// plan.js — rewrite + rank 两个 task 的落地
// 说明：本站是纯前端符号引擎，无 LLM。这里用「本站实际实现的 tactic 族 + 启发式排序」
//      替代 prompt 中的神经 rewrite/rank，输出同样带 tactic / precondition / cost 的可审计结构。
//      排序为符号启发式（按 cost 与可关闭性），不是神经网络打分，front-end 会如实标注。

const LEMMA_HINT = {
  normalize: 'uvw / pqr 归约（L003）',
  sum_of_squares: 'SOS 平方和分解（L001）',
  cyclic_sos: '轮换约化 SOS 平方和（L001）',
  scale_amgm: '加权 AM-GM 单项式覆盖（L002）',
  homogenize: '通分 / 齐次化（L000）',
  nonneg_certificate: 'Bernstein / Sturm 非负证书（L005）',
  integral_representation: '注意力积分表示（L004）',
  substitution: 'b=c 代入（L003）',
  buffalo_way: 'Buffalo Way 排序 + 差量代换（L007）',
  tangent_line: '切线法 + Bernstein/Sturm（L008）',
  abc1_substitution: 'abc=1 齐次化代换 a=x/y（L009）'
};

/**
 * generateRewrites — 对应 prompt §2.2 rewrite task。
 * 只生成「本站确实实现」的等价变换候选，带适用条件与代价；不做放缩（放缩由引理库枚举）。
 */
export function generateRewrites(ir) {
  const out = [];
  const push = (tactic, before, after, equivalence, precondition, cost) =>
    out.push({ tactic, before, after, equivalence, precondition, cost });

  if (ir.task_class === 'B') {
    push('integral_representation', ir.goal, '∫₀¹ f(x)dx（f 显然非负）',
      '恒等变形：常数差写成定积分', '被积函数在区间上非负；系数在 Q 或 Q(√D) 中精确求解', 1);
    return out;
  }

  // A 类：先看类别
  if (ir.class === 'rational') {
    push('homogenize', ir.goal, '通分后分子的多项式 ≥ 0',
      '等价变形：分母在定义域内为正', '分母非零且符号确定（通常需变量非负）；不等号方向保持', 1);
  }
  if (ir.class === 'radical') {
    // 根式引擎已上线：单根号移项平方、配对 Cauchy、常数根号孤立平方、Hölder 等
    push('substitution', ir.goal, '（根式：移项平方 / 配对 Cauchy / Hölder 去根号）',
      '等价化后交给代数引擎', '平方要求被移项的一侧非负；立方根用 Hölder / 立方代换', 3);
    return out;
  }
  if (ir.class === 'transcendental') {
    push('substitution', ir.goal, '（超越函数与变量：不在代数引擎范围）',
      '未生成可用变换', '信息论/概率/超越估计建议专门工具', 5);
    return out;
  }

  const st = ir.structure || {};
  // sum_of_squares 与 tangent_line 两族不得省略（prompt 红线，消融显示关键）
  // 本站以 sum_of_squares 覆盖实数域恒真；tangent_line 尚未实现，明确标注为不可用候选。
  if (st.symmetric && st.homogeneous) {
    push('normalize', ir.goal, 'F(q,r)（p=1）',
      '齐次归一化：固定 p=a+b+c=1', '对称齐次；齐次时不妨设 p=1，方向保持', 1);
    push('substitution', 'F(q,r)', 'b=c=t 时的单变量多项式',
      'uvw 原理：r 单调/凹凸 ⇒ 最值在两变量相等处', '关于 r 至多一次或凹；端点对应 b=c', 2);
    push('nonneg_certificate', '单变量多项式', 'Bernstein 基系数全非负',
      '等价变形：换 Bernstein 基', '区间 [0,1]；系数非负即证', 1);
  }
  const isCyclic = !!(st.cyclic && !st.symmetric);
  push('sum_of_squares', ir.goal, 'Σ dᵢ Qᵢ(x)²（dᵢ ≥ 0）',
    '恒等变形：P = vᵀAv，精确有理 LDLᵀ', isCyclic
      ? '实数域恒真；轮换矩阵加不变约束降维后搜索半正定 Gram（如 Vasc）'
      : '实数域恒真；需存在半正定 Gram 矩阵', isCyclic ? 1 : 2);
  if (isCyclic) push('cyclic_sos', ir.goal, '轮换约化的平方和分解',
    '恒等变形：A_{σ(i),σ(j)}=A_{i,j} 降维 + LDLᵀ', '轮换对称齐次式；用 n 个循环移位约束大幅削减自由度', 1);
  push('scale_amgm', ir.goal, 'Σ wᵢ·正项 ≥ 负单项式',
    '等价变形：负项写成正项加权几何平均', '变量非负；权重非负且指数平衡', 2);
  // 轮换/非对称齐次式（三元非负）：Buffalo Way
  if (ir.n === 3 && (isCyclic || !st.symmetric)) {
    push('buffalo_way', ir.goal, '按变量全序作差量代换 b=a+u,c=a+u+v',
      '等价变形：排序假设 + 差量代换，展开后逐分支闭合', '三元齐次，变量非负；轮换式 2 分支、非对称式 6 分支', 2);
  }
  // 可分离 + 和约束：切线法
  if (st.homogeneous === false && /\b([a-z])\+([a-z])\+([a-z])=/.test(JSON.stringify(ir.constraints || {}))) {
    push('tangent_line', ir.goal, '在均值点作一阶切线 L(x)，累加',
      '单向放缩（下界）：Σg(xᵢ) ≥ ΣL(xᵢ)', '可分离形如 Σg(xᵢ)+c，带和约束 Σxᵢ=k', 2);
  }
  // 等式约束 abc=1
  const eqStr = JSON.stringify(ir.constraints && ir.constraints.eq_constraints || {});
  if (/abc|b\*c|a\*b\*c/.test(eqStr)) {
    push('abc1_substitution', ir.goal, 'a=x/y,b=y/z,c=z/x 齐次化',
      '等价代换：abc=1 自动满足，两边乘正数', 'abc=1，变量为正', 1);
  }

  return out;
}

/**
 * rankCandidates — 对应 prompt §2.3 rank task 的符号替代。
 * 维度：齐次/解耦、树深度下降、可被引理/SOS 关闭、方向保持。
 * 明确标注为启发式，不伪造 confidence 为神经置信度。
 */
export function rankCandidates(ir, cands) {
  if (!cands.length) return { reasoning: '无候选变换。', ranking: [], best: null, heuristic: true, confidence: 0 };
  const reasoning = [];
  const scored = cands.map((c, i) => {
    let s = 6 - c.cost;                       // cost 越低越优
    const reason = [];
    if (c.tactic === 'normalize') { s += 2; reason.push('齐次归一化解耦，降低自由度'); }
    if (c.tactic === 'nonneg_certificate') { s += 2; reason.push('直接以非负系数关闭，接近平凡证明'); }
    if (c.tactic === 'sum_of_squares' || c.tactic === 'integral_representation') { s += 1; reason.push('引理/证书可直接关闭子式'); }
    // 轮换四次式（如 Vasc）：轮换约化 SOS 与 Buffalo Way 是最直接的通道，优先排
    const st = ir.structure || {};
    if (st.cyclic && !st.symmetric && st.degree === 4 && (c.tactic === 'sum_of_squares' || c.tactic === 'cyclic_sos' || c.tactic === 'buffalo_way')) {
      s += 3; reason.push('轮换四次式：轮换约化 SOS / BW 可一步关闭');
    }
    if (c.tactic === 'abc1_substitution') { s += 2; reason.push('abc=1 代换直接齐次化，降为非负域问题'); }
    if (c.tactic === 'tangent_line') { s += 1; reason.push('可分离和约束：切线法一步降为单变量非负证书'); }
    if (c.tactic === 'homogenize') { s += 1; reason.push('先通分化为多项式，树深度下降'); }
    if (c.cost >= 5) { s -= 10; reason.push('本站未实现/不在范围，直接淘汰'); }
    // 方向保持：precondition 中声明方向保持的加分
    if (/方向保持|方向未反转/.test(c.precondition || '')) s += 0.5;
    reasoning.push(`${c.tactic}：${reason.join('；') || '一般变换'}（cost ${c.cost} → 分 ${s.toFixed(1)}）`);
    return { id: `s${i + 1}`, c, score: s };
  });
  scored.sort((a, b) => b.score - a.score);
  const ranking = scored.map(x => x.id);
  const best = scored[0].score > 0 ? scored[0].id : null;
  return {
    reasoning: '符号启发式排序（非神经排序）：' + reasoning.join(' | '),
    ranking, best, heuristic: true,
    // 分数差归一化到 0~1，仅表示相对偏好强度，非神经置信度
    confidence: scored.length > 1 ? Math.min(0.99, (scored[0].score - scored[1].score + 3) / 12) : 0.9
  };
}

/** 把 rewrite 候选 + rank 结果打包成管线可附带的 plan 结构。 */
export function buildPlan(ir) {
  const rewrites = generateRewrites(ir);
  const rank = rankCandidates(ir, rewrites);
  return { rewrites, rank };
}
