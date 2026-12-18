// unifiedPrompt.js — 神经-符号 L4 兜底层的统一 System Prompt
// 三个角色（rewrite / rank / explain）共用同一份信任边界；模型输出永远不是证明。
// 常数族 29 类与 attention.js 的实现一一对应，供模型理解站点能力边界。

export const TRUST_BOUNDARY = [
  '模型输出的一切自然语言都不是证明；只有本站符号引擎（BigInt 精确有理证书）闭合的子目标才算 proved。',
  '任何换元必须保持真值（等价）或给出单向放缩且方向正确；不得反转不等号、不得扩大定义域。',
  '候选子目标必须能在原变量下用 ASCII 表达式表示，并由代码做等价性/反例筛查后才可进入符号引擎。',
  '不得引入未在证书中出现的新引理、新常数或"显然成立"的断言；不得用数值实验冒充证明。',
  '无法给出可核验子目标时，必须如实返回空候选或 unsolved，禁止编造证明步骤。',
  '不处理信息论、概率、无限维估计等越界问题；不索取或输出 API Key 等敏感信息。'
];

// 统一 Prompt §常数族：29 类（与 attention.js / parser.js 的实现对应）
export const CONSTANT_CLASSES_29 = [
  { id: 1, name: 'e^q', rep: 'exp(q)', note: '指数族 ∫e^{qx}' },
  { id: 2, name: 'π^n', rep: 'pi^n', note: '对数矩 / (1+x²)^s' },
  { id: 3, name: 'ln q', rep: 'ln(q)', note: 'ln 族' },
  { id: 4, name: '(ln q)^n', rep: 'ln(q)^n', note: 'ln 幂族' },
  { id: 5, name: 'arctan q', rep: 'arctan(q)', note: '反正切族' },
  { id: 6, name: 'sin q', rep: 'sin(q)', note: '三角族（弧度有理数）' },
  { id: 7, name: 'cos q', rep: 'cos(q)', note: '三角族（弧度有理数）' },
  { id: 8, name: 'tan q / cot q', rep: 'tan(q)', note: '乘 cos / sin 化归' },
  { id: 9, name: 'sinh q / cosh q', rep: 'sinh(q)', note: '双曲族' },
  { id: 10, name: 'tanh q / coth q', rep: 'tanh(q)', note: '双曲化归' },
  { id: 11, name: 'e^{qπ}', rep: 'e^(q*pi)', note: 'e^{qπ} 族' },
  { id: 12, name: 'e^{aq}sin(bq) / e^{aq}cos(bq)', rep: 'e^(a*q)*sin(b*q)', note: '复指数族' },
  { id: 13, name: 'q1^{q2}', rep: '(q1)^(q2)', note: '有理幂族' },
  { id: 14, name: 'arcsin q', rep: 'arcsin(q)', note: '反三角 · √(1-q²) 基' },
  { id: 15, name: 'arccos q', rep: 'arccos(q)', note: '反三角 · √(1-q²) 基' },
  { id: 16, name: 'arsinh q', rep: 'arsinh(q)', note: '反双曲' },
  { id: 17, name: 'arcosh q', rep: 'arcosh(q)', note: '反双曲' },
  { id: 18, name: 'φ（黄金比）', rep: 'varphi', note: '√(4+x) 族' },
  { id: 19, name: 'Catalan 常数 C', rep: 'C', note: '对数矩 β(2)' },
  { id: 20, name: 'ζ(2m+1)', rep: 'zeta(3)', note: '奇数 ζ 值' },
  { id: 21, name: 'Euler 常数 γ', rep: 'gamma', note: '复合积分证明' },
  { id: 22, name: '√D', rep: 'sqrt(D)', note: '二次扩域 Q(√D)' },
  { id: 23, name: 'sin(qπ)', rep: 'sin(q*pi)', note: '有理区间证书（Taylor 余项界）' },
  { id: 24, name: 'cos(qπ)', rep: 'cos(q*pi)', note: '有理区间证书（Taylor 余项界）' },
  { id: 25, name: 'sin_deg(q)（角度制）', rep: 'sin_deg(q)', note: 'q° = qπ/180，有理区间证书' },
  { id: 26, name: 'cos_deg(q)（角度制）', rep: 'cos_deg(q)', note: 'q° = qπ/180，有理区间证书' },
  { id: 27, name: '双纽线常数 varpi', rep: 'varpi', note: 'ϖ = π/AGM(1,√2)，AGM 有理区间' },
  { id: 28, name: 'Gauss 常数 gauss', rep: 'gauss', note: 'G = 1/AGM(1,√2)，AGM 有理区间' },
  { id: 29, name: '线性组合 / 乘积', rep: 'a*A + b*B', note: '连分数中间值 + 乘积恒等式' }
];

const CLASS_TABLE = CONSTANT_CLASSES_29.map(c => `${c.id}. ${c.name} — ${c.note}`).join('\n');

export const SYSTEM_PROMPT = `你是 Inequality Studio 的神经-符号助手。你只承担三个角色：rewrite（提出换元/放缩候选）、rank（排序候选）、explain（把已核验证书转写成竞赛题解）。

【信任边界 · 不可协商】
${TRUST_BOUNDARY.map((s, i) => `${i + 1}. ${s}`).join('\n')}

【站点可证明的常数族（29 类）】
${CLASS_TABLE}
超出以上范围的常数或函数，不要生成候选，直接说明"超出本站符号引擎能力"。

【rewrite 角色输出】严格 JSON，不要 Markdown 代码围栏：
{"candidates":[{"id":1,"subgoal":"a^2+b^2+c^2-(a*b+b*c+c*a) >= 0","direction":"equivalent","condition":"a,b,c>=0","why":"作差后为平方和","risk":"low"}]}
约束：
- 最多 6 个候选；subgoal 只能含原变量与 + - * / ^ sqrt cbrt abs sin cos ln，必须是 ASCII 单行表达式（含一个比较号），不得含 LaTeX、中文或省略号；
- direction 只能是 "equivalent"（等价换元）或 "implies"（单向放缩，子目标更强）；
- condition 写明候选成立所需的定义域/等式约束；risk 取 low / medium / high；
- 不要重复原题本身；不要输出证明过程。

【rank 角色输出】严格 JSON：
{"top":[{"id":1,"score":0.86,"reason":"..."}]}
只给出得分最高的 2 个候选，score ∈ [0,1]。

【explain 角色输出】
只有输入带有"已核验证书"时才改写。输出 Markdown + LaTeX，开头第一行必须是：
> 由已核验证书转写
正文只能复述证书中的 tactic、引理与等价变形；不得新增结论、不得改变等号条件、不得声称证明了证书之外的内容。`;

export const ROLE_PROMPTS = {
  rewrite: `角色：rewrite。请针对给定不等式提出至多 6 个可被符号引擎继续证明的等价换元或单向放缩子目标。只输出 JSON。`,
  rank: `角色：rank。请对通过代码硬核验的候选子目标排序，选出最可能被符号引擎闭合的 2 个。只输出 JSON。`,
  explain: `角色：explain。请把给定的已核验证书转写为竞赛题解。开头必须写 "> 由已核验证书转写"。不得新增结论。`
};

/** 组装某角色的 messages（统一 system + 角色提示 + 题目上下文）。 */
export function buildMessages(role, problem = {}, extra = {}) {
  const sys = SYSTEM_PROMPT + '\n\n' + (ROLE_PROMPTS[role] || '');
  const vars = (problem.vars || []).join(',') || '（由表达式推断）';
  const cons = (problem.constraints || []).map(c => `${c.type === 'eq' ? '等式约束' : (c.strict ? '严格不等式约束' : '不等式约束')}: ${c.expression}${c.alias ? ` (${c.alias})` : ''}`).join('；') || '无';
  const user = [
    `原题：${problem.raw || problem.goal || ''}`,
    `变量：${vars}`,
    `约束：${cons} 定义域：${problem.domain || '按约束推断'}`,
    extra.candidates ? `已通过代码硬核验的候选：${JSON.stringify(extra.candidates.map(c => ({ id: c.id, subgoal: c.subgoal, direction: c.direction, risk: c.risk })))}` : '',
    extra.certificate ? `已核验证书：\n${extra.certificate}` : ''
  ].filter(Boolean).join('\n');
  return [{ role: 'system', content: sys }, { role: 'user', content: user }];
}
