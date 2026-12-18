// ir.js — parse task：把用户输入结构化为统一 IR（对应统一 prompt §1.1）
import { parse, toPoly, collectVars, toTerms, valueOfTerms } from './parser.js?sharecode=ZYJUMM427X';
import { isSymmetric } from './triples.js?sharecode=ZYJUMM427X';
import { Poly, cyclicInvariant } from './core.js?sharecode=ZYJUMM427X';

// 轮换判别：复用 core 的共享实现（与 triples.js 的 SOS 降维使用同一逻辑）
export function isCyclic(P, n) { return cyclicInvariant(P, n); }

// 齐次判别与次数
function homogeneity(P) {
  const terms = P.terms();
  if (!terms.length) return { degree: 0, homogeneous: true };
  const degs = new Set(terms.map(t => t.e.reduce((a, x) => a + x, 0)));
  return { degree: Math.max(...degs), homogeneous: degs.size === 1 };
}

// 类别判别
const CONST_NAMES = ['pi', 'phi', 'varphi', 'gamma', 'C', 'varpi', 'gauss', 'zeta'];
// 变量名：单字母，或带下标的 x1 / x_2 / a_1（竞赛常用的下标变量）
const VAR_NAME = /^[A-Za-z](?:_?\d+)?$/;
function collectLetterNames(ast, out = new Set()) {
  if (!ast || typeof ast !== 'object') return out;
  if (ast.type === 'name' && VAR_NAME.test(ast.name)) out.add(ast.name);
  if (ast.type === 'paren' || ast.type === 'neg') collectLetterNames(ast.a, out);
  if (ast.type === 'bin') { collectLetterNames(ast.l, out); collectLetterNames(ast.r, out); }
  if (ast.type === 'call') ast.args.forEach(a => collectLetterNames(a, out));
  if (ast.type === 'cmp') { collectLetterNames(ast.l, out); collectLetterNames(ast.r, out); }
  return out;
}
function classify(src, ast, ctxLetters = new Set()) {
  // 根式判定：sqrt / cbrt / √ / 分数幂（^(1/2)、^(1/3)、^(2/3) 会被 parser 归一为根式）
  const hasRoot = /sqrt|cbrt|√|\^\s*\(\s*-?\d+\s*\/\s*\d+\s*\)/.test(src);
  const hasDiv = /[a-zA-Z]\s*\/|\/\s*\(|\)\s*\/|\/\s*[a-zA-Z]/.test(src);
  let transcendental = false, eUsed = false, cUsed = false;
  const letters = new Set();
  const walk = (n) => {
    if (!n || typeof n !== 'object') return;
    if (n.type === 'call' && !['sqrt', 'cbrt', 'abs', 'cyc', 'sym', 'prod_cyc'].includes(n.fn)) transcendental = true;
    if (n.type === 'name') {
      if (n.name === 'e') eUsed = true;
      else if (n.name === 'C') cUsed = true;
      else if (VAR_NAME.test(n.name)) letters.add(n.name);
      else if (CONST_NAMES.includes(n.name)) transcendental = true;
    }
    if (n.type === 'paren') walk(n.a);
    if (n.type === 'neg') walk(n.a);
    if (n.type === 'bin') { walk(n.l); walk(n.r); }
    if (n.type === 'call') n.args.forEach(walk);
    if (n.type === 'cmp') { walk(n.l); walk(n.r); }
  };
  walk(ast);
  // e / C 的上下文消歧：按竞赛惯例，a,b,c,d,e 五元题里的 e、三角题里的 A,B,C 都是变量。
  // 判据联合目标式与全部约束的字母集合（只看目标式会把「A+B+C 出现于约束」的情况漏掉）。
  const all = new Set([...letters, ...ctxLetters]);
  // e 只有在「没有任何其他变量、且约束也未声明 e」时才视为自然常数；
  // a^2+e^2>=3ae 这类五元/多元题里的 e 必须按变量处理。exp(...) 已由 call 分支拦截。
  if (eUsed && letters.size === 0 && !ctxLetters.has('e')) transcendental = true;
  // C 只有孤立出现（没有 A/B 也没有其他变量）时才按卡塔兰常数处理
  if (cUsed && !(all.has('A') || all.has('B') || all.size >= 2)) transcendental = true;
  if (transcendental) return 'transcendental';
  if (hasRoot) return 'radical';
  if (hasDiv) return 'rational';
  return 'polynomial';
}

// 拆分比较式；无比较号时默认 ">= 0"
// 先把 LaTeX 关系符（\geqslant / \ge / \geq 等）统一成 ASCII，再切分，否则会切出 ">=slant" 之类的残片。
function splitGoal(raw0) {
  const raw = String(raw0 || '')
    .replace(/\\geqslant|\\geqq|\\geq|\\ge(?![a-zA-Z])/g, '>=')
    .replace(/\\leqslant|\\leqq|\\leq|\\le(?![a-zA-Z])/g, '<=')
    .replace(/\\neq/g, '!=')
    .replace(/≥/g, '>=').replace(/≤/g, '<=');
  // != 不是良序关系，必须先单独识别，避免被后面的 '=' 拆成残缺比较式。
  const ne = raw.match(/^(.*?)\s*!=\s*(.*)$/);
  if (ne) return { lhs: ne[1].trim(), relation: '!=', rhs: ne[2].trim() };
  // 连不等式：只取第一段作为主目标，并在 parseIR 中登记歧义，由外层 splitChain 分段求证。
  const chain = raw.match(/^(.*?)\s*(<=|>=|≤|≥|<|>)\s*(.+?)\s*(<=|>=|≤|≥|<|>)\s*([^<>≤≥]+)$/);
  if (chain) return { lhs: chain[1].trim(), relation: chain[2], rhs: chain[3].trim(), chain: true };
  const m = raw.match(/^(.*?)(>=|<=|>|<|=)(.*)$/);
  if (!m) return { lhs: raw.trim(), relation: '>=', rhs: '0' };
  const rel = m[2];
  return { lhs: m[1].trim(), relation: rel, rhs: m[3].trim() };
}

// 把 goal 归一为 LHS-RHS，relation 归一为 >= 或 >
function normalize(lhs, relation, rhs) {
  // 统一为 expr >= 0 / expr > 0：<= 与 < 时取负
  const flip = relation === '<=' || relation === '<';
  const strict = relation === '>' || relation === '<';
  return { expr: `(${lhs})-(${rhs})`, flipped: flip, relation: strict ? '>' : '>=' };
}

function equalityGuess(P, n) {
  if (!P || n < 2) return [];
  const out = [];
  try {
    const ones = new Array(n).fill(1);
    if (Math.abs(P.evaluateNum(ones)) < 1e-12) out.push(n === 3 ? 'a=b=c' : '所有变量相等');
  } catch (e) { /* ignore */ }
  return out;
}

/**
 * parseIR — 对应 prompt 的 parse task。
 * @param {string} raw 用户原话中的数学式（可含或不含比较号）
 * @param {Array} constraints 约束数组 [{type:'ineq'|'eq', expression, alias}]
 * @param {{domain?:'R_+'|'R'|null}} opts
 */
export function parseIR(raw, constraints = [], opts = {}) {
  const ir = {
    goal: '', relation: '>=', vars: [], domain: opts.domain || null,
    constraints: { ineq_constraints: [], eq_constraints: {} },
    structure: { degree: null, homogeneous: false, symmetric: false, cyclic: false },
    class: 'polynomial', n: 0, equality_cases: [], ambiguities: [], task_class: 'A'
  };
  const notes = ir.ambiguities;

  const { lhs, relation, rhs, chain } = splitGoal(raw);
  const norm = normalize(lhs, relation, rhs);
  ir.relation = norm.relation;
  ir.lhs = lhs; ir.rhs = rhs; ir.rawRelation = relation;
  if (chain) notes.push('连不等式：IR 只记录首段，完整链式拆分由外层证明管线逐段核验');
  if (relation === '!=') notes.push('!= 不是不等式关系：已拒绝签发任何成立/不成立结论');

  for (const c of constraints) {
    if (!c.expression || !c.expression.trim()) continue;
    // 结构化的 ineq_constraints 必须保留 strict 标记，不能只留表达式字符串。
    if (c.type === 'ineq') ir.constraints.ineq_constraints.push({ expr: c.expression.trim(), strict: !!c.strict });
    else ir.constraints.eq_constraints[c.expression.trim()] = (c.alias && c.alias.trim()) || '';
  }

  // 先按多项式解析（变量=单字母）
  let ast = null, polyErr = null;
  const src = norm.flipped ? `(${rhs})-(${lhs})` : `(${lhs})-(${rhs})`;
  try { ast = parse(src, 'poly'); } catch (e) { polyErr = e; }

  if (ast) {
    // 约束里的字母也参与 e / C 的变量消歧（五元题常在约束里才出现 e）
    const ctxLetters = new Set();
    for (const c of constraints) {
      for (const mm of String(c.expression || '').matchAll(/[A-Za-z](?:_?\d+)?/g)) {
        if (VAR_NAME.test(mm[0])) ctxLetters.add(mm[0]);
      }
    }
    let vars = [...collectVars(ast)].filter(v => VAR_NAME.test(v) && !['pi', 'varpi', 'gauss', 'e', 'phi', 'varphi', 'gamma', 'C', 'zeta'].includes(v)).sort();
    const cls = classify(raw, ast, ctxLetters);
    const names = new Set([...collectVars(ast), ...ctxLetters]);
    // e / C 被判为普通变量（多元代数题）时纳入变量集
    if (names.has('e') && cls !== 'transcendental') vars.push('e');
    if (names.has('C') && cls !== 'transcendental' && (ctxLetters.has('A') || ctxLetters.has('B') || vars.length >= 2)) vars.push('C');
    vars = [...new Set(vars)].sort();
    ir.vars = vars; ir.n = vars.length;
    ir.class = cls;
    ir.goal = src;

    let P = null;
    try { P = toPoly(ast, vars); } catch (e) { P = null; }
    if (P) {
      const h = homogeneity(P);
      ir.structure.degree = h.degree;
      ir.structure.homogeneous = h.homogeneous;
      // 对称/轮换判定要枚举 n! 个置换：n ≥ 7 时单是判定就要 4 秒以上，直接跳过（只影响展示标签）
      if (vars.length <= 6 && P.m.size <= 400) {
        try { ir.structure.symmetric = isSymmetric(P, vars.length); } catch (e) { /* */ }
        try { ir.structure.cyclic = isCyclic(P, vars.length); } catch (e) { /* */ }
      }
      ir.equality_cases = equalityGuess(P, vars.length);
    } else {
      // 分式/根式：给不出多项式结构
      if (ir.class === 'rational') notes.push('含有分式：分母需非零；引擎将自动通分后处理');
      if (ir.class === 'radical') notes.push('含有根式：根号内需非负');
    }

    if (ir.class === 'transcendental') {
      // 含变量又含超越函数：不是本引擎的处理对象
      ir.task_class = vars.length ? 'A' : 'B';
      if (vars.length) notes.push('含超越函数与变量：不在代数引擎范围内');
    }
    if (!vars.length) ir.task_class = 'B';
  } else {
    // 常数模式（π、e、ln q…）
    ir.task_class = 'B'; ir.class = 'transcendental'; ir.n = 0;
    ir.goal = src;
    try {
      const astC = parse(src, 'const');
      const t = toTerms(astC);
      ir._numeric = valueOfTerms(t);
    } catch (e) {
      // 区分「多元代数式解析失败」与「常数解析失败」：剔除已知常数名后仍有字母即视为含变量
      const bare = raw.replace(/\b(pi|varpi|gauss|phi|varphi|gamma|zeta|C|e)\b/g, '');
      const looksAlgebraic = /[A-Za-z]/.test(bare);
      notes.push((looksAlgebraic ? '代数式解析失败：' : '常数解析失败：') + (polyErr ? polyErr.message : e.message));
    }
  }

  // 定义域与歧义
  if (ir.task_class === 'A') {
    if (!ir.domain) {
      // 非负域只能由「每个变量都有显式单变量非负约束」推出；
      // a,b,c >= -1 或 2-x²-y² >= 0 这类非变量约束一律按实数域 R 处理，防 uvw/AM-GM 越界误证。
      const bare = new Set(ir.constraints.ineq_constraints.map(o => (typeof o === 'string' ? o : o.expr).replace(/\s+/g, '').replace(/^\(?([A-Za-z](?:_?\d+)?)\)?(?:-0|-\(0\))?$/, '$1')).filter(s => /^[A-Za-z](?:_?\d+)?$/.test(s)));
      const allNonneg = ir.vars.length > 0 && ir.vars.every(v => bare.has(v));
      ir.domain = allNonneg ? 'R_+' : 'R';
      notes.push(allNonneg
        ? '定义域按所给非负约束取 R_+'
        : (ir.constraints.ineq_constraints.length
          ? '约束不是逐变量非负：按实数域 R 处理，禁用只在非负象限成立的引擎'
          : '未指定变量定义域，默认按实数 R 处理；若变量非负请添加约束（如 a,b,c ≥ 0）'));
    }
    if (!ir.constraints.ineq_constraints.length && (ir.class === 'rational' || ir.class === 'radical')) {
      notes.push('分式/根式通常需要变量非负或分母非零的假设，当前未给出');
    }
  }
  return ir;
}

// IR 摘要（前端 chips 用）
export function irSummary(ir) {
  const chips = [];
  chips.push(ir.task_class === 'B' ? '常数比较' : `${ir.n} 元`);
  if (ir.structure.degree != null) chips.push(`${ir.structure.degree} 次`);
  if (ir.structure.homogeneous) chips.push('齐次');
  if (ir.structure.symmetric) chips.push('对称');
  else if (ir.structure.cyclic) chips.push('轮换');
  chips.push({ polynomial: '多项式', rational: '有理式', radical: '根式', transcendental: '超越式' }[ir.class] || ir.class);
  chips.push(ir.domain === 'R_+' ? 'R₊' : 'R');
  return chips;
}
