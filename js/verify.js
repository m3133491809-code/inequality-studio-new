// verify.js — 信任边界：数值求值、恒等核验、反例搜索、五法官自检（统一 prompt §1.4 / §2.4）
import { parse, toPoly, collectVars } from './parser.js?sharecode=ZYJUMM427X';
import { Q, Q0, Q1, Poly } from './core.js?sharecode=ZYJUMM427X';

// ---------- 数值求值（双精度，用于方向判断与反例；不作精确证明） ----------
const M = Math;
const FN = {
  sqrt: M.sqrt, cbrt: M.cbrt || (x => M.sign(x) * M.pow(M.abs(x), 1 / 3)), ln: M.log, log: M.log, exp: M.exp, abs: M.abs,
  sin: M.sin, cos: M.cos, tan: M.tan, sinh: M.sinh, cosh: M.cosh, tanh: M.tanh,
  asin: M.asin, acos: M.acos, atan: M.atan, arcsin: M.asin, arccos: M.acos, arctan: M.atan,
  asinh: M.asinh, acosh: M.acosh, atanh: M.atanh, arsinh: M.asinh, arcosh: M.acosh
};
function evalNode(node, env) {
  switch (node.type) {
    case 'num': return parseFloat(node.v);
    case 'name': {
      // 变量优先：五个及以上变量的题常用 e 作变量名，不能先被自然常数 Math.E 覆盖
      if (env && node.name in env) return env[node.name];
      if (node.name === 'pi') return M.PI;
      if (node.name === 'e') return M.E;
      throw new Error('未知符号 ' + node.name);
    }
    case 'paren': return evalNode(node.a, env);
    case 'neg': return -evalNode(node.a, env);
    case 'bin': {
      const l = evalNode(node.l, env), r = evalNode(node.r, env);
      switch (node.op) {
        case '+': return l + r; case '-': return l - r;
        case '*': return l * r;
        case '/':
          // 分母趋零的点没有讨论意义（强分式题的反例常贴着边界出现），直接丢弃该采样点
          if (!isFinite(r) || M.abs(r) < 1e-12) throw new Error('分母趋零，丢弃该点');
          return l / r;
        case '^': return M.pow(l, r);
      }
    }
    case 'call': {
      const f = FN[node.fn];
      if (!f) throw new Error('不支持的函数 ' + node.fn);
      const args = node.args.map(a => evalNode(a, env));
      // 定义域外（如 sqrt 负数、ln 非正）直接抛错，由采样层丢弃该点，避免 NaN 污染方向判断
      if (node.fn === 'sqrt' && (args[0] < -1e-15)) throw new Error('sqrt 定义域外，丢弃该点');
      if (node.fn === 'cbrt') return M.cbrt ? M.cbrt(args[0]) : M.sign(args[0]) * M.pow(M.abs(args[0]), 1 / 3);
      if ((node.fn === 'ln' || node.fn === 'log') && args[0] <= 0) throw new Error('ln 定义域外，丢弃该点');
      return f(...args);
    }
    case 'cmp': throw new Error('比较号不应出现在子表达式');
  }
  throw new Error('无法求值');
}

/** 编译为数值函数。vars 决定参数顺序；extra 为别名→表达式 的附加定义。 */
export function compileNumeric(src, vars = [], extra = {}) {
  const ast = parse(src, 'poly');
  // 别名表达式在编译期解析一次（原先每次求值都重新 parse，6 变量题会放大成百万次解析）
  const aliasAsts = [];
  const aliasNames = Object.keys(extra);
  if (aliasNames.length) {
    for (const alias of aliasNames) {
      if (!/^[A-Za-z][A-Za-z0-9_]*$/.test(alias)) continue;
      try { aliasAsts.push([alias, parse(extra[alias], 'poly')]); } catch (e) { /* 无法解析的别名跳过 */ }
    }
  }
  return (point, env2 = {}) => {
    const env = {};
    vars.forEach((v, i) => { env[v] = point[i]; });
    // 别名（递归一层即可，别名通常是简单多项式）
    for (const [alias, aast] of aliasAsts) {
      try { env[alias] = evalNode(aast, env); } catch (e) { /* ignore */ }
    }
    Object.assign(env, env2);
    return evalNode(ast, env);
  };
}

// ---------- 采样 ----------
function randPoint(n, scale) {
  return Array.from({ length: n }, () => (M.random() * 2 - 1) * scale);
}
function specialPoints(n) {
  const pts = [];
  const base = [
    new Array(n).fill(1),
    new Array(n).fill(0),
    Array.from({ length: n }, (_, i) => i + 1),
    Array.from({ length: n }, (_, i) => (i % 2 ? 2 : 1)),
    Array.from({ length: n }, (_, i) => (i === 0 ? 4 : 1)),
  ];
  for (const b of base) pts.push(b);
  // 两变量相等 / 一变量为零
  for (let k = 0; k < n; k++) {
    const p = new Array(n).fill(1); p[k] = 0; pts.push(p);
    const q = new Array(n).fill(2); q[k] = 5; pts.push(q);
    // 近边界严格正点：强分式题的反例常出现在某变量趋 0 处，这里用 1/100 与 1/10 探边
    const s1 = new Array(n).fill(1); s1[k] = 0.01; pts.push(s1);
    const s2 = new Array(n).fill(1); s2[k] = 0.1; pts.push(s2);
  }
  return pts;
}

function constraintFns(constraints = [], vars = []) {
  const ineq = [], eq = [], strict = [], aliases = {}, rawEq = [];
  for (const c of constraints) {
    if (!c.expression || !c.expression.trim()) continue;
    const ex = c.expression.trim();
    const alias = (c.alias && c.alias.trim()) || '';
    if (alias && /^[A-Za-z][A-Za-z0-9_]*$/.test(alias)) aliases[alias] = ex;
    try {
      const f = compileNumeric(ex, vars, aliases);
      (c.type === 'ineq' ? ineq : eq).push(f);
      if (c.type === 'ineq' && c.strict) strict.push(f);
      if (c.type === 'eq') rawEq.push(ex);
    } catch (e) { /* 无法求值的约束跳过（采样时不筛） */ }
  }
  return { ineq, eq, strict, aliases, rawEq };
}

// 等式约束参数化采样：识别 a+b+c-k / a*b*c-1 / a^2+b^2+c^2-k，
// 以及一般单等式约束的阻尼牛顿投影，生成满足等式的候选点。
function equalityParamSamples(cf, vars, count) {
  const out = [];
  const raw = cf.rawEq || [];
  const idx = new Map(vars.map((v, i) => [v, i]));
  const eqFns = cf.eq;
  const needNonneg = cf.ineq.length > 0;
  for (let t = 0; t < count; t++) {
    const pt = new Array(vars.length).fill(0);
    let handled = false;
    for (const ex of raw) {
      const s = ex.replace(/\s+/g, '');
      // a+b+c-k
      let m = s.match(/^([a-z])\+([a-z])\+([a-z])-(\d+(?:\/\d+)?)$/);
      if (m && [m[1], m[2], m[3]].every(v => idx.has(v))) {
        const k = eval(m[4]);
        let w = [M.random() + 1e-6, M.random() + 1e-6, M.random() + 1e-6];
        const sum = w.reduce((a, x) => a + x, 0);
        w = w.map(x => x / sum * k);
        [m[1], m[2], m[3]].forEach((v, i) => pt[idx.get(v)] = w[i]);
        handled = true; break;
      }
      // a*b*c-1
      m = s.match(/^([a-z])\*([a-z])\*([a-z])-1$/);
      if (m && [m[1], m[2], m[3]].every(v => idx.has(v))) {
        let a = 0.1 + M.random() * 3, b = 0.1 + M.random() * 3;
        // 实数域（无 a,b,c≥0 约束）必须覆盖偶数个负号的象限：a,b<0 时 c=1/(ab)>0
        if (!needNonneg && t % 2 === 1) { a = -a; b = -b; }
        const c = 1 / (a * b);
        pt[idx.get(m[1])] = a; pt[idx.get(m[2])] = b; pt[idx.get(m[3])] = c;
        handled = true; break;
      }
      // a^2+b^2+c^2-k
      m = s.match(/^([a-z])\^2\+([a-z])\^2\+([a-z])\^2-(\d+(?:\/\d+)?)$/);
      if (m && [m[1], m[2], m[3]].every(v => idx.has(v))) {
        const k = eval(m[4]);
        let w = [M.random() * 2 - 1, M.random() * 2 - 1, M.random() * 2 - 1];
        if (needNonneg) w = w.map(x => M.abs(x) + 1e-6);
        const norm = M.sqrt(w.reduce((a, x) => a + x * x, 0)) || 1;
        w = w.map(x => x / norm * M.sqrt(k));
        [m[1], m[2], m[3]].forEach((v, i) => pt[idx.get(v)] = w[i]);
        handled = true; break;
      }
    }
    if (!handled && eqFns.length) {
      // 单/多等式：随机点 + 对每个等式轮流做阻尼牛顿投影（多约束等价于联合投影的 Gauss-Seidel 版）
      let x = Array.from({ length: vars.length }, () => (needNonneg ? M.random() : (M.random() * 2 - 1)) + 0.1);
      for (let pass = 0; pass < 3; pass++) {
        for (const g of eqFns) {
          for (let it = 0; it < 5; it++) {
            let val; try { val = g(x); } catch (e) { break; }
            if (!isFinite(val)) break;
            if (M.abs(val) < 1e-10) break;
            const h = 1e-5;
            const grad = x.map((xi, j) => { const xp = x.slice(); xp[j] += h; const xm = x.slice(); xm[j] -= h; try { return (g(xp) - g(xm)) / (2 * h); } catch (e) { return 0; } });
            const g2 = grad.reduce((a, gg) => a + gg * gg, 0);
            if (g2 < 1e-18) break;
            const step = M.max(-5, M.min(5, val / g2)) * 0.8; // 阻尼 0.8
            x = x.map((xi, j) => needNonneg ? M.max(1e-6, xi - step * grad[j]) : xi - step * grad[j]);
          }
        }
      }
      for (let i = 0; i < vars.length; i++) pt[i] = x[i];
    }
    out.push(pt);
  }
  return out;
}

// 坐标轮换局部寻优：在以 seed 为中心的邻域内最小化 f（满足约束），约 steps 步。
function localMinimize(f, seed, cf, steps) {
  let x = seed.slice();
  let best = f(x);
  let radius = 0.3;
  for (let it = 0; it < steps; it++) {
    let improved = false;
    for (let j = 0; j < x.length; j++) for (const dir of [1, -1]) {
      const trial = x.slice(); trial[j] += dir * radius;
      if (cf.ineq.length && trial[j] < 0) continue;
      let v; try { v = f(trial); } catch (e) { continue; }
      if (isFinite(v) && v < best - 1e-14) { best = v; x = trial; improved = true; }
    }
    if (!improved) radius *= 0.6;
    if (radius < 1e-6) break;
  }
  return { point: x, value: best };
}

function satisfies(pt, cf) {
  try {
    for (const f of cf.ineq) { const v = f(pt); if (!isFinite(v) || v < -1e-9) return false; }
    // 严格正性（a,b,c > 0）：候选点必须真正离开边界，禁止把 (0,0,0) 当作正数反例
    for (const f of cf.strict || []) { const v = f(pt); if (!isFinite(v) || v <= 1e-7) return false; }
    for (const f of cf.eq) { const v = f(pt); if (!isFinite(v) || M.abs(v) > 1e-6) return false; }
  } catch (e) { return false; }
  return true;
}

/**
 * 反例搜索：在满足约束的采样点上寻找 expr < 0。
 * 返回 {point, value, vars} 或 null。数值证据，非形式化证伪（点值精确代入即可复核）。
 */
export function findCounterexample(exprSrc, vars, constraints = [], opts = {}) {
  if (!vars.length) return null;
  const N = opts.samples || 4000;
  let f;
  try { f = compileNumeric(exprSrc, vars, constraintFns(constraints, vars).aliases); }
  catch (e) { return { error: e.message }; }
  const cf = constraintFns(constraints, vars);
  const hasEq = cf.eq.length > 0;
  const tol = opts.tol || 1e-9;
  let best = null; // 记录最小值点（即使非负，也可用于"最小值>0"的佐证）
  const lowPoints = []; // Top-5 最小值点，供局部寻优

  const consider = (pt) => {
    if (!satisfies(pt, cf)) return;
    let v; try { v = f(pt); } catch (e) { return; }
    if (!isFinite(v)) return;
    if (!best || v < best.value) best = { point: pt.slice(), value: v };
    lowPoints.push({ point: pt.slice(), value: v });
    if (lowPoints.length > 40) { lowPoints.sort((a, b) => a.value - b.value); lowPoints.length = 5; }
  };

  for (const p of specialPoints(vars.length)) consider(p);
  const scales = [1, 0.3, 3, 10];
  const interior = cf.strict.length ? 0.05 : 0; // 严格正约束 a>0：采样必须离开边界
  for (let i = 0; i < N; i++) {
    const s = scales[i % scales.length];
    const pt = randPoint(vars.length, s).map(x => (cf.ineq.length ? M.abs(x) + interior : x));
    consider(pt);
    if (best && (opts.strictGoal ? best.value <= 0 : best.value < -tol)) break;
  }
  // 等式约束：参数化采样（解决随机点全被过滤的问题）
  if (hasEq) {
    lowPoints.sort((a, b) => a.value - b.value);
    const seeds = lowPoints.slice(0, 5).map(x => x.point);
    for (const pt of equalityParamSamples(cf, vars, Math.max(400, Math.floor(N / 4)))) consider(pt);
    // 对等式约束点做局部寻优（保持在等式流形附近：用牛顿投影点作种子）
    for (const seed of seeds.slice(0, 3)) {
      const lm = localMinimize(f, seed, cf, 30);
      consider(lm.point);
    }
  }
  // Top-5 最小值点的坐标轮换局部寻优（捕捉紧边界反例与近似取等点）
  const violates = (v) => (opts.strictGoal ? v <= 0 : v < -tol);
  if (!best || !violates(best.value)) {
    lowPoints.sort((a, b) => a.value - b.value);
    for (const lp of lowPoints.slice(0, 5)) {
      const lm = localMinimize(f, lp.point, cf, 80);
      consider(lm.point);
      if (best && violates(best.value)) break;
    }
  }
  if (best && violates(best.value)) {
    const ce = { point: best.point, value: best.value, vars, strictGoal: !!opts.strictGoal };
    const rat = rationalizeCounterexample(exprSrc, ce, vars, constraints, opts);
    if (rat && rat.exact === true) return rat;
    const qce = exactQuickCounterexample(exprSrc, vars, constraints, opts);
    if (qce) return qce;
    return rat;
  }
  const qce = exactQuickCounterexample(exprSrc, vars, constraints, opts);
  if (qce) return qce;
  if (vars.length === 3 && (constraints || []).some(c => c.type === 'eq')) {
    try {
      const astF = parse(exprSrc, 'poly');
      let PF = null; try { PF = toPoly(astF, vars); } catch (e) { PF = null; }
      const gridHit = exactGridCounterexample(astF, PF, vars, constraints, opts);
      if (gridHit) return gridHit;
    } catch (e) { /* ignore */ }
  }
  return best ? { none: true, min: best.value, at: best.point } : null;
}

// 快速精确有理反例探测：直接测试对称点、盒角点、移位下界点与小整数非对称点，
// 全程由 rationalSatisfiesExact + exactEvalAst/intervalEvalAst 精确 BigInt 核验，零误否。
function exactQuickCounterexample(exprSrc, vars, constraints = [], opts = {}) {
  let ast, useVars = vars, P = null;
  try {
    ast = parse(exprSrc, 'poly');
    const varSet = [...collectVars(ast)].filter(v => v !== 'pi');
    if (varSet.length && varSet.length === vars.length) useVars = varSet;
    try { P = toPoly(ast, useVars); } catch (e) { P = null; }
  } catch (e) { return null; }
  const n = useVars.length;
  const cands = [];
  // 1. 对称有理点 (t, t, ..., t)
  const symVals = ['1', '1/2', '1/3', '2', '3/2', '2/3', '3', '-1', '0', '4', '8', '9', '27', '-2', '1/4', '3/4', '1/5', '1/8', '-1/2'];
  for (const s of symVals) {
    const qv = Q.parse(s);
    cands.push(new Array(n).fill(qv));
  }
  if (n >= 2 && n % 2 === 0) {
    for (const s of ['1', '1/2', '1/3', '2', '1/4']) {
      const qv = Q.parse(s);
      cands.push(Array.from({ length: n }, (_, i) => (i % 2 === 0 ? qv : qv.neg())));
    }
  }
  // 2. 移位线性下界点：若约束含 x_i + c >= 0（如 a + 1 >= 0），尝试全取 -c 或边界混合
  const shiftLows = new Array(n).fill(null);
  let hasShift = false;
  for (const c of (constraints || [])) {
    if (!c || c.type !== 'ineq' || !c.expression) continue;
    try {
      const cp = toPoly(parse(c.expression, 'poly'), useVars);
      if (cp && cp.deg() === 1) {
        const terms = cp.terms();
        const lin = terms.filter(t => t.e.reduce((a, b) => a + b, 0) === 1);
        const cst = cp.get(new Array(n).fill(0));
        if (lin.length === 1 && lin[0].c.sign() > 0 && cst.sign() > 0) {
          const vi = lin[0].e.findIndex(x => x > 0);
          const lb = cst.neg().div(lin[0].c);
          shiftLows[vi] = c.strict ? lb.add(new Q(1n, 10n)) : lb;
          hasShift = true;
        }
      }
    } catch (e) { /* ignore */ }
  }
  if (hasShift) cands.push(shiftLows.map(v => v || Q0));
  // 3. 盒角点 e_i, 1-e_i, 以及 0/1 稀疏角点（覆盖 [0,1]^n 高维反例）
  if (n >= 2 && n <= 10) {
    for (let i = 0; i < n; i++) {
      const e1 = new Array(n).fill(Q0); e1[i] = Q1; cands.push(e1);
      const e2 = new Array(n).fill(Q1); e2[i] = Q0; cands.push(e2);
    }
    if (n >= 3) {
      const h2 = new Array(n).fill(Q0); h2[0] = Q1; h2[1] = Q1; cands.push(h2);
    }
  }
  // 4. 小整数非对称点（n=2, 3）
  if (n === 2) {
    for (const [a, b] of [[0,1],[1,0],[1,2],[2,1],[1,-1],[-1,1],[1,3],[2,-1],[0,2]]) {
      cands.push([Q.parse(String(a)), Q.parse(String(b))]);
    }
  } else if (n === 3) {
    const tri = [[0,1,2],[1,1,-1],[1,-1,1],[-1,1,1],[0,1,1],[1,2,3],[1,1,2],[2,1,1],[1,2,-1],[2,-1,-1],[1,1,0],[0,0,1],[1,2,0]];
    for (const row of tri) cands.push(row.map(x => Q.parse(String(x))));
  }
  for (const pt of cands) {
    if (!rationalSatisfiesExact(pt, useVars, constraints)) continue;
    let val = null, ivHi = null;
    try { val = P ? P.evaluate(pt) : exactEvalAst(ast, useVars, pt); }
    catch (e) {
      try {
        const iv = intervalEvalAst(ast, useVars, pt);
        const badIv = opts.strictGoal ? iv[1].sign() <= 0 : iv[1].sign() < 0;
        if (badIv) ivHi = iv[1];
      } catch (e2) { continue; }
    }
    if (ivHi) {
      return {
        point: pt.map(q => q.toNumber()),
        pointQ: pt.map(q => q.toString()),
        valueQ: `<= ${ivHi.toString()}`,
        value: ivHi.toNumber(),
        vars: useVars,
        strictGoal: !!opts.strictGoal,
        exact: true,
        denomCap: 10,
        note: `精确有理探测命中，经 BigInt 区间算术严格复核：原式 <= ${ivHi.toString()}${ivHi.sign() === 0 ? '（严格不等式取等）' : ' < 0'}、约束逐项精确成立`
      };
    }
    if (val && (opts.strictGoal ? val.sign() <= 0 : val.sign() < 0)) {
      return {
        point: pt.map(q => q.toNumber()),
        pointQ: pt.map(q => q.toString()),
        valueQ: val.toString(),
        value: val.toNumber(),
        vars: useVars,
        strictGoal: !!opts.strictGoal,
        exact: true,
        denomCap: 10,
        note: `精确有理探测命中并经 BigInt 精确复核：原式 = ${val.toString()}${val.sign() === 0 ? '（严格不等式在此取等）' : ' < 0'}、约束逐项精确成立`
      };
    }
  }
  return null;
}

// 把浮点反例压缩成简洁有理点，并用精确有理数复核 P(point) < 0 与约束。
// 逐级尝试分母上限 [10, 50, 200, 1000]（连分数最佳逼近），优先返回最简单的有理点。
// 分式题无法直接转 Poly 时，改用「精确有理求值」复核；边界 0 会被扰动成 1/100 等严格正点再复核。
// 失败则保留原浮点反例（仍可代入复核），但绝不伪造 exact 标记。
function rationalizeCounterexample(exprSrc, ce, vars, constraints = [], opts = {}) {
  const hasRadicalOrFrac = /sqrt|cbrt|\//.test(exprSrc);
  let ast = null, useVars = vars, P = null;
  try {
    ast = parse(exprSrc, 'poly');
    const varSet = [...collectVars(ast)].filter(v => v !== 'pi');
    useVars = varSet.length ? varSet : vars;
    try { P = toPoly(ast, useVars); } catch (e) { P = null; } // 分式：稍后走精确求值
    const eqCons = constraints.filter(c => c.type === 'eq' && (c.expression || '').trim());
    // ---- 等式约束下的精确投影：先构造精确满足等式的有理点，再精确复核 ----
    // 只有能被 BigInt 精确代入复核的反例才可作为 disproved 输出，杜绝 Korea 1998 型误证伪。
    if (eqCons.length) {
      const projected = projectedCounterexample(ast, P, useVars, constraints, ce.point);
      if (projected) return { ...ce, ...projected };
      const eqFns = constraintFns(constraints, useVars).eq;
      const res = maxEqResidual(eqFns, ce.point);
      // 投影失败：残差必须极小且目标值远大于残差量级，否则拒绝证伪
      if (!(res < 1e-12 && Math.abs(ce.value) > 1e4 * res)) {
        if (opts.strictGoal || ce.value < -1e-5) {
          try {
            const astR = parse(exprSrc, 'poly');
            let PR = null; try { PR = toPoly(astR, useVars); } catch (e) { PR = null; }
            const gridR = exactGridCounterexample(astR, PR, useVars, constraints, opts);
            if (gridR) return { ...ce, ...gridR };
          } catch (e) { /* ignore */ }
        }
        return { none: true, min: ce.value, at: ce.point.slice(), rejected: 'eq-residual', residual: res };
      }
    }
    const base = rationalCandidates(ce.point, useVars);
    // 分式/根式题优先返回严格正反例：先把边界 0 扰动成 1/100 等，通过精确复核即采用
    const cands = positivePerturbations(base, hasRadicalOrFrac).concat(base);
    for (const { point: pt, cap } of cands) {
      if (!rationalSatisfiesExact(pt, useVars, constraints)) continue;
      let val = null, ivHi = null;
      try { val = P ? P.evaluate(pt) : exactEvalAst(ast, useVars, pt); }
      catch (e) {
        try {
          const iv = intervalEvalAst(ast, useVars, pt);
          const badIv = opts.strictGoal ? iv[1].sign() <= 0 : iv[1].sign() < 0;
          if (badIv) ivHi = iv[1];
        } catch (e2) { continue; }
      }
      if (ivHi) {
        return {
          ...ce,
          point: pt.map(q => q.toNumber()),
          pointQ: pt.map(q => q.toString()),
          valueQ: `<= ${ivHi.toString()}`,
          value: ivHi.toNumber(),
          exact: true,
          denomCap: cap,
          note: `已用 BigInt 精确有理区间算术复核：在该精确有理点处原式严格 <= ${ivHi.toString()}${ivHi.sign() === 0 ? '（严格不等式取等）' : ' < 0'}、约束逐项精确成立`
        };
      }
      // 严格不等号：差式取 0 即为反例（非严格时要求严格为负）
      const bad = val && (opts.strictGoal ? val.sign() <= 0 : val.sign() < 0);
      if (val && bad) {
        return {
          ...ce,
          point: pt.map(q => q.toNumber()),
          pointQ: pt.map(q => q.toString()),
          valueQ: val.toString(),
          value: val.toNumber(),
          exact: true,
          denomCap: cap,
          note: `已用连分数把反例有理化（分母上限 ${cap}），并以精确有理数复核原式 = ${val.toString()}${val.sign() === 0 ? '（严格不等式在此取等）' : ' < 0'}、约束逐项精确成立`
        };
      }
    }
    // 连分数候选都失败（常见于根式题）：改用小分母有理网格做精确穷举
    const grid = exactGridCounterexample(ast, P, useVars, constraints, opts);
    if (grid) return { ...ce, ...grid };
  } catch (e) { /* 表达式含根式等无法精确求值：保留浮点反例 */ }
  return ce;
}

// 小分母有理网格上的精确穷举：根式题里浮点反例常有非有理余量，
// 但同一失败区域往往存在让所有根号都成为完全平方/立方的有理点。
// 这里逐点做 BigInt 精确代入复核，命中即给出可完全核验的反例（否则保持「疑似反例」）。
function exactGridCounterexample(ast, P, vars, constraints, opts) {
  if (vars.length > 3) return null;
  // 三元非线性流形 a+b+c = abc 确定性有理采样（c = (a+b)/(ab-1)）
  if (vars.length === 3 && (constraints || []).some(c => c.type === 'eq')) {
    const abSeeds = ['7/4', '9/5', '5/3', '12/7', '17/10', '2', '3/2'];
    for (const s0 of abSeeds) {
      const a0 = Q.parse(s0);
      const den = a0.mul(a0).sub(Q1);
      if (den.sign() <= 0) continue;
      const c0 = a0.add(a0).div(den);
      const cand = [a0, a0, c0];
      if (!rationalSatisfiesExact(cand, vars, constraints)) continue;
      const val = (P ? P.evalQ(cand) : exactEvalAst(ast, vars, cand));
      if (val && (opts.strictGoal ? val.sign() <= 0 : val.sign() < 0)) {
        return {
          point: cand.map(q => q.toNumber()),
          pointQ: cand.map(q => q.toString()),
          valueQ: val.toString(),
          value: val.toNumber(),
          exact: true,
          note: `流形精确有理反例，原式 = ${val.toString()}，约束逐项精确成立`
        };
      }
    }
  }
  // 三元单位球面 a^2+b^2+c^2 = 1 确定性勾股有理采样
  if (vars.length === 3 && (constraints || []).some(c => c.type === 'eq')) {
    const sphSeeds = [
      ['24/41', '24/41', '23/41'], ['6/11', '6/11', '7/11'], ['2/3', '2/3', '1/3'], ['2/7', '3/7', '6/7'],
      ['1/9', '4/9', '8/9'], ['4/9', '4/9', '7/9']
    ];
    for (const [s1, s2, s3] of sphSeeds) {
      const cand = [Q.parse(s1), Q.parse(s2), Q.parse(s3)];
      if (!rationalSatisfiesExact(cand, vars, constraints)) continue;
      const val = (P ? P.evalQ(cand) : exactEvalAst(ast, vars, cand));
      if (val && (opts.strictGoal ? val.sign() <= 0 : val.sign() < 0)) {
        return {
          point: cand.map(q => q.toNumber()),
          pointQ: cand.map(q => q.toString()),
          valueQ: val.toString(),
          value: val.toNumber(),
          exact: true,
          note: `单位球面勾股精确有理反例，原式 = ${val.toString()}，约束逐项精确成立`
        };
      }
    }
  }
  if (opts && opts.fastL0) return null;
  const pool = ['1', '-1', '2', '-2', '3', '-3', '4', '-4', '8', '-8', '9', '-9', '27', '1/2', '-1/2', '3/2', '-3/2', '1/3', '-1/3', '2/3', '-2/3', '1/4', '9/4', '1/5', '1/8']
    .map(s => Q.parse(s));
  const pt = new Array(vars.length).fill(Q0);
  let tried = 0;
  const rec = (i) => {
    if (tried > 6000) return null;
    if (i === vars.length) {
      tried++;
      if (!rationalSatisfiesExact(pt, vars, constraints)) return null;
      let val;
      try { val = P ? P.evaluate(pt) : exactEvalAst(ast, vars, pt); } catch (e) { return null; }
      const bad = opts.strictGoal ? val.sign() <= 0 : val.sign() < 0;
      if (!bad) return null;
      return {
        point: pt.map(q => q.toNumber()),
        pointQ: pt.map(q => q.toString()),
        valueQ: val.toString(),
        value: val.toNumber(),
        exact: true,
        denomCap: 9,
        note: `小分母有理网格精确穷举命中：原式 = ${val.toString()}${val.sign() === 0 ? '（严格不等式在此取等）' : ' < 0'}，约束逐项精确成立`
      };
    }
    for (const q of pool) {
      pt[i] = q;
      const r = rec(i + 1);
      if (r) return r;
    }
    return null;
  };
  return rec(0);
}

/** 等式约束残差上界（数值）。 */
function maxEqResidual(eqFns, pt) {
  let res = 0;
  for (const g of eqFns) {
    let v; try { v = g(pt); } catch (e) { return Infinity; }
    if (!isFinite(v)) return Infinity;
    res = Math.max(res, Math.abs(v));
  }
  return res;
}

/** 单变量求根（对数网格扫描 + 二分），用于把浮动反例投影回等式流形。 */
function solveForVar(fn, pt, idx) {
  const h = (t) => { const p = pt.slice(); p[idx] = t; try { return fn(p); } catch (e) { return NaN; } };
  const grid = [];
  for (let e = -3.5; e <= 3.5; e += 0.125) grid.push(Math.pow(10, e));
  let prevT = grid[0], prevV = h(grid[0]);
  for (let i = 1; i < grid.length; i++) {
    const t = grid[i], v = h(t);
    if (isFinite(prevV) && prevV === 0) return prevT;
    if (isFinite(prevV) && isFinite(v) && prevV * v < 0) {
      let lo = prevT, hi = t, flo = prevV;
      for (let k = 0; k < 200; k++) {
        const mid = (lo + hi) / 2, fm = h(mid);
        if (!isFinite(fm)) break;
        if (fm === 0) return mid;
        if (flo * fm < 0) hi = mid; else { lo = mid; flo = fm; }
      }
      return (lo + hi) / 2;
    }
    prevT = t; prevV = v;
  }
  return null;
}

/** 等式约束下的精确反例投影：固定若干有理坐标，解出末变量再有理化，最后 BigInt 精确复核。 */
function projectedCounterexample(ast, P, useVars, constraints, floatPoint) {
  const eqFns = constraintFns(constraints, useVars).eq;
  if (!eqFns.length) return null;
  const g0 = eqFns[0];
  const base = rationalCandidates(floatPoint, useVars);
  const DEN = [10, 50, 200, 1000, 10000, 1000000];
  for (const { point: cand } of base) {
    for (let idx = 0; idx < useVars.length; idx++) {
      const root = solveForVar(g0, cand.map(q => q.toNumber()), idx);
      if (root == null || !isFinite(root) || root <= 0) continue;
      const seen = new Set();
      for (const cap of DEN) {
        const q = continuedFractionApprox(root, cap);
        const key = q.toString();
        if (seen.has(key)) continue;
        seen.add(key);
        const pt = cand.slice(); pt[idx] = q;
        if (!rationalSatisfiesExact(pt, useVars, constraints)) continue;
        let val;
        try { val = P ? P.evaluate(pt) : exactEvalAst(ast, useVars, pt); } catch (e) { continue; }
        if (val && val.sign() < 0) {
          return {
            point: pt.map(x => x.toNumber()),
            pointQ: pt.map(x => x.toString()),
            valueQ: val.toString(),
            value: val.toNumber(),
            exact: true,
            denomCap: cap,
            note: `等式约束下用精确有理投影构造反例（固定其余坐标为有理数，解出 ${useVars[idx]} 并有理化，分母上限 ${cap}），原式 = ${val.toString()} < 0，且所有约束逐项精确成立`
          };
        }
      }
    }
  }
  return null;
}

/** 浮点反例 → 若干有理候选（分母上限递增 + 整数化兜底）。 */
function rationalCandidates(point, useVars) {
  const DENOM_CAPS = [10, 50, 200, 1000];
  const candidates = [];
  for (const maxDen of DENOM_CAPS) {
    const pt = point.map(x => continuedFractionApprox(x, maxDen));
    if (pt.some(q => !q)) continue;
    candidates.push({ point: pt, cap: maxDen });
  }
  const first = candidates[0];
  if (first) {
    let lm = 1n;
    for (const q of first.point) lm = lcmB(lm, q.d);
    if (lm > 1n) candidates.push({ point: first.point.map(q => new Q(q.n * (lm / q.d), 1n)), cap: 'integer' });
  }
  return candidates;
}

/** 把候选点里的非正坐标（多为边界 0）扰动成严格正有理数，再交给精确复核。 */
function positivePerturbations(candidates, enabled) {
  if (!enabled) return [];
  const POS = [new Q(1n, 100n), new Q(1n, 50n), new Q(1n, 10n)];
  const out = [];
  for (const { point, cap } of candidates) {
    if (!point.some(q => q.sign() <= 0)) continue;
    for (const eps of POS) {
      out.push({ point: point.map(q => (q.sign() <= 0 ? eps : q)), cap: `perturb:${eps.toString()}` });
    }
  }
  return out;
}

/** 精确有理求值：支持 + − × ÷、非负整数幂与嵌套括号（覆盖一切有理分式）。 */
// BigInt 精确有理区间求值：支持含无理根式（sqrt / cbrt）反例的严格数学认证。
// 对任意有理数 q >= 0，用 BigInt 整数开方求 [lo, hi] 满足 lo^k <= q <= hi^k（精度 10^-12），
// 全程纯 BigInt 运算，若最终区间上界 hi < 0（严格不等号 hi <= 0），则 100% 严格证伪。
function bigintNthRootFloor(N, k) {
  if (N <= 0n) return 0n;
  const bits = N.toString(2).length;
  let x = 1n << BigInt(Math.ceil(bits / k));
  const bk = BigInt(k), bk1 = bk - 1n;
  for (let i = 0; i < 80; i++) {
    let xp = 1n;
    for (let j = 0; j < k - 1; j++) xp *= x;
    const nx = (bk1 * x + N / xp) / bk;
    if (nx >= x) break;
    x = nx;
  }
  const powK = (v) => { let r = 1n; for (let j = 0; j < k; j++) r *= v; return r; };
  while (powK(x + 1n) <= N) x += 1n;
  while (powK(x) > N) x -= 1n;
  return x;
}

function intervalRootQ(qv, k) {
  // 返回 [lo, hi] 精确满足 lo^k <= qv <= hi^k
  if (k % 2 === 0 && qv.sign() < 0) throw new Error('偶次根号内为负');
  if (qv.sign() === 0) return [Q0, Q0];
  const neg = qv.sign() < 0;
  const a = neg ? qv.neg() : qv;
  const SCALE = 1000000000000n; // 10^12
  const powK = (v) => { let r = 1n; for (let j = 0; j < k; j++) r *= v; return r; };
  const scaleK = powK(SCALE);
  // floor( (a.n * scaleK) / a.d ) <= (a.n / a.d) * scaleK <= ceil(...)
  const numS = a.n * scaleK;
  const qFloor = numS / a.d;
  const qCeil = numS % a.d === 0n ? qFloor : qFloor + 1n;
  const rLo = bigintNthRootFloor(qFloor, k);
  let rHi = bigintNthRootFloor(qCeil, k);
  if (powK(rHi) < qCeil) rHi += 1n;
  const lo = new Q(rLo, SCALE), hi = new Q(rHi, SCALE);
  return neg ? [hi.neg(), lo.neg()] : [lo, hi];
}

function intervalEvalAst(node, vars, pt) {
  const idx = new Map(vars.map((v, i) => [v, i]));
  const qMin = (a, b) => (a.cmp(b) <= 0 ? a : b);
  const qMax = (a, b) => (a.cmp(b) >= 0 ? a : b);
  const ivMul = ([a, b], [c, d]) => {
    const p1 = a.mul(c), p2 = a.mul(d), p3 = b.mul(c), p4 = b.mul(d);
    return [qMin(qMin(p1, p2), qMin(p3, p4)), qMax(qMax(p1, p2), qMax(p3, p4))];
  };
  const rec = (nd) => {
    switch (nd.type) {
      case 'num': { const v = Q.parse(nd.v); return [v, v]; }
      case 'name': {
        if (idx.has(nd.name)) { const v = pt[idx.get(nd.name)]; return [v, v]; }
        throw new Error('未知符号 ' + nd.name);
      }
      case 'paren': return rec(nd.a);
      case 'neg': { const [l, h] = rec(nd.a); return [h.neg(), l.neg()]; }
      case 'bin': {
        const A = rec(nd.l), B2 = rec(nd.r);
        if (nd.op === '+') return [A[0].add(B2[0]), A[1].add(B2[1])];
        if (nd.op === '-') return [A[0].sub(B2[1]), A[1].sub(B2[0])];
        if (nd.op === '*') return ivMul(A, B2);
        if (nd.op === '/') {
          if (B2[0].sign() <= 0 && B2[1].sign() >= 0) throw new Error('区间除数跨零');
          return ivMul(A, [Q1.div(B2[1]), Q1.div(B2[0])]);
        }
        if (nd.op === '^') {
          if (B2[0].cmp(B2[1]) !== 0) throw new Error('区间幂次须为精确常数');
          if (!B2[0].isInt()) {
            const pv = Number(B2[0].n), qv = Number(B2[0].d);
            if (!Number.isFinite(pv) || !Number.isFinite(qv) || qv < 2 || qv > 12 || Math.abs(pv) > 20) {
              throw new Error('区间有理幂次超出支持范围');
            }
            if (A[0].sign() < 0 || (pv < 0 && A[0].sign() <= 0)) throw new Error('有理幂底数非正');
            const ap = Math.abs(pv);
            let lo = A[0].pow(ap), hi = A[1].pow(ap);
            if (pv < 0) { const tmp = Q1.div(hi); hi = Q1.div(lo); lo = tmp; }
            return [intervalRootQ(lo, qv)[0], intervalRootQ(hi, qv)[1]];
          }
          const k = Number(B2[0].n);
          if (k === 0) return [Q1, Q1];
          if (k < 0) {
            if (A[0].sign() <= 0 && A[1].sign() >= 0) throw new Error('负幂底数跨零');
            const inv = [Q1.div(A[1]), Q1.div(A[0])];
            let acc = [Q1, Q1];
            for (let i = 0; i < -k; i++) acc = ivMul(acc, inv);
            return acc;
          }
          if (k % 2 === 0 && A[0].sign() <= 0 && A[1].sign() >= 0) {
            const m = qMax(A[0].abs(), A[1].abs());
            return [Q0, m.pow(k)];
          }
          const p0 = A[0].pow(k), p1 = A[1].pow(k);
          return [qMin(p0, p1), qMax(p0, p1)];
        }
        throw new Error('不支持的区间运算');
      }
      case 'call': {
        if (nd.fn === 'abs') {
          const [l, h] = rec(nd.args[0]);
          if (l.sign() >= 0) return [l, h];
          if (h.sign() <= 0) return [h.neg(), l.neg()];
          return [Q0, qMax(l.abs(), h.abs())];
        }
        if (nd.fn === 'sqrt') {
          const [l, h] = rec(nd.args[0]);
          if (l.sign() < 0) throw new Error('根号内可能为负');
          return [intervalRootQ(l, 2)[0], intervalRootQ(h, 2)[1]];
        }
        if (nd.fn === 'cbrt') {
          const [l, h] = rec(nd.args[0]);
          return [intervalRootQ(l, 3)[0], intervalRootQ(h, 3)[1]];
        }
        throw new Error('不支持的区间函数 ' + nd.fn);
      }
      default: throw new Error('无法区间求值');
    }
  };
  return rec(node);
}

function exactEvalAst(node, vars, pt) {
  const idx = new Map(vars.map((v, i) => [v, i]));
  const rec = (nd) => {
    switch (nd.type) {
      case 'num': return Q.parse(nd.v);
      case 'name': {
        if (idx.has(nd.name)) return pt[idx.get(nd.name)];
        throw new Error('未知符号 ' + nd.name);
      }
      case 'paren': return rec(nd.a);
      case 'neg': return rec(nd.a).neg();
      case 'bin': {
        const a = rec(nd.l);
        if (nd.op === '+') return a.add(rec(nd.r));
        if (nd.op === '-') return a.sub(rec(nd.r));
        if (nd.op === '*') return a.mul(rec(nd.r));
        if (nd.op === '/') { const b = rec(nd.r); if (b.sign() === 0) throw new Error('分母为零'); return a.div(b); }
        if (nd.op === '^') {
          const e = rec(nd.r);
          if (!e.isInt()) throw new Error('指数必须是整数');
          const k = Number(e.n);
          if (k < 0) {
            const base = a.pow(-k);
            if (base.sign() === 0) throw new Error('负指数底数为零');
            return new Q(base.d, base.n);
          }
          return a.pow(k);
        }
        throw new Error('无法精确求值');
      }
      case 'call': {
        // 根式只在被开方数恰为完全平方/立方（有理意义下）时才能精确求值；
        // 其余情况抛错，由上层保留「疑似反例」，绝不伪造精确标记。
        if (nd.fn === 'abs') return rec(nd.args[0]).abs();
        if (nd.fn === 'sqrt') {
          const v = rec(nd.args[0]);
          if (v.sign() < 0) throw new Error('根号内为负');
          const s = perfectRootQ(v, 2);
          if (!s) throw new Error('根号内非完全平方');
          return s;
        }
        if (nd.fn === 'cbrt') {
          const v = rec(nd.args[0]);
          const neg = v.sign() < 0;
          const s = perfectRootQ(neg ? v.neg() : v, 3);
          if (!s) throw new Error('根号内非完全立方');
          return neg ? s.neg() : s;
        }
        throw new Error('无法精确求值');
      }
      default: throw new Error('无法精确求值');
    }
  };
  return rec(node);
}

// BigInt 整数平方根（Newton 迭代 + 校正）
function isqrtB(x) {
  if (x < 0n) return null;
  if (x < 2n) return x;
  let r = BigInt(Math.max(1, Math.floor(Math.sqrt(Number(x)))));
  for (let i = 0; i < 100; i++) {
    const nr = (r + x / r) / 2n;
    if (nr === r) break;
    r = nr;
  }
  while (r * r > x) r--;
  while ((r + 1n) * (r + 1n) <= x) r++;
  return r;
}
// 有理数的精确 k 次根：完全 k 次方时返回 Q，否则 null
function perfectRootQ(q, k) {
  if (q.sign() < 0) return null;
  if (q.isZero()) return Q0;
  const root = (x) => {
    if (k === 2) { const r = isqrtB(x); return r != null && r * r === x ? r : null; }
    let r = BigInt(Math.max(1, Math.round(Math.pow(Number(x), 1 / k))));
    while (r > 1n && r ** BigInt(k) > x) r--;
    while ((r + 1n) ** BigInt(k) <= x) r++;
    return r ** BigInt(k) === x ? r : null;
  };
  const rn = root(q.n), rd = root(q.d);
  if (rn == null || rd == null) return null;
  return new Q(rn, rd);
}
function lcmB(a, b) { const g = (x, y) => { x = x < 0n ? -x : x; y = y < 0n ? -y : y; while (y) { const t = x % y; x = y; y = t; } return x || 1n; }; return a / g(a, b) * b; }

// 连分数最佳逼近：返回分母 ≤ maxDen、与 x 最接近的有理数。
// 先走连分数收敛子；超过上限时取最后一个半收敛子，并与前一收敛子比较误差。
function continuedFractionApprox(x, maxDen) {
  if (!isFinite(x) || maxDen < 1) return null;
  const neg = x < 0;
  const v = Math.abs(x);
  const cap = BigInt(Math.trunc(maxDen));
  let best = new Q(BigInt(Math.round(x)), 1n);
  let bestErr = Math.abs(best.toNumber() - x);
  const consider = (pn, qd) => {
    if (qd === 0n || qd > cap) return;
    const qq = new Q(neg ? -pn : pn, qd);
    const err = Math.abs(qq.toNumber() - x);
    if (err < bestErr - 1e-15 || (Math.abs(err - bestErr) <= 1e-15 && qq.d < best.d)) { best = qq; bestErr = err; }
  };
  let p0 = 0n, q0 = 1n, p1 = 1n, q1 = 0n;
  let b = v;
  for (let i = 0; i < 64; i++) {
    const a = Math.floor(b);
    const p2 = BigInt(a) * p1 + p0;
    const q2 = BigInt(a) * q1 + q0;
    if (q2 > cap) {
      // 半收敛子：k·q1 + q0 ≤ cap 的最大 k
      if (q1 > 0n) {
        const k = (cap - q0) / q1;
        if (k >= 1n) consider(k * p1 + p0, k * q1 + q0);
      }
      const kk = (cap - q0) / (q1 || 1n);
      if (kk >= 0n) consider(kk * p1 + p0, kk * q1 + q0);
      break;
    }
    consider(p2, q2);
    p0 = p1; q0 = q1; p1 = p2; q1 = q2;
    const frac = b - a;
    if (frac < 1e-13) break;
    b = 1 / frac;
    if (!isFinite(b)) break;
  }
  return best;
}

// 精确复核约束：约束表达式须可转为 Poly；不等式要求值 ≥ 0，等式要求值 = 0。
function rationalSatisfiesExact(pt, vars, constraints) {
  for (const c of constraints || []) {
    if (!c.expression || !c.expression.trim()) continue;
    let val;
    try {
      const ast = parse(c.expression, 'poly');
      try { val = toPoly(ast, vars).evaluate(pt); }
      catch (e2) { val = exactEvalAst(ast, vars, pt); }
    } catch (e) { return false; }
    if (c.type === 'eq') { if (!val.isZero()) return false; }
    else if (c.strict ? val.sign() <= 0 : val.sign() < 0) return false;
  }
  return true;
}

// 预处理后端证书：展开 CyclicSum(...) / SymmetricSum(...) / Σ(...) / \sum_{cyc}(...) 记号。
// 这些是求和缩写，按变量轮换 / 全排列展开为普通表达式，供数值求值器解析。
function expandSumNotation(src, vars) {
  let s = String(src || '');
  // 反复展开，直到没有匹配的求和记号
  for (let pass = 0; pass < 8; pass++) {
    const re = /(?:CyclicSum|SymmetricSum|Sigma|SigmaSum|cycsum|symsum|\\sum_\{?(?:cyc|sym|circ)?\}?|Σ)\s*\(/gi;
    const mm = re.exec(s);
    if (!mm) break;
    const start = mm.index + mm[0].length; // 左括号后
    let depth = 1, i = start;
    for (; i < s.length && depth > 0; i++) { if (s[i] === '(') depth++; else if (s[i] === ')') depth--; }
    if (depth !== 0) break;
    const inner = s.slice(start, i - 1);
    const tail = s.slice(i);
    const kind = mm[0].toLowerCase();
    const perms = [];
    if (/sym/.test(kind)) {
      const rec = (arr, rest) => { if (!rest.length) { perms.push(arr); return; } for (const x of rest) rec([...arr, x], rest.filter(y => y !== x)); };
      rec([], vars.slice());
    } else {
      for (let sh = 0; sh < vars.length; sh++) perms.push(vars.map((_, j) => vars[(j + sh) % vars.length]));
    }
    // 对内层表达式做变量替换：把 inner 中的变量 v 替换为 perms[k][index]
    const expanded = perms.map(pm => {
      const map = {}; vars.forEach((v, j) => map[v] = pm[j]);
      // 只替换完整标识符：避免把 sin(x)、sqrt(x) 里的字母也当成变量替换掉
      return inner.replace(/[A-Za-z][A-Za-z0-9_]*/g, tok => (map[tok] !== undefined ? map[tok] : tok));
    }).join('+');
    s = s.slice(0, mm.index) + '(' + expanded + ')' + tail;
  }
  // 去掉常见 LaTeX 包裹与 \left \right
  s = s.replace(/\\left/g, '').replace(/\\right/g, '').replace(/\\cdot/g, '*').replace(/\\,/g, '');
  return s;
}

/**
 * 后端证书的数值恒等核验：在满足约束的点上比较 expr 与证书解的表达式的值。
 * 返回 {ok:true|false|null, maxRelErr, samples, reason}
 */
export function verifyIdentityNumeric(exprSrc, certSrc, vars, constraints = [], opts = {}) {
  if (!vars.length) return { ok: null, reason: '无变量，跳过' };
  const cf = constraintFns(constraints, vars);
  let f, g;
  try {
    f = compileNumeric(exprSrc, vars, cf.aliases);
    g = compileNumeric(expandSumNotation(certSrc, vars), vars, cf.aliases);
  } catch (e) { return { ok: null, reason: '证书含无法解析的符号：' + e.message }; }

  let maxRel = 0, used = 0, certMin = Infinity;
  const test = (pt) => {
    if (!satisfies(pt, cf)) return;
    let a, b;
    try { a = f(pt); b = g(pt); } catch (e) { return; }
    if (!isFinite(a) || !isFinite(b)) return;
    const denom = M.max(1, M.abs(a), M.abs(b));
    maxRel = M.max(maxRel, M.abs(a - b) / denom);
    certMin = M.min(certMin, b);
    used++;
  };
  for (const p of specialPoints(vars.length)) test(p);
  for (let i = 0; i < (opts.samples || 400); i++) {
    const pt = randPoint(vars.length, [1, 0.4, 2.5][i % 3]).map(x => (cf.ineq.length ? M.abs(x) : x));
    test(pt);
  }
  if (!used) return { ok: null, reason: '没有可用的采样点（可能受等式约束限制）' };
  return { ok: maxRel < 1e-7, maxRelErr: maxRel, samples: used, certMin };
}

// ---------- 五法官 ----------
/**
 * runJudges — 每项基于真实检测给出 verdict（pass|fail|skip），evidence 说明依据。
 * skip 表示该项无法自动核验，需人工复核（不伪造 pass）。
 */
export function runJudges(ctx) {
  const { status, steps = [], identity = null, exact = false, methodLabel = '', numericOnly = false } = ctx;
  const out = [];

  // 1. final_answer：结论是否与求解状态一致且有依据
  if (status === 'proved') {
    const strong = exact || (identity && identity.ok === true);
    out.push({ judge: 'final_answer', verdict: strong ? 'pass' : 'skip',
      evidence: strong ? '结论"非负"由可核验证书支撑' : '已给出证书但未完成自动恒等核验，结论待复核',
      suggestion: strong ? '' : '展开证书与原式逐项比对' });
  } else if (status === 'disproved') {
    out.push({ judge: 'final_answer', verdict: 'pass', evidence: '结论为"不成立"，并给出数值反例', suggestion: '' });
  } else {
    out.push({ judge: 'final_answer', verdict: 'skip', evidence: '未得出成立/不成立结论', suggestion: '' });
  }

  // 2. toy_case：是否用特殊值推断一般结论
  if (status === 'proved') {
    out.push(numericOnly
      ? { judge: 'toy_case', verdict: 'fail', evidence: '仅依据数值采样，未给出一般性推理', suggestion: '给出恒等变形或 SOS 证书' }
      : { judge: 'toy_case', verdict: 'pass', evidence: `结论由${methodLabel || '恒等变形与证书'}得出，未用特殊值代入代替一般证明`, suggestion: '' });
  } else {
    out.push({ judge: 'toy_case', verdict: 'pass', evidence: '未以特殊值推断一般结论', suggestion: '' });
  }

  // 3. logical_gap：步骤是否带 tactic 与理由
  if (steps.length) {
    const gaps = steps.filter(s => !s.tactic || (!s.equivalence_reason && !s.lemma && !s.after));
    out.push(gaps.length
      ? { judge: 'logical_gap', verdict: 'fail', step: steps.indexOf(gaps[0]) + 1, evidence: '存在未标注 tactic/理由的步骤', suggestion: '为该步补充引理与等价变形理由' }
      : { judge: 'logical_gap', verdict: 'pass', evidence: `${steps.length} 个步骤均标注了 tactic 与理由`, suggestion: '' });
  } else {
    out.push({ judge: 'logical_gap', verdict: status === 'proved' ? 'fail' : 'skip', evidence: steps.length ? '' : '未提供步骤明细', suggestion: '补充分步证明' });
  }

  // 4. numerical_approximation：是否以近似值代替精确界
  out.push(exact
    ? { judge: 'numerical_approximation', verdict: 'pass', evidence: '系数为精确有理数，数值仅用于辅助核对', suggestion: '' }
    : { judge: 'numerical_approximation', verdict: 'skip', evidence: '证书来自外部求解器，本站未逐系数复核其精确性', suggestion: '在 SymPy 中 expand 验证恒等式' });

  // 5. numerical_computation：恒等/算术核验
  if (identity && identity.ok === true) {
    out.push({ judge: 'numerical_computation', verdict: 'pass', evidence: `${identity.samples} 个采样点上 LHS 与证书一致（最大相对偏差 ${identity.maxRelErr.toExponential(2)}）`, suggestion: '' });
  } else if (identity && identity.ok === false) {
    out.push({ judge: 'numerical_computation', verdict: 'fail', evidence: `数值核验不一致（最大相对偏差 ${identity.maxRelErr.toExponential(2)}）`, suggestion: '检查证书展开是否有误' });
  } else if (exact) {
    out.push({ judge: 'numerical_computation', verdict: 'pass', evidence: '本地证书由精确有理数构造，恒等式在构造过程中逐步成立', suggestion: '' });
  } else {
    out.push({ judge: 'numerical_computation', verdict: 'skip', evidence: (identity && identity.reason) || '未做恒等核验', suggestion: '' });
  }
  return out;
}

// ---------- 外部证书符号展开核验 ----------
// 尝试把远端返回的 solution 中「表达式 = 表达式」或纯多项式解析为本地 Poly，
// 用 BigInt 精确展开比对 lhs-rhs 与证书是否恒等。成功返回 {ok:true,exact:true}，否则 null（不伪造）。
export function verifyCertificateExact(exprSrc, certText, vars) {
  if (!certText || !vars || !vars.length) return null;
  const src = String(certText);
  // 抓取形如 "EXPR" 的候选（去 LaTeX 命令、求和记号），优先最后几行（通常含最终恒等式）
  const cleaned = expandSumNotation(src.replace(/\\left|\\right|\\,|\\text\{[^}]*\}/g, ''), vars)
    .replace(/\\frac\{([^{}]+)\}\{([^{}]+)\}/g, '(($1)/($2))');
  // 尝试解析候选子串为多项式并验证恒等：用数值恒等已覆盖，这里只做「纯多项式差」精确核验
  try {
    const ast = parse(exprSrc, 'poly');
    const P = toPoly(ast, vars);
    // 若证书文本含 "= 0" 且左侧可解析为多项式，比对
    const m = cleaned.match(/([+\-*/^()0-9a-zA-Z\s]+?)\s*=\s*0/);
    if (m) {
      const cand = m[1].trim();
      if (cand && /[a-zA-Z]/.test(cand)) {
        const cAst = parse(cand, 'poly');
        const C = toPoly(cAst, vars);
        if (C.m.size && P.m.size) {
          let eq = C.m.size === P.m.size;
          if (eq) for (const [k, v] of P.m) if ((C.m.get(k) || Q0).cmp(v) !== 0) { eq = false; break; }
          if (eq) return { ok: true, exact: true, method: 'poly-expand', note: '证书已用本地 Poly 精确展开比对' };
        }
      }
    }
  } catch (e) { /* 证书非纯多项式：交给数值核验 */ }
  return null;
}
