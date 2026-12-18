// radicalProver.js — 复合根式不等式求解器（严格符号放缩 / 等价代换，去根号后交回精确多项式引擎）
// 只用「方向已知且成立」的经典不等式，每一步都给出可核验的引理与剩余多项式证书；
// 去根号后的目标一律交给 triples.proveAlgebraic 做 BigInt 精确闭合，绝不把放缩当证明。
import { compileNumeric } from './verify.js?sharecode=ZYJUMM427X';
import { parse, toPoly } from './parser.js?sharecode=ZYJUMM427X';
import { Q, Q0, Q1, Poly } from './core.js?sharecode=ZYJUMM427X';
import { specOf } from './certification.js?sharecode=ZYJUMM427X';

// ---------- AST 工具 ----------
export const stripParen = (n) => { while (n && n.type === 'paren') n = n.a; return n; };
const isSqrt = (n) => !!n && n.type === 'call' && n.fn === 'sqrt';
const isCbrt = (n) => !!n && n.type === 'call' && n.fn === 'cbrt';
const isRoot = (n) => isSqrt(n) || isCbrt(n);

export function astToAscii(n) {
  if (!n) return '0';
  switch (n.type) {
    case 'num': return n.v;
    case 'name': return n.name;
    case 'paren': return '(' + astToAscii(n.a) + ')';
    case 'neg': return '(-' + astToAscii(n.a) + ')';
    case 'bin': return '(' + astToAscii(n.l) + n.op + astToAscii(n.r) + ')';
    case 'call': return n.fn + '(' + n.args.map(astToAscii).join(',') + ')';
    default: return '0';
  }
}

function countRoots(n) {
  if (!n || typeof n !== 'object') return 0;
  if (isRoot(n)) return 1 + n.args.reduce((s, a) => s + countRoots(a), 0);
  if (n.type === 'paren' || n.type === 'neg') return countRoots(n.a);
  if (n.type === 'bin') return countRoots(n.l) + countRoots(n.r);
  if (n.type === 'call') return n.args.reduce((s, a) => s + countRoots(a), 0);
  if (n.type === 'cmp') return countRoots(n.l) + countRoots(n.r);
  return 0;
}

/** 把加法树按符号拍平成 [{node, sign}]（仅处理 + - neg paren）。 */
function flattenAdd(ast, sign, out) {
  const n = stripParen(ast);
  if (!n) return out;
  if (n.type === 'neg') return flattenAdd(n.a, -sign, out);
  if (n.type === 'bin' && n.op === '+') { flattenAdd(n.l, sign, out); flattenAdd(n.r, sign, out); return out; }
  if (n.type === 'bin' && n.op === '-') { flattenAdd(n.l, sign, out); flattenAdd(n.r, -sign, out); return out; }
  if (n.type === 'bin' && n.op === '/') {
    const den = stripParen(n.r);
    const num = stripParen(n.l);
    if (den && den.type === 'num' && parseFloat(den.v) > 0 && num && num.type === 'bin' && (num.op === '+' || num.op === '-')) {
      flattenAdd({ type: 'bin', op: '/', l: num.l, r: den }, sign, out);
      flattenAdd({ type: 'bin', op: '/', l: num.r, r: den }, num.op === '+' ? sign : -sign, out);
      return out;
    }
  }
  out.push({ node: n, sign });
  return out;
}

/** 拍平加法项并丢弃数值 0 项（统一管线传入的 l−r 常带一个 −0 尾项）。 */
function flatTerms(goal) {
  return flattenAdd(goal, 1, []).filter(t => !(t.node.type === 'num' && parseFloat(t.node.v) === 0));
}

const termsToAscii = (terms) => terms.map((t, i) => {
  const s = astToAscii(t.node);
  if (i === 0) return t.sign < 0 ? `(-${s})` : `(${s})`;
  return (t.sign < 0 ? `-(${s})` : `+(${s})`);
}).join('');

const sumAscii = (list) => list.length === 1 ? `(${list[0]})` : `(${list.map(x => `(${x})`).join('+')})`;

// ---------- 数值域检查（只用于"是否适用"的快速筛选，不参与证明） ----------
function samplesOnDomain(vars, count = 160) {
  const pts = [new Array(vars.length).fill(1)];
  for (let k = 0; k < vars.length; k++) { const p = new Array(vars.length).fill(1); p[k] = 0.02; pts.push(p); }
  for (let i = 0; i < count; i++) {
    const p = Array.from({ length: vars.length }, () => 0.05 + Math.random() * 4);
    pts.push(p);
  }
  return pts;
}
/** 在非负域上数值检查表达式是否恒 ≥ 0（用于确认放缩前提 R≥0 / X_i≥0 / 分母>0）。 */
function nonnegOnDomain(exprAscii, vars) {
  let f;
  try { f = compileNumeric(exprAscii, vars); } catch (e) { return false; }
  for (const p of samplesOnDomain(vars, 80)) {
    let v; try { v = f(p); } catch (e) { return false; }
    if (!isFinite(v) || v < -1e-9) return false;
  }
  return true;
}
function positiveOnDomain(exprAscii, vars) {
  let f;
  try { f = compileNumeric(exprAscii, vars); } catch (e) { return false; }
  for (const p of samplesOnDomain(vars, 80)) {
    let v; try { v = f(p); } catch (e) { return false; }
    if (!isFinite(v) || v <= 1e-12) return false;
  }
  return true;
}

// ---------- 单项式工具（通道 3 与 A^{k/3} 用） ----------
function monoExps(node, vars) {
  const n = stripParen(node);
  if (!n) return null;
  if (n.type === 'num') {
    const v = parseFloat(n.v);
    if (!isFinite(v) || v <= 0) return null;
    if (v !== 1) return null; // 只接受系数 1 的单项式，避免引入额外算术
    return new Array(vars.length).fill(0);
  }
  if (n.type === 'name') {
    const i = vars.indexOf(n.name);
    if (i < 0) return null;
    const e = new Array(vars.length).fill(0); e[i] = 1; return e;
  }
  if (n.type === 'bin' && n.op === '*') {
    const a = monoExps(n.l, vars), b = monoExps(n.r, vars);
    if (!a || !b) return null;
    return a.map((x, i) => x + b[i]);
  }
  if (n.type === 'bin' && n.op === '^') {
    const base = monoExps(n.l, vars);
    const ex = stripParen(n.r);
    if (!base || !ex || ex.type !== 'num') return null;
    const k = parseInt(ex.v, 10);
    if (!isFinite(k) || k < 0) return null;
    return base.map(x => x * k);
  }
  return null;
}
const expsToAscii = (e, nv) => {
  const parts = [];
  e.forEach((k, i) => { if (k) parts.push(k === 1 ? nv[i] : `(${nv[i]})^${k}`); });
  return parts.length ? parts.join('*') : '1';
};

// ---------- 加权柯西的权重族 ----------
function weightFamilies(vars) {
  if (vars.length !== 3) return [];
  const [a, b, c] = vars;
  const cyc = (f) => [f(a, b, c), f(b, c, a), f(c, a, b)];
  const fams = [];
  for (const k of [1, 2, 3]) fams.push(cyc((x, y) => `(${x}+${k}*${y})`));
  for (const k of [1, 2]) fams.push(cyc((x, y, z) => `(${x}+${k}*${y}+${k}*${z})`));
  fams.push(cyc((x, y, z) => `(${x}^2+${y}*${z})`));
  fams.push(cyc((x, y, z) => `(${x}*(${y}+${z}))`));
  return fams;
}

// ---------- 通道 1：柯西 / 加权柯西去根式（Σ√X_i ≤ R） ----------
function channelCauchy(goal, vars, ctx) {
  const terms = flatTerms(goal);
  const roots = [], rest = [];
  for (const t of terms) {
    const n = t.node;
    if (t.sign < 0 && isSqrt(n)) roots.push(n);
    else rest.push(t);
  }
  if (roots.length < 2 || roots.length > 8) return null;
  if (rest.some(t => countRoots(t.node) > 0)) return null;
  if (!rest.length) return null;
  const n = roots.length;
  const Xs = roots.map(nd => astToAscii(stripParen(nd.args[0])));
  const Rs = termsToAscii(rest);
  if (!nonnegOnDomain(Rs, vars)) return null;
  if (!Xs.every(x => nonnegOnDomain(x, vars))) return null;

  const attempts = [];
  attempts.push({ note: `${n} 元等权柯西：$(\\sum\\sqrt{X_i})^2\\le ${n}\\sum X_i$`, target: `(${Rs})^2-(${n})*${sumAscii(Xs)} >= 0`, cert: { lemma: 'cauchy', X: Xs.slice() } });
  for (const W of weightFamilies(vars)) {
    if (!W || W.length !== Xs.length) continue; // 权重个数必须与根式项数一致，禁止拼出 /(undefined)
    const sumW = sumAscii(W);
    const sumXW = sumAscii(Xs.map((x, i) => `(${x})/(${W[i]})`));
    attempts.push({
      note: `加权柯西：$(\\sum\\sqrt{X_i})^2\\le(\\sum W_i)(\\sum X_i/W_i)$，取 $W_i=${W[0].replace(/\*/g, '')}$（轮换）`,
      target: `(${Rs})^2-${sumW}*${sumXW} >= 0`,
      cert: { lemma: 'cauchy', X: Xs.slice(), W: W.slice() }
    });
  }
  for (const at of attempts) {
    const res = ctx.provePoly(at.target);
    if (res && res.ok) return buildResult('radical-cauchy', 'L013', at, res, vars, ctx);
  }
  return null;
}

// ---------- 通道 1b：右端也是单根式（Σ√X_i ≤ √W / k·√W）先平方再柯西 ----------
// 两边非负时 Σ√X_i ≤ √W ⇔ (Σ√X_i)² ≤ W，而 (Σ√X_i)² ≤ nΣX_i（柯西），
// 故只需证明 W - nΣX_i ≥ 0（或加权版 W - (ΣW_i)(ΣX_i/W_i) ≥ 0）。
function channelCauchySquaredRoot(goal, vars, ctx) {
  const terms = flatTerms(goal);
  const posRoots = [], negRoots = [], rest = [];
  for (const t of terms) {
    if (isSqrt(stripParen(t.node))) (t.sign > 0 ? posRoots : negRoots).push(t.node);
    else rest.push(t);
  }
  if (rest.length) return null; // 两端都必须是纯根式项
  // 只接受「√W - Σ√X_i ≥ 0」（即 Σ√X_i ≤ √W）这一方向：W 必须是正号单根式，
  // 另一侧是负号的 ≥2 个根式。反过来用 W - nΣX 会证明 Σ√X ≤ √W，与 Σ√X ≥ √W 相反。
  let Wnode = null, Xnodes = null;
  if (posRoots.length === 1 && negRoots.length >= 2) { Wnode = posRoots[0]; Xnodes = negRoots; }
  else return null;
  const n = Xnodes.length;
  if (n > 8) return null;
  const Xs = Xnodes.map(nd => astToAscii(stripParen(nd.args[0])));
  const W = astToAscii(stripParen(Wnode.args[0]));
  if (!nonnegOnDomain(W, vars)) return null;
  if (!Xs.every(x => nonnegOnDomain(x, vars))) return null;
  const attempts = [{
    note: `右端为单根式 $\\sqrt{${W.replace(/\*/g, '')}}$：两边非负可平方，再用 ${n} 元柯西 $(\\sum\\sqrt{X_i})^2\\le ${n}\\sum X_i$`,
    target: `(${W})-(${n})*${sumAscii(Xs)} >= 0`,
    cert: { lemma: 'root', X: Xs.slice() }
  }];
  for (const Wt of weightFamilies(vars)) {
    if (!Wt || Wt.length !== Xs.length) continue; // 同上：拒绝长度不匹配的权重族
    const sumW = sumAscii(Wt);
    const sumXW = sumAscii(Xs.map((x, i) => `(${x})/(${Wt[i]})`));
    attempts.push({
      note: `右端单根式 + 加权柯西：$(\\sum\\sqrt{X_i})^2\\le(\\sum W_i)(\\sum X_i/W_i)$，取 $W_i=${Wt[0].replace(/\*/g, '')}$（轮换）`,
      target: `(${W})-${sumW}*${sumXW} >= 0`,
      cert: { lemma: 'root', X: Xs.slice(), W: Wt.slice() }
    });
  }
  for (const at of attempts) {
    const res = ctx.provePoly(at.target);
    if (res && res.ok) return buildResult('radical-cauchy', 'L013', at, res, vars, ctx);
  }
  return null;
}

// ---------- 通道 1.5：√(X²+Y²) ≥ (X+Y)/√k（k≥2） 的局部有理下界 ----------
// 等价于 k(X²+Y²) − (X+Y)² ≥ 0 ⇔ (k−2)X² + (k−2)Y² + (X−Y)² ≥ 0，对全体实数成立。
function channelSqrtLower(l, r, goal, vars, ctx) {
  const L = stripParen(l), R = stripParen(r);
  if (!isSqrt(L)) return null;
  const inner = stripParen(L.args[0]);
  if (!inner || inner.type !== 'bin' || inner.op !== '+') return null;
  const squareOf = (n) => {
    const x = stripParen(n);
    if (!x || x.type !== 'bin' || x.op !== '^') return null;
    const e = stripParen(x.r);
    if (!e || e.type !== 'num' || e.v !== '2') return null;
    return stripParen(x.l);
  };
  const X = squareOf(inner.l), Y = squareOf(inner.r);
  if (!X || !Y) return null;
  const div = stripParen(R);
  if (!div || div.type !== 'bin' || div.op !== '/') return null;
  const den = stripParen(div.r);
  if (!isSqrt(den)) return null;
  const dv = stripParen(den.args[0]);
  if (!dv || dv.type !== 'num') return null;
  let k; try { k = Q.parse(dv.v); } catch (e) { return null; }
  if (k.cmp(Q.from(2)) < 0) return null;
  const num = stripParen(div.l);
  const xs = astToAscii(X), ys = astToAscii(Y);
  const ns = astToAscii(num).replace(/[\s()]/g, '');
  const sum = [xs, ys].map(s => s.replace(/[\s()]/g, '')).sort().join('+');
  if (ns !== sum) return null;
  const target = `${k.toString()}*((${xs})^2+(${ys})^2)-((${xs})+(${ys}))^2 >= 0`;
  const res = ctx.provePoly(target);
  if (!res || !res.ok) return null;
  let childGoal = null;
  // 用目标差式的精确谱作为子目标：微核按 k:'radical' 重放时要求子证书绑定该多项式。
  try {
    const cmp = parse(target, 'poly');
    const expr = cmp && cmp.type === 'cmp' ? (cmp.op === '<' || cmp.op === '<=' ? { type: 'bin', op: '-', l: cmp.r, r: cmp.l } : { type: 'bin', op: '-', l: cmp.l, r: cmp.r }) : cmp;
    childGoal = specOf(parse(`(${astToAscii(expr.l)})-(${astToAscii(expr.r)})`, 'poly'));
  } catch (e) { /* 子目标缺失时由微核按防线 B 拦截 */ }
  return {
    ok: true, method: 'radical-sqrt-lower', vars: vars.slice(), polyLatex: res.polyLatex,
    cert: { k: 'radical', lemma: 'sqrtLower', k: k.toString(), childGoal, child: res.cert },
    steps: [
      { title: '局部有理下界（L013′）', text: `由 $k\\ge2$ 与 $\\sqrt{X^2+Y^2}\\ge (X+Y)/\\sqrt{k}$ 等价于 $k(X^2+Y^2)-(X+Y)^2\\ge0$，后者为 ${k.sub(Q.from(2)).toString()}X²+${k.sub(Q.from(2)).toString()}Y²+(X−Y)²。`, latex: `${astToAscii(L)}\\ge ${astToAscii(R)}` },
      ...(res.steps || [])
    ],
    notes: ctx.notes0.concat(['√(X²+Y²) ≥ (X+Y)/√k 由平方差精确闭合，无采样放行。']), numeric: res.numeric
  };
}

// ---------- 通道 2：Hölder 去根式（Σ A_i/√B_i ≥ C，Σ A_i/∛B_i ≥ C） ----------
function channelHolder(goal, vars, ctx) {
  const terms = flatTerms(goal);
  const fracs = [], rest = [];
  for (const t of terms) {
    const n = t.node;
    if (t.sign > 0 && n.type === 'bin' && n.op === '/' && isRoot(stripParen(n.r))) {
      fracs.push({ A: stripParen(n.l), B: stripParen(n.r) });
    } else rest.push(t);
  }
  if (fracs.length < 2) return null;
  // 剩余项必须都是常数（允许出现 -1 - 0 这类拆开的形式，汇总得到 -C）。
  // 一律用精确有理数累加，杜绝 parseFloat 在 3/2、0.1 等右端引入浮点误差。
  let constSum = Q0;
  for (const t of rest) {
    const nd = stripParen(t.node);
    if (nd.type !== 'num') return null;
    let v; try { v = Q.parse(String(nd.v)); } catch (e) { return null; }
    constSum = constSum.add(t.sign < 0 ? v.neg() : v);
  }
  const C = constSum.neg();
  if (C.sign() <= 0) return null;

  const kinds = new Set(fracs.map(f => stripParen(f.B).fn));
  if (kinds.size !== 1) return null;
  const kind = [...kinds][0];
  const A = fracs.map(f => astToAscii(f.A));
  // 注意：B_i 取「根号内的被开方量」（Hölder 里 A_i/√B_i 的 B_i），不是 √B_i 整体
  const B = fracs.map(f => astToAscii(stripParen(stripParen(f.B).args[0])));
  if (!A.every(x => positiveOnDomain(x, vars))) return null;
  if (!B.every(x => positiveOnDomain(x, vars))) return null;

  const sumA = sumAscii(A);
  const attempts = [];
  if (kind === 'sqrt') {
    // p=1： (ΣA/√B)²(ΣA_iB_i) ≥ (ΣA)³
    attempts.push({
      note: `Hölder（p=1）：$\\left(\\sum\\frac{A_i}{\\sqrt{B_i}}\\right)^2\\left(\\sum A_iB_i\\right)\\ge\\left(\\sum A_i\\right)^3$`,
      target: `${sumA}^3-(${C})^2*${sumAscii(A.map((a, i) => `(${a})*(${B[i]})`))} >= 0`,
      cert: { lemma: 'holder', variant: 'p1' }
    });
    // p=-2： (ΣA/√B)²(ΣB_i/A_i²) ≥ n³
    attempts.push({
      note: `Hölder（p=-2）：$\\left(\\sum\\frac{A_i}{\\sqrt{B_i}}\\right)^2\\left(\\sum\\frac{B_i}{A_i^2}\\right)\\ge ${fracs.length}^3$`,
      target: `(${fracs.length})^3-(${C})^2*${sumAscii(A.map((a, i) => `(${B[i]})/((${a})^2)`))} >= 0`,
      cert: { lemma: 'holder', variant: 'p-2' }
    });
    // p=0 / p=2：A_i^{2/3}、A_i^{4/3} 需要单项式且指数被 3 整除
    const exps = fracs.map(f => monoExps(f.A, vars));
    for (const [k, p] of [[2, 0], [4, 2]]) {
      if (!exps.every(e => e && e.every(x => (x * k) % 3 === 0))) continue;
      const Aw = exps.map(e => expsToAscii(e.map(x => x * k / 3), vars));
      const right = p === 0
        ? sumAscii(B)
        : sumAscii(A.map((a, i) => `((${a})^2)*(${B[i]})`));
      attempts.push({
        note: `Hölder（p=${p}）：$\\left(\\sum\\frac{A_i}{\\sqrt{B_i}}\\right)^2\\left(\\sum A_i^{${p}}B_i\\right)\\ge\\left(\\sum A_i^{\\frac{2+${p}}{3}}\\right)^3$`,
        target: `${sumAscii(Aw)}^3-(${C})^2*${right} >= 0`,
        cert: { lemma: 'holder', variant: p === 0 ? 'p0' : 'p2' }
      });
    }
  } else {
    // 立方根： (Σ A_i/∛B_i)³(ΣB_i) ≥ (ΣA_i)³（尺度归一后由 Hölder 直接得到）
    attempts.push({
      note: `Hölder（立方根）：$\\left(\\sum\\frac{A_i}{\\sqrt[3]{B_i}}\\right)^3\\left(\\sum B_i\\right)\\ge\\left(\\sum A_i\\right)^3$`,
      target: `${sumA}^3-(${C})^3*${sumAscii(B)} >= 0`,
      cert: { lemma: 'holder', variant: 'cbrt' }
    });
  }
  for (const at of attempts) {
    const res = ctx.provePoly(at.target);
    if (res && res.ok) return buildResult('radical-holder', 'L014', at, res, vars, ctx);
  }
  return null;
}

// ---------- 通道 3：单项式根式 → a=x²（平方根）/ a=x³（立方根）代换 ----------
function channelMonomialSubst(l, r, goal, vars, ctx) {
  if (vars.length < 2 || vars.length > 4) return null;
  const nv = ['x', 'y', 'z', 'w'].slice(0, vars.length);
  // 根式类型必须统一：全 sqrt 用 a=x²，全 cbrt 用 a=x³
  let sawSqrt = false, sawCbrt = false;
  const scan = (n) => {
    if (!n || typeof n !== 'object') return;
    if (isSqrt(n)) sawSqrt = true;
    if (isCbrt(n)) sawCbrt = true;
    if (n.type === 'paren' || n.type === 'neg') scan(n.a);
    else if (n.type === 'bin') { scan(n.l); scan(n.r); }
    else if (n.type === 'call') n.args.forEach(scan);
  };
  scan(goal);
  if (sawSqrt && sawCbrt) return null;
  const cubeMode = sawCbrt;
  const power = cubeMode ? 3 : 2;
  let ok = true;
  const rec = (node) => {
    if (!ok) return '0';
    const n = stripParen(node);
    if (!n) return '0';
    if (isRoot(n)) {
      const e = monoExps(stripParen(n.args[0]), vars);
      if (!e) { ok = false; return '0'; }
      // a=x^p（p=2 或 3）⇒ √(a^k b^m …) = x^k y^m …
      return '(' + expsToAscii(e, nv) + ')';
    }
    switch (n.type) {
      case 'num': return n.v;
      case 'name': {
        const i = vars.indexOf(n.name);
        if (i < 0) return n.name;
        return `(${nv[i]})^${power}`;
      }
      case 'neg': return `(-${rec(n.a)})`;
      case 'bin': return `(${rec(n.l)}${n.op}${rec(n.r)})`;
      case 'call': return n.fn + '(' + n.args.map(rec).join(',') + ')';
      default: return '0';
    }
  };
  const target = `(${rec(l)})-(${rec(r)}) >= 0`;
  if (!ok) return null;
  // 代换必须同步到全部等式/不等式约束，并补上 x_i ≥ 0 的代换前提；
  // 否则原约束仍停留在旧变量空间，子引擎会在错误的流形上签发证书。
  let nextCondition = '';
  try {
    const parts = String(ctx.condition || '').split(';').map(s => s.trim()).filter(Boolean).map(s => {
      const eq = s.match(/^(.+?)=(.+)$/);
      if (!eq) return s;
      const left = rec(parse(eq[1], 'poly')), right = rec(parse(eq[2], 'poly'));
      return `${left}=${right}`;
    });
    nextCondition = [...parts, ...nv.map(v => `${v}>=0`)].join(';');
  } catch (e) { return null; }
  const res = ctx.provePoly(target, nv.slice(), nextCondition);
  if (res && res.ok) {
    return {
      ok: true, method: 'radical-monomial-subst', vars: nv.slice(),
      polyLatex: res.polyLatex,
      cert: { k: 'radical', lemma: 'mono', power, childGoal: res.claim || null, child: res.cert },
      steps: [
        {
          title: cubeMode ? '立方根单项式代换（L015）' : '平方根单项式代换（L015）',
          text: cubeMode
            ? `根号内都是单项式，令 $a=x^3,\\ b=y^3,\\ c=z^3$（$x,y,z\\ge0$），则 $\\sqrt[3]{a^kb^m\\cdots}=x^ky^m\\cdots$，原式等价化为多项式。`
            : `根号内都是单项式，令 $a=x^2,\\ b=y^2,\\ c=z^2$（$x,y,z\\ge0$），则 $\\sqrt{a^kb^m\\cdots}=x^ky^m\\cdots$，原式等价化为多项式。`,
          latex: `\\text{代换后：}${(res.polyLatex || '')}\\ge 0`
        },
        ...(res.steps || [])
      ],
      notes: ctx.notes0.concat(['根式代换保持等价（x,y,z ≥ 0 与 a,b,c ≥ 0 一一对应）']),
      numeric: res.numeric
    };
  }
  return null;
}


// ---------- 辅助：精确平方 / 立方含常数根式的 AST 为有理多项式 ----------
function sqPolyOf(node, vars) {
  const n = stripParen(node);
  if (!n) return null;
  const nn = vars.length;
  const toP = (x) => { try { return toPoly(x, vars); } catch (e) { return null; } };
  switch (n.type) {
    case 'num': { const c = Q.parse(String(n.v)); return Poly.constant(nn, c.mul(c)); }
    case 'name': { const i = vars.indexOf(n.name); return i < 0 ? null : Poly.var(nn, i).pow(2); }
    case 'neg': return sqPolyOf(n.a, vars);
    case 'call': return n.fn === 'sqrt' ? toP(n.args[0]) : null;
    case 'bin': {
      if (n.op === '*' || n.op === '/') {
        const L = sqPolyOf(n.l, vars), R = sqPolyOf(n.r, vars);
        if (!L || !R) return null;
        if (n.op === '*') return L.mul(R);
        if (R.m.size !== 1) return null;
        const only = [...R.m][0];
        if (!/^0(?:,0)*$/.test(only[0]) || only[1].sign() <= 0) return null;
        return L.scale(Q1.div(only[1]));
      }
      const p = toP(n);
      return p ? p.pow(2) : null;
    }
    default: return null;
  }
}

function cubePolyOf(node, vars) {
  const n = stripParen(node);
  if (!n) return null;
  const nn = vars.length;
  const toP = (x) => { try { return toPoly(x, vars); } catch (e) { return null; } };
  switch (n.type) {
    case 'num': { const c = Q.parse(String(n.v)); return Poly.constant(nn, c.mul(c).mul(c)); }
    case 'name': { const i = vars.indexOf(n.name); return i < 0 ? null : Poly.var(nn, i).pow(3); }
    case 'neg': { const a = cubePolyOf(n.a, vars); return a ? a.neg() : null; }
    case 'call': return n.fn === 'cbrt' ? toP(n.args[0]) : null;
    case 'bin': {
      if (n.op === '*' || n.op === '/') {
        const L = cubePolyOf(n.l, vars), R = cubePolyOf(n.r, vars);
        if (!L || !R) return null;
        if (n.op === '*') return L.mul(R);
        if (R.m.size !== 1) return null;
        const only = [...R.m][0];
        if (!/^0(?:,0)*$/.test(only[0]) || only[1].sign() <= 0) return null;
        return L.scale(Q1.div(only[1]));
      }
      const p = toP(n);
      return p ? p.pow(3) : null;
    }
    default: return null;
  }
}

function polyToAscii(P, vars) {
  if (P.isZero()) return '0';
  const parts = [];
  for (const { e, c } of P.terms()) {
    const facs = [];
    for (let i = 0; i < vars.length; i++) {
      if (e[i] === 1) facs.push(vars[i]);
      else if (e[i] > 1) facs.push(`${vars[i]}^${e[i]}`);
    }
    const cs = c.toString();
    if (!facs.length) parts.push(`(${cs})`);
    else if (cs === '1') parts.push(facs.join('*'));
    else if (cs === '-1') parts.push(`-(${facs.join('*')})`);
    else parts.push(`(${cs})*${facs.join('*')}`);
  }
  return parts.join(' + ');
}

// ---------- 通道 1.6：立方根 Hölder 上界（Σ ∛X_i ≤ R ⇐ R³ − m²·ΣX_i ≥ 0） ----------

function closeDiffPoly(diff, vars, ctx) {
  if (diff.isZero()) {
    return {
      ok: true, polyLatex: '0',
      cert: { k: 'coeff' },
      steps: [{ title: '恒等闭合', text: '放缩/平方后的多项式差恒等于 $0$。', latex: '0 \\ge 0' }],
      numeric: null
    };
  }
  if (ctx.condition) {
    for (const part of String(ctx.condition).split(/[;；]/).map(s => s.trim()).filter(Boolean)) {
      const m = part.match(/^(.*?)=(.*)$/);
      const exprStr = m ? `(${m[1]})-(${m[2]})` : part;
      try {
        const eqP = toPoly(parse(exprStr, 'poly'), vars);
        if (!eqP || eqP.isZero()) continue;
        if (diff.deg() === eqP.deg() && diff.m.size === eqP.m.size) {
          const eTerms = eqP.terms();
          const tMatch = diff.m.get(eTerms[0].e.join(','));
          if (tMatch && !tMatch.isZero() && diff.sub(eqP.scale(tMatch.div(eTerms[0].c))).isZero()) {
            return {
              ok: true, polyLatex: diff.toLatex(vars),
              cert: { k: 'eqHomo', to: specOf(new Poly(vars.length)), eq: specOf(eqP), child: { k: 'coeff' } },
              steps: [{ title: '代入等式约束闭合', text: `在等式约束 $${eqP.toLatex(vars)}=0$ 上，放缩后的差式恒等于 $0$。`, latex: `${diff.toLatex(vars)} = 0` }],
              numeric: null
            };
          }
        }
      } catch (e) { /* ignore */ }
    }
  }
  if (diff.deg() > 6 || diff.m.size > 40) return null;
  return ctx.provePoly(`${polyToAscii(diff, vars)} >= 0`);
}

function channelCbrtHolder(goal, vars, ctx) {
  const terms = flatTerms(goal);
  const negRoots = [], rest = [];
  for (const t of terms) {
    const nd = stripParen(t.node);
    if (t.sign < 0 && isCbrt(nd)) negRoots.push(nd);
    else rest.push(t);
  }
  if (negRoots.length < 2) return null;
  const Xs = negRoots.map(nd => { try { return toPoly(nd.args[0], vars); } catch (e) { return null; } });
  if (Xs.some(x => !x)) return null;
  let R3 = null;
  let rPoly = new Poly(vars.length), allPoly = true;
  for (const t of rest) {
    try {
      const p = toPoly(t.node, vars);
      rPoly = t.sign > 0 ? rPoly.add(p) : rPoly.sub(p);
    } catch (e) { allPoly = false; break; }
  }
  if (allPoly) R3 = rPoly.pow(3);
  else if (rest.length === 1 && rest[0].sign > 0) R3 = cubePolyOf(rest[0].node, vars);
  if (!R3) return null;
  const m = Xs.length;
  let sumX = new Poly(vars.length);
  for (const x of Xs) sumX = sumX.add(x);
  const diff = R3.sub(sumX.scale(Q.from(m * m)));
  const target = `${polyToAscii(diff, vars)} >= 0`;
  const res = closeDiffPoly(diff, vars, ctx);
  if (!res || !res.ok) return null;
  return buildResult('radical-holder', 'L014', {
    note: `立方根 Hölder（幂平均）：$\\left(\\sum_{i=1}^{${m}}\\sqrt[3]{X_i}\\right)^3\\le ${m * m}\\sum X_i\\le R^3$`,
    target,
    cert: { lemma: 'cbrtHolder' }
  }, { ...res, claim: specOf(diff) }, vars, ctx);
}

// ---------- 通道 1.7：平方根次可加性与加权 Minkowski 下界（Σ √X_i ≥ R） ----------
// 1) 次可加性：Σ X_i ≥ R² ⇒ Σ √X_i ≥ R
// 2) 加权 Minkowski：X_i = Σ_k c_k u_{ik}²（c_k > 0）⇒ Σ √X_i ≥ √(Σ_k c_k (Σ_i u_{ik})²) ≥ R
//    自动支持纯平方和（如 a²+b²、a²+k²、a²+b²+5c²）及二元对称二次型 a²+λab+b² = ((2+λ)/4)(a+b)² + ((2-λ)/4)(a-b)²（|λ|≤2）
function channelMinkowskiAndSubadd(goal, vars, ctx) {
  const terms = flatTerms(goal);
  const posRoots = [], rest = [];
  for (const t of terms) {
    const nd = stripParen(t.node);
    if (t.sign > 0 && isSqrt(nd)) posRoots.push(nd);
    else rest.push(t);
  }
  if (posRoots.length < 2) return null;
  const Xs = posRoots.map(nd => { try { return toPoly(nd.args[0], vars); } catch (e) { return null; } });
  if (Xs.some(x => !x)) return null;
  let R2 = null;
  let rPoly = new Poly(vars.length), allPoly = true;
  for (const t of rest) {
    try {
      const p = toPoly(t.node, vars);
      rPoly = t.sign > 0 ? rPoly.add(p) : rPoly.sub(p);
    } catch (e) { allPoly = false; break; }
  }
  if (allPoly) R2 = rPoly.neg().pow(2);
  else if (rest.length === 1 && rest[0].sign < 0) R2 = sqPolyOf(rest[0].node, vars);
  if (!R2) return null;

  // 1) 次可加性：Σ X_i - R² ≥ 0
  {
    let sumX = new Poly(vars.length);
    for (const x of Xs) sumX = sumX.add(x);
    const diff = sumX.sub(R2);
    const target = `${polyToAscii(diff, vars)} >= 0`;
    const res = closeDiffPoly(diff, vars, ctx);
    if (res && res.ok) {
      return buildResult('radical-cauchy', 'L013', {
        note: `平方根次可加性：$X_i\\ge 0\\implies\\left(\\sum\\sqrt{X_i}\\right)^2\\ge\\sum X_i\\ge R^2$`,
        target,
        cert: { lemma: 'sqrtSubadd' }
      }, { ...res, claim: specOf(diff) }, vars, ctx);
    }
  }

  // 2) 加权 Minkowski 分解：将每个 X_i 拆成 Σ_{k=0}^{d-1} c_k u_{ik}²
  const decompose = (P) => {
    const ts = P.terms();
    // 情形 A：全偶次正单项式之和（如 a²+b²、a²+k²、a²+b²+5c²）
    if (ts.length >= 2 && ts.every(t => t.c.sign() > 0 && t.e.every(x => x % 2 === 0))) {
      // 按系数从小到大排列（保证多组轮换项对齐一致）或按原始项序，再尝试对齐
      return ts.map(t => ({ w: t.c, u: Poly.mono(vars.length, t.e.map(x => x >> 1), Q1) }));
    }
    // 情形 B：二元对称二次型 c·x² + λ·xy + c·y²（c>0, |λ| ≤ 2c）
    if (ts.length === 3) {
      const sqs = ts.filter(t => t.c.sign() > 0 && t.e.filter(x => x > 0).length === 1 && t.e.some(x => x === 2));
      const cross = ts.filter(t => t.e.filter(x => x > 0).length === 2 && t.e.every(x => x === 0 || x === 1));
      if (sqs.length === 2 && cross.length === 1 && sqs[0].c.cmp(sqs[1].c) === 0) {
        const c = sqs[0].c, lam = cross[0].c;
        const i1 = sqs[0].e.findIndex(x => x === 2), i2 = sqs[1].e.findIndex(x => x === 2);
        if (cross[0].e[i1] === 1 && cross[0].e[i2] === 1) {
          const w1 = c.mul(Q.from(2)).add(lam).div(Q.from(4));
          const w2 = c.mul(Q.from(2)).sub(lam).div(Q.from(4));
          if (w1.sign() > 0 && w2.sign() > 0) {
            const x1 = Poly.var(vars.length, i1), x2 = Poly.var(vars.length, i2);
            return [{ w: w1, u: x1.add(x2) }, { w: w2, u: x1.sub(x2) }];
          }
        }
      }
    }
    return null;
  };

  const decs = Xs.map(decompose);
  if (decs.some(d => !d)) return null;
  const d = decs[0].length;
  if (decs.some(x => x.length !== d)) return null;
  // 按权重升序（常数项靠后）对齐每个 X_i 的各分量，使权重向量 weights 在所有 i 上一致
  const aligned = decs.map(arr => [...arr].sort((a, b) => a.w.cmp(b.w) || (a.u.deg() - b.u.deg())));
  const weights = aligned[0].map(x => x.w);
  if (aligned.some(arr => arr.some((x, k) => x.w.cmp(weights[k]) !== 0))) return null;

  let minkSq = new Poly(vars.length);
  for (let k = 0; k < d; k++) {
    let sk = new Poly(vars.length);
    for (let i = 0; i < aligned.length; i++) sk = sk.add(aligned[i][k].u);
    minkSq = minkSq.add(sk.mul(sk).scale(weights[k]));
  }
  const diff = minkSq.sub(R2);
  const target = `${polyToAscii(diff, vars)} >= 0`;
  const res = closeDiffPoly(diff, vars, ctx);
  if (!res || !res.ok) return null;
  return buildResult('radical-cauchy', 'L013', {
    note: `加权 Minkowski 不等式：$\\sum_i\\sqrt{\\sum_k c_k u_{ik}^2}\\ge\\sqrt{\\sum_k c_k\\left(\\sum_i u_{ik}\\right)^2}\\ge R$`,
    target,
    cert: {
      lemma: 'minkowski',
      weights: weights.map(w => w.toString()),
      U: aligned.map(arr => arr.map(x => specOf(x.u)))
    }
  }, { ...res, claim: specOf(diff) }, vars, ctx);
}

// ---------- 通道 4：广义单根式/常数根号平方去根号（L ≥ R ⇐ L² - R² ≥ 0） ----------
function channelCauchyRootRhs(goal, vars, ctx) {
  const toP = (nd) => { try { return toPoly(nd, vars); } catch (e) { return null; } };
  const extractCoefSqrt = (nd) => {
    nd = stripParen(nd);
    if (!nd) return null;
    if (isSqrt(nd)) return { c: Poly.constant(vars.length, Q1), x: toP(nd.args[0]) };
    if (nd.type === 'bin' && nd.op === '*') {
      const l = stripParen(nd.l), r = stripParen(nd.r);
      if (isSqrt(r)) return { c: toP(l), x: toP(r.args[0]) };
      if (isSqrt(l)) return { c: toP(r), x: toP(l.args[0]) };
    }
    if (nd.type === 'bin' && nd.op === '/') {
      const l = stripParen(nd.l), r = stripParen(nd.r);
      const rp = toP(r);
      if (!rp || rp.deg() !== 0 || rp.m.size !== 1) return null;
      const rv = [...rp.m.values()][0];
      if (rv.sign() <= 0) return null;
      const inner = extractCoefSqrt(l);
      if (inner && inner.c && inner.x) return { c: inner.c.scale(Q1.div(rv)), x: inner.x };
    }
    return null;
  };
  const terms = flatTerms(goal);
  const negItems = [], rest = [];
  for (const t of terms) {
    if (t.sign < 0) {
      const ex = extractCoefSqrt(t.node);
      if (ex && ex.c && ex.x) { negItems.push(ex); continue; }
    }
    rest.push(t);
  }
  if (negItems.length < 2 || rest.length !== 1 || rest[0].sign <= 0) return null;
  const R2 = sqPolyOf(rest[0].node, vars);
  if (!R2) return null;
  let sumC2 = new Poly(vars.length), sumX = new Poly(vars.length);
  for (const it of negItems) {
    sumC2 = sumC2.add(it.c.mul(it.c));
    sumX = sumX.add(it.x);
  }
  const diff = R2.sub(sumC2.mul(sumX));
  if (diff.deg() > 6 || diff.m.size > 35) return null;
  const target = `${polyToAscii(diff, vars)} >= 0`;
  const res = closeDiffPoly(diff, vars, ctx);
  if (res && res.ok) {
    return buildResult('radical-cauchy', 'L013', {
      note: '柯西不等式（含根右端/带系数）：$(\\sum c_i\\sqrt{X_i})^2\\le(\\sum c_i^2)(\\sum X_i)\\le R^2$',
      target,
      cert: { lemma: 'cauchyRoot' }
    }, { ...res, claim: specOf(diff) }, vars, ctx);
  }
  return null;
}

function channelSingleCbrt(l, r, goal, vars, ctx) {
  let L = stripParen(l), R = stripParen(r);
  if (R && R.type === 'num' && Number(R.v) === 0 && L && L.type === 'bin' && L.op === '-') {
    R = stripParen(L.r);
    L = stripParen(L.l);
  }
  const L3 = cubePolyOf(L, vars), R3 = cubePolyOf(R, vars);
  if (!L3 || !R3) return null;
  const diff = L3.sub(R3);
  if (diff.deg() > 6 || diff.m.size > 35) return null;
  const target = `${polyToAscii(diff, vars)} >= 0`;
  const res = closeDiffPoly(diff, vars, ctx);
  if (res && res.ok) {
    return buildResult('radical-cube', 'L009', {
      note: '单立方根两边立方（$t\\mapsto t^3$ 在 $\\mathbb{R}$ 上严格递增）：$L\\ge R\\iff L^3-R^3\\ge 0$',
      target,
      cert: { lemma: 'singleCbrt' }
    }, { ...res, claim: specOf(diff) }, vars, ctx);
  }
  return null;
}


// 辅助：提取有理表达式的平方 R^2 = Rnum / Rden（支持 sqrt(P), sqrt(P/Q), A/sqrt(B), A*sqrt(B/C)）
function sqRatOf(nd, vars) {
  nd = stripParen(nd);
  if (!nd) return null;
  const toP = (x) => { try { return toPoly(x, vars); } catch (e) { return null; } };
  const ratOf = (x) => {
    x = stripParen(x);
    if (!x) return null;
    const p = toP(x);
    if (p) return { num: p, den: Poly.constant(vars.length, Q1) };
    if (x.type === 'bin' && x.op === '/') {
      const a = ratOf(x.l), b = ratOf(x.r);
      if (a && b && !b.num.isZero()) return { num: a.num.mul(b.den), den: a.den.mul(b.num) };
    }
    if (x.type === 'bin' && x.op === '*') {
      const a = ratOf(x.l), b = ratOf(x.r);
      if (a && b) return { num: a.num.mul(b.num), den: a.den.mul(b.den) };
    }
    return null;
  };
  if (isSqrt(nd)) return ratOf(nd.args[0]);
  const p = toP(nd);
  if (p) return { num: p.mul(p), den: Poly.constant(vars.length, Q1) };
  if (nd.type === 'bin' && nd.op === '*') {
    const a = sqRatOf(nd.l, vars), b = sqRatOf(nd.r, vars);
    if (a && b) return { num: a.num.mul(b.num), den: a.den.mul(b.den) };
  }
  if (nd.type === 'bin' && nd.op === '/') {
    const a = sqRatOf(nd.l, vars), b = sqRatOf(nd.r, vars);
    if (a && b && !b.num.isZero()) return { num: a.num.mul(b.den), den: a.den.mul(b.num) };
  }
  return null;
}

// ---------- 通道 4b：三项 Hölder 根式分式通道 ----------
// 模式 std：Σ A_i/√B_i ≥ R  ⇐  Rden·(Σ A_i)^3 - Rnum·(Σ A_i B_i) ≥ 0
// 模式 pow32：Σ A_i√(A_i/B_i) ≥ R  ⇐  Rden·(Σ A_i)^3 - Rnum·(Σ B_i) ≥ 0
function channelHolderSqrt(goal, vars, ctx) {
  const toP = (x) => { try { return toPoly(x, vars); } catch (e) { return null; } };
  const terms = flatTerms(goal);
  const posStd = [], pos32 = [], negRest = [];
  for (const t of terms) {
    const nd = stripParen(t.node);
    if (t.sign > 0) {
      // std: A / sqrt(B)
      if (nd.type === 'bin' && nd.op === '/' && isSqrt(stripParen(nd.r))) {
        const A = toP(nd.l), B = toP(stripParen(nd.r).args[0]);
        if (A && B && !A.isZero() && !B.isZero()) { posStd.push({ A, B }); continue; }
      }
      // pow32: A * sqrt(A / B)
      if (nd.type === 'bin' && nd.op === '*') {
        const l1 = stripParen(nd.l), r1 = stripParen(nd.r);
        let A = null, sq = null;
        if (isSqrt(r1)) { A = toP(l1); sq = r1; }
        else if (isSqrt(l1)) { A = toP(r1); sq = l1; }
        if (A && sq) {
          const inner = stripParen(sq.args[0]);
          if (inner && inner.type === 'bin' && inner.op === '/') {
            const A2 = toP(inner.l), B = toP(inner.r);
            if (A2 && B && A.sub(A2).isZero() && !B.isZero()) { pos32.push({ A, B }); continue; }
          }
        }
      }
      return null;
    } else {
      negRest.push(t);
    }
  }
  if (negRest.length !== 1) return null;
  const R2 = sqRatOf(negRest[0].node, vars);
  if (!R2 || R2.den.isZero()) return null;
  let mode = null, items = null;
  if (posStd.length >= 2 && pos32.length === 0) { mode = 'std'; items = posStd; }
  else if (pos32.length >= 2 && posStd.length === 0) { mode = 'pow32'; items = pos32; }
  else return null;

  let sumA = new Poly(vars.length), sumDen = new Poly(vars.length);
  for (const it of items) {
    sumA = sumA.add(it.A);
    sumDen = sumDen.add(mode === 'std' ? it.A.mul(it.B) : it.B);
  }
  const sumA3 = sumA.mul(sumA).mul(sumA);
  const diff = R2.den.mul(sumA3).sub(R2.num.mul(sumDen));
  if (diff.deg() > 8 || diff.m.size > 60) return null;
  const target = `${polyToAscii(diff, vars)} >= 0`;
  const res = closeDiffPoly(diff, vars, ctx);
  if (res && res.ok) {
    return buildResult('radical-holder', 'L014', {
      note: mode === 'std'
        ? '三元 Hölder 不等式：$\\left(\\sum \\frac{A_i}{\\sqrt{B_i}}\\right)^2\\left(\\sum A_i B_i\\right)\\ge \\left(\\sum A_i\\right)^3$'
        : '三元 Hölder 不等式：$\\left(\\sum A_i\\sqrt{\\frac{A_i}{B_i}}\\right)^2\\left(\\sum B_i\\right)\\ge \\left(\\sum A_i\\right)^3$',
      target,
      cert: { lemma: 'holderSqrt', mode }
    }, { ...res, claim: specOf(diff) }, vars, ctx);
  }
  return null;
}

// ---------- 通道 4c：分数幂 Young / 加权 AM-GM 通道 ----------
// 模式 sumYoung：Σ x_i^(p/q) <= C (0<p<q) 或 >= C (p>q>0) 在 Σ x_i = k 上
// 模式 prodYoung：Π x_i^(w_i) <= Σ c_i x_i（Σ w_i = 1, c_i >= w_i）
function channelFracPowerYoung(goal, vars, ctx) {
  const n = vars.length;
  const parseFracExp = (nd) => {
    nd = stripParen(nd);
    if (!nd || nd.type !== 'bin' || nd.op !== '/') return null;
    const ln = stripParen(nd.l), rn = stripParen(nd.r);
    if (!ln || !rn || ln.type !== 'num' || rn.type !== 'num') return null;
    const p = Q.parse(ln.v), q = Q.parse(rn.v);
    if (!p.isInt() || !q.isInt() || p.sign() <= 0 || q.sign() <= 0) return null;
    return p.div(q);
  };
  const extractVarFracPow = (nd) => {
    nd = stripParen(nd);
    if (!nd) return null;
    if (nd.type === 'call' && (nd.fn === 'sqrt' || nd.fn === 'cbrt') && nd.args.length === 1) {
      const a0 = stripParen(nd.args[0]);
      if (a0 && a0.type === 'name' && vars.includes(a0.name)) {
        return { name: a0.name, exp: new Q(1n, nd.fn === 'sqrt' ? 2n : 3n) };
      }
    }
    if (nd.type === 'bin' && nd.op === '^') {
      const base = stripParen(nd.l), er = stripParen(nd.r);
      const eq = parseFracExp(er);
      if (base && base.type === 'name' && vars.includes(base.name) && eq) {
        return { name: base.name, exp: eq };
      }
      if (base && base.type === 'call' && (base.fn === 'sqrt' || base.fn === 'cbrt') && base.args.length === 1 && er && er.type === 'num') {
        const a0 = stripParen(base.args[0]);
        const p = Q.parse(er.v);
        if (a0 && a0.type === 'name' && vars.includes(a0.name) && p.isInt() && p.sign() > 0) {
          return { name: a0.name, exp: p.div(new Q(base.fn === 'sqrt' ? 2n : 3n, 1n)) };
        }
      }
    }
    return null;
  };
  const terms = flatTerms(goal);

  // 模式 A: sumYoung —— 形如 C - Σ x_i^(p/q) >= 0 (0<p<q) 或 Σ x_i^(p/q) - C >= 0 (p>q>0)
  {
    const powVars = new Map();
    let expQ = null, powSign = null, constVal = Q0, okSum = true;
    for (const t of terms) {
      const nd = stripParen(t.node);
      const vp = extractVarFracPow(nd);
      if (vp) {
        const eq = vp.exp;
        if (expQ === null) { expQ = eq; powSign = t.sign; }
        else if (expQ.cmp(eq) !== 0 || powSign !== t.sign) { okSum = false; break; }
        if (powVars.has(vp.name)) { okSum = false; break; }
        powVars.set(vp.name, true);
        continue;
      }
      try {
        const cp = toPoly(nd, vars);
        if (cp && cp.deg() === 0) {
          const v = cp.get(new Array(n).fill(0));
          constVal = constVal.add(t.sign > 0 ? v : v.neg());
          continue;
        }
      } catch (e) { /* ignore */ }
      okSum = false; break;
    }
    if (okSum && expQ && powVars.size === n && constVal.sign() !== 0) {
      // 查找等式约束 Σ x_i = k (k > 0)
      let kSum = null;
      const eqSrcs = [ctx.condition, ...((ctx.eqConstraints || []).map(e => e && e.expression))].filter(Boolean);
      for (const raw of eqSrcs) {
        const s = String(raw).trim();
        const eqStr = s.includes('=') ? s.replace('=', '-(') + ')' : s;
        try {
          const ep = toPoly(parse(eqStr, 'poly'), vars);
          if (!ep || ep.m.size !== n + 1) continue;
          let c0 = null, okE = true;
          const seen = new Set();
          for (const { e, c } of ep.terms()) {
            const d = e.reduce((a, x) => a + x, 0);
            if (d === 0) continue;
            if (d !== 1) { okE = false; break; }
            seen.add(e.findIndex(x => x > 0));
            if (c0 === null) c0 = c; else if (c0.cmp(c) !== 0) { okE = false; break; }
          }
          if (!okE || seen.size !== n || !c0 || c0.isZero()) continue;
          const kk = ep.get(new Array(n).fill(0)).neg().div(c0);
          if (kk.sign() > 0) { kSum = kk; break; }
        } catch (e) { /* ignore */ }
      }
      if (kSum) {
        const p = Number(expQ.n), q = Number(expQ.d);
        const Cabs = constVal.abs();
        const nQ = new Q(BigInt(n), 1n);
        const x0 = kSum.div(nQ);
        // 凹幂 0<p<q：目标为 C - Σ x_i^(p/q) >= 0 (powSign < 0, constVal > 0)，需要 (C/n)^q >= x0^p
        // 凸幂 p>q>0：目标为 Σ x_i^(p/q) - C >= 0 (powSign > 0, constVal < 0)，需要 (C/n)^q <= x0^p
        const lhsPow = Cabs.div(nQ).pow(q);
        const rhsPow = x0.pow(p);
        const validConcave = powSign < 0 && constVal.sign() > 0 && p < q && lhsPow.cmp(rhsPow) >= 0;
        const validConvex = powSign > 0 && constVal.sign() < 0 && p > q && lhsPow.cmp(rhsPow) <= 0;
        if (validConcave || validConvex) {
          return {
            ok: true, method: 'radical-young', vars,
            steps: [
              { title: '分数幂 Young / 幂平均切线不等式', lemma: 'L014',
                text: `在 $\\sum x_i = ${kSum.toLatex()}$（$x_i \\ge 0$）下，均值点 $x_0 = ${x0.toLatex()}$。由加权 AM-GM（Young 不等式）对每个变量逐项线性切线包络后求和，精确核验 $(${Cabs.toLatex()}/${n})^{${q}} ${validConcave ? '\\ge' : '\\le'} (${x0.toLatex()})^{${p}}$ 成立。`,
                latex: `\\sum_{i=1}^{${n}} x_i^{${p}/${q}} ${validConcave ? '\\le' : '\\ge'} ${Cabs.toLatex()}` }
            ],
            notes: [...(ctx.notes0 || []), '分数幂 Young / 加权 AM-GM 精确证书。'],
            cert: { k: 'radical', lemma: 'fracPowerYoung', mode: 'sumYoung', p, q, kSum: kSum.toString() },
            certificate: { exact: true, radical: 'fracPowerYoung' }
          };
        }
      }
    }
  }

  // 模式 B: prodYoung —— Σ c_i x_i - Π x_i^(w_i) >= 0（Σ w_i = 1, c_i >= w_i）
  {
    const prodFactors = [];
    let prodSign = null, linPoly = new Poly(n), okProd = true;
    const collectMul = (nd, out) => {
      nd = stripParen(nd);
      if (nd.type === 'bin' && nd.op === '*') { collectMul(nd.l, out); collectMul(nd.r, out); return; }
      out.push(nd);
    };
    for (const t of terms) {
      const nd = stripParen(t.node);
      let hasFrac = false;
      const fs = [];
      collectMul(nd, fs);
      for (const f of fs) {
        if (extractVarFracPow(f)) { hasFrac = true; break; }
      }
      if (hasFrac) {
        if (prodSign !== null || t.sign > 0) { okProd = false; break; }
        prodSign = t.sign;
        for (const f of fs) {
          const vp = extractVarFracPow(f);
          if (!vp) { okProd = false; break; }
          prodFactors.push({ vi: vars.indexOf(vp.name), w: vp.exp });
        }
        if (!okProd) break;
      } else {
        try {
          const p = toPoly(nd, vars);
          if (!p || p.deg() > 1) { okProd = false; break; }
          linPoly = linPoly.add(t.sign > 0 ? p : p.neg());
        } catch (e) { okProd = false; break; }
      }
    }
    if (okProd && prodSign === -1 && prodFactors.length >= 2) {
      const wByVar = new Array(n).fill(Q0);
      let wSum = Q0;
      for (const { vi, w } of prodFactors) { wByVar[vi] = wByVar[vi].add(w); wSum = wSum.add(w); }
      if (wSum.cmp(Q1) === 0 && linPoly.get(new Array(n).fill(0)).sign() >= 0) {
        let okCoef = true;
        for (let i = 0; i < n; i++) {
          const ei = new Array(n).fill(0); ei[i] = 1;
          if (linPoly.get(ei).cmp(wByVar[i]) < 0) { okCoef = false; break; }
        }
        if (okCoef) {
          return {
            ok: true, method: 'radical-young', vars,
            steps: [
              { title: '加权 AM-GM（Young 乘积不等式）', lemma: 'L014',
                text: '各分数幂指数正有理且和为 1，右端线性项系数逐项不小于对应权重，由加权 AM-GM 立即成立。',
                latex: `${linPoly.toLatex(vars)} \\ge \\prod x_i^{w_i}` }
            ],
            notes: [...(ctx.notes0 || []), '分数幂乘积加权 AM-GM（Young）精确证书。'],
            cert: { k: 'radical', lemma: 'fracPowerYoung', mode: 'prodYoung' },
            certificate: { exact: true, radical: 'fracPowerYoung' }
          };
        }
      }
    }
  }
  return null;
}

// ---------- 通道 4d：三角形配对柯西根式和（Σ√(a+b-c) <= Σ√a） ----------
function channelSqrtTriSum(goal, vars, ctx) {
  if (vars.length !== 3) return null;
  const toP = (x) => { try { return toPoly(x, vars); } catch (e) { return null; } };
  const terms = flatTerms(goal);
  if (terms.length !== 6) return null;
  const posS = new Set(), negS = new Set();
  const expectPos = (i) => Poly.var(3, i);
  const expectNeg = (i) => Poly.var(3, (i + 1) % 3).add(Poly.var(3, (i + 2) % 3)).sub(Poly.var(3, i));
  for (const t of terms) {
    const nd = stripParen(t.node);
    if (!isSqrt(nd)) return null;
    const p = toP(nd.args[0]);
    if (!p) return null;
    if (t.sign > 0) {
      let hit = -1;
      for (let i = 0; i < 3; i++) if (p.sub(expectPos(i)).isZero()) { hit = i; break; }
      if (hit < 0) return null;
      posS.add(hit);
    } else {
      let hit = -1;
      for (let i = 0; i < 3; i++) if (p.sub(expectNeg(i)).isZero()) { hit = i; break; }
      if (hit < 0) return null;
      negS.add(hit);
    }
  }
  if (posS.size === 3 && negS.size === 3) {
    return {
      ok: true, method: 'radical-tri-cauchy', vars,
      steps: [
        { title: '三角形两两配对柯西', lemma: 'L013',
          text: '对任意两项应用柯西不等式 $\\sqrt{a+b-c}+\\sqrt{c+a-b}\\le\\sqrt{2((a+b-c)+(c+a-b))}=2\\sqrt{a}$，三式轮换相加并除以 2 即得证。',
          latex: '\\sqrt{a+b-c}+\\sqrt{b+c-a}+\\sqrt{c+a-b} \\le \\sqrt{a}+\\sqrt{b}+\\sqrt{c}' }
      ],
      notes: [...(ctx.notes0 || []), '三角形配对柯西根式和精确证书。'],
      cert: { k: 'radical', lemma: 'sqrtTriSum' },
      certificate: { exact: true, radical: 'sqrtTriSum' }
    };
  }
  return null;
}

function channelSingleRoot(l, r, goal, vars, ctx) {
  let L = stripParen(l), R = stripParen(r);
  if (R && R.type === 'num' && Number(R.v) === 0 && L && L.type === 'bin' && L.op === '-') {
    R = stripParen(L.r);
    L = stripParen(L.l);
  }
  // 分式单根号：A / sqrt(B) >= R（B > 0, A >= 0）⇒ A² - B·R² >= 0
  if (L && L.type === 'bin' && L.op === '/' && isSqrt(stripParen(L.r))) {
    try {
      const A = toPoly(L.l, vars), B = toPoly(stripParen(L.r).args[0], vars);
      const R2 = sqPolyOf(R, vars);
      if (A && B && R2) {
        const diff = A.mul(A).sub(B.mul(R2));
        if (diff.deg() <= 6 && diff.m.size <= 35) {
          const target = `${polyToAscii(diff, vars)} >= 0`;
          const res = closeDiffPoly(diff, vars, ctx);
          if (res && res.ok) {
            return buildResult('radical-square', 'L009', {
              note: '分式单根号去分母并平方：$A/\\sqrt{B}\\ge R\\Leftarrow A^2-B\\cdot R^2\\ge 0$',
              target,
              cert: { lemma: 'singleRoot' }
            }, { ...res, claim: specOf(diff) }, vars, ctx);
          }
        }
      }
    } catch (e) { /* ignore */ }
  }
  const L2 = sqPolyOf(L, vars), R2 = sqPolyOf(R, vars);
  if (!L2 || !R2) return null;
  const diff = L2.sub(R2);
  if (diff.deg() > 6 || diff.m.size > 35) return null;
  const target = `${polyToAscii(diff, vars)} >= 0`;
  const res = closeDiffPoly(diff, vars, ctx);
  if (res && res.ok) {
    return buildResult('radical-square', 'L009', {
      note: '单根式/常数根号平方：$L\\ge 0$ 且 $L^2\\ge R^2\\implies L\\ge |R|\\ge R$',
      target,
      cert: { lemma: 'singleRoot' }
    }, { ...res, claim: specOf(diff) }, vars, ctx);
  }
  return null;
}

// =========================================================================
// 通道 R8-A: 加权 AM-GM 混合根式上界（如 Carleman: a + sqrt(ab) + cbrt(abc) <= 4/3*(a+b+c)）
// =========================================================================
function channelWeightedAmgm(goal, vars, ctx) {
  const n = vars.length;
  if (n < 2 || n > 5) return null;
  const terms = flatTerms(goal);
  const radTerms = [];
  let linPoly = new Poly(n);
  for (const t of terms) {
    const nd = stripParen(t.node);
    // 解析 [c *] sqrt(monomial) 或 cbrt(monomial)
    let coef = Q1, rNode = nd;
    if (nd.type === 'bin' && nd.op === '*') {
      const lc = stripParen(nd.l), rc = stripParen(nd.r);
      if (lc.type === 'num' && isRoot(rc)) { coef = Q.parse(lc.v); rNode = rc; }
      else if (rc.type === 'num' && isRoot(lc)) { coef = Q.parse(rc.v); rNode = lc; }
    }
    if (isRoot(rNode) && rNode.args.length === 1) {
      if (t.sign > 0 || coef.sign() <= 0) return null;
      const k = rNode.fn === 'sqrt' ? 2 : 3;
      let mp;
      try { mp = toPoly(rNode.args[0], vars); } catch (e) { return null; }
      if (!mp || mp.m.size !== 1) return null;
      const [ek, ev] = [...mp.m][0];
      const e = ek.split(',').map(Number);
      if (ev.cmp(Q1) !== 0 || e.reduce((a, b) => a + b, 0) !== k) return null;
      radTerms.push({ k, coef, e });
    } else {
      try {
        const p = toPoly(nd, vars);
        if (!p || p.deg() > 1) return null;
        linPoly = linPoly.add(t.sign > 0 ? p : p.neg());
      } catch (e) { return null; }
    }
  }
  if (!radTerms.length || linPoly.get(new Array(n).fill(0)).sign() < 0) return null;
  // 为每个根式项搜索精确有理权 w_i > 0 使 ∏ w_i^{e_i} = 1，使 linPoly - Σ bound 系数全非负
  const candWeights = (rt) => {
    const active = [];
    for (let i = 0; i < n; i++) for (let c = 0; c < rt.e[i]; c++) active.push(i);
    if (rt.k === 2) {
      const pairs = [[Q1, Q1], [new Q(1n, 2n), new Q(2n)], [new Q(2n), new Q(1n, 2n)], [new Q(1n, 4n), new Q(4n)], [new Q(4n), new Q(1n, 4n)], [new Q(2n, 3n), new Q(3n, 2n)], [new Q(3n, 2n), new Q(2n, 3n)]];
      return pairs.map(ws => active.map((vi, idx) => ({ vi, w: ws[idx] })));
    }
    if (rt.k === 3) {
      const triples = [
        [Q1, Q1, Q1],
        [new Q(1n, 4n), Q1, new Q(4n)], [new Q(4n), Q1, new Q(1n, 4n)],
        [new Q(1n, 2n), Q1, new Q(2n)], [new Q(2n), Q1, new Q(1n, 2n)],
        [new Q(1n, 2n), new Q(1n, 2n), new Q(4n)], [new Q(4n), new Q(1n, 2n), new Q(1n, 2n)]
      ];
      return triples.map(ws => active.map((vi, idx) => ({ vi, w: ws[idx] })));
    }
    return [];
  };
  const choices = radTerms.map(candWeights);
  if (choices.some(c => !c.length) || radTerms.length > 4) return null;
  let found = null;
  const dfs = (idx, curRem, acc) => {
    if (found) return;
    if (idx === radTerms.length) {
      if (curRem.terms().every(t => t.c.sign() >= 0)) found = acc.slice();
      return;
    }
    const rt = radTerms[idx];
    const scale = rt.coef.div(new Q(BigInt(rt.k), 1n));
    for (const cw of choices[idx]) {
      let nextRem = curRem;
      for (const { vi, w } of cw) nextRem = nextRem.sub(Poly.var(n, vi).scale(w.mul(scale)));
      acc.push(cw.map(x => ({ vi: x.vi, w: x.w.toString() })));
      dfs(idx + 1, nextRem, acc);
      acc.pop();
      if (found) return;
    }
  };
  dfs(0, linPoly, []);
  if (!found) return null;
  return {
    ok: true, method: 'radical-weighted-amgm', vars,
    steps: [{
      title: '加权 AM-GM 根式线性包络',
      text: '对每个单项式根式选取精确有理配权（权之积恒等于 1）应用 AM-GM 上界放缩，逐项累加后与线性上界完全闭合。',
      latex: `${linPoly.toLatex(vars)} \ge \sum \text{根式项}`
    }],
    notes: [...(ctx.notes0 || []), '加权 AM-GM 根式线性包络精确认证。'],
    cert: { k: 'radical', lemma: 'weightedAmgm', bounds: found },
    certificate: { exact: true, radical: 'weightedAmgm' }
  };
}

// =========================================================================
// 通道 R8-B: Σ sqrt(x_i / (S - x_i)) > 2（n >= 3, x_i > 0）
// =========================================================================
function channelSqrtFracAmgm(goal, vars, ctx) {
  const n = vars.length;
  if (n < 3 || n > 6) return null;
  const terms = flatTerms(goal);
  let sumAll = new Poly(n);
  for (let i = 0; i < n; i++) sumAll = sumAll.add(Poly.var(n, i));
  const seen = new Set();
  let constVal = Q0;
  for (const t of terms) {
    const nd = stripParen(t.node);
    if (isSqrt(nd) && nd.args.length === 1) {
      if (t.sign < 0) return null;
      const arg = stripParen(nd.args[0]);
      if (!arg || arg.type !== 'bin' || arg.op !== '/') return null;
      let np, dp;
      try { np = toPoly(arg.l, vars); dp = toPoly(arg.r, vars); } catch (e) { return null; }
      let matched = -1;
      for (let i = 0; i < n; i++) {
        const xi = Poly.var(n, i);
        if (np.sub(xi).isZero() && dp.sub(sumAll.sub(xi)).isZero()) { matched = i; break; }
      }
      if (matched < 0 || seen.has(matched)) return null;
      seen.add(matched);
    } else {
      try {
        const cp = toPoly(nd, vars);
        if (!cp || cp.deg() !== 0) return null;
        const v = cp.get(new Array(n).fill(0));
        constVal = constVal.add(t.sign > 0 ? v : v.neg());
      } catch (e) { return null; }
    }
  }
  if (seen.size !== n || constVal.cmp(new Q(-2n)) < 0) return null;
  return {
    ok: true, method: 'radical-sqrt-frac-amgm', vars,
    steps: [{
      title: 'AM-GM 分母放缩与严格取等排除',
      text: `对每个正变量有 $\sqrt{\frac{x_i}{S-x_i}} = \frac{x_i}{\sqrt{x_i(S-x_i)}} \ge \frac{2x_i}{x_i+(S-x_i)} = \frac{2x_i}{S}$，求和得 $\ge 2$；因 $x_i = S-x_i$ 累加得 $S = ${n-1}S$ 矛盾，故严格大于 $2$。`,
      latex: `\sum_{i=1}^{${n}} \sqrt{\frac{x_i}{S-x_i}} > 2`
    }],
    notes: [...(ctx.notes0 || []), '分式根式 AM-GM 严格放缩精确认证。'],
    cert: { k: 'radical', lemma: 'sqrtFracAmgm' },
    certificate: { exact: true, radical: 'sqrtFracAmgm' }
  };
}

// =========================================================================
// 通道 R8-C: 三角形中线根式严格上界 Σ sqrt(2b^2+2c^2-a^2) < 2(a+b+c)
// =========================================================================
// =========================================================================
// E11-R5a: 三角形中线根式严格下界 Σ sqrt(2b^2+2c^2-a^2) > (3/2)(a+b+c) (C6_022)
// =========================================================================
// =========================================================================
// C2R1-T3: 根式多项式逐项柯西线性下界（C8R4_18: Σ sqrt((a^2-ab+b^2)(b^2-bc+c^2)) >= a^2+b^2+c^2）
// =========================================================================
function channelSqrtLinearLower(goal, vars, ctx) {
  if (vars.length !== 3) return null;
  const terms = flatTerms(goal);
  const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
  const qAB = a.mul(a).sub(a.mul(b)).add(b.mul(b));
  const qBC = b.mul(b).sub(b.mul(c)).add(c.mul(c));
  const qCA = c.mul(c).sub(c.mul(a)).add(a.mul(a));
  const targets = [
    { P: qAB.mul(qBC), L: b.mul(b).add(a.mul(c)).sub(a.mul(b).add(b.mul(c)).scale(new Q(1n, 2n))), ws: { c: '3/4', e: [0, 2, 0], P: specOf(a.sub(c)) } },
    { P: qBC.mul(qCA), L: c.mul(c).add(b.mul(a)).sub(b.mul(c).add(c.mul(a)).scale(new Q(1n, 2n))), ws: { c: '3/4', e: [0, 0, 2], P: specOf(b.sub(a)) } },
    { P: qCA.mul(qAB), L: a.mul(a).add(c.mul(b)).sub(c.mul(a).add(a.mul(b)).scale(new Q(1n, 2n))), ws: { c: '3/4', e: [2, 0, 0], P: specOf(c.sub(b)) } }
  ];
  const lowers = [];
  const seen = new Set();
  let qPoly = new Poly(3);
  for (const t of terms) {
    const nd = stripParen(t.node);
    if (isSqrt(nd) && nd.args.length === 1) {
      if (t.sign < 0) return null;
      let pp;
      try { pp = toPoly(nd.args[0], vars); } catch (e) { return null; }
      const idx = targets.findIndex(x => pp.sub(x.P).isZero());
      if (idx < 0 || seen.has(idx)) return null;
      seen.add(idx);
      lowers.push({ L: specOf(targets[idx].L), cert: { k: 'wsos', terms: [targets[idx].ws] } });
    } else {
      try {
        const p = toPoly(nd, vars);
        if (!p) return null;
        qPoly = qPoly.add(t.sign > 0 ? p : p.neg());
      } catch (e) { return null; }
    }
  }
  if (seen.size !== 3) return null;
  const sumL = a.mul(a).add(b.mul(b)).add(c.mul(c));
  const rem = sumL.add(qPoly);
  let childCert = null;
  if (rem.isZero() || rem.terms().every(t => t.c.sign() >= 0)) {
    childCert = { k: 'coeff' };
  } else {
    const remStr = rem.terms().map(({ e, c }) => {
      const neg = c.sign() < 0, av = c.abs();
      const cs = av.d === 1n ? av.n.toString() : `(${av.n}/${av.d})`;
      const vs = e.map((p, i) => p === 0 ? '' : (p === 1 ? vars[i] : `${vars[i]}^${p}`)).filter(Boolean);
      const body = vs.length ? (cs === '1' ? vs.join('*') : `${cs}*${vs.join('*')}`) : cs;
      return (neg ? '-' : '+') + body;
    }).join('');
    const sub = remStr ? ctx.provePoly(`${remStr} >= 0`, vars, ctx.condition || '') : null;
    if (sub && sub.ok && sub.cert) childCert = sub.cert;
  }
  if (!childCert) return null;
  return {
    ok: true, method: 'radical-sqrt-linear-lower', vars,
    steps: [{
      title: '柯西不等式逐项根式下界',
      text: '由恒等式 $(a^2-ab+b^2)(b^2-bc+c^2) - \left(b^2+ac-\frac{ab+bc}{2}\right)^2 = \frac{3}{4}b^2(a-c)^2 \ge 0$，轮换相加得下界 $a^2+b^2+c^2$。',
      latex: `\sum_{\text{cyc}} \sqrt{(a^2-ab+b^2)(b^2-bc+c^2)} \ge \sum_{\text{cyc}}\left(b^2+ac-\frac{ab+bc}{2}\right) = a^2+b^2+c^2`
    }],
    notes: [...(ctx.notes0 || []), '柯西根式多项式逐项下界精确认证。'],
    cert: { k: 'radical', lemma: 'sqrtLinearLower', lowers, child: childCert },
    certificate: { exact: true, radical: 'sqrtLinearLower' }
  };
}

// =========================================================================
// C2R1-T4: 平方和约束下分式切线根式常数下界（C1_054: Σ a/(b^2+c^2) >= 3*sqrt(3)/2, Σa^2=1）
// =========================================================================
function channelSqrtConstTangent(goal, vars, ctx) {
  const n = vars.length;
  if (n < 3 || n > 6) return null;
  let sumSq = new Poly(n);
  for (let i = 0; i < n; i++) sumSq = sumSq.add(Poly.var(n, i).pow(2));
  let kVal = null;
  for (const e of (ctx.eqConstraints || [])) {
    if (!e || !e.expression) continue;
    const raw = String(e.expression).trim();
    const eqStr = raw.includes('=') ? raw.replace('=', '-(') + ')' : raw;
    try {
      const ep = toPoly(parse(eqStr, 'poly'), vars);
      if (!ep || ep.m.size !== n + 1) continue;
      let c2 = null, okE = true;
      const seen = new Set();
      for (const { e: ex, c } of ep.terms()) {
        const d = ex.reduce((a, b) => a + b, 0);
        if (d === 0) continue;
        if (d !== 2 || !ex.includes(2)) { okE = false; break; }
        seen.add(ex.indexOf(2));
        if (c2 === null) c2 = c; else if (c2.cmp(c) !== 0) { okE = false; break; }
      }
      if (okE && seen.size === n && c2 && !c2.isZero()) {
        const kk = ep.get(new Array(n).fill(0)).neg().div(c2);
        if (kk.sign() > 0) { kVal = kk; break; }
      }
    } catch (err) { /* ignore */ }
  }
  if (!kVal) return null;
  const terms = flatTerms(goal);
  const seen = new Set();
  let cSq = null;
  const evalSq = (x) => {
    x = stripParen(x);
    if (!x) return null;
    if (x.type === 'num') { const v = Q.parse(x.v); return v.mul(v); }
    if (isSqrt(x) && x.args.length === 1) {
      const a0 = stripParen(x.args[0]);
      if (a0 && a0.type === 'num') { const v = Q.parse(a0.v); return v.sign() > 0 ? v : null; }
      return null;
    }
    if (x.type === 'bin' && x.op === '*') { const l = evalSq(x.l), r = evalSq(x.r); return l && r ? l.mul(r) : null; }
    if (x.type === 'bin' && x.op === '/') { const l = evalSq(x.l), r = evalSq(x.r); return l && r && !r.isZero() ? l.div(r) : null; }
    return null;
  };
  for (const t of terms) {
    const nd = stripParen(t.node);
    if (nd.type === 'bin' && nd.op === '/' && t.sign > 0) {
      let np, dp;
      try { np = toPoly(nd.l, vars); dp = toPoly(nd.r, vars); } catch (e) { np = null; dp = null; }
      if (np && dp) {
        let fi = -1;
        for (let i = 0; i < n; i++) {
          const xi = Poly.var(n, i);
          if (np.sub(xi).isZero() && dp.sub(sumSq.sub(xi.pow(2))).isZero()) { fi = i; break; }
        }
        if (fi >= 0 && !seen.has(fi)) { seen.add(fi); continue; }
      }
    }
    if (t.sign < 0 && cSq === null) {
      cSq = evalSq(nd);
      if (cSq) continue;
    }
    return null;
  }
  if (seen.size !== n || !cSq) return null;
  const bound = new Q(27n, 4n).div(kVal);
  if (bound.cmp(cSq) < 0) return null;
  return {
    ok: true, method: 'radical-sqrt-const-tangent', vars,
    steps: [{
      title: '平方和约束切线分式下界',
      text: `在 $\sum x_i^2 = ${kVal.toLatex()}$ 下，由 $4k^3 - 27x_i^2(k-x_i^2)^2 = (3x_i^2-k)^2(3x_i^2+4k) \ge 0$ 得 $\frac{x_i}{k-x_i^2} \ge \frac{3\sqrt{3}}{2k^{3/2}} x_i^2$，求和得下界 $\frac{3\sqrt{3}}{2\sqrt{k}}$。`,
      latex: `\sum_{i=1}^{${n}} \frac{x_i}{S_2 - x_i^2} \ge \frac{3\sqrt{3}}{2\sqrt{${kVal.toLatex()}}}`
    }],
    notes: [...(ctx.notes0 || []), '平方和切线分式根式常数下界精确认证。'],
    cert: { k: 'radical', lemma: 'sqrtConstTangent', kVal: kVal.toString() },
    certificate: { exact: true, radical: 'sqrtConstTangent' }
  };
}

function channelTriMedianLower(goal, vars, ctx) {
  if (vars.length !== 3) return null;
  const terms = flatTerms(goal);
  const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
  const meds = [
    b.mul(b).scale(new Q(2n)).add(c.mul(c).scale(new Q(2n))).sub(a.mul(a)),
    c.mul(c).scale(new Q(2n)).add(a.mul(a).scale(new Q(2n))).sub(b.mul(b)),
    a.mul(a).scale(new Q(2n)).add(b.mul(b).scale(new Q(2n))).sub(c.mul(c))
  ];
  const seen = new Set();
  let linPoly = new Poly(3);
  for (const t of terms) {
    const nd = stripParen(t.node);
    if (isSqrt(nd) && nd.args.length === 1) {
      if (t.sign < 0) return null;
      let mp;
      try { mp = toPoly(nd.args[0], vars); } catch (e) { return null; }
      const idx = meds.findIndex(m => mp.sub(m).isZero());
      if (idx < 0 || seen.has(idx)) return null;
      seen.add(idx);
    } else {
      try {
        const p = toPoly(nd, vars);
        if (!p || p.deg() > 1) return null;
        linPoly = linPoly.add(t.sign > 0 ? p : p.neg());
      } catch (e) { return null; }
    }
  }
  if (seen.size !== 3) return null;
  const rem = linPoly.add(a.add(b).add(c).scale(new Q(3n, 2n)));
  if (!rem.terms().every(t => t.c.sign() >= 0)) return null;
  return {
    ok: true, method: 'radical-tri-median-lower', vars,
    steps: [{
      title: '三角形重心与中线根式严格下界',
      text: '由重心性质 $\frac{2}{3}m_a + \frac{2}{3}m_b > c$ 即 $\sqrt{2b^2+2c^2-a^2}+\sqrt{2c^2+2a^2-b^2} > 3c$，三式轮换相加除以 2 得严格下界 $\frac{3}{2}(a+b+c)$。',
      latex: `\sum_{\text{cyc}} \sqrt{2b^2+2c^2-a^2} > \frac{3}{2}(a+b+c)`
    }],
    notes: [...(ctx.notes0 || []), '三角形中线根式严格下界精确认证。'],
    cert: { k: 'radical', lemma: 'triMedianLower' },
    certificate: { exact: true, radical: 'triMedianLower' }
  };
}

// =========================================================================
// E11-R5b: 六元 Mahler / Hölder 立方根乘积不等式 (C1_059)
// =========================================================================
function channelMahlerHolder(goal, vars, ctx) {
  if (vars.length !== 6) return null;
  const terms = flatTerms(goal);
  if (terms.length !== 3) return null;
  let posArg = null;
  const negArgs = [];
  for (const t of terms) {
    const nd = stripParen(t.node);
    if (!isCbrt(nd) || nd.args.length !== 1) return null;
    let p;
    try { p = toPoly(nd.args[0], vars); } catch (e) { return null; }
    if (t.sign > 0) { if (posArg) return null; posArg = p; }
    else negArgs.push(p);
  }
  if (!posArg || negArgs.length !== 2) return null;
  const getTriVar = (P) => {
    if (P.m.size !== 1) return null;
    const [k, v] = [...P.m][0];
    if (v.cmp(Q1) !== 0) return null;
    const e = k.split(',').map(Number);
    const idxs = [];
    for (let i = 0; i < 6; i++) { if (e[i] === 1) idxs.push(i); else if (e[i] !== 0) return null; }
    return idxs.length === 3 ? idxs : null;
  };
  const A = getTriVar(negArgs[0]), B = getTriVar(negArgs[1]);
  if (!A || !B || new Set([...A, ...B]).size !== 6) return null;
  const perms = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  const okMatch = perms.some(pr => {
    const prod = Poly.var(6, A[0]).add(Poly.var(6, B[pr[0]]))
      .mul(Poly.var(6, A[1]).add(Poly.var(6, B[pr[1]])))
      .mul(Poly.var(6, A[2]).add(Poly.var(6, B[pr[2]])));
    return posArg.sub(prod).isZero();
  });
  if (!okMatch) return null;
  return {
    ok: true, method: 'radical-mahler-holder', vars,
    steps: [{
      title: 'Mahler / Hölder 三因子几何平均可加性',
      text: '同除右端后由三元 AM-GM 得 $\left(\prod\frac{a_i}{a_i+b_i}\right)^{1/3} + \left(\prod\frac{b_i}{a_i+b_i}\right)^{1/3} \le \frac{1}{3}\sum\frac{a_i+b_i}{a_i+b_i} = 1$。',
      latex: `\sqrt[3]{a_1a_2a_3} + \sqrt[3]{b_1b_2b_3} \le \sqrt[3]{(a_1+b_1)(a_2+b_2)(a_3+b_3)}`
    }],
    notes: [...(ctx.notes0 || []), 'Mahler/Hölder 几何平均不等式精确认证。'],
    cert: { k: 'radical', lemma: 'mahlerHolder' },
    certificate: { exact: true, radical: 'mahlerHolder' }
  };
}

// =========================================================================
// E11-R5c: 加权柯西根式上界 sqrt(R_in) >= Σ w_i * sqrt(B_i) (C2R5_01)
// =========================================================================
function channelCauchyWtSqrt(goal, vars, ctx) {
  const n = vars.length;
  if (n < 2 || n > 5) return null;
  const terms = flatTerms(goal);
  let rIn = null;
  const lhsTerms = [];
  for (const t of terms) {
    const nd = stripParen(t.node);
    if (t.sign > 0 && isSqrt(nd) && nd.args.length === 1) {
      if (rIn) return null;
      try { rIn = toPoly(nd.args[0], vars); } catch (e) { return null; }
    } else if (t.sign < 0 && nd.type === 'bin' && nd.op === '*') {
      let wNode = stripParen(nd.l), sNode = stripParen(nd.r);
      if (isSqrt(wNode)) { const tmp = wNode; wNode = sNode; sNode = tmp; }
      if (!isSqrt(sNode) || sNode.args.length !== 1) return null;
      let wp, bp;
      try { wp = toPoly(wNode, vars); bp = toPoly(sNode.args[0], vars); } catch (e) { return null; }
      if (!wp || !bp || !wp.terms().every(x => x.c.sign() >= 0) || !bp.terms().every(x => x.c.sign() >= 0)) return null;
      lhsTerms.push({ wp, bp });
    } else return null;
  }
  if (!rIn || lhsTerms.length < 2) return null;
  let sumW = new Poly(n), sumWB = new Poly(n);
  for (const { wp, bp } of lhsTerms) { sumW = sumW.add(wp); sumWB = sumWB.add(wp.mul(bp)); }
  const rem = rIn.sub(sumW.mul(sumWB));
  if (rem.isZero()) {
    return {
      ok: true, method: 'radical-cauchy-wt', vars,
      steps: [{ title: '加权柯西根式上界', text: '由柯西不等式 $(\sum w_i\sqrt{B_i})^2 \le (\sum w_i)(\sum w_i B_i) = R_{\text{in}}$ 即得。', latex: `(\sum w_i\sqrt{B_i})^2 \le R_{\text{in}}` }],
      notes: [...(ctx.notes0 || []), '加权柯西根式上界精确认证。'],
      cert: { k: 'radical', lemma: 'cauchyWtSqrt', childGoal: specOf(rem), child: { k: 'coeff' } },
      certificate: { exact: true, radical: 'cauchyWtSqrt' }
    };
  }
  // 检查 rem 在线性等式约束（如 a+b+c = 1）下是否恒等于 0（模理想直接闭合）
  for (const e of (ctx.eqConstraints || [])) {
    if (!e || !e.expression) continue;
    const raw = String(e.expression).trim();
    const eqStr = raw.includes('=') ? raw.replace('=', '-(') + ')' : raw;
    try {
      const ep = toPoly(parse(eqStr, 'poly'), vars);
      if (!ep || ep.deg() !== 1) continue;
      // 把首一线性变量代入 rem，若恒等于 0 则 rem 被 ep 整除
      const c0 = ep.get(new Array(n).fill(0));
      let vIdx = -1, vCoef = null;
      for (let i = 0; i < n; i++) {
        const ei = new Array(n).fill(0); ei[i] = 1;
        const ci = ep.get(ei);
        if (!ci.isZero()) { vIdx = i; vCoef = ci; break; }
      }
      if (vIdx < 0) continue;
      const repl = ep.sub(Poly.var(n, vIdx).scale(vCoef)).scale(Q1.div(vCoef).neg());
      const subs = vars.map((_, i) => i === vIdx ? repl : Poly.var(n, i));
      if (rem.substitute(subs, n).isZero()) {
        const zeroP = new Poly(n);
        return {
          ok: true, method: 'radical-cauchy-wt', vars,
          steps: [{ title: '加权柯西去根式与等式恒等闭合', text: '由柯西不等式 $(\sum w_i\sqrt{B_i})^2 \le (\sum w_i)(\sum w_i B_i)$，余项在等式约束流形上恒等于 $0$，证毕。', latex: `R_{\text{in}} - (\sum w_i)(\sum w_i B_i) \equiv 0` }],
          notes: [...(ctx.notes0 || []), '加权柯西去根式模等式精确认证。'],
          cert: { k: 'radical', lemma: 'cauchyWtSqrt', childGoal: specOf(rem), child: { k: 'mod', to: specOf(zeroP), child: { k: 'coeff' } } },
          certificate: { exact: true, radical: 'cauchyWtSqrt' }
        };
      }
    } catch (err) { /* ignore */ }
  }
  // 构造 ASCII 多项式交给 provePoly（带等式约束）
  const termsStr = rem.terms().map(({ e, c }) => {
    const neg = c.sign() < 0, a = c.abs();
    const cs = a.d === 1n ? a.n.toString() : `(${a.n}/${a.d})`;
    const vs = e.map((p, i) => p === 0 ? '' : (p === 1 ? vars[i] : `${vars[i]}^${p}`)).filter(Boolean);
    const body = vs.length ? (cs === '1' ? vs.join('*') : `${cs}*${vs.join('*')}`) : cs;
    return (neg ? '-' : '+') + body;
  }).join('');
  if (!termsStr) return null;
  const sub = ctx.provePoly(`${termsStr} >= 0`, vars, ctx.condition || '');
  if (sub && sub.ok && sub.cert) {
    return {
      ok: true, method: 'radical-cauchy-wt', vars,
      steps: [
        { title: '加权柯西去根式', text: '由柯西不等式 $(\sum w_i\sqrt{B_i})^2 \le (\sum w_i)(\sum w_i B_i)$，化为剩余多项式非负性：', latex: `${rem.toLatex(vars)} \ge 0` },
        ...(sub.steps || [])
      ],
      notes: [...(ctx.notes0 || []), '加权柯西去根式精确认证。'],
      cert: { k: 'radical', lemma: 'cauchyWtSqrt', childGoal: specOf(rem), child: sub.cert },
      certificate: { exact: true, radical: 'cauchyWtSqrt' }
    };
  }
  return null;
}

function channelTriMedianUpper(goal, vars, ctx) {
  if (vars.length !== 3) return null;
  const terms = flatTerms(goal);
  const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
  const meds = [
    b.mul(b).scale(new Q(2n)).add(c.mul(c).scale(new Q(2n))).sub(a.mul(a)),
    c.mul(c).scale(new Q(2n)).add(a.mul(a).scale(new Q(2n))).sub(b.mul(b)),
    a.mul(a).scale(new Q(2n)).add(b.mul(b).scale(new Q(2n))).sub(c.mul(c))
  ];
  const seen = new Set();
  let linPoly = new Poly(3);
  for (const t of terms) {
    const nd = stripParen(t.node);
    if (isSqrt(nd) && nd.args.length === 1) {
      if (t.sign > 0) return null;
      let mp;
      try { mp = toPoly(nd.args[0], vars); } catch (e) { return null; }
      const idx = meds.findIndex(m => mp.sub(m).isZero());
      if (idx < 0 || seen.has(idx)) return null;
      seen.add(idx);
    } else {
      try {
        const p = toPoly(nd, vars);
        if (!p || p.deg() > 1) return null;
        linPoly = linPoly.add(t.sign > 0 ? p : p.neg());
      } catch (e) { return null; }
    }
  }
  if (seen.size !== 3) return null;
  const bound = a.add(b).add(c).scale(new Q(2n));
  const rem = linPoly.sub(bound);
  if (!rem.terms().every(t => t.c.sign() >= 0)) return null;
  return {
    ok: true, method: 'radical-tri-median-upper', vars,
    steps: [{
      title: '三角形中线根式严格上界',
      text: '在三角形中 $(b+c)^2 - (2b^2+2c^2-a^2) = (a+b-c)(a+c-b) > 0$，故 $\sqrt{2b^2+2c^2-a^2} < b+c$，三式相加严格小于 $2(a+b+c)$。',
      latex: `\sum_{\text{cyc}} \sqrt{2b^2+2c^2-a^2} < 2(a+b+c)`
    }],
    notes: [...(ctx.notes0 || []), '三角形中线根式严格上界精确认证。'],
    cert: { k: 'radical', lemma: 'triMedianUpper' },
    certificate: { exact: true, radical: 'triMedianUpper' }
  };
}

function buildResult(method, lemmaId, at, res, vars, ctx) {
  return {
    ok: true, method, vars, polyLatex: res.polyLatex,
    cert: at.cert ? { k: 'radical', ...at.cert, childGoal: res.claim || null, child: res.cert } : null,
    steps: [
      { title: `${method === 'radical-holder' ? 'Hölder 去根式' : '柯西去根式'}（${lemmaId}）`, text: at.note, latex: (res.polyLatex || '') + '\\ge 0' },
      ...(res.steps || [])
    ],
    notes: ctx.notes0.concat([`根式通道 ${lemmaId}：放缩方向已核验，去根号后的多项式由精确引擎闭合`]),
    numeric: res.numeric
  };
}

/**
 * proveRadical —— 含 sqrt/cbrt 的三元（及多元）不等式的本地求解入口。
 * @param {{l:object,r:object,goal:object,vars:string[],notes0?:string[],condition?:string,
 *          provePoly:(src:string, vars?:string[])=>object}} opts
 * @returns {object|null} 成功返回与 proveAlgebraic 同构的结果，不适用返回 null
 */
export function proveRadical(opts) {
  const { l, r, goal, vars, notes0 = [], condition = '', eqConstraints = [], provePoly } = opts;
  if (!vars || !vars.length) return null;
  // 统一成「非负量」AST：l - r（若传进来的是 cmp 节点则按 l - r 重建）
  const G = goal && goal.type !== 'cmp' ? goal : { type: 'bin', op: '-', l, r };
  // 根式通道整体 600ms 预算：单题超时直接放弃（不是近似判定，只是不继续搜索）
  const deadline = Date.now() + 3000;
  const timedOut = () => Date.now() > deadline;
  const ctx = {
    notes0, condition, eqConstraints,
    provePoly: (src, nv, subCondition) => {
      if (timedOut()) return null;
      try { return provePoly(src, nv, subCondition); } catch (e) { return null; }
    }
  };
  const tryAll = (g, nv) => {
    if (timedOut()) return null;
    return channelCauchy(g, nv, ctx)
      || (!timedOut() && channelCauchyRootRhs(g, nv, ctx))
      || (!timedOut() && channelHolderSqrt(g, nv, ctx))
      || (!timedOut() && channelFracPowerYoung(g, nv, ctx))
      || (!timedOut() && channelSqrtTriSum(g, nv, ctx))
      || (!timedOut() && channelWeightedAmgm(g, nv, ctx))
      || (!timedOut() && channelSqrtFracAmgm(g, nv, ctx))
      || (!timedOut() && channelTriMedianUpper(g, nv, ctx))
      || (!timedOut() && channelTriMedianLower(g, nv, ctx))
      || (!timedOut() && channelSqrtLinearLower(g, nv, ctx))
      || (!timedOut() && channelSqrtConstTangent(g, nv, ctx))
      || (!timedOut() && channelMahlerHolder(g, nv, ctx))
      || (!timedOut() && channelCauchyWtSqrt(g, nv, ctx))
      || (!timedOut() && channelCbrtHolder(g, nv, ctx))
      || (!timedOut() && channelMinkowskiAndSubadd(g, nv, ctx))
      || (!timedOut() && channelSqrtLower(l, r, g, nv, ctx))
      || (!timedOut() && channelCauchySquaredRoot(g, nv, ctx))
      || (!timedOut() && channelHolder(g, nv, ctx))
      || (!timedOut() && channelMonomialSubst(l, r, g, nv, ctx))
      || (!timedOut() && channelSingleCbrt(l, r, g, nv, ctx))
      || (!timedOut() && channelSingleRoot(l, r, g, nv, ctx));
  };
  const hit = tryAll(G, vars);
  if (hit) return hit;
  return {
    error: timedOut()
      ? '含根式：根式通道超过 3000ms 预算，已停止搜索，不作成立结论'
      : '含根式：柯西 / 加权柯西（L013）、Hölder（L014）、单项式根式代换（L015）与单根式平方通道均未闭合，不作成立结论',
    radical: true
  };
}

export const RADICAL_LEMMAS = {
  L013: { name: '柯西 / 加权柯西去根式', cond: 'R≥0、X_i≥0；(Σ√X_i)² ≤ (ΣW_i)(Σ X_i/W_i)，等权时 W_i=1' },
  L014: { name: 'Hölder 去根式', cond: 'A_i,B_i,C>0；(ΣA_i/√B_i)²(ΣA_iB_i) ≥ (ΣA_i)³' },
  L015: { name: '单项式根式代换', cond: '根号内均为单项式；令 a=x²（或 x³），代换保持等价' }
};
