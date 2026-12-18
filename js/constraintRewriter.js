// constraintRewriter.js — 约束重写器（精确、可核验证书）
// 1) 有序变量：x_{π(1)} ≥ x_{π(2)} ≥ … ≥ x_{π(n)} ≥ 0 的单向差量代换
// 2) 盒约束：[0,1]^n 上的 Bernstein 基系数非负证书
// 两个重写都是恒等变形 + 精确有理系数判别，不做任何数值放缩，证书可直接核验。
import { specOf } from './certification.js?sharecode=ZYJUMM427X';
import { rationalToPoly } from './triples.js?sharecode=ZYJUMM427X';
import { Q, Q0, Q1, Poly } from './core.js?sharecode=ZYJUMM427X';
import { parse, toPoly } from './parser.js?sharecode=ZYJUMM427X';

const asPoly = (src, vars) => { try { return toPoly(parse(src, 'poly'), vars); } catch (e) { return null; } };
const B = (x) => BigInt(x);
const C = (n, k) => { // 二项式系数（BigInt）
  let r = 1n;
  for (let i = 0; i < k; i++) r = (r * B(n - i)) / B(i + 1);
  return r;
};

// ---------- 通用线性等式消元 ----------
const asciiOfPoly = (P, vars) => {
  const items = P.terms().map(({ e, c }) => {
    const parts = [];
    for (let i = 0; i < e.length; i++) if (e[i]) parts.push(e[i] === 1 ? vars[i] : `${vars[i]}^${e[i]}`);
    const mono = parts.join('*') || '1';
    if (c.cmp(1) === 0) return mono;
    if (c.cmp(-1) === 0) return '-' + mono;
    return `(${c.toString()})*${mono}`;
  });
  if (!items.length) return '0';
  return items.join('+').replace(/\+-/g, '-');
};

/**
 * 线性等式自动消元：约束里若有「恰含一个变量且总次数为 1」的等式（如 a+d-b-c=0、a+b+c=0），
 * 解出该变量并代入目标式，同时删除这条等式（证明在更大的可行域上成立 ⇒ 原约束下也成立）。
 * 只做恒等代入，不含近似。
 */
export function eliminateLinearEq(exprSrc, cons, vars) {
  const P = asPoly(exprSrc, vars);
  if (!P) return null;
  for (let ci = 0; ci < cons.length; ci++) {
    const c = cons[ci];
    if (c.type !== 'eq') continue;
    const E = asPoly(c.expression || '', vars);
    if (!E || !E.m.size) continue;
    let target = -1, coef = null, ok = true;
    for (const [k, v] of E.m) {
      const e = k.split(',').map(Number);
      const deg = e.reduce((a, x) => a + x, 0);
      if (deg === 0) continue;
      if (deg !== 1) { ok = false; break; }
      const idx = e.findIndex(x => x > 0);
      if (target === -1) { target = idx; coef = v; }
      else if (target === idx) coef = coef.add(v);
      // 其余变量保留在解出的表达式里（多变量线性等式同样可消元）
    }
    if (!ok || target < 0 || !coef || coef.isZero()) continue;
    const xt = Poly.var(vars.length, target);
    const rest = E.sub(xt.scale(coef));            // 其余项（含常数）
    const R = rest.neg().scale(Q.from(1).div(coef)); // x_target = -rest/coef
    const subs = vars.map((_, i) => (i === target ? R : Poly.var(vars.length, i)));
    let S;
    try { S = P.substitute(subs, vars.length); } catch (e) { return null; }
    if (S.m.size > 400) return null;
    // 其余约束也必须同步代入，否则会丢失真实上界（如 a,b≥0、a+b=1 消去 a 后必须留下 1−b≥0）
    const newCons = [];
    for (let j = 0; j < cons.length; j++) {
      if (j === ci) continue;
      const cj = cons[j];
      if (!cj || !cj.expression) { newCons.push(cj); continue; }
      const Cj = asPoly(cj.expression, vars);
      if (!Cj) { newCons.push(cj); continue; }
      let C2;
      try { C2 = Cj.substitute(subs, vars.length); } catch (e) { newCons.push(cj); continue; }
      if (!C2.m.size || C2.isZero()) continue; // 变成 0 ≥ 0，恒真，剔除
      if (C2.m.size > 400) { newCons.push(cj); continue; }
      newCons.push({ ...cj, expression: asciiOfPoly(C2, vars) });
    }
    return {
      ok: true,
      method: 'linear-elim',
      expr: asciiOfPoly(S, vars),
      zero: S.isZero(),
      cons: newCons,
      target: vars[target],
      steps: [{
        title: `线性等式消元（L021：消去 ${vars[target]}）`,
        text: `由约束 ${c.expression} = 0 解出 ${vars[target]} = ${asciiOfPoly(R, vars)}，同步代入目标式与其余全部约束后求证。`,
        latex: S.toLatex(vars)
      }]
    };
  }
  return null;
}

// ---------- 有序变量：差量代换 ----------
// 若 P 恰为 c·(x_i − x_j) 且 c > 0，返回 [i, j]（表示 x_i ≥ x_j），否则 null。
function diffPair(P, n) {
  if (!P || !P.m.size) return null;
  const coef = new Map();
  for (const [k, v] of P.m) {
    const e = k.split(',').map(Number);
    const nz = [];
    for (let i = 0; i < n; i++) if (e[i]) nz.push(i);
    if (nz.length !== 1 || e[nz[0]] !== 1) return null;
    coef.set(nz[0], v);
  }
  if (coef.size !== 2) return null;
  const [i, j] = [...coef.keys()];
  const ci = coef.get(i), cj = coef.get(j);
  if (ci.sign() > 0 && ci.add(cj).isZero()) return [i, j];
  if (cj.sign() > 0 && ci.add(cj).isZero()) return [j, i];
  return null;
}

// 在约束图上找一条覆盖全部变量的链 x_{π(0)} ≥ x_{π(1)} ≥ … ≥ x_{π(n-1)}
function findChain(edges, n) {
  const used = new Array(n).fill(false);
  let found = null;
  const dfs = (path) => {
    if (found) return;
    if (path.length === n) { found = [...path]; return; }
    const cand = path.length === 0
      ? [...Array(n).keys()]
      : [...(edges.get(path[path.length - 1]) || [])].filter(j => !used[j]);
    for (const j of cand) {
      if (used[j]) continue;
      used[j] = true; path.push(j);
      dfs(path);
      path.pop(); used[j] = false;
      if (found) return;
    }
  };
  dfs([]);
  return found;
}

/**
 * 有序约束差量代换：若约束给出 a ≥ b ≥ c(≥ d) ≥ 0，
 * 令最小元 = t_n, 次小 = t_n + t_{n-1}, …（t_i ≥ 0），展开后系数全非负即证毕。
 * 仅做恒等代换，不引入任何近似；系数出现负值则返回 null 交给后续引擎。
 */
export function proveByOrderedDiff(exprSrc, cons, vars) {
  const n = vars.length;
  if (n < 2 || n > 6) return null;
  const edges = new Map();
  const nonneg = new Set();
  for (const c of cons) {
    if (c.type !== 'ineq') continue;
    const P = asPoly(c.expression || '', vars);
    if (!P) continue;
    const d = diffPair(P, n);
    if (d) { if (!edges.has(d[0])) edges.set(d[0], new Set()); edges.get(d[0]).add(d[1]); continue; }
    // 单变量非负约束 x_i ≥ 0
    if (P.m.size === 1) {
      const [k, v] = [...P.m][0];
      const e = k.split(',').map(Number);
      if (v.sign() > 0 && e.reduce((a, x) => a + x, 0) === 1) nonneg.add(e.findIndex(x => x));
    }
  }
  const order = findChain(edges, n);
  if (!order) return null;
  const smallest = order[n - 1];
  // 差量新变量统一记作 u, v, w, z, s, t（坐标 i 存 t_i，与原始变量槽位一一对应）
  const disp = ['u', 'v', 'w', 'z', 's', 't'].slice(0, n);
  // 代换：x_{order[k]} = t_k + t_{k+1} + … + t_{n-1}（t_i 均 ≥ 0）
  const subs = new Array(n);
  for (let k = 0; k < n; k++) {
    const poly = new Poly(n);
    for (let m = k; m < n; m++) {
      const e = new Array(n).fill(0); e[m] = 1;
      poly.m.set(e.join(','), Q.from(1));
    }
    subs[order[k]] = poly;
  }
  let P = asPoly(exprSrc, vars);
  if (!P) {
    try {
      const rt = rationalToPoly(parse(exprSrc, 'poly'), vars);
      if (rt && !rt.den.isZero() && [...rt.den.m.values()].every(v => v.sign() >= 0) && nonneg.size === n) {
        P = rt.num;
      }
    } catch (e) { P = null; }
  }
  if (!P) return null;
  let S;
  try { S = P.substitute(subs, n); } catch (e) { return null; }
  // S 已换到新槽位：最小元对应新坐标 n-1（不能再用原始下标 smallest 索引）
  const usesSmallest = [...S.m.keys()].some(k => k.split(',').map(Number)[n - 1] > 0);
  // 最小元未声明非负时，结论式必须与它无关（否则需 t ≥ 0 才能由系数非负推出非负）
  if (usesSmallest && !nonneg.has(smallest)) return null;
  let childCert = null;
  const allNonnegS = [...S.m.values()].every(v => v.sign() >= 0);
  if (!allNonnegS) {
    // 齐次二次型贪心配方：若 S 为二次型且对某个含负交叉项的变量配方后余项系数全非负，构造精确 wsos 证书
    const isHomQuad = S.m.size > 0 && [...S.m.keys()].every(k => k.split(',').reduce((a, b) => a + Number(b), 0) === 2);
    if (isHomQuad) {
      const zeroE = new Array(n).fill(0);
      const oneP = Poly.constant(n, Q.from(1));
      for (let pivot = 0; pivot < n && !childCert; pivot++) {
        const ePP = zeroE.slice(); ePP[pivot] = 2;
        const cPP = S.get(ePP);
        if (!cPP || cPP.sign() <= 0) continue;
        let L = Poly.var(n, pivot).scale(cPP);
        let hasNeg = false;
        for (let j = 0; j < n; j++) {
          if (j === pivot) continue;
          const ePJ = zeroE.slice(); ePJ[pivot] = 1; ePJ[j] = 1;
          const cPJ = S.get(ePJ);
          if (cPJ && cPJ.sign() < 0) {
            hasNeg = true;
            L = L.add(Poly.var(n, j).scale(cPJ.div(Q.from(2))));
          }
        }
        if (!hasNeg) continue;
        const w0 = Q.from(1).div(cPP);
        const rem = S.sub(L.mul(L).scale(w0));
        if ([...rem.m.values()].every(v => v.sign() >= 0)) {
          const terms = [{ c: w0.toString(), e: zeroE.slice(), P: specOf(L) }];
          for (const [kk, vv] of rem.m) {
            if (vv.sign() > 0) terms.push({ c: vv.toString(), e: kk.split(',').map(Number), P: specOf(oneP) });
          }
          childCert = { k: 'wsos', terms };
        }
      }
    }
    if (!childCert) return null;
  }
  const rel = order.map(i => vars[i]).join(' ≥ ');
  const substText = order.map(i => `${vars[i]} = ${order.map((_, m) => disp[m]).slice(order.indexOf(i)).join('+')}`).join('，');
  return {
    ok: true,
    method: 'ordered-diff',
    order: order.map(i => vars[i]),
    cert: childCert ? { k: 'ordered', order: order.slice(), child: childCert } : { k: 'ordered', order: order.slice() },
    steps: [{
      title: `有序变量差量代换（L016：${rel}）`,
      text: `由约束得 ${rel}。令 ${substText}，其中 ${disp.join(', ')} ≥ 0。代入后原式${childCert ? '经二次配方化为加权平方和' : '展开为系数全非负的多项式'}，故原不等式成立。`,
      latex: S.toLatex(disp)
    }],
    substituted: S
  };
}

// ---------- 盒约束：[0,1]^n 的 Bernstein 证书 ----------
const isVarPoly = (P, i, n) => { // P = c·x_i, c > 0
  if (!P || P.m.size !== 1) return false;
  const [k, v] = [...P.m][0];
  const e = k.split(',').map(Number);
  return v.sign() > 0 && e[i] === 1 && e.reduce((a, x) => a + x, 0) === 1;
};
// 解析单变量仿射约束 c·x_i + c0 ≥ 0 → 给出下界或上界
function parseBound(P, i) {
  if (!P || !P.m.size) return null;
  let cp = null, c0 = Q0;
  for (const [k, v] of P.m) {
    const e = k.split(',').map(Number);
    const deg = e.reduce((a, x) => a + x, 0);
    if (deg === 0) { c0 = v; continue; }
    if (deg !== 1 || e[i] !== 1) return null;
    cp = v;
  }
  if (!cp || cp.isZero()) return null;
  const b = c0.neg().div(cp); // c·x + c0 ≥ 0 ⟺ x ≥ b（c>0）或 x ≤ b（c<0）
  return cp.sign() > 0 ? { lo: b } : { hi: b };
}

// 幂基 → 张量 Bernstein 基（精确有理）。返回 {d,size,stride,A,total} 或 null（规模超限）。
function bernsteinBasis(P, n) {
  if (!P || !P.m.size) return null;
  const d = new Array(n).fill(0);
  for (const k of P.m.keys()) {
    const e = k.split(',').map(Number);
    for (let i = 0; i < n; i++) if (e[i] > d[i]) d[i] = e[i];
  }
  const size = d.map(x => x + 1);
  const stride = new Array(n).fill(1);
  for (let i = n - 2; i >= 0; i--) stride[i] = stride[i + 1] * size[i + 1];
  const total = size.reduce((a, b) => a * b, 1);
  if (total > 2000) return null;
  const idx = (e) => { let r = 0; for (let i = 0; i < n; i++) r += e[i] * stride[i]; return r; };
  const A = new Array(total).fill(Q0);
  for (const [k, v] of P.m) {
    const e = k.split(',').map(Number);
    const j = idx(e); A[j] = A[j].add(v);
  }
  // 逐轴：幂基 → Bernstein 基：b_k = Σ_{j≤k} C(k,j)/C(d,j)·a_j
  for (let axis = 0; axis < n; axis++) {
    const dd = d[axis];
    if (!dd) continue;
    const st = stride[axis];
    const others = [];
    for (let i = 0; i < n; i++) if (i !== axis) others.push(i);
    const counters = others.map(() => 0);
    const combos = others.reduce((a, i) => a * size[i], 1);
    for (let c = 0; c < combos; c++) {
      let base = 0;
      for (let t = 0; t < others.length; t++) base += counters[t] * stride[others[t]];
      const a = [];
      for (let k = 0; k <= dd; k++) a.push(A[base + k * st]);
      const b = [];
      for (let k = 0; k <= dd; k++) {
        let s = Q0;
        for (let j = 0; j <= k; j++) {
          if (a[j].isZero()) continue;
          s = s.add(a[j].mul(new Q(C(k, j), C(dd, j))));
        }
        b.push(s);
      }
      for (let k = 0; k <= dd; k++) A[base + k * st] = b[k];
      for (let t = others.length - 1; t >= 0; t--) {
        counters[t]++;
        if (counters[t] < size[others[t]]) break;
        counters[t] = 0;
      }
    }
  }
  return { d, size, stride, A, total };
}

// 多元有理式精确解析：返回 {num, den} 两个多元 Poly（只含 + − × ÷ 与整数幂）
function ratFromAstN(node, vars) {
  const strip = (n) => { while (n && n.type === 'paren') n = n.a; return n; };
  const one = () => Poly.constant(vars.length, 1);
  const rec = (n) => {
    n = strip(n);
    if (!n) return null;
    if (n.type === 'num') return { num: Poly.constant(vars.length, Q.parse(n.v)), den: one() };
    if (n.type === 'name') {
      const i = vars.indexOf(n.name);
      return i < 0 ? null : { num: Poly.var(vars.length, i), den: one() };
    }
    if (n.type === 'neg') { const a = rec(n.a); return a && { num: a.num.neg(), den: a.den }; }
    if (n.type !== 'bin') return null;
    const A = rec(n.l), B = rec(n.r);
    if (!A || !B) return null;
    switch (n.op) {
      case '+': return { num: A.num.mul(B.den).add(B.num.mul(A.den)), den: A.den.mul(B.den) };
      case '-': return { num: A.num.mul(B.den).sub(B.num.mul(A.den)), den: A.den.mul(B.den) };
      case '*': return { num: A.num.mul(B.num), den: A.den.mul(B.den) };
      case '/': return { num: A.num.mul(B.den), den: A.den.mul(B.num) };
      case '^': {
        const e = strip(n.r);
        if (!e || e.type !== 'num' || !/^-?\d+$/.test(e.v)) return null;
        const k = parseInt(e.v, 10);
        return k >= 0 ? { num: A.num.pow(k), den: A.den.pow(k) } : { num: A.den.pow(-k), den: A.num.pow(-k) };
      }
      default: return null;
    }
  };
  try { return rec(node); } catch (e) { return null; }
}

// 盒上定号：返回 +1 / −1 / null。den=true 时要求严格同号（分母非零）。
function boxSign(P, n, strict) {
  const B = bernsteinBasis(P, n);
  if (!B) return null;
  if (B.A.every(v => v.isZero())) return strict ? null : 0;
  const pos = B.A.every(v => (strict ? v.sign() > 0 : v.sign() >= 0));
  if (pos) return 1;
  const neg = B.A.every(v => (strict ? v.sign() < 0 : v.sign() <= 0));
  if (neg) return -1;
  return null;
}

/**
 * 任意盒约束 ∏[m_i, M_i]：先做仿射归一化 x_i = m_i + (M_i-m_i)·u_i，
 * 再把目标多项式展开到 [0,1]^n 上的 Bernstein 基
 * P = Σ_α b_α Π u_i^{α_i}(1-u_i)^{d_i-α_i}；
 * 若所有 b_α ≥ 0，则 P ≥ 0 于整个盒上。全过程精确有理运算。
 */
export function proveByBoxBernstein(exprSrc, cons, vars) {
  const n = vars.length;
  if (n < 1 || n > 4) return null;
  const lo = new Array(n).fill(null), hi = new Array(n).fill(null);
  for (const c of cons) {
    if (c.type !== 'ineq') continue;
    const P = asPoly(c.expression || '', vars);
    if (!P) continue;
    for (let i = 0; i < n; i++) {
      const b = parseBound(P, i);
      if (!b) continue;
      if (b.lo != null && (lo[i] == null || b.lo.cmp(lo[i]) > 0)) lo[i] = b.lo;
      if (b.hi != null && (hi[i] == null || b.hi.cmp(hi[i]) < 0)) hi[i] = b.hi;
    }
  }
  if (lo.some(x => x == null) || hi.some(x => x == null)) return null;
  for (let i = 0; i < n; i++) if (lo[i].cmp(hi[i]) >= 0) return null;
  const P0 = asPoly(exprSrc, vars);
  // 仿射归一化 x_i = lo_i + (hi_i - lo_i)·u_i
  const subs = vars.map((_, i) => Poly.constant(n, lo[i]).add(Poly.var(n, i).scale(hi[i].sub(lo[i]))));
  if (!P0) {
    // 盒上分式：分子分母分别展开到 Bernstein 基，分母严格定号，分子与之同号即可。
    if (!/\//.test(exprSrc)) return null;
    let ast; try { ast = parse(exprSrc, 'poly'); } catch (e) { return null; }
    const rat = ratFromAstN(ast, vars);
    if (!rat || rat.den.isZero()) return null;
    let N, D;
    try { N = rat.num.substitute(subs, n); D = rat.den.substitute(subs, n); } catch (e) { return null; }
    if (!D || !D.m.size) return null;
    const sd = boxSign(D, n, true);
    if (!sd) return null;
    const sn = boxSign(N, n, false);
    if (sn === null || (sn !== 0 && sn !== sd)) return null;
    const boxText = vars.map((v, i) => `${lo[i].toString()} \\le ${v} \\le ${hi[i].toString()}`).join('，');
    return {
      ok: true,
      method: 'box-bernstein-rational',
      cert: { k: 'boxrat' },
      steps: [{
        title: '盒约束有理式 Bernstein 证书（L017）',
        text: `由约束得 ${boxText}。通分后在盒上作仿射归一化，分母的 Bernstein 系数全部${sd > 0 ? '为正' : '为负'}（故分母处处非零），分子 Bernstein 系数与分母同号${sn === 0 ? '（分子恒为 0）' : ''}，商在盒上非负。`,
        latex: `\\frac{${rat.num.toLatex(vars)}}{${rat.den.toLatex(vars)}}\\ge 0`
      }]
    };
  }
  let P;
  try { P = P0.substitute(subs, n); } catch (e) { return null; }
  const BB = bernsteinBasis(P, n);
  if (!BB) return null;
  const { d, size, stride, A, total } = BB;
  let minCoef = null;
  for (const v of A) if (!v.isZero() && (minCoef === null || v.cmp(minCoef) < 0)) minCoef = v;
  if (minCoef && minCoef.sign() < 0) {
    // De Casteljau 二分细化：首轮 Bernstein 有负系数时，把盒沿各维中点细分，
    // 最多两层、总叶节点上限 64；只有所有子盒都通过精确系数检验才签发。
    const half = new Q(1n, 2n);
    const checkBox = (L, H) => {
      const s = vars.map((_, i) => Poly.constant(n, L[i]).add(Poly.var(n, i).scale(H[i].sub(L[i]))));
      let Ps; try { Ps = P0.substitute(s, n); } catch (e) { return false; }
      const B2 = bernsteinBasis(Ps, n);
      return !!B2 && B2.A.every(x => x.sign() >= 0);
    };
    const dfs = (L, H, depth) => {
      if (checkBox(L, H)) return [{ lo: L.map(x => x.toString()), hi: H.map(x => x.toString()) }];
      if (depth >= 2) return null;
      const M = L.map((x, i) => x.add(H[i].sub(x).mul(half)));
      const acc = [];
      for (let mask = 0; mask < (1 << n); mask++) {
        const L2 = L.map((x, i) => (mask & (1 << i)) ? M[i] : x);
        const H2 = H.map((x, i) => (mask & (1 << i)) ? x : M[i]);
        const r = dfs(L2, H2, depth + 1);
        if (!r) return null;
        acc.push(...r);
        if (acc.length > 64) return null;
      }
      return acc;
    };
    const leaves = dfs(lo.slice(), hi.slice(), 0);
    if (!leaves) return null;
    const boxText = vars.map((v, i) => `${lo[i].toString()} \\le ${v} \\le ${hi[i].toString()}`).join('，');
    return {
      ok: true,
      method: 'box-bernstein-refined',
      cert: { k: 'boxRefine', boxes: leaves },
      steps: [{
        title: '盒约束 De Casteljau 二分 Bernstein 证书（L017′）',
        text: `由约束得 ${boxText}。首轮 Bernstein 存在负系数，按中点做至多两层精确二分；${leaves.length} 个子盒的 Bernstein 系数全部非负，故原盒上目标式非负。`,
        latex: P0.toLatex(vars) + ' \\ge 0'
      }]
    };
  }
  // 证书恒等式自检（精确有理）：在 u=(1/3,…,1/3) 处，Bernstein 展开值必须与多项式值逐位相等。
  // 若二项式权重 C(d_i,α_i) 漏乘，这一步立刻失败（例如 2-a²-b² 在 (0.5,0.5) 处会得到 0.75 ≠ 1.5）。
  {
    const o = new Q(1n, 3n), t2 = new Q(2n, 3n);
    let ber = Q0;
    for (let j = 0; j < total; j++) {
      const v = A[j];
      if (v.isZero()) continue;
      let t = j, mono = new Q(1n, 1n);
      for (let i = 0; i < n; i++) {
        const ei = Math.floor(t / stride[i]); t -= ei * stride[i];
        mono = mono.mul(new Q(C(d[i], ei), 1n));
        for (let p = 0; p < ei; p++) mono = mono.mul(o);
        for (let p = 0; p < d[i] - ei; p++) mono = mono.mul(t2);
      }
      ber = ber.add(v.mul(mono));
    }
    const xeval = vars.map((_, i) => lo[i].add(hi[i].sub(lo[i]).mul(o)));
    if (ber.cmp(P0.evaluate(xeval)) !== 0) return null;
  }
  const bernLatex = A.map((v, j) => {
    if (v.isZero()) return null;
    const e = new Array(n).fill(0); let t = j;
    for (let i = 0; i < n; i++) { e[i] = Math.floor(t / stride[i]); t -= e[i] * stride[i]; }
    // A 里存的是 Bernstein 系数 b_α；真正的展开项是 b_α·Π C(d_i,α_i)·u_i^{α_i}(1-u_i)^{d_i-α_i}，
    // 导出 LaTeX 时必须把二项式权重乘回去，否则证书恒等式在高次时会失真。
    let coef = v;
    for (let i = 0; i < n; i++) if (e[i]) coef = coef.mul(new Q(C(d[i], e[i]), 1n));
    const factors = [];
    for (let i = 0; i < n; i++) {
      const u = `u_{${i}}`;
      if (e[i] > 0) factors.push(`${u}^{${e[i]}}`);
      if (d[i] - e[i] > 0) factors.push(`(1-${u})^{${d[i] - e[i]}}`);
    }
    return `${coef.toLatex()}\\,${factors.join('\\,') || '1'}`;
  }).filter(Boolean).join('+');
  const boxText = vars.map((v, i) => `${lo[i].toString()} \\le ${v} \\le ${hi[i].toString()}`).join('，');
  return {
    ok: true,
    method: 'box-bernstein',
    cert: { k: 'box' },
    steps: [{
      title: '盒约束 Bernstein 证书（L017）',
      text: `由约束得 ${boxText}。作仿射归一化 x_i = m_i + (M_i-m_i)u_i（u_i∈[0,1]）后，把目标式改写为 Bernstein 基 P = Σ b_α Π u_i^{α_i}(1-u_i)^{d_i-α_i}，逐项系数 b_α 均非负，而每个基函数在 [0,1]^n 上非负，故 P ≥ 0。`,
      latex: bernLatex || '0'
    }]
  };
}

// ---------- 减法分母的等式替换（恒等变形） ----------
// 约束给出 Σ x_i = k（各变量系数相同的线性等式）时，k − x_i 恒等于其余变量之和：
// 例如 a+b+c=1 下 1−a = b+c > 0，于是 a/(1−a) 的分母严格正定，可直接通分。
// 只做约束流形上的恒等替换，不引入任何放缩。
function astAscii(n) {
  if (!n) return '';
  switch (n.type) {
    case 'num': return n.v;
    case 'name': return n.name;
    case 'paren': return '(' + astAscii(n.a) + ')';
    case 'neg': return '-(' + astAscii(n.a) + ')';
    case 'bin': return '(' + astAscii(n.l) + n.op + astAscii(n.r) + ')';
    case 'call': return n.fn + '(' + n.args.map(astAscii).join(',') + ')';
    default: return '';
  }
}
export function replaceSubtractiveDenominators(exprSrc, cons, vars) {
  let k = null, eqVars = null;
  for (const c of cons) {
    if (!c || c.type !== 'eq') continue;
    const E = asPoly(c.expression || '', vars);
    if (!E || !E.m.size) continue;
    let coef = null, ok = true;
    const seen = new Set();
    for (const [key, v] of E.m) {
      const e = key.split(',').map(Number);
      const deg = e.reduce((a, x) => a + x, 0);
      if (deg === 0) continue;
      if (deg !== 1) { ok = false; break; }
      e.forEach((x, i) => { if (x > 0) seen.add(i); });
      if (coef === null) coef = v;
      else if (coef.cmp(v) !== 0) { ok = false; break; }
    }
    if (!ok || !coef || coef.sign() <= 0) continue;
    // 只有「等式确实覆盖 ≥2 个变量」时才可断言 k − x = 其余变量之和；
    // 部分和等式（如 a+b=1 里没有 c）绝不能把 1−a 换成 b+c。
    if (seen.size < 2) continue;
    const cst = E.m.get(new Array(vars.length).fill(0).join(',')) || Q0;
    const kk = cst.neg().div(coef);
    if (kk.sign() <= 0) continue;
    k = kk; eqVars = [...seen].sort((x, y) => x - y); break;
  }
  if (!k || !eqVars) return null;
  let ast; try { ast = parse(exprSrc, 'poly'); } catch (e) { return null; }
  const strip = (n) => { while (n && n.type === 'paren') n = n.a; return n; };
  let changed = 0;
  // 只对等式实际出现的变量求和：其余变量与 a+b=1 无关，不能参与替换
  const restSum = (name) => {
    const idx = vars.indexOf(name);
    const others = eqVars.filter(i => i !== idx).map(i => vars[i]);
    if (!others.length) return null;
    return others.reduce((acc, v) => (acc ? { type: 'bin', op: '+', l: acc, r: { type: 'name', name: v } } : { type: 'name', name: v }), null);
  };
  const rec = (n) => {
    if (!n || typeof n !== 'object') return n;
    if (n.type === 'paren') return { ...n, a: rec(n.a) };
    if (n.type === 'neg') return { ...n, a: rec(n.a) };
    if (n.type === 'call') return { ...n, args: n.args.map(rec) };
    if (n.type !== 'bin') return n;
    const L = strip(n.l), R = strip(n.r);
    if (n.op === '-' && L && L.type === 'num' && R && R.type === 'name' && eqVars.includes(vars.indexOf(R.name))) {
      const cv = Q.parse(L.v);
      const cmp = cv.cmp(k);
      if (cmp === 0) {
        const s = restSum(R.name);
        if (s) { changed++; return s; }
      } else if (cmp > 0) {
        // c - x = (c/k - 1)*x + (c/k)*restSum(x)，在 Σx_i = k 上恒等且齐次正定
        const s = restSum(R.name);
        if (s) {
          const r1 = cv.div(k).sub(Q1);
          const r2 = cv.div(k);
          const mkNum = (qv) => qv.d === 1n
            ? { type: 'num', v: qv.n.toString() }
            : { type: 'bin', op: '/', l: { type: 'num', v: qv.n.toString() }, r: { type: 'num', v: qv.d.toString() } };
          changed++;
          return {
            type: 'bin', op: '+',
            l: { type: 'bin', op: '*', l: mkNum(r1), r: { type: 'name', name: R.name } },
            r: { type: 'bin', op: '*', l: mkNum(r2), r: { type: 'paren', a: s } }
          };
        }
      }
    }
    return { ...n, l: rec(n.l), r: rec(n.r) };
  };
  const out = rec(ast);
  if (!changed) return null;
  return { changed, expr: astAscii(out), sum: k };
}
