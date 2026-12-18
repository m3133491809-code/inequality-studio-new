// certification.js — 单一签发总闸 + BigInt 精确微核（防线 A/B/C/D）
//
// 定位：全站唯一的 proved 签发点。所有引擎（triples / univariate / constraintRewriter /
// radicalProver / pipeline 自身）只产出「候选证书」CandidateProof；本模块独立重解析原始输入，
// 用 Q / Poly 精确展开逐项核验证书恒等式，任一环节无法闭合即降级 unsolved（Fail-Closed）。
//
// 四道防线：
//   A 目标/方向/定义域强绑定：独立重解析原文，核对目标式、方向（< / <= 已取反）、变量集、
//     定义域与约束集，完全一致才继续；
//   B 独立精确微核：M·G ≡ Σ c_i P_i² + Σ g_j C_j 形式的恒等式逐项比对，c_i ∈ Q_{≥0}，
//     一元/盒约束独立重算 Bernstein 系数，常数不等式独立核验精确残差符号；
//   C 放缩前提只用符号认证：非负/正性前提一律走系数非负、SOS 或 Bernstein 精确判定，
//     绝不使用随机采样「确认」；
//   D 远端默认拒绝 + 五法官硬门禁 + 反例自检：远端证书须本地精确展开通过才认，
//     任一法官 fail/skip 即禁止签发，签发前跑定向反例攻击。
import { Q, Q0, Q1, Poly, bernsteinCoeffs, sturmSequence, sturmCount, cyclicInvariant } from './core.js?sharecode=ZYJUMM427X';
import { parse, toPoly, collectVars, normalizeInput, extractNaturalLanguage, canonicalizeConstraints, toTerms, valueOfTermsF, expandAggregates } from './parser.js?sharecode=ZYJUMM427X';
import { parseIR } from './ir.js?sharecode=ZYJUMM427X';
import { exactConstEval } from './attention.js?sharecode=ZYJUMM427X';

const q = (s) => Q.parse(String(s));
const B = (x) => BigInt(x);
const gcdBig = (a, b) => {
  let x = a < 0n ? -a : a, y = b < 0n ? -b : b;
  while (y) { const t = x % y; x = y; y = t; }
  return x || 1n;
};

// ---------- 证书数据序列化（引擎 → 微核，纯 Q 字符串，可结构化克隆） ----------
export function specOf(P) {
  return { v: P.n, t: P.terms().map(({ e, c }) => [e.slice(), c.toString()]) };
}
export function polyOfSpec(s) {
  const P = new Poly(s.v);
  for (const [e, cs] of s.t) {
    const k = e.join(',');
    const nv = (P.m.get(k) || Q0).add(q(cs));
    if (nv.isZero()) P.m.delete(k); else P.m.set(k, nv);
  }
  return P;
}
const samePoly = (A, Bp) => {
  if (A.m.size !== Bp.m.size) return false;
  for (const [k, v] of A.m) { const o = Bp.m.get(k); if (!o || o.cmp(v) !== 0) return false; }
  return true;
};

// ---------- 精确判定原语 ----------
const coeffNonneg = (P) => [...P.m.values()].every(c => c.sign() >= 0);
const coeffPosWitness = (P, strictVars) => {
  // 存在系数为正、且其全部变量都在定义域内严格为正的单项式
  for (const [k, c] of P.m) {
    if (c.sign() <= 0) continue;
    const e = k.split(',').map(Number);
    let ok = true;
    for (let i = 0; i < e.length; i++) if (e[i] > 0 && !strictVars.has(i)) { ok = false; break; }
    if (ok) return true;
  }
  return false;
};
const totalDeg = (k) => k.split(',').reduce((a, x) => a + Number(x), 0);
const isHomogeneous = (P, D) => { for (const k of P.m.keys()) if (totalDeg(k) !== D) return false; return true; };

// 严格性：系数非负的多项式在 R_+ 上取等 ⇔ 其所有正项同时消失。
// 若每种「能让正项全消失」的变量支撑都被某条严格约束（系数非负）排除，则可断言 P > 0。
// 该判据只用精确系数/支撑集合，不涉及采样或数值容差。
function strictZeroSetExcluded(P, ctx) {
  if (ctx.domain !== 'R_+' || !P || !P.m.size) return false;
  if (!coeffNonneg(P)) return false;
  const n = ctx.vars.length;
  const posMons = P.terms().filter(t => t.c.sign() > 0).map(t => t.e);
  if (!posMons.length) return false;
  const strictCons = (ctx.cons || []).filter(c => c.type === 'ineq' && c.strict && coeffNonneg(c.P) && c.P.m.size);
  if (!strictCons.length) return false;
  // 严格约束 c.P > 0 在支撑 S（S 外变量取 0）上仍可能为正 ⇔ 存在正系数项，其变量全部落在 S 内
  const consCanBePositive = (c, mask) => {
    for (const [key, v] of c.P.m) {
      if (v.sign() <= 0) continue;
      const e = key.split(',').map(Number);
      let inside = true;
      for (let i = 0; i < n; i++) if (e[i] > 0 && !((mask >> i) & 1)) { inside = false; break; }
      if (inside) return true;
    }
    return false;
  };
  for (let mask = 0; mask < (1 << n); mask++) {
    const allVanish = posMons.every(e => {
      for (let i = 0; i < n; i++) if (e[i] > 0 && ((mask >> i) & 1)) return false;
      return true;
    });
    if (!allVanish) continue;
    // 该支撑下正项全为 0；若严格约束在此支撑上也不可能为正，则该取等点被排除
    const feasible = strictCons.every(c => consCanBePositive(c, mask));
    if (feasible) return false;
  }
  return true;
}

// 对称有理矩阵半正定（精确 LDLᵗ；零对角 + 非零非对角 ⇒ 不定）
function isPSD(M) {
  const n = M.length;
  const A = M.map(r => r.map(x => q(x)));
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) if (A[i][j].cmp(A[j][i]) !== 0) return false;
  const used = new Array(n).fill(false);
  for (let step = 0; step < n; step++) {
    let p = -1;
    for (let i = 0; i < n; i++) if (!used[i] && A[i][i].sign() > 0) { p = i; break; }
    if (p < 0) {
      for (let i = 0; i < n; i++) if (!used[i]) for (let j = 0; j < n; j++) if (!used[j] && !A[i][j].isZero()) return false;
      return true;
    }
    used[p] = true;
    const d = A[p][p];
    for (let i = 0; i < n; i++) if (!used[i] && !A[i][p].isZero()) {
      const f = A[i][p].div(d);
      for (let j = 0; j < n; j++) if (!used[j]) A[i][j] = A[i][j].sub(f.mul(A[p][j]));
    }
  }
  return true;
}
const gramPolys = (Vs, A) => {
  // Σ_{i≤j} A_ij v_i v_j（i<j 时系数 2）
  const t = Vs.length;
  let acc = null;
  for (let i = 0; i < t; i++) for (let j = i; j < t; j++) {
    const a = q(A[i][j]);
    if (a.isZero()) continue;
    const term = Vs[i].mul(Vs[j]).scale(i === j ? a : a.mul(B(2)));
    acc = acc ? acc.add(term) : term;
  }
  return acc || new Poly(Vs[0] ? Vs[0].n : 0);
};
const monoPoly = (n, e) => { const P = new Poly(n); P.m.set(e.join(','), Q1); return P; };

// 一元系数（要求多项式只含 vars[0]）
function uniCoeffsOf(P) {
  const d = P.deg();
  const out = new Array(d + 1).fill(Q0);
  for (const { e, c } of P.terms()) {
    let i = -1;
    for (let j = 0; j < e.length; j++) if (e[j] > 0) { if (j !== 0) return null; i = e[0]; }
    if (i < 0) i = 0;
    out[i] = out[i].add(c);
  }
  return out;
}
const mobius = (coeffs) => {
  const d = coeffs.length - 1;
  const binom = (n2, k) => { let r = 1n; for (let i = 0; i < k; i++) r = (r * B(n2 - i)) / B(i + 1); return r; };
  const out = new Array(d + 1).fill(Q0);
  for (let j = 0; j <= d; j++) {
    const a = coeffs[j];
    if (a.isZero()) continue;
    for (let m = 0; m <= d - j; m++) {
      const k = j + m;
      const t = a.mul(new Q(binom(d - j, m)));
      out[k] = out[k].add(m % 2 ? t.neg() : t);
    }
  }
  return out;
};
const trimU = (c) => { const r = c.slice(); while (r.length > 1 && r[r.length - 1].isZero()) r.pop(); return r; };
const uEval = (a, x) => { let s = Q0, p = Q1; for (const c of a) { s = s.add(c.mul(p)); p = p.mul(x); } return s; };
function uRem(a, b) {
  let r = trimU(a.slice());
  const db = b.length - 1, lb = b[db];
  while (r.length && r.length - 1 >= db) {
    const dr = r.length - 1, f = r[dr].div(lb);
    for (let i = 0; i <= db; i++) r[dr - db + i] = r[dr - db + i].sub(f.mul(b[i]));
    while (r.length && r[r.length - 1].isZero()) r.pop();
  }
  return r;
}
function uDiv(a, b) {
  const r = trimU(a.slice());
  const db = b.length - 1, lb = b[db];
  const q = new Array(Math.max(1, r.length - db)).fill(Q0);
  let rest = r;
  while (rest.length && rest.length - 1 >= db) {
    const dr = rest.length - 1, f = rest[dr].div(lb);
    q[dr - db] = q[dr - db].add(f);
    for (let i = 0; i <= db; i++) rest[dr - db + i] = rest[dr - db + i].sub(f.mul(b[i]));
    while (rest.length && rest[rest.length - 1].isZero()) rest.pop();
  }
  return { q: trimU(q), r: rest };
}
function uGcd(a, b) {
  let x = trimU(a.slice()), y = trimU(b.slice());
  let guard = 0;
  while (y.length && guard++ < 200) { const r = uRem(x, y); x = y; y = r; }
  if (!x.length) return [Q1];
  const lc = x[x.length - 1];
  return x.map(c => c.div(lc));
}
const uDeriv = (a) => { const d = trimU(a.map((c, i) => (i ? c.mul(B(i)) : Q0)).slice(1)); return d.length ? d : [Q0]; };
// 全实数域严格正判定：偶次 + 正首项 + 无实根（Cauchy 界内 Sturm 计数为 0，界外由首项定号）
function uniPosOnR(c) {
  const cc = trimU(c);
  const d = cc.length - 1;
  if (d < 0) return false;
  if (d === 0) return cc[0].sign() > 0;
  if (d % 2 === 1) return false;
  const lc = cc[d];
  if (lc.sign() <= 0) return false;
  let mx = Q0;
  for (let i = 0; i < d; i++) {
    const v = cc[i].div(lc).abs();
    if (v.cmp(mx) > 0) mx = v;
  }
  const Bnd = mx.add(Q1);
  try {
    const g = uDiv(cc, uGcd(cc, uDeriv(cc))).q;
    if (!g || g.length < 2) return cc[0].sign() > 0;
    const seq = sturmSequence(g);
    if (!seq.length) return false;
    return sturmCount(seq, Bnd.neg(), Bnd) === 0;
  } catch (e) { return false; }
}
// 平方自由分解（Yun）：返回 [{f, i}]，满足 P = const · Π f_i^i，f_i 互素且平方自由
function yunFactors(f) {
  const A = trimU(f.slice());
  if (A.length < 2) return [];
  const lc = A[A.length - 1];
  const monic = A.map(c => c.div(lc));
  let c = uGcd(monic, uDeriv(monic));
  let w = uDiv(monic, c).q;
  const out = [];
  let i = 1;
  while (w.length > 1 || (w.length === 1 && w[0].cmp(Q1) !== 0)) {
    if (i > 40) break;
    const y = uGcd(w, c);
    const z = uDiv(w, y).q;
    if (z.length > 1) out.push({ f: z, i });
    w = y; c = uDiv(c, y).q; i++;
  }
  return out;
}

// 闭区间 [0,1] 上的非负判定：Bernstein 全非负，或「平方自由分解 + Sturm」完整判定
// （奇重根落在开区间内 ⇒ 变号；偶重根可以取零，但不满足严格正）。
function uniNonneg01(c, wantStrict, openLo = false, openHi = false) {
  const cc = trimU(c);
  const d = cc.length - 1;
  if (d < 0) return { ok: !wantStrict, strict: false };
  for (let D = d; D <= d + 24; D++) {
    const b = bernsteinCoeffs(cc, D);
    if (b.every(x => x.sign() >= 0)) {
      const anyPos = b.some(x => x.sign() > 0);
      const loOk = openLo || (b.length > 0 && b[0].sign() > 0);
      const hiOk = openHi || (b.length > 0 && b[b.length - 1].sign() > 0);
      const strict = anyPos && loOk && hiOk;
      if (!wantStrict || strict) return { ok: true, strict };
    }
  }
  try {
    const fac = yunFactors(cc);
    let oddRoot = false, anyRoot = false;
    for (const { f: ff0, i } of fac) {
      // 先剥掉端点 0/1 的根：端点取等不影响区间内非负性判定
      let ff = ff0;
      let guard = 0;
      while (ff.length > 1 && uEval(ff, Q0).isZero() && guard++ < 20) ff = uDiv(ff, [Q0, Q1]).q;
      while (ff.length > 1 && uEval(ff, Q1).isZero() && guard++ < 40) ff = uDiv(ff, [q('-1'), Q1]).q;
      if (ff.length < 2) continue;
      const seq = sturmSequence(ff);
      const cnt = seq.length ? sturmCount(seq, Q0, Q1) : 0;
      if (cnt > 0) { anyRoot = true; if (i % 2 === 1) oddRoot = true; }
    }
    if (oddRoot) return { ok: false, strict: false };
    const v0 = uEval(cc, Q0), v1 = uEval(cc, Q1), vh = uEval(cc, new Q(1n, 2n));
    if (v0.sign() < 0 || v1.sign() < 0 || vh.sign() < 0) return { ok: false, strict: false };
    const loPos = openLo || v0.sign() > 0;
    const hiPos = openHi || v1.sign() > 0;
    if (wantStrict) {
      if (anyRoot || !loPos || !hiPos || vh.sign() <= 0) return { ok: false, strict: false };
      return { ok: true, strict: true };
    }
    return { ok: true, strict: !anyRoot && loPos && hiPos && vh.sign() > 0 };
  } catch (e) { return { ok: false, strict: false }; }
}
function uniNonnegHalf(c, wantStrict, openLo = false) {
  return uniNonneg01(mobius(c), wantStrict, openLo, true);
}

// 张量 Bernstein 系数（精确）：盒 [lo_i, hi_i] 上先仿射归一化到 [0,1]^n
function tensorBernstein(P, n) {
  if (!P || !P.m.size) return { A: [Q0], ok: true };
  const d = new Array(n).fill(0);
  for (const k of P.m.keys()) {
    const e = k.split(',').map(Number);
    for (let i = 0; i < n; i++) if (e[i] > d[i]) d[i] = e[i];
  }
  const size = d.map(x => x + 1);
  const stride = new Array(n).fill(1);
  for (let i = n - 2; i >= 0; i--) stride[i] = stride[i + 1] * size[i + 1];
  const total = size.reduce((a, b) => a * b, 1);
  if (total > 4000) return null;
  const idx = (e) => { let r = 0; for (let i = 0; i < n; i++) r += e[i] * stride[i]; return r; };
  const A = new Array(total).fill(Q0);
  for (const [k, v] of P.m) { const e = k.split(',').map(Number); const j = idx(e); A[j] = A[j].add(v); }
  const C = (nn, kk) => { let r = 1n; for (let i = 0; i < kk; i++) r = (r * B(nn - i)) / B(i + 1); return r; };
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
        for (let j = 0; j <= k; j++) if (!a[j].isZero()) s = s.add(a[j].mul(new Q(C(k, j), C(dd, j))));
        b.push(s);
      }
      for (let k = 0; k <= dd; k++) A[base + k * st] = b[k];
      for (let t = others.length - 1; t >= 0; t--) { counters[t]++; if (counters[t] < size[others[t]]) break; counters[t] = 0; }
    }
  }
  return { A, d, size, stride, total };
}

// 单变量仿射界：c·x_i + c0 ≥ 0 → {lo} / {hi}
function affineBound(P, i, n) {
  if (!P || !P.m.size) return null;
  let cp = null, c0 = Q0;
  for (const [k, v] of P.m) {
    const e = k.split(',').map(Number);
    const deg = e.reduce((a, x) => a + x, 0);
    if (deg === 0) { c0 = c0.add(v); continue; }
    if (deg !== 1 || e[i] !== 1) return null;
    cp = cp ? cp.add(v) : v;
  }
  if (!cp || cp.isZero()) return null;
  const bnd = c0.neg().div(cp);
  return cp.sign() > 0 ? { lo: bnd, strict: false } : { hi: bnd, strict: false };
}
function boxBounds(vars, cons) {
  const n = vars.length;
  const lo = new Array(n).fill(null), hi = new Array(n).fill(null);
  for (const c of cons) {
    if (c.type !== 'ineq') continue;
    for (let i = 0; i < n; i++) {
      const b = affineBound(c.P, i, n);
      if (!b) continue;
      if (b.lo && (lo[i] == null || b.lo.cmp(lo[i]) > 0)) lo[i] = b.lo;
      if (b.hi && (hi[i] == null || b.hi.cmp(hi[i]) < 0)) hi[i] = b.hi;
    }
  }
  if (lo.some(x => x == null) || hi.some(x => x == null)) return null;
  for (let i = 0; i < n; i++) if (lo[i].cmp(hi[i]) >= 0) return null;
  return { lo, hi };
}

// 除式：由约束多项式构造（要求关于某一变量是「首一线性」）
function divisorInfo(E) {
  if (!E || !E.m.size) return null;
  for (let j = 0; j < E.n; j++) {
    let lead = null, ok = true;
    for (const [k, v] of E.m) {
      const e = k.split(',').map(Number);
      if (e[j] > 1) { ok = false; break; }
      if (e[j] === 1) {
        for (let i = 0; i < E.n; i++) if (i !== j && e[i] > 0) { ok = false; break; }
        if (!ok) break;
        lead = lead ? lead.add(v) : v;
      }
    }
    if (!ok || !lead || lead.isZero()) continue;
    return { varIdx: j, lead };
  }
  return null;
}
// P 能否被首一线性约束 E 整除（关于 varIdx 做长除法），返回商或 null
function divideByLinear(P, E, varIdx) {
  const n = P.n;
  const E0 = new Poly(n); // E 中 x_j 之外的常数部分
  let lead = null;
  for (const [k, v] of E.m) {
    const e = k.split(',').map(Number);
    if (e[varIdx] === 0) { E0.set(e, E0.get(e).add(v)); }
    else lead = lead ? lead.add(v) : v;
  }
  if (!lead) return null;
  // E = lead·x_j + E0 ⇒ x_j = -E0/lead
  let acc = new Poly(n);
  let rest = P.clone();
  let guard = 0;
  while (true) {
    if (guard++ > 200) return null;
    let maxDeg = -1;
    for (const k of rest.m.keys()) { const dd = Number(k.split(',')[varIdx]); if (dd > maxDeg) maxDeg = dd; }
    if (maxDeg <= 0) break;
    // 取 x_j^maxDeg 的系数（关于其余变量）
    const coef = new Poly(n);
    for (const [k, v] of rest.m) { const e = k.split(',').map(Number); if (e[varIdx] === maxDeg) { e[varIdx] = 0; coef.set(e, coef.get(e).add(v)); } }
    if (!coef.m.size) return null;
    const cScale = coef.scale(Q1.div(lead));
    // 减去 cScale·x_j^{maxDeg-1}·E
    const xj = Poly.var(n, varIdx);
    let term = cScale;
    for (let i = 0; i < maxDeg - 1; i++) term = term.mul(xj);
    const sub = term.mul(E);
    rest = rest.sub(sub);
    let qterm = term;
    acc = acc.add(qterm);
  }
  return rest.isZero() ? acc : null;
}

// ---------- 上下文 ----------
const consListOf = (vars, constraints) => {
  const out = [];
  for (const c of constraints || []) {
    if (!c || !c.expression || !c.expression.trim()) continue;
    let P, denP = null;
    try { P = toPoly(parse(c.expression, 'poly'), vars); } catch (e) { P = null; }
    if (!P || !P.m.size) {
      // 有理等式约束（如 1/a+1/b+1/c=1）：取通分分子作为多项式约束（分母须可定号）
      try {
        const ast = parse(c.expression, 'poly');
        const rt = ratOf(ast, vars);
        if (rt && rt.den && !rt.den.isZero()) {
          const ctx0 = { vars, domain: kernelDomain(vars, out), cons: out };
          if (denNonnegOnDomain(rt.den, ctx0)) { P = rt.num; denP = rt.den; }
        }
      } catch (e) { /* 保持无法解析 */ }
    }
    if (!P || !P.m.size) continue;
    out.push({ type: c.type === 'eq' ? 'eq' : 'ineq', P, strict: !!c.strict, den: denP });
  }
  return out;
};
const kernelDomain = (vars, cons) => {
  const bare = new Set();
  for (const c of cons) {
    if (c.type !== 'ineq') continue;
    if (c.P.m.size !== 1) continue;
    const [k, v] = [...c.P.m][0];
    const e = k.split(',').map(Number);
    if (v.sign() <= 0) continue;
    const idx = e.findIndex(x => x > 0);
    if (idx < 0 || e.reduce((a, x) => a + x, 0) !== 1) continue;
    bare.add(vars[idx]);
  }
  return vars.length > 0 && vars.every(v => bare.has(v)) ? 'R_+' : 'R';
};
const strictVarSet = (vars, cons) => {
  const s = new Set();
  for (const c of cons) {
    if (c.type !== 'ineq' || !c.strict) continue;
    if (c.P.m.size !== 1) continue;
    const [k, v] = [...c.P.m][0];
    const e = k.split(',').map(Number);
    if (v.sign() <= 0) continue;
    const idx = e.findIndex(x => x > 0);
    if (idx < 0 || e.reduce((a, x) => a + x, 0) !== 1) continue;
    s.add(idx);
  }
  return s;
};

// Ravi 代换识别：约束中同时含 a+b−c、b+c−a、c+a−b ≥ 0（三角形三边）时，
// 返回按 ctx.vars 排列的映射 a↦y+z, b↦z+x, c↦x+y（新变量 x,y,z ≥ 0）。
function raviSubsFor(ctx) {
  const vars = ctx.vars || [];
  if (vars.length !== 3) return null;
  const pos = ['a', 'b', 'c'].map(v => vars.indexOf(v));
  if (pos.some(i => i < 0)) return null;
  const V = (i) => Poly.var(3, i);
  const needs = [
    V(pos[0]).add(V(pos[1])).sub(V(pos[2])),
    V(pos[1]).add(V(pos[2])).sub(V(pos[0])),
    V(pos[2]).add(V(pos[0])).sub(V(pos[1]))
  ];
  for (const N of needs) {
    const ok = (ctx.cons || []).some(c => c.type === 'ineq' && (positiveMultiple(c.P, N) || positiveMultiple(N, c.P)));
    if (!ok) return null;
  }
  const byName = {
    a: V(1).add(V(2)),
    b: V(2).add(V(0)),
    c: V(0).add(V(1))
  };
  return vars.map(v => byName[v]);
}

// 分母在可行域上非负：先直接符号认证；三角形域上先做 Ravi 代换到 (x,y,z) ≥ 0 再定号，
// 绝不在代换前对 b+c−a 之类的因子在 R_+ 上强行定号。
function denNonnegOnDomain(D, ctx) {
  if (!D || D.isZero()) return false;
  if (coeffNonneg(D)) return true;
  try { if (symbolicallyNonneg(D, ctx, false)) return true; } catch (e) { /* 继续尝试 Ravi */ }
  const subs = raviSubsFor(ctx);
  if (!subs) return false;
  let D2 = null;
  try { D2 = D.substitute(subs, 3); } catch (e) { D2 = null; }
  return !!D2 && !D2.isZero() && coeffNonneg(D2);
}

// 有理目标的分母符号（AST 口径）：逐个除法分母独立定号。
// 规则均为精确判定：偶次幂/显然非负；系数非负；SOS；或在某条等式约束流形上与系数非负多项式恒等。
function denAstNonneg(ast, ctx) {
  let ok = true;
  const walk = (n) => {
    n = stripNode(n);
    if (!n || !ok) return;
    if (n.type === 'neg') return walk(n.a);
    if (n.type === 'bin') {
      if (n.op === '/') {
        const d = stripNode(n.r);
        if (d && d.type === 'num' && parseFloat(d.v) === 0) { ok = false; return; }
        let good = false;
        try {
          if (astNonneg(d, ctx, false)) good = true;
          else {
            const D = astPoly(d, ctx.vars);
            if (D && !D.isZero()) {
              if (coeffNonneg(D) || symbolicallyNonneg(D, ctx, false)) good = true;
              else {
                for (const c of ctx.cons) {
                  if (c.type !== 'eq') continue;
                  const q1 = D.sub(c.P), q2 = D.add(c.P);
                  if (coeffNonneg(q1) && !q1.isZero()) { good = true; break; }
                  if (coeffNonneg(q2) && !q2.isZero()) { good = true; break; }
                }
              }
            }
          }
        } catch (e) { good = false; }
        if (!good) { ok = false; return; }
      }
      walk(n.l); walk(n.r); return;
    }
    if (n.type === 'call') n.args.forEach(walk);
  };
  walk(ast);
  return ok;
}

// ---------- 防线 A：独立重解析 + 目标/方向/定义域绑定 ----------
export function bindTarget(rawInput, constraints, opts = {}) {
  let raw = normalizeInput(rawInput);
  const sm = String(raw).match(/\s*search=(\d+)\s*$/);
  if (sm) raw = raw.replace(/\s*search=\d+\s*$/, '');
  let cons = canonicalizeConstraints(constraints).map(c => ({ ...c, expression: normalizeInput(c.expression || '') }));
  if (/[\u4e00-\u9fa5]|证明|求证|prove|show\s+that|such\s+that/i.test(String(rawInput))) {
    const ex = extractNaturalLanguage(String(rawInput));
    if (ex.hadPrefix) {
      raw = ex.expr;
      for (const v of ex.nonneg) if (!cons.some(c => c.type === 'ineq' && c.expression.replace(/\s+/g, '') === v)) cons.push({ type: 'ineq', expression: v, alias: v });
      for (const e of ex.eqs) if (!cons.some(c => c.type === 'eq' && c.expression.replace(/\s+/g, '') === e.expression.replace(/\s+/g, ''))) cons.push({ type: 'eq', expression: e.expression, alias: e.alias });
    }
  }
  const ir = parseIR(raw, cons, opts);
  if (!ir || ir.task_class !== 'A') return { taskClass: 'B', ir };
  const vars = ir.vars || [];
  const cl = consListOf(vars, cons);
  // 自然语言抽取出来的非负/等式约束同样纳入（与管线口径一致）
  const clExtra = [];
  const safePoly = (s) => {
    try {
      let a = parse(s, 'poly');
      try { a = expandAggregates(a, vars); } catch (e2) { /* 保持原 AST */ }
      const P = toPoly(a, vars);
      return P && P.m.size ? P : null;
    } catch (e) { return null; }
  };
  for (const v of (ir.constraints.ineq_constraints || [])) {
    const P = safePoly(typeof v === 'string' ? v : v.expr);
    if (P && !cl.some(c => c.type === 'ineq' && samePoly(c.P, P))) clExtra.push({ type: 'ineq', P, strict: !!(v && v.strict) });
  }
  for (const e of Object.keys(ir.constraints.eq_constraints || {})) {
    const P = safePoly(e);
    if (P && !cl.some(c => c.type === 'eq' && samePoly(c.P, P))) clExtra.push({ type: 'eq', P, strict: false });
  }
  const allCons = [...cl, ...clExtra];
  let G = null, rat = null;
  const ast = (() => {
    try {
      let a = parse(ir.goal, 'poly');
      // 与管线口径一致：先把 cyc/sym 等聚合记号展开，否则微核会把 cyc(...) 当成未知函数
      try { a = expandAggregates(a, ir.vars); } catch (e2) { /* 保持原 AST */ }
      return a;
    } catch (e) { return null; }
  })();
  if (ast) {
    try { G = toPoly(ast, ir.vars); } catch (e) { G = null; }
    if (!G) {
      // 有理目标：取通分后的分子作为微核目标式（分母须符号可认证为正；
      // 三角形域上先 Ravi 代换到 (x,y,z) ≥ 0 再对分母定号）
      const rt = ratOf(ast, ir.vars);
      if (rt && !rt.den.isZero()) {
        const ctx0 = { vars: ir.vars, domain: kernelDomain(ir.vars, allCons), cons: allCons };
        if (denNonnegOnDomain(rt.den, ctx0) || denAstNonneg(ast, ctx0)) { rat = rt; G = rt.num; }
      }
    }
  }
  return {
    taskClass: 'A', ir, goal: ir.goal, relation: ir.relation, vars, domain: kernelDomain(vars, allCons),
    cons: allCons, G, rat, ast
  };
}

// ---------- 防线 C：符号前提认证（绝不采样） ----------
// 目标：P ≥ 0（strict 时 P > 0）于当前定义域。只用精确判定，失败即返回 false。
export function symbolicallyNonneg(P, ctx, wantStrict) {
  if (!P || P.isZero()) return !wantStrict;
  // 若存在完整三角形约束 a+b-c, b+c-a, c+a-b >= 0，则 2a = (a+b-c)+(c+a-b) >= 0，故所有变量非负
  const triNonneg = P.n === 3 && [0, 1, 2].every(i => {
    const j = (i + 1) % 3, k = (i + 2) % 3;
    const tri = Poly.var(3, j).add(Poly.var(3, k)).sub(Poly.var(3, i));
    return (ctx.cons || []).some(c => c.type === 'ineq' && c.P && positiveMultiple(c.P, tri));
  });
  if (coeffNonneg(P) && (!wantStrict || coeffPosWitness(P, strictVarSet(ctx.vars, ctx.cons)))) {
    // 系数非负 ⇒ 非负；严格性需正单项式见证
    if (ctx.domain === 'R_+' || triNonneg) return true;
  }
  // 显式不等式约束直接见证（正有理倍式）
  for (const c of (ctx.cons || [])) {
    if (c.type !== 'ineq' || !c.P) continue;
    if (wantStrict && !c.strict) continue;
    if (positiveMultiple(P, c.P)) return true;
  }
  // 三角形中线平方 2b²+2c²-a² = (b+c-a)(b+c+a) + (b-c)² 在三角形约束下恒正
  if (P.n === 3 && P.deg() === 2 && ctx.domain === 'R_+') {
    for (let i = 0; i < 3; i++) {
      const j = (i + 1) % 3, k = (i + 2) % 3;
      const xi = Poly.var(3, i), xj = Poly.var(3, j), xk = Poly.var(3, k);
      const tri = xj.add(xk).sub(xi);
      const hasTri = (ctx.cons || []).some(c => c.type === 'ineq' && c.P && (!wantStrict || c.strict) && positiveMultiple(c.P, tri));
      if (!hasTri) continue;
      const med = xj.mul(xj).scale(new Q(2n)).add(xk.mul(xk).scale(new Q(2n))).sub(xi.mul(xi));
      if (positiveMultiple(P, med)) return true;
    }
    // 三角形恒正二次型 2(ab+bc+ca)-(a²+b²+c²) = a(b+c-a)+b(c+a-b)+c(a+b-c)
    if (triNonneg) {
      const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
      const hf = a.mul(b).add(b.mul(c)).add(c.mul(a)).scale(new Q(2n)).sub(a.mul(a).add(b.mul(b)).add(c.mul(c)));
      if (positiveMultiple(P, hf)) return true;
    }
  }
  // SOS：把 P 展开为 q^T A q（次数偶）并做精确半正定判定
  const D = P.deg();
  if (D > 0 && D % 2 === 0) {
    const half = D / 2;
    const vs = monomialsUpTo(P.n, half).map(e => monoPoly(P.n, e));
    const t = vs.length;
    if (t <= 40) {
      const keys = new Set();
      for (let i = 0; i < t; i++) for (let j = i; j < t; j++) {
        const e = vs[i].mul(vs[j]);
        for (const k of e.m.keys()) keys.add(k);
      }
      let covered = true;
      for (const k of P.m.keys()) if (!keys.has(k)) { covered = false; break; }
      const keyList = covered ? [...keys] : [];
      const rows = [], rhs = keyList.map(k => P.m.get(k) || Q0);
      const cols = (t * (t + 1)) / 2;
      if (covered && cols <= 200 && keyList.length <= 200) {
        for (const k of keyList) {
          const row = new Array(cols).fill(Q0);
          let c = 0;
          for (let i = 0; i < t; i++) for (let j = i; j < t; j++) {
            const e = vs[i].mul(vs[j]);
            const v = e.m.get(k);
            if (v) row[c] = v.mul(i === j ? Q1 : new Q(B(2)));
            c++;
          }
          rows.push(row);
        }
        const sol = solveLin(rows, rhs);
        if (sol) {
          const A = [];
          let c = 0;
          for (let i = 0; i < t; i++) { A.push(new Array(t).fill(Q0)); }
          for (let i = 0; i < t; i++) for (let j = i; j < t; j++) { A[i][j] = sol[c]; A[j][i] = sol[c]; c++; }
          if (isPSD(A.map(r => r.map(x => x.toString())))) {
            if (!wantStrict) return true;
          }
        }
      }
    }
  }
  // 一元：Möbius 归约到 [0,1]
  const uc = uniCoeffsOf(P);
  if (uc) {
    let ok = false;
    if (ctx.domain === 'R_+') ok = uniNonnegHalf(uc, wantStrict).ok;
    else {
      ok = uniNonnegHalf(uc, false).ok;
      const even = uc.map((c2, i) => (i % 2 ? c2.neg() : c2));
      ok = ok && uniNonnegHalf(even, false).ok;
    }
    if (ok && !wantStrict) return true;
  }
  return false;
}
const monomialsUpTo = (n, d) => {
  const out = [];
  const rec = (i, left, cur) => {
    if (i === n - 1) { out.push([...cur, left]); return; }
    for (let k = 0; k <= left; k++) { cur.push(k); rec(i + 1, left - k, cur); cur.pop(); }
  };
  for (let k = 0; k <= d; k++) {
    if (n === 1) { out.push([k]); continue; }
    rec(0, k, []);
  }
  return out;
};
function solveLin(A, b) {
  const m = A.length, n = A[0].length;
  const M = A.map((row, i) => [...row, b[i]]);
  const piv = []; let row = 0;
  for (let col = 0; col < n && row < m; col++) {
    let p = -1; for (let r = row; r < m; r++) if (!M[r][col].isZero()) { p = r; break; }
    if (p < 0) continue;
    [M[row], M[p]] = [M[p], M[row]];
    const pv = M[row][col]; for (let c = col; c <= n; c++) M[row][c] = M[row][c].div(pv);
    for (let r = 0; r < m; r++) if (r !== row && !M[r][col].isZero()) { const f = M[r][col]; for (let c = col; c <= n; c++) M[r][c] = M[r][c].sub(f.mul(M[row][c])); }
    piv.push(col); row++;
  }
  for (let r = row; r < m; r++) if (!M[r][n].isZero()) return null;
  const x = new Array(n).fill(Q0); for (let i = 0; i < piv.length; i++) x[piv[i]] = M[i][n];
  return x;
}

// ---------- 有理式 → num/den（精确，只含 + − × ÷ 与整数幂） ----------
const stripNode = (n) => { while (n && n.type === 'paren') n = n.a; return n; };
function ratOf(node, vars) {
  const nv = vars.length;
  const one = () => Poly.constant(nv, 1);
  const rec = (nd) => {
    const n = stripNode(nd);
    if (!n) return null;
    if (n.type === 'num') return { num: Poly.constant(nv, q(n.v)), den: one() };
    if (n.type === 'name') { const i = vars.indexOf(n.name); return i < 0 ? null : { num: Poly.var(nv, i), den: one() }; }
    if (n.type === 'neg') { const a = rec(n.a); return a && { num: a.num.neg(), den: a.den }; }
    if (n.type !== 'bin') return null;
    const A = rec(n.l), Br = rec(n.r);
    if (!A || !Br) return null;
    switch (n.op) {
      case '+': return samePoly(A.den, Br.den) ? { num: A.num.add(Br.num), den: A.den } : { num: A.num.mul(Br.den).add(Br.num.mul(A.den)), den: A.den.mul(Br.den) };
      case '-': return samePoly(A.den, Br.den) ? { num: A.num.sub(Br.num), den: A.den } : { num: A.num.mul(Br.den).sub(Br.num.mul(A.den)), den: A.den.mul(Br.den) };
      case '*': return { num: A.num.mul(Br.num), den: A.den.mul(Br.den) };
      case '/': return { num: A.num.mul(Br.den), den: A.den.mul(Br.num) };
      case '^': {
        const e = stripNode(n.r);
        if (!e || e.type !== 'num' || !/^-?\d+$/.test(e.v)) return null;
        const k = parseInt(e.v, 10);
        return k >= 0 ? { num: A.num.pow(k), den: A.den.pow(k) } : { num: A.den.pow(-k), den: A.num.pow(-k) };
      }
      default: return null;
    }
  };
  try {
    const r = rec(node);
    if (!r || !r.num || !r.den || r.num.isZero() || r.den.isZero()) return r;
    const minE = new Array(nv).fill(Infinity);
    for (const k of r.num.m.keys()) {
      const e = k.split(',').map(Number);
      for (let i = 0; i < nv; i++) if (e[i] < minE[i]) minE[i] = e[i];
    }
    for (const k of r.den.m.keys()) {
      const e = k.split(',').map(Number);
      for (let i = 0; i < nv; i++) if (e[i] < minE[i]) minE[i] = e[i];
    }
    if (!minE.some(v => Number.isFinite(v) && v > 0)) return r;
    const shift = (P) => {
      const out = new Poly(nv);
      for (const [k, v] of P.m) {
        const e = k.split(',').map(Number);
        for (let i = 0; i < nv; i++) e[i] -= minE[i];
        out.m.set(e.join(','), v);
      }
      return out;
    };
    return { num: shift(r.num), den: shift(r.den) };
  } catch (e) { return null; }
}
const denPositive = (D) => !!D && !D.isZero() && coeffNonneg(D);

// 求 claim 与目标式的正比例因子 κ（claim = κ·G），失败返回 null
function positiveMultiple(claim, G) {
  if (G.isZero()) return claim.isZero() ? Q1 : null;
  if (!claim || claim.m.size !== G.m.size) return null;
  let kappa = null;
  for (const [key, v] of G.m) {
    const c = claim.m.get(key);
    if (!c || c.isZero()) return null;
    if (!kappa) kappa = c.div(v);
    else if (c.cmp(v.mul(kappa)) !== 0) return null;
  }
  if (!kappa || kappa.sign() <= 0) return null;
  for (const key of claim.m.keys()) if (!G.m.has(key)) return null;
  return kappa;
}

// ---------- 目标式常量：精确证书优先，60 位定点只兜底非零符号 ----------
function constSign(ir) {
  let terms = null;
  try { terms = toTerms(parse(ir.goal, 'const')); } catch (e) { terms = null; }
  // 精确证书：A + P·π + Σ n·arctan(r) 在 Q(√2,√3) + Q(i) 上闭合（判等/定号都不用浮点裕度）
  try {
    const ex = terms ? exactConstEval(terms) : null;
    if (ex && ex.ok && ex.zero) return { sign: 0, decisive: true, exact: true, cert: ex.cert };
    if (ex && ex.ok && ex.sign === 1) return { sign: 1, decisive: true, exact: true, cert: ex.cert };
    if (ex && ex.ok && ex.sign === -1) return { sign: -1, decisive: true, exact: true, cert: ex.cert };
  } catch (e) { /* 回退到定点 */ }
  try {
    if (!terms) return { sign: null, decisive: false };
    const f = valueOfTermsF(terms);
    if (f.sign() === 0) return { sign: 0, decisive: true };
    const v = Math.abs(f.toNumber());
    // F 为 60 位定点：|差值| > 1e-40 视为区间可分辨，符号可信；否则不签发（绝不把噪声当 0）
    if (!isFinite(v) || v < 1e-40) return { sign: null, decisive: false };
    return { sign: f.sign(), decisive: true };
  } catch (e) { return { sign: null, decisive: false }; }
}

// atan 证书独立重放：把候选声明的数据与「从原始输入重新解析并精确计算」的结果逐项比对。
// 任何字段不一致都视为篡改/失配（fail-closed），不做容差近似。
function compareAtanCert(cand, ref) {
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  if (ref.k !== 'atan') return '候选声明为 atan 证书，但重解析未得到 atan 结构（含非有理 arctan 系数或超范围原子）';
  const ca = cand.atans || [], ra = ref.atans || [];
  if (ca.length !== ra.length) return `arctan 项数不一致：候选 ${ca.length} vs 重算 ${ra.length}`;
  for (let i = 0; i < ra.length; i++) {
    if (String(ca[i].n) !== String(ra[i].n) || Q.parse(String(ca[i].r)).cmp(Q.parse(String(ra[i].r))) !== 0)
      return `第 ${i + 1} 个 arctan 项不一致：候选 ${ca[i].n}·atan(${ca[i].r}) vs 重算 ${ra[i].n}·atan(${ra[i].r})`;
  }
  if (String(cand.pi) !== String(ref.pi)) return `π 系数不一致：候选 ${cand.pi} vs 重算 ${ref.pi}`;
  if (!same(cand.W, ref.W)) return `高斯乘积不一致：候选 ${JSON.stringify(cand.W)} vs 重算 ${JSON.stringify(ref.W)}`;
  if (!cand.dir || !same(cand.dir.cross, ref.dir.cross) || !same(cand.dir.dot, ref.dir.dot))
    return '方向比对数据（cross / dot）与重算不一致';
  if (!cand.fold || String(cand.fold.t) !== String(ref.fold.t) || String(cand.fold.k) !== String(ref.fold.k))
    return `折叠终态不一致：候选 ${cand.fold && cand.fold.t}/${cand.fold && cand.fold.k} vs 重算 ${ref.fold.t}/${ref.fold.k}`;
  return null;
}

// ---------- 一元 / 盒 / 乘积 通道 ----------
const sumPolyN = (n) => { const s = new Poly(n); for (let i = 0; i < n; i++) { const e = new Array(n).fill(0); e[i] = 1; s.m.set(e.join(','), Q1); } return s; };
const pairSumN = (n) => { const s = new Poly(n); for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) { const e = new Array(n).fill(0); e[i] = 1; e[j] = 1; s.m.set(e.join(','), Q1); } return s; };
const prodN = (n) => { let r = Poly.constant(n, 1); for (let i = 0; i < n; i++) r = r.mul(Poly.var(n, i)); return r; };
const permuteP = (P, perm) => P.substitute(perm.map(i => Poly.var(P.n, i)), P.n);

// [0,1] 上一元多项式的 Bernstein 非负（含严格见证）
function bernUni(coeffs, wantStrict, openLo = false, openHi = false) {
  return uniNonneg01(coeffs, wantStrict, openLo, openHi);
}
// 半轴 x ≥ 0
function halfUni(coeffs, wantStrict, openLo = false) {
  return uniNonnegHalf(coeffs, wantStrict, openLo);
}

// ---------- 系数表工具（uvw / pqr 锥） ----------
const FmapOf = (rows) => { const m = new Map(); for (const r of rows || []) { const key = Number(r[0]) + ',' + Number(r[1]); m.set(key, (m.get(key) || Q0).add(q(r[2]))); } return m; };
const coeffQ = (F, C) => { const out = []; for (const [k, c] of F) { const [bb, cc] = k.split(',').map(Number); if (cc !== C) continue; while (out.length <= bb) out.push(Q0); out[bb] = out[bb].add(c); } while (out.length && out[out.length - 1].isZero()) out.pop(); return out; };
const scaleTo01 = (c, L) => c.map((x, i) => x.mul(L.pow(i)));
const rDegOf = (F) => { let d = 0; for (const k of F.keys()) d = Math.max(d, Number(k.split(',')[1])); return d; };
const qDegOf = (F) => { let d = 0; for (const k of F.keys()) d = Math.max(d, Number(k.split(',')[0])); return d; };

// 一般多元除法（单一生成元 + 字典序）：返回 true 表示 P 被 E 整除
function dividesBy(P, E) {
  if (!E || E.isZero()) return false;
  const leadMon = (Q) => {
    let best = null;
    for (const k of Q.m.keys()) {
      const e = k.split(',').map(Number);
      if (!best) { best = { e, k }; continue; }
      for (let i = 0; i < e.length; i++) { if (e[i] !== best.e[i]) { if (e[i] > best.e[i]) best = { e, k }; break; } }
    }
    return best;
  };
  const lmE = leadMon(E);
  if (!lmE) return false;
  const lcE = E.m.get(lmE.k);
  let rest = P.clone();
  let guard = 0;
  while (rest.m.size) {
    if (guard++ > 4000) return false;
    const lm = leadMon(rest);
    // 判断 lm 能否被 lmE 整除
    let ok = true;
    for (let i = 0; i < lm.e.length; i++) if (lm.e[i] < lmE.e[i]) { ok = false; break; }
    if (!ok) return false;
    const kk = rest.m.get(lm.k).div(lcE);
    const e = lm.e.map((x, i) => x - lmE.e[i]);
    const term = Poly.mono(P.n, e, kk);
    rest = rest.sub(term.mul(E));
  }
  return true;
}
const FAIL = (code, reason) => ({ ok: false, code, reason });
const OK = (note) => ({ ok: true, note: note || '' });

// 结构遍历：统计根式个数 / 收集加法项
const countRoots = (n) => {
  if (!n || typeof n !== 'object') return 0;
  if (n.type === 'call' && (n.fn === 'sqrt' || n.fn === 'cbrt')) return 1 + n.args.reduce((s, a) => s + countRoots(a), 0);
  if (n.type === 'paren' || n.type === 'neg') return countRoots(n.a);
  if (n.type === 'bin') return countRoots(n.l) + countRoots(n.r);
  if (n.type === 'call') return n.args.reduce((s, a) => s + countRoots(a), 0);
  return 0;
};
function flatTerms(n, sign, out) {
  const node = stripNode(n);
  if (!node) return out;
  if (node.type === 'neg') return flatTerms(node.a, -sign, out);
  if (node.type === 'bin' && node.op === '+') { flatTerms(node.l, sign, out); flatTerms(node.r, sign, out); return out; }
  if (node.type === 'bin' && node.op === '-') { flatTerms(node.l, sign, out); flatTerms(node.r, -sign, out); return out; }
  if (node.type === 'bin' && node.op === '/') {
    const den = stripNode(node.r);
    const num = stripNode(node.l);
    if (den && den.type === 'num' && parseFloat(den.v) > 0 && num && num.type === 'bin' && (num.op === '+' || num.op === '-')) {
      flatTerms({ type: 'bin', op: '/', l: num.l, r: den }, sign, out);
      flatTerms({ type: 'bin', op: '/', l: num.r, r: den }, num.op === '+' ? sign : -sign, out);
      return out;
    }
  }
  out.push({ node, sign });
  return out;
}
const polyOfTerms = (terms, vars) => {
  let acc = new Poly(vars.length);
  for (const t of terms) {
    let P;
    try { P = toPoly(t.node, vars); } catch (e) { return null; }
    acc = acc.add(t.sign < 0 ? P.neg() : P);
  }
  return acc;
};

// ---------- 叶子证书核验 ----------
function checkLeaf(node, claim, ctx, strict) {
  const sv = strictVarSet(ctx.vars, ctx.cons);
  switch (node.k) {
    case 'identity': {
      if (!claim.isZero()) return FAIL('B-identity', '差式并非恒等于 0');
      return strict ? FAIL('B-strict', '差式恒为 0，无法排除取等') : OK();
    }
    case 'coeff': {
      if (ctx.domain !== 'R_+') {
        // 全偶次幂多项式（P = Q(x²)）在 R 上也只取非负值；零多项式恒等亦直接成立
        const allEven = claim.terms().every(t => t.e.every(x => x % 2 === 0));
        if (!claim.isZero() && !allEven) return FAIL('B-domain', '系数非负证书只在逐变量非负域（R_+）成立，定义域为 R');
        if (strict) return FAIL('B-strict', 'R 域上的偶次系数证书无法排除取等');
      }
      if (!coeffNonneg(claim)) return FAIL('B-coeff', '存在负系数，系数非负证书不成立');
      if (strict && !coeffPosWitness(claim, sv) && !strictZeroSetExcluded(claim, ctx)) {
        return FAIL('B-strict', '系数非负但找不到严格正单项式见证（无法排除取等）');
      }
      return OK();
    }
    case 'sos': {
      const vs = (node.vs || []).map(e => monoPoly(claim.n, e));
      if (!vs.length) return FAIL('B-sos', '平方基为空');
      const A = node.A || [];
      if (A.length !== vs.length || A.some(r => r.length !== vs.length)) return FAIL('B-sos', 'Gram 矩阵维度与平方基不一致');
      const G2 = gramPolys(vs, A);
      // 允许正有理比例：Gram 展开 = c · G（c > 0）。先在 Q 上统一通分，再核验正比例常数。
      let kappa = samePoly(G2, claim) ? Q1 : positiveMultiple(G2, claim);
      if (!kappa) return FAIL('B-sos', 'Σ A_ij v_i v_j 与原式不成正比例（含负系数或项集不一致）');
      let L = B(1);
      const den = (x) => x.d;
      for (const row of A) for (const x of row) { const d = den(q(x)); L = (L / gcdBig(L, d)) * d; }
      const M = kappa.mul(new Q(L));
      if (M.sign() <= 0) return FAIL('B-sos', '正比例常数 c 必须严格为正');
      // 统一通分后的整数矩阵 A' = L·A 满足 Σ A'_ij v_i v_j = (L·c)·G
      const Aint = A.map(r => r.map(x => q(x).mul(new Q(L))));
      if (Aint.some(r => r.some(x => !x.isInt()))) return FAIL('B-sos', '通分后 Gram 矩阵仍含分母');
      if (!isPSD(Aint.map(r => r.map(x => x.toString())))) return FAIL('B-sos', 'Gram 矩阵不是半正定（存在负主元）');
      if (strict) {
        // 严格性：平方和为零的公共零点集必须被排除
        if (ctx.domain === 'R_+' && coeffNonneg(claim) && (coeffPosWitness(claim, sv) || strictZeroSetExcluded(claim, ctx))) return OK();
        return FAIL('B-strict', 'SOS 证书未给出取等点排除见证');
      }
      return OK();
    }
    case 'amgm': {
      const pos = claim.terms().filter(t => t.c.sign() > 0);
      const neg = claim.terms().filter(t => t.c.sign() < 0).map(t => ({ e: t.e, d: t.c.neg() }));
      // 实数域上，若所有正项的指数均为全偶次，则 x^{e_i}=|x|^{e_i}≥0，由加权 AM-GM 有 Σw_ij|x|^{e_i}≥d_j|x|^{g_j}≥d_j x^{g_j}
      const posAllEven = pos.length > 0 && pos.every(t => t.e.every(x => x % 2 === 0));
      if (ctx.domain !== 'R_+' && !posAllEven) return FAIL('B-domain', 'AM-GM 单项式覆盖只在非负变量域或全偶正项下成立');
      if (node.prodOne) {
        if (ctx.domain !== 'R_+' && !posAllEven) return FAIL('B-domain', '乘积为 1 的 AM-GM 平移仅在非负变量域或全偶正项下成立');
        const ones = new Array(claim.n).fill(1);
        const prodP = monoPoly(claim.n, ones).sub(Poly.constant(claim.n, Q1));
        const hasProdEq = ctx.cons.some(c => c.type === 'eq' && c.P && (samePoly(c.P, prodP) || samePoly(c.P, prodP.neg())));
        if (!hasProdEq) return FAIL('B-amgm', '乘积约束 AM-GM 缺少精确等式约束 ∏x_i = 1');
      }
      if (node.prodK) {
        const kv = q(String(node.prodK));
        if (kv.sign() <= 0) return FAIL('B-amgm', '乘积约束常数 k 必须严格为正');
        if (ctx.domain !== 'R_+' && !posAllEven) return FAIL('B-domain', '乘积约束 ∏x_i = k 的 AM-GM 仅在非负变量域或全偶正项下成立');
        const ones = new Array(claim.n).fill(1);
        const prodP = monoPoly(claim.n, ones).sub(Poly.constant(claim.n, kv));
        const hasProdEq = ctx.cons.some(c => c.type === 'eq' && c.P && (samePoly(c.P, prodP) || samePoly(c.P, prodP.neg()) || positiveMultiple(c.P, prodP) || positiveMultiple(c.P, prodP.neg())));
        if (!hasProdEq) return FAIL('B-amgm', '乘积约束 AM-GM 缺少精确等式约束 ∏x_i = k');
        if (!neg.length) return FAIL('B-amgm', '无负项，应改用系数非负证书');
        const w = node.w || [];
        if (w.length !== pos.length) return FAIL('B-amgm', '权重矩阵行数与正项数不一致');
        for (let i = 0; i < pos.length; i++) {
          const row = w[i];
          if (!row || row.length !== neg.length) return FAIL('B-amgm', '权重矩阵列数与负项数不一致');
          let rsum = Q0;
          for (let j = 0; j < neg.length; j++) {
            const wij = q(row[j]);
            if (wij.sign() < 0) return FAIL('B-amgm', '出现负权重');
            rsum = rsum.add(wij);
          }
          if (pos[i].c.sub(rsum).sign() < 0) return FAIL('B-amgm', '正项系数不足以覆盖分配权重');
        }
        for (let j = 0; j < neg.length; j++) {
          let wsum = Q0;
          for (let i = 0; i < pos.length; i++) wsum = wsum.add(q(w[i][j]));
          if (wsum.sign() <= 0) return FAIL('B-amgm', '负项权重和必须为正');
          let delta0 = null;
          for (let t = 0; t < claim.n; t++) {
            let lhs = Q0;
            for (let i = 0; i < pos.length; i++) lhs = lhs.add(q(w[i][j]).mul(B(pos[i].e[t])));
            const diff = lhs.sub(wsum.mul(B(neg[j].e[t])));
            if (delta0 === null) delta0 = diff;
            else if (delta0.cmp(diff) !== 0) return FAIL('B-amgm', '乘积约束 AM-GM 指数平移不相等');
          }
          const lam = delta0.div(wsum);
          const p = Number(lam.n), qden = Number(lam.d);
          if (!Number.isInteger(p) || !Number.isInteger(qden) || qden <= 0 || qden > 16 || Math.abs(p) > 24) {
            return FAIL('B-amgm', '乘积约束 AM-GM 指数平移超出精确幂检验范围');
          }
          const lhsPow = p >= 0 ? wsum.pow(qden).mul(kv.pow(p)) : wsum.pow(qden);
          const rhsPow = p >= 0 ? neg[j].d.pow(qden) : neg[j].d.pow(qden).mul(kv.pow(-p));
          const cmp = lhsPow.cmp(rhsPow);
          if (cmp < 0 || (strict && cmp === 0)) return FAIL('B-amgm', '乘积约束 AM-GM 几何平均系数不足以覆盖负项');
        }
        return OK();
      }
      if (!neg.length) return FAIL('B-amgm', '无负项，应改用系数非负证书');
      const w = node.w || [];
      if (w.length !== pos.length) return FAIL('B-amgm', '权重矩阵行数与正项数不一致');
      // 引擎权重可能对应「原式的正有理倍数」：由负项权重和反解正比例常数 κ>0，
      // 再要求每个正项系数 ≥ κ·(该行权重和)。全部为精确 Q 运算。
      let kappa = null;
      for (let j = 0; j < neg.length; j++) {
        let wsum = Q0;
        for (let i = 0; i < pos.length; i++) {
          const row = w[i];
          if (!row || row.length !== neg.length) return FAIL('B-amgm', '权重矩阵列数与负项数不一致');
          const wij = q(row[j]);
          if (wij.sign() < 0) return FAIL('B-amgm', '出现负权重（AM-GM 前提不成立）');
          wsum = wsum.add(wij);
        }
        if (wsum.sign() <= 0) return FAIL('B-amgm', '负项的权重和必须严格为正');
        const kj = neg[j].d.div(wsum);
        if (kappa && kappa.cmp(kj) !== 0) return FAIL('B-amgm', '各负项给出的正比例常数不一致');
        kappa = kj;
      }
      if (!kappa || kappa.sign() <= 0) return FAIL('B-amgm', '正比例常数必须严格为正');
      const s = [];
      for (let i = 0; i < pos.length; i++) {
        let sum = Q0;
        for (let j = 0; j < neg.length; j++) sum = sum.add(q(w[i][j]));
        const slack = pos[i].c.sub(kappa.mul(sum));
        if (slack.sign() < 0) return FAIL('B-amgm', '正项系数不足以覆盖分配给它的权重');
        s.push(slack);
      }
      for (let j = 0; j < neg.length; j++) {
        let wsum = Q0;
        for (let i = 0; i < pos.length; i++) wsum = wsum.add(q(w[i][j]));
        // 权重归一化后：Σ_i w_ij·e_i = (Σ_i w_ij)·e_j（若 prodOne 且 ∏x_i=1，允许各分量等量有理平移 Δ_0）
        let delta0 = null;
        for (let t = 0; t < claim.n; t++) {
          let lhs = Q0;
          for (let i = 0; i < pos.length; i++) lhs = lhs.add(q(w[i][j]).mul(B(pos[i].e[t])));
          const diff = lhs.sub(wsum.mul(B(neg[j].e[t])));
          if (node.prodOne) {
            if (delta0 === null) delta0 = diff;
            else if (diff.cmp(delta0) !== 0) return FAIL('B-amgm', '乘积约束 AM-GM 各变量指数平移不一致');
          } else {
            if (!diff.isZero()) return FAIL('B-amgm', '加权指数平均与负项指数不匹配');
          }
        }
      }
      if (strict) {
        const allPos = s.every(x => x.sign() > 0);
        if (!allPos) return FAIL('B-strict', 'AM-GM 覆盖存在取等可能（剩余系数非严格正）');
      }
      return OK();
    }
    case 'uni': {
      const c = uniCoeffsOf(claim);
      if (!c) return FAIL('B-uni', '目标式不是单变量多项式');
      const mode = node.mode || 'bern';
      let r;
      if (mode === 'bern') r = bernUni(c, strict);
      else if (mode === 'half') {
        if (ctx.domain !== 'R_+') return FAIL('B-domain', '半轴 Möbius 归约需要变量非负');
        r = halfUni(c, strict);
      } else if (mode === 'R') {
        const even = c.map((x, i) => (i % 2 ? x.neg() : x));
        const r1 = halfUni(c, false), r2 = halfUni(even, false);
        r = { ok: r1.ok && r2.ok, strict: false };
        if (strict) {
          if (!uniPosOnR(c)) return FAIL('B-strict', '全实数域一元证书未给出严格正见证（Sturm 实根计数非零或首项符号不符）');
          return OK();
        }
      } else return FAIL('B-uni', '未知的一元归约模式');
      if (!r.ok) return FAIL('B-uni', '一元 Bernstein/Sturm 精确判定未通过');
      if (strict && !r.strict) return FAIL('B-strict', '一元证书非严格正');
      return OK();
    }
    case 'box': {
      const bb = boxBounds(ctx.vars, ctx.cons);
      if (!bb) return FAIL('B-box', '约束未给出完整的逐变量盒区间');
      const n = ctx.vars.length;
      const subs = ctx.vars.map((_, i) => Poly.constant(n, bb.lo[i]).add(Poly.var(n, i).scale(bb.hi[i].sub(bb.lo[i]))));
      let P2;
      try { P2 = claim.substitute(subs, n); } catch (e) { return FAIL('B-box', '盒归一化展开失败'); }
      const TB = tensorBernstein(P2, n);
      if (!TB) return FAIL('B-box', 'Bernstein 展开规模超限');
      const A = TB.A;
      if (!A.every(x => x.sign() >= 0)) return FAIL('B-box', '存在负 Bernstein 系数');
      if (strict) {
        for (let mask = 0; mask < (1 << n); mask++) {
          let idx = 0;
          for (let i = 0; i < n; i++) idx += ((mask >> i) & 1 ? TB.d[i] : 0) * TB.stride[i];
          if (A[idx].sign() <= 0) return FAIL('B-strict', '盒角点处 Bernstein 系数非严格正，无法排除角点取等');
        }
      }
      return OK();
    }
    case 'boxRefine': {
      if (!claim) return FAIL('B-box', '缺少目标式');
      const bb = boxBounds(ctx.vars, ctx.cons);
      if (!bb) return FAIL('B-box', '约束未给出完整的逐变量盒区间');
      const n = ctx.vars.length;
      const boxes = Array.isArray(node.boxes) ? node.boxes : [];
      if (!boxes.length || boxes.length > 64) return FAIL('B-box', '二分盒数量为空或超过上限');
      const parsedBoxes = [];
      let volSum = Q0;
      for (const bx of boxes) {
        const L = (bx.lo || []).map(q), H = (bx.hi || []).map(q);
        if (L.length !== n || H.length !== n) return FAIL('B-box', '子盒维数不一致');
        let vol = Q1;
        for (let i = 0; i < n; i++) {
          if (L[i].cmp(H[i]) >= 0) return FAIL('B-box', '子盒区间退化或反转');
          if (L[i].cmp(bb.lo[i]) < 0 || H[i].cmp(bb.hi[i]) > 0) return FAIL('B-box', '子盒超出原盒定义域');
          vol = vol.mul(H[i].sub(L[i]));
        }
        volSum = volSum.add(vol);
        parsedBoxes.push({ L, H });
      }
      for (let a = 0; a < parsedBoxes.length; a++) {
        for (let b = a + 1; b < parsedBoxes.length; b++) {
          let overlap = true;
          for (let i = 0; i < n; i++) {
            const mxL = parsedBoxes[a].L[i].cmp(parsedBoxes[b].L[i]) >= 0 ? parsedBoxes[a].L[i] : parsedBoxes[b].L[i];
            const mnH = parsedBoxes[a].H[i].cmp(parsedBoxes[b].H[i]) <= 0 ? parsedBoxes[a].H[i] : parsedBoxes[b].H[i];
            if (mxL.cmp(mnH) >= 0) { overlap = false; break; }
          }
          if (overlap) return FAIL('B-box', '子盒存在内部重叠，无法构成有效剖分');
        }
      }
      let fullVol = Q1;
      for (let i = 0; i < n; i++) fullVol = fullVol.mul(bb.hi[i].sub(bb.lo[i]));
      if (volSum.cmp(fullVol) !== 0) return FAIL('B-box', '子盒并集未完全覆盖原盒区间');
      for (const { L, H } of parsedBoxes) {
        let P2;
        try {
          const subs = L.map((v, i) => Poly.constant(n, v).add(Poly.var(n, i).scale(H[i].sub(v))));
          P2 = claim.substitute(subs, n);
        } catch (e) { return FAIL('B-box', '子盒归一化展开失败'); }
        const TB = tensorBernstein(P2, n);
        if (!TB || !TB.A.every(x => x.sign() >= 0)) return FAIL('B-box', '存在未通过精确 Bernstein 检验的子盒');
        if (strict) {
          for (let mask = 0; mask < (1 << n); mask++) {
            let idx = 0;
            for (let i = 0; i < n; i++) idx += ((mask >> i) & 1 ? TB.d[i] : 0) * TB.stride[i];
            if (TB.A[idx].sign() <= 0) return FAIL('B-strict', '子盒角点处 Bernstein 系数非严格正，无法排除取等');
          }
        }
      }
      return OK();
    }
    case 'rat': {
      // 一元有理式定号：分母与分子在同一半轴/区间同号
      const r = ctx.rat;
      if (!r) return FAIL('B-rat', '目标式不是有理式（无分子分母）');
      const mode = node.mode || 'auto';
      const x = ctx.vars[0];
      const bnd = { lo: null, hi: null, loStrict: false, hiStrict: false };
      for (const c of ctx.cons) {
        if (c.type !== 'ineq') continue;
        const bd = affineBound(c.P, 0, 1);
        if (!bd) continue;
        if (bd.lo) {
          const cmp = bnd.lo ? bd.lo.cmp(bnd.lo) : 1;
          if (cmp > 0) { bnd.lo = bd.lo; bnd.loStrict = !!c.strict; }
          else if (cmp === 0 && c.strict) bnd.loStrict = true;
        }
        if (bd.hi) {
          const cmp = bnd.hi ? bd.hi.cmp(bnd.hi) : -1;
          if (cmp < 0) { bnd.hi = bd.hi; bnd.hiStrict = !!c.strict; }
          else if (cmp === 0 && c.strict) bnd.hiStrict = true;
        }
      }
      const uniOf = (P) => { const cc = uniCoeffsOf(P); return cc; };
      const intervals = [];
      if (mode === 'auto') {
        if (bnd.lo && bnd.hi) intervals.push({ kind: 'interval', lo: bnd.lo, hi: bnd.hi });
        else if (bnd.lo) intervals.push({ kind: 'lo', lo: bnd.lo });
        else if (bnd.hi) intervals.push({ kind: 'hi', hi: bnd.hi });
        else intervals.push({ kind: 'half' });
        intervals.push({ kind: 'half' });
      } else if (mode === 'interval' && bnd.lo && bnd.hi) intervals.push({ kind: 'interval', lo: bnd.lo, hi: bnd.hi });
      else if (mode === 'lo' && bnd.lo) intervals.push({ kind: 'lo', lo: bnd.lo });
      else if (mode === 'hi' && bnd.hi) intervals.push({ kind: 'hi', hi: bnd.hi });
      else intervals.push({ kind: 'half' });
      const shift = (P, iv) => {
        const n = P.n, t = Poly.var(n, 0);
        if (iv.kind === 'interval') return P.substitute([Poly.constant(n, iv.lo).add(t.scale(iv.hi.sub(iv.lo)))], n);
        if (iv.kind === 'lo') return P.substitute([Poly.constant(n, iv.lo).add(t)], n);
        if (iv.kind === 'hi') return P.substitute([Poly.constant(n, iv.hi).sub(t)], n);
        return P;
      };
      for (const iv of intervals) {
        const dn = shift(r.den, iv), nu = shift(r.num, iv);
        const dc = uniOf(dn), nc = uniOf(nu);
        if (!dc || !nc) continue;
        const openLo = iv.kind === 'hi' ? bnd.hiStrict : bnd.loStrict;
        const openHi = iv.kind === 'interval' ? bnd.hiStrict : true;
        const chk = (cc, wantStrict) => (iv.kind === 'interval' ? bernUni(cc, wantStrict, openLo, openHi) : halfUni(cc, wantStrict, openLo));
        const D = chk(dc, true);
        if (!D.ok) continue;
        if (!nc.some(x => !x.isZero())) return strict ? FAIL('B-strict', '分子恒为 0') : OK();
        const N = chk(nc, false);
        if (!N.ok) continue;
        if (strict) {
          const Ns = chk(nc, true);
          if (!Ns.ok) return FAIL('B-strict', '有理式分子未给出严格正见证');
        }
        return OK();
      }
      return FAIL('B-rat', '未能在任一允许区间上给分母/分子定号');
    }
    case 'boxrat': {
      const r = ctx.rat;
      if (!r) return FAIL('B-boxrat', '目标式不是有理式');
      const bb = boxBounds(ctx.vars, ctx.cons);
      if (!bb) return FAIL('B-boxrat', '约束未给出完整盒区间');
      const n = ctx.vars.length;
      const subs = ctx.vars.map((_, i) => Poly.constant(n, bb.lo[i]).add(Poly.var(n, i).scale(bb.hi[i].sub(bb.lo[i]))));
      let D2, N2;
      try { D2 = r.den.substitute(subs, n); N2 = r.num.substitute(subs, n); } catch (e) { return FAIL('B-boxrat', '盒归一化展开失败'); }
      if (!D2 || !D2.m.size) return FAIL('B-boxrat', '分母为 0');
      const TBD = tensorBernstein(D2, n), TBN = tensorBernstein(N2, n);
      if (!TBD || !TBN) return FAIL('B-boxrat', 'Bernstein 展开规模超限');
      const sd = TBD.A.every(x => x.sign() > 0) ? 1 : TBD.A.every(x => x.sign() < 0) ? -1 : 0;
      if (!sd) return FAIL('B-boxrat', '分母在盒上未严格定号');
      if (!TBN.A.every(x => sd > 0 ? x.sign() >= 0 : x.sign() <= 0)) return FAIL('B-boxrat', '分子与分母在盒上不同号');
      if (strict) {
        for (let mask = 0; mask < (1 << n); mask++) {
          let idx = 0;
          for (let i = 0; i < n; i++) idx += ((mask >> i) & 1 ? TBN.d[i] : 0) * TBN.stride[i];
          if (sd > 0 ? TBN.A[idx].sign() <= 0 : TBN.A[idx].sign() >= 0) return FAIL('B-strict', '有理分子在盒角点处未严格定号，无法排除取等');
        }
      }
      return OK();
    }
    default:
      return FAIL('B-unknown', `未知证书类型 ${node.k}`);
  }
}

// ---------- 主校验：变换节点 + 叶子 ----------
function checkNode(node, claim, ctx, strict, depth) {
  if (!node || typeof node !== 'object') return FAIL('B-missing', '候选缺少结构化证书');
  if (depth > 24) return FAIL('B-depth', '证书链过深，已熔断');
  const k = node.k;
  // 除根式平方化/绝对值拆分等自建目标类型外，其余节点都必须有可核验的多项式目标式；
  // 目标式为 null 时明确拒绝（fail-closed），绝不让 null 流入多项式运算导致异常。
  const selfContained = ['sqrtSq', 'absSplit', 'absTri', 'radical', 'triPowerAmgm', 'const', 'absEven', 'absSquare', 'cauchyReverse', 'csFracUpper', 'cyc4PairSq', 'cyc4DiffTitu', 'cyc4Prod1Titu', 'ratTangent'].includes(k);
  if (!claim && !selfContained) return FAIL('A-goal', '目标式无法绑定为多项式（' + k + ' 节点）');
  if (k === 'subst') {
    const subs = (node.subs || []).map(polyOfSpec);
    const nv = node.nv || (subs[0] ? subs[0].n : 0);
    if (!subs.length || subs.length !== ctx.vars.length) return FAIL('B-subst', '代换个数与变量数不一致');
    for (const s of subs) if (s.n !== nv) return FAIL('B-subst', '代换目标变量数不一致');
    let to;
    try { to = polyOfSpec(node.to); } catch (e) { return FAIL('B-subst', '子目标式无法还原'); }
    let img;
    try { img = claim.substitute(subs, nv); } catch (e) { return FAIL('B-subst', '代换展开失败'); }
    if (!samePoly(img, to) && !positiveMultiple(img, to)) return FAIL('B-subst', '代换后与原式不恒等');
    const pos = (node.pos || []).map(polyOfSpec);
    if (pos.length !== nv) return FAIL('B-subst', '缺少新变量非负凭据（pos）');
    const childVars = node.vars || new Array(nv).fill(0).map((_, i) => 'x' + i);
    const childCons = [];
    for (let i = 0; i < nv; i++) {
      const pi = pos[i];
      // pos 必须是 subs 的逆：pos_i(subs) ≡ 新变量 i
      let back;
      try { back = pi.substitute(subs, nv); } catch (e) { return FAIL('B-subst', '逆代换展开失败'); }
      const e = new Array(nv).fill(0); e[i] = 1;
      if (!samePoly(back, Poly.mono(nv, e, 1))) return FAIL('B-subst', `pos[${i}] 不是代换的逆映射`);
      const just = justifyNonneg(pi, ctx);
      if (!just) return FAIL('B-subst', `新变量 #${i} 的非负性未由父约束给出`);
      childCons.push({ type: 'ineq', P: Poly.mono(nv, e, 1), strict: just.strict });
    }
    // 父域单变量严格约束 a_j > 0 代换后成为 subs[j] > 0（新坐标下的严格约束），
    // 用于在子空间上排除取等点（例如 Ravi 代换后 x+y>0、y+z>0、z+x>0）。
    for (let j = 0; j < ctx.vars.length; j++) {
      for (const c of ctx.cons) {
        if (c.type !== 'ineq' || !c.strict || c.P.m.size !== 1) continue;
        const [kk, vv] = [...c.P.m][0];
        const e = kk.split(',').map(Number);
        if (vv.sign() <= 0 || e.reduce((a, x) => a + x, 0) !== 1) continue;
        if (e.findIndex(x => x > 0) !== j) continue;
        childCons.push({ type: 'ineq', P: subs[j], strict: true });
      }
    }
    const ctx2 = { vars: childVars, domain: 'R_+', cons: childCons, ast: null, rat: null, ir: null };
    return checkNode(node.child, to, ctx2, strict, depth + 1);
  }
  if (k === 'eqHomo') {
    // 等式约束齐次化：G_hom 与 G 之差必须落在等式理想 (E) 内（约束流形上的恒等替换）。
    // 记录 E 本身，并与原约束集精确比对，防止引擎借用一条不存在的等式。
    let to;
    try { to = polyOfSpec(node.to); } catch (e) { return FAIL('B-eqHomo', '齐次化后的子目标式无法还原'); }
    if (!to) return FAIL('B-eqHomo', '齐次化后的子目标式无法还原');
    if (!claim || claim.isZero()) return FAIL('B-eqHomo', '缺少原目标式，无法核验齐次化变换');
    let E;
    try { E = node.eq ? polyOfSpec(node.eq) : null; } catch (e) { return FAIL('B-eqHomo', '齐次化所用的等式约束无法还原'); }
    if (!E || E.isZero()) return FAIL('B-eqHomo', '缺少齐次化所用的等式约束');
    const backed = ctx.cons.some(c => c.type === 'eq' && (positiveMultiple(c.P, E) || positiveMultiple(E, c.P)));
    if (!backed) return FAIL('B-eqHomo', '齐次化所依据的等式不在约束集中');
    if (node.c && q(node.c).sign() <= 0) return FAIL('B-eqHomo', '齐次化比例常数必须严格为正');
    const kap0 = (node.c && typeof node.c === 'string' && /^[-0-9/]+$/.test(node.c)) ? q(node.c) : Q1;
    if (to.isZero()) {
      // 子目标在流形上恒为零：只要 G（同比例）也被等式整除，即取等情形，非负性成立
      const capZ = claim.scale(kap0);
      if (capZ.isZero() || dividesBy(capZ, E)) return strict ? FAIL('B-strict', '目标在等式流形上恒为零，严格不等号不成立') : OK();
      return FAIL('B-eqHomo', '齐次化子目标为零但原目标在流形上不为零');
    }
    const diff0 = claim.scale(kap0).sub(to);
    let diff = diff0;
    if (!diff.isZero() && !dividesBy(diff, E)) {
      // 允许引擎使用正有理通分口径：在等式流形上求唯一的正比例常数 κ，使 to ≡ κ·G
      const kr = eqModScale(claim, to, E, ctx.vars);
      if (!kr) return FAIL('B-eqHomo', '找不到合法的正比例常数（通分口径无法核验）');
      diff = claim.scale(kr).sub(to);
      if (!diff.isZero() && !dividesBy(diff, E)) return FAIL('B-eqHomo', 'G_hom − G 不能被等式约束整除（流形上的恒等替换不成立）');
    }
    const D = to.deg();
    if (!isHomogeneous(to, D)) return FAIL('B-eqHomo', '齐次化后的子目标式并非齐次');
    if (claim.deg() > D) return FAIL('B-eqHomo', '齐次化后的次数低于原目标');
    // 子节点在齐次目标上核验 M·G_hom ≡ v^T Q v（含正比例常数 c>0）
    return checkNode(node.child, to, ctx, strict, depth + 1);
  }
  if (k === 'recipSubst') {
    // 倒数代换 a_i = 1/x_i（a_i>0）：在父空间用 (∏a)^D 把子目标拉回，
    // 核验 T − (∏a)^{D−m}·G 被父等式约束整除，且子等式经同一变换精确对应父等式。
    const n = ctx.vars.length;
    let to, E;
    try { to = polyOfSpec(node.to); } catch (e) { return FAIL('B-recip', '倒数子目标式无法还原'); }
    try { E = node.eq ? polyOfSpec(node.eq) : null; } catch (e) { E = null; }
    if (!to || !E || to.n !== n || !claim) return FAIL('B-recip', '倒数代换结构不完整');
    // 倒数代换 x_i = 1/a_i：to 是 (∏x)^m·G(1/x)（m = to 中任一变量的最大指数，
    // 引擎可能额外乘 (∏x) 的正幂次以提高次数，不影响符号）。拉回后必须与 G 逐项相等。
    let mto = 0;
    for (const { e } of to.terms()) for (const x of e) if (x > mto) mto = x;
    if (mto <= 0) return FAIL('B-recip', '倒数子目标为常数，无法拉回');
    const pull = (P, Dg) => {
      const out2 = new Poly(n);
      for (const { e, c } of P.terms()) {
        const f = [];
        let ok = true;
        for (let i = 0; i < n; i++) { const v = Dg - e[i]; if (v < 0) { ok = false; break; } f.push(v); }
        if (!ok) return null;
        const key = f.join(',');
        out2.m.set(key, (out2.m.get(key) || Q0).add(c));
      }
      return out2;
    };
    let prod = Poly.constant(n, 1);
    for (let i = 0; i < n; i++) prod = prod.mul(Poly.var(n, i));
    const T = pull(to, mto);
    if (!T) return FAIL('B-recip', '倒数拉回后出现负指数（通分因子口径不符）');
    if (!samePoly(T, claim) && !positiveMultiple(T, claim)) return FAIL('B-recip', '倒数通分分子与原目标式不恒等');
    const econs = ctx.cons.filter(c => c.type === 'eq');
    const R = pull(E, E.deg());
    if (!R || !econs.some(c => samePoly(R, c.P) || positiveMultiple(R, c.P))) return FAIL('B-recip', '子空间等式与原等式约束不对应');
    const nv = Array.isArray(node.vars) && node.vars.length === n ? node.vars : ctx.vars.map((_, i) => 'x' + i);
    const childCons = [{ type: 'eq', P: E, strict: false }];
    for (let i = 0; i < n; i++) {
      let strictVar = false;
      for (const c of ctx.cons) {
        if (c.type !== 'ineq' || !c.strict || c.P.m.size !== 1) continue;
        const [kk, vv] = [...c.P.m][0];
        const e = kk.split(',').map(Number);
        if (vv.sign() > 0 && e.reduce((a, x) => a + x, 0) === 1 && e.findIndex(x => x > 0) === i) { strictVar = true; break; }
      }
      childCons.push({ type: 'ineq', P: Poly.var(n, i), strict: strictVar });
    }
    const ctx2 = { vars: nv, domain: 'R_+', cons: childCons, ast: null, rat: null, ir: null };
    return checkNode(node.child, to, ctx2, strict, depth + 1);
  }
  if (k === 'evenSq') {
    // 全偶次变量平方归约：若 claim 的所有单项式指数均为偶数，则 claim(x) === G(x_1^2,...,x_n^2)，
    // 因实数平方非负，在 R_+ 域上证明 G >= 0 即可在全实数域 R^n 上严格闭合。
    if (!claim || claim.isZero()) return FAIL('B-evenSq', '缺少非零目标式');
    const Gexp = new Poly(claim.n);
    for (const { e, c } of claim.terms()) {
      if (e.some(x => x % 2 !== 0)) return FAIL('B-evenSq', '原多项式含奇数次幂，不可做全偶平方归约');
      Gexp.set(e.map(x => x / 2), c);
    }
    let to;
    try { to = polyOfSpec(node.to); } catch (e) { return FAIL('B-evenSq', '子目标式无法还原'); }
    if (!to || (!samePoly(Gexp, to) && !positiveMultiple(Gexp, to))) {
      return FAIL('B-evenSq', '平方归约子目标与原式半次多项式不一致');
    }
    const childVars = Array.isArray(node.vars) && node.vars.length === claim.n ? node.vars : ctx.vars;
    const childCons = childVars.map((_, i) => ({ type: 'ineq', P: Poly.var(claim.n, i), strict: false }));
    const ctx2 = { vars: childVars, domain: 'R_+', cons: childCons, ast: null, rat: null, ir: null };
    return checkNode(node.child, to, ctx2, strict, depth + 1);
  }
  if (k === 'mod') {
    let to = polyOfSpec(node.to);
    const nv = Array.isArray(node.vars) ? node.vars : null;
    if (nv && nv.join(',') !== ctx.vars.join(',')) {
      // 变量消元：子目标式在更小的变量集里；内核自行解出被消元变量并代入原式
      let E = null;
      if (typeof node.by === 'number' && ctx.cons[node.by]) E = ctx.cons[node.by].P;
      else for (const c of ctx.cons) if (c.type === 'eq' && divisorInfo(c.P)) { E = c.P; break; }
      if (!E) return FAIL('B-mod', '缺少可用于消元的等式约束');
      const info = divisorInfo(E);
      if (!info) return FAIL('B-mod', '等式约束不是首一线性形式，无法做消元核验');
      const j = info.varIdx;
      if (nv.includes(ctx.vars[j])) return FAIL('B-mod', '子空间仍包含被消去的变量');
      const E0 = new Poly(ctx.vars.length);
      for (const [key, v] of E.m) { const e = key.split(',').map(Number); if (e[j] === 0) E0.set(e, E0.get(e).add(v)); }
      const mappedE0 = remapPoly(E0, ctx.vars, nv);
      if (!mappedE0) return FAIL('B-mod', '等式约束含子空间之外的变量');
      const subs = ctx.vars.map(p => {
        if (p === ctx.vars[j]) return mappedE0.scale(Q1.div(info.lead).neg());
        const i2 = nv.indexOf(p);
        return i2 < 0 ? null : Poly.var(nv.length, i2);
      });
      if (subs.some(x => !x)) return FAIL('B-mod', '子空间缺少父变量');
      let Ct;
      try { Ct = claim.substitute(subs, nv.length); } catch (e) { return FAIL('B-mod', '消元代入失败'); }
      if (!samePoly(Ct, to)) return FAIL('B-mod', '消元后与子目标式不恒等');
      const childCons = [];
      for (const c of ctx.cons) {
        if (c.P === E) continue;
        // 用消元映射把每条父约束精确代入子空间（不能只做变量投影：a≥0 消去 a 后应得 2−b≥0）
        let P2 = null;
        try { P2 = c.P.substitute(subs, nv.length); } catch (e) { P2 = null; }
        if (P2 && !P2.isZero()) childCons.push({ type: c.type, P: P2, strict: c.strict });
      }
      const ctx2 = { vars: nv, domain: kernelDomain(nv, childCons), cons: childCons, ast: null, rat: null, ir: null };
      return checkNode(node.child, to, ctx2, strict, depth + 1);
    }
    let diff = claim.sub(to);
    let idx = typeof node.by === 'number' ? node.by : -1;
    if (idx < 0) {
      // 自动检索：差式（或正有理倍缩放后的差式 kr*claim - to）能被某条等式约束整除即可
      if (diff.isZero()) idx = -2;
      else {
        const qMul = node.Q ? polyOfSpec(node.Q) : null;
        for (let i = 0; i < ctx.cons.length; i++) {
          if (ctx.cons[i].type !== 'eq') continue;
          if (dividesBy(diff, ctx.cons[i].P)) { idx = i; break; }
          if (qMul && (samePoly(diff, qMul.mul(ctx.cons[i].P)) || samePoly(diff, qMul.mul(ctx.cons[i].P).neg()))) { idx = -2; break; }
        }
        if (idx === -1 && !to.isZero()) {
          // 尝试由最高次共同单项式反解正缩放倍数 kr > 0（如分数常数通分后的 16*claim）
          const cTerms = claim.terms().filter(t => t.e.reduce((a, b) => a + b, 0) > 0);
          cTerms.sort((a, b) => b.e.reduce((x, y) => x + y, 0) - a.e.reduce((x, y) => x + y, 0));
          for (const t of cTerms) {
            const tv = to.get(t.e);
            if (!tv.isZero()) {
              const kr = tv.div(t.c);
              if (kr.sign() > 0 && kr.cmp(Q1) !== 0) {
                const diffS = claim.scale(kr).sub(to);
                if (diffS.isZero()) { diff = diffS; idx = -2; break; }
                for (let i = 0; i < ctx.cons.length; i++) {
                  if (ctx.cons[i].type !== 'eq') continue;
                  if (dividesBy(diffS, ctx.cons[i].P)) { diff = diffS; idx = i; break; }
                }
              }
              break;
            }
          }
        }
      }
      if (idx === -1) return FAIL('B-mod', '差式不能被任何等式约束整除（约束流形上的恒等式不成立）');
    }
    if (idx >= 0) {
      const E = ctx.cons[idx];
      if (E.type !== 'eq') return FAIL('B-mod', '模等式理想必须来自等式约束');
      if (!diff.isZero() && !dividesBy(diff, E.P)) return FAIL('B-mod', '差式不能被约束多项式整除（约束流形上的恒等式不成立）');
    }
    const ctx2 = idx >= 0 ? ctx : ctx;
    return checkNode(node.child, to, ctx2, strict, depth + 1);
  }
  if (k === 'mult') {
    const M = polyOfSpec(node.M);
    if (!M || M.isZero()) return FAIL('B-mult', '乘子恒为零（0/0 假证）');
    let mOk = coeffNonneg(M) && (ctx.domain === 'R_+' || M.terms().every(t => t.e.every(ex => ex % 2 === 0)));
    if (!mOk && node.mCert) {
      const mr = checkNode(node.mCert, M, ctx, false, depth + 1);
      mOk = mr.ok;
    }
    if (!mOk) return FAIL('B-mult', '乘子未通过非负核验');
    const MP = claim.mul(M);
    const cg = node.childGoal ? polyOfSpec(node.childGoal) : null;
    if (!cg || (!samePoly(cg, MP) && !positiveMultiple(cg, MP))) return FAIL('B-mult', 'M·G 与子目标式不恒等');
    if (strict) return FAIL('B-strict', '乘子法无法排除乘子零点处的取等');
    return checkNode(node.child, cg, ctx, strict, depth + 1);
  }
  if (k === 'bound') {
    // 一元仿射界归约：核验 sub 恰为「约束给出的 lo/hi」对应的仿射映射，而不是采纳引擎自报
    if (ctx.vars.length !== 1 || claim.n !== 1) return FAIL('B-bound', '仿射界归约仅适用于单变量');
    const bnd = { lo: null, hi: null };
    for (const c of ctx.cons) {
      if (c.type !== 'ineq') continue;
      const bd = affineBound(c.P, 0, 1);
      if (!bd) continue;
      if (bd.lo && (!bnd.lo || bd.lo.cmp(bnd.lo) > 0)) bnd.lo = bd.lo;
      if (bd.hi && (!bnd.hi || bd.hi.cmp(bnd.hi) < 0)) bnd.hi = bd.hi;
    }
    const t = Poly.var(1, 0);
    let sub = null, leafMode = 'bern';
    if (node.mode === 'interval') {
      if (!bnd.lo || !bnd.hi || bnd.lo.cmp(bnd.hi) >= 0) return FAIL('B-bound', '约束未给出 l<u 的区间');
      sub = Poly.constant(1, bnd.lo).add(t.scale(bnd.hi.sub(bnd.lo)));
    } else if (node.mode === 'lo') {
      if (!bnd.lo) return FAIL('B-bound', '约束未给出下界');
      sub = Poly.constant(1, bnd.lo).add(t); leafMode = 'half';
    } else if (node.mode === 'hi') {
      if (!bnd.hi) return FAIL('B-bound', '约束未给出上界');
      sub = Poly.constant(1, bnd.hi).sub(t); leafMode = 'half';
    } else return FAIL('B-bound', '未知的界模式');
    const to = polyOfSpec(node.to);
    let img;
    try { img = claim.substitute([sub], 1); } catch (e) { return FAIL('B-bound', '仿射代入失败'); }
    if (!samePoly(img, to)) return FAIL('B-bound', '仿射归约后的多项式与内核重建结果不一致');
    const ctx2 = { vars: [node.var || 't'], domain: leafMode === 'half' ? 'R_+' : 'R', cons: [], ast: null, rat: null, ir: null };
    const leaf = { k: 'uni', mode: leafMode };
    return checkNode(leaf, to, ctx2, strict, depth + 1);
  }
  if (k === 'product') {
    if (ctx.vars.length !== 2) return FAIL('B-product', '乘积归约仅适用于二元');
    let kk = null;
    for (const c of ctx.cons) {
      if (c.type !== 'eq') continue;
      let c0 = null, c1 = Q0;
      let bad = false;
      for (const [key, v] of c.P.m) {
        const e = key.split(',').map(Number);
        if (e[0] + e[1] === 0) { c1 = c1.add(v); continue; }
        if (e[0] === 1 && e[1] === 1) { c0 = c0 ? c0.add(v) : v; continue; }
        bad = true; break;
      }
      if (bad || !c0 || c0.isZero()) continue;
      const cand = c1.neg().div(c0);
      if (cand.sign() > 0) { kk = cand; break; }
    }
    if (!kk) return FAIL('B-product', '未找到 x0·x1 = k（k>0）形式的等式约束');
    let M = 0;
    for (const key of claim.m.keys()) {
      const e = key.split(',').map(Number);
      M = Math.max(M, e[1] - e[0], 0);
    }
    const T = new Poly(1);
    for (const [key, v] of claim.m) {
      const e = key.split(',').map(Number);
      const exp = e[0] - e[1] + M;
      if (exp < 0) return FAIL('B-product', '清分母后仍有负指数');
      const coef = v.mul(kk.pow(e[1]));
      const kk2 = String(exp);
      T.set([exp], T.get([exp]).add(coef));
    }
    const to = polyOfSpec(node.to);
    if (!samePoly(T, to)) return FAIL('B-product', 'x1=k/x0 代换并清分母后的多项式与内核重建结果不一致');
    const ctx2 = { vars: [node.var || 'x'], domain: 'R_+', cons: [], ast: null, rat: null, ir: null };
    return checkNode({ k: 'uni', mode: 'half' }, to, ctx2, strict, depth + 1);
  }
  if (k === 'abc1') {
    if (ctx.vars.length !== 3 || ctx.domain !== 'R_+') return FAIL('B-abc1', 'abc=1 代换仅适用于三元非负域');
    const abcM1 = Poly.var(3, 0).mul(Poly.var(3, 1)).mul(Poly.var(3, 2)).sub(Poly.constant(3, 1));
    const hasAbcEq = (ctx.cons || []).some(c => c.type === 'eq' && (positiveMultiple(c.P, abcM1) || positiveMultiple(c.P, abcM1.neg())));
    if (!hasAbcEq) return FAIL('B-abc1', '约束集中缺少 abc = 1 等式，拒绝执行 abc=1 代换');
    const to = polyOfSpec(node.to);
    const form = node.form === 'yzx2' ? 'yzx2' : 'xy';
    const raw = [];
    let M = 0;
    for (const { e, c } of claim.terms()) {
      const ex = form === 'xy'
        ? [e[0] - e[2], e[1] - e[0], e[2] - e[1]]
        : [-2 * e[0] + e[1] + e[2], e[0] - 2 * e[1] + e[2], e[0] + e[1] - 2 * e[2]];
      ex.forEach(v => { if (v < 0) M = Math.max(M, -v); });
      raw.push({ ex, c });
    }
    const exp = new Poly(3);
    for (const { ex, c } of raw) {
      const e2 = ex.map(v => v + M);
      const kk = e2.join(',');
      exp.set(e2, exp.get(e2).add(c));
    }
    if (!samePoly(exp, to)) return FAIL('B-abc1', 'abc=1 代换后的多项式与内核重建结果不一致');
    const ctx2 = {
      vars: ['x', 'y', 'z'], domain: 'R_+', rat: null, ast: null,
      cons: [0, 1, 2].map(i => ({ type: 'ineq', P: Poly.var(3, i), strict: false }))
    };
    return checkNode(node.child, to, ctx2, strict, depth + 1);
  }
  const SPECIAL = new Set(['uvw', 'pqrcone', 'sosdiff', 'cycsos', 'titu', 'bw', 'ordered', 'chain', 'const', 'atan', 'atanFold', 'radical', 'sqrtSq', 'absEven', 'absSquare', 'wsos', 'combine', 'absSplit', 'absTri', 'triPowerAmgm', 'ineqMod', 'pigeonhole', 'cauchyReverse', 'csFracUpper', 'cyc4PairSq', 'cyc4DiffTitu', 'cyc4Prod1Titu', 'schurEven', 'prodFactorLift', 'symOrdered', 'ratTangent']);
  if (SPECIAL.has(k)) return checkSpecial(node, claim, ctx, strict, depth);
  return checkLeaf(node, claim, ctx, strict);
}

// 父空间中某表达式 ≥ 0 是否由父约束直接给出（精确同型比对，允许正有理倍数）
function justifyNonneg(expr, ctx) {
  for (const c of ctx.cons) {
    if (c.type !== 'ineq') continue;
    const kap = positiveMultiple(c.P, expr);
    if (kap) return { strict: c.strict };
    const kap2 = positiveMultiple(expr, c.P);
    if (kap2) return { strict: c.strict };
  }
  return null;
}

const upolyScale = (c, k) => c.map(x => x.mul(k));

// 系数非负的 W 在可行域上是否严格为正：枚举使 W 正项全消失的变量支撑，
// 若每个这样的支撑都与某条等式约束矛盾（该支撑上等式恒为非零常数），则可断言 W>0。
function strictPositiveOnFeasible(W, ctx) {
  if (!W || !W.m.size || !coeffNonneg(W)) return false;
  const n = ctx.vars.length;
  const posMons = W.terms().filter(t => t.c.sign() > 0).map(t => t.e);
  if (!posMons.length) return false;
  const eqs = (ctx.cons || []).filter(c => c.type === 'eq');
  if (!eqs.length) return false;
  for (let mask = 0; mask < (1 << n); mask++) {
    const vanish = posMons.every(e => {
      for (let i = 0; i < n; i++) if (e[i] > 0 && ((mask >> i) & 1)) return false;
      return true;
    });
    if (!vanish) continue;
    let excluded = false;
    for (const c of eqs) {
      let nonconstInside = false, constVal = Q0;
      for (const [key, v] of c.P.m) {
        if (v.isZero()) continue;
        const e = key.split(',').map(Number);
        let inside = true;
        for (let i = 0; i < n; i++) if (e[i] > 0 && !((mask >> i) & 1)) { inside = false; break; }
        if (!inside) continue;
        if (e.some(x => x > 0)) { nonconstInside = true; break; }
        constVal = constVal.add(v);
      }
      if (!nonconstInside && !constVal.isZero()) { excluded = true; break; }
    }
    if (!excluded) return false;
  }
  return true;
}

// 在（线性）等式约束流形上求 to = κ·claim 的唯一正比例常数：消去一个变量后逐项比对。
function eqModScale(claim, to, E, vars) {
  const info = divisorInfo(E);
  if (!info) {
    // 非线性等式约束（如 a²+b²+c²-3=0）：从 claim 与 to 的共有单项式提取候选正比例常数，
    // 严格核验 claim·kr - to 是否被 E 精确整除。
    for (const [key, vc] of claim.m) {
      const vt = to.m.get(key);
      if (!vt || vc.isZero() || vt.isZero()) continue;
      const kr = vt.div(vc);
      if (kr.sign() <= 0) continue;
      const diff = claim.scale(kr).sub(to);
      if (diff.isZero() || dividesBy(diff, E)) return kr;
    }
    return null;
  }
  const j = info.varIdx, n = vars.length;
  if (n < 2) return null;
  const nvIdx = [];
  for (let i = 0; i < n; i++) if (i !== j) nvIdx.push(i);
  const n2 = nvIdx.length;
  const E0 = new Poly(n);
  for (const [key, v] of E.m) {
    const e = key.split(',').map(Number);
    if (e[j] === 0) E0.set(e, (E0.get(e) || Q0).add(v));
  }
  const mappedE0 = new Poly(n2);
  for (const [key, v] of E0.m) {
    const e = key.split(',').map(Number);
    const f = nvIdx.map(i => e[i]).join(',');
    mappedE0.m.set(f, (mappedE0.m.get(f) || Q0).add(v));
  }
  const subs = [];
  for (let i = 0; i < n; i++) {
    if (i === j) subs.push(mappedE0.scale(Q1.div(info.lead).neg()));
    else subs.push(Poly.var(n2, nvIdx.indexOf(i)));
  }
  let A, B;
  try { A = claim.substitute(subs, n2); B = to.substitute(subs, n2); } catch (e) { return null; }
  if (!B || B.isZero()) return null;
  let kappa = null;
  for (const [key, v] of B.m) {
    if (!v || v.isZero()) continue;
    const a = A.m.get(key);
    if (!a || a.isZero()) return null;
    const k = v.div(a);
    if (kappa) { if (kappa.cmp(k) !== 0) return null; } else kappa = k;
  }
  if (!kappa || kappa.sign() <= 0) return null;
  for (const [key, v] of A.m) if (v && !v.isZero() && !B.m.has(key)) return null;
  return kappa;
}
// 变量重映射：把 from 变量集下的多项式改写为 to 变量集下（只含 to 中的变量才可映射）
function remapPoly(P, from, to) {
  const n2 = to.length;
  const out = new Poly(n2);
  for (const [key, v] of P.m) {
    const e = key.split(',').map(Number);
    const e2 = new Array(n2).fill(0);
    let ok = true;
    for (let i = 0; i < e.length; i++) {
      if (!e[i]) continue;
      const j = to.indexOf(from[i]);
      if (j < 0) { ok = false; break; }
      e2[j] += e[i];
    }
    if (!ok) return null;
    out.set(e2, out.get(e2).add(v));
  }
  return out;
}
const upolyMul = (a, b) => { const r = new Array(a.length + b.length - 1).fill(Q0); for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++) r[i + j] = r[i + j].add(a[i].mul(b[j])); return r; };
const upolySub = (a, b) => { const n = Math.max(a.length, b.length); const r = []; for (let i = 0; i < n; i++) r.push((a[i] || Q0).sub(b[i] || Q0)); return r; };

const isSym3 = (P) => {
  if (P.n !== 3) return false;
  const perms = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
  for (const pm of perms) { if (!samePoly(permuteP(P, pm), P)) return false; }
  return true;
};
const sumConstraintValue = (ctx) => {
  const n = ctx.vars.length;
  for (const c of ctx.cons) {
    if (c.type !== 'eq') continue;
    let coef = null, c0 = Q0, ok = true;
    for (const [key, v] of c.P.m) {
      const e = key.split(',').map(Number);
      const deg = e.reduce((a, x) => a + x, 0);
      if (deg === 0) { c0 = c0.add(v); continue; }
      if (deg !== 1) { ok = false; break; }
      if (coef === null) coef = v;
      else if (v.cmp(coef) !== 0) { ok = false; break; }
    }
    if (!ok || !coef || coef.isZero()) continue;
    const k = c0.neg().div(coef);
    if (k.sign() > 0) return k;
  }
  return null;
};
// 校验 claim ≡ F(q,r)，且 p 被固定在 p0（模 p−p0 恒等）
function uvwIdentity(claim, F, p0) {
  const n = claim.n;
  if (n !== 3) return { ok: false, reason: 'uvw 归约仅适用于三元' };
  const qq = pairSumN(3), rr = prodN(3), pp = sumPolyN(3);
  let FR = new Poly(3);
  for (const [key, c] of F) {
    const [bb, cc] = key.split(',').map(Number);
    if (!c.isZero()) FR = FR.add(qq.pow(bb).mul(rr.pow(cc)).scale(c));
  }
  const diff = claim.sub(FR);
  if (!diff.isZero()) {
    const Div = pp.sub(Poly.constant(3, p0));
    if (!divideByLinear(diff, Div, 0)) return { ok: false, reason: 'claim ≠ F(q,r)（模 p=p0 的 pqr 恒等式不成立）' };
  }
  return { ok: true, FR };
}

// ---------- 特殊叶子：uvw / pqr 锥 / SOS 差分 / 轮换配方 / Titu / BW / 有序 / 根式 ----------
function checkSpecial(node, claim, ctx, strict, depth) {
  switch (node.k) {
    case 'pigeonhole': {
      // 抽屉原理对称证书（3 元对称多项式）：对任意一元多项式 h(x)，在 h(a),h(b),h(c) 中必有两数同号，
      // 由对称性不妨设 h(a)h(b) >= 0。核验 claim ≡ Q * h(a)h(b) + R 且 Q >= 0, R >= 0。
      if (!claim || claim.n !== 3) return FAIL('B-pigeonhole', '抽屉原理证书仅适用于三元多项式');
      const swap01 = claim.substitute([Poly.var(3, 1), Poly.var(3, 0), Poly.var(3, 2)], 3);
      const swap12 = claim.substitute([Poly.var(3, 0), Poly.var(3, 2), Poly.var(3, 1)], 3);
      if (!samePoly(claim, swap01) || !samePoly(claim, swap12)) return FAIL('B-pigeonhole', '目标式非三元完全对称，不能使用抽屉原理');
      const hArr = node.h;
      if (!Array.isArray(hArr) || hArr.length < 2 || hArr.length > 4) return FAIL('B-pigeonhole', '抽屉判别多项式 h(x) 非法');
      const evalH = (vi) => {
        let out = new Poly(3), xp = Poly.constant(3, Q1), xv = Poly.var(3, vi);
        for (let d = 0; d < hArr.length; d++) {
          const c = q(String(hArr[d]));
          if (!c.isZero()) out = out.add(xp.scale(c));
          xp = xp.mul(xv);
        }
        return out;
      };
      const H = evalH(0).mul(evalH(1));
      const Qp = polyOfSpec(node.Q);
      const Rp = polyOfSpec(node.childGoal);
      if (!Qp || Qp.isZero() || !Rp) return FAIL('B-pigeonhole', '乘子 Q 或余项 R 无效');
      const qNonneg = (ctx.domain === 'R_+' && coeffNonneg(Qp)) || symbolicallyNonneg(Qp, ctx, false);
      if (!qNonneg) return FAIL('B-pigeonhole', '乘子 Q 在当前域非负性未通过认证');
      const acc = Qp.mul(H).add(Rp);
      if (!samePoly(acc, claim) && !positiveMultiple(acc, claim)) return FAIL('B-pigeonhole', '抽屉原理分解与目标式不恒等');
      return checkNode(node.child, Rp, ctx, strict, depth + 1);
    }
    case 'cauchyReverse': {
      // 轮换反用柯西：Σ x_i / (x_{π(i)}^2 + k^2) - C >= 0 (x_i > 0, k > 0)
      // 恒等式：x_i/(x_j^2+k^2) - (x_i/k^2 - x_i x_j/(2k^3)) = x_i x_j (x_j - k)^2 / (2k^3(x_j^2+k^2)) >= 0
      if (ctx.domain !== 'R_+') return FAIL('B-cauchyRev', '反用柯西仅在 R_+ 域成立');
      const n = ctx.vars.length;
      if (n < 3 || n > 6) return FAIL('B-cauchyRev', '反用柯西仅支持 3–6 元');
      const k = q(String(node.kv || '0'));
      if (k.sign() <= 0) return FAIL('B-cauchyRev', '常数 k 必须为正有理数');
      const k2 = k.mul(k), k3 = k2.mul(k);
      const terms = []; flatTerms(ctx.ast, 1, terms);
      if (!terms || !terms.length) return FAIL('B-cauchyRev', '无法展平目标式');
      const matched = new Set();
      const pairs = [];
      let constVal = Q0;
      for (const t of terms) {
        const nd = stripNode(t.node);
        const cpConst = astPoly(nd, ctx.vars);
        if (cpConst && cpConst.deg() === 0) {
          const v = cpConst.get(new Array(n).fill(0));
          constVal = constVal.add(t.sign > 0 ? v : v.neg());
          continue;
        }
        if (nd.type === 'bin' && nd.op === '/') {
          if (t.sign < 0) return FAIL('B-cauchyRev', '分式项符号必须为正');
          const np = astPoly(nd.l, ctx.vars), dp = astPoly(nd.r, ctx.vars);
          if (!np || !dp) return FAIL('B-cauchyRev', '分式项解析失败');
          let fi = -1, fj = -1;
          for (let i = 0; i < n; i++) if (samePoly(np, Poly.var(n, i))) { fi = i; break; }
          if (fi < 0) return FAIL('B-cauchyRev', '分子须为单变量');
          for (let j = 0; j < n; j++) {
            const xj = Poly.var(n, j);
            const targetD = xj.mul(xj).add(Poly.constant(n, k2));
            if (samePoly(dp, targetD)) { fj = j; break; }
          }
          if (fj < 0 || fj === fi || matched.has(fi)) return FAIL('B-cauchyRev', '分母结构不匹配 x_j^2 + k^2');
          matched.add(fi);
          pairs.push([fi, fj]);
        } else {
          const cp = astPoly(nd, ctx.vars);
          if (!cp || cp.deg() !== 0) return FAIL('B-cauchyRev', '含非法非分式项');
          const v = cp.get(new Array(n).fill(0));
          constVal = constVal.add(t.sign > 0 ? v : v.neg());
        }
      }
      if (matched.size !== n) return FAIL('B-cauchyRev', '缺少完整轮换分式项');
      // 构造多项式余项：Σ (x_i/k^2 - x_i x_j/(2k^3)) + constVal
      let rem = Poly.constant(n, constVal);
      const invK2 = Q1.div(k2), inv2K3 = Q1.div(k3.mul(new Q(2n)));
      for (const [i, j] of pairs) {
        const xi = Poly.var(n, i), xj = Poly.var(n, j);
        rem = rem.add(xi.scale(invK2)).sub(xi.mul(xj).scale(inv2K3));
      }
      const cg = polyOfSpec(node.childGoal);
      if (!cg || (!samePoly(cg, rem) && !positiveMultiple(cg, rem))) return FAIL('B-cauchyRev', '反用柯西多项式余项不匹配');
      return checkNode(node.child, cg, ctx, strict, depth + 1);
    }
    case 'ratTangent': {
      // 可分离有理切线法：在 Σ x_i = k (x_i >= 0 => x_i ∈ [0, k]) 上证 C - Σ p(x_i)/q(x_i) >= 0（dir='upper'）
      // 或 Σ p(x_i)/q(x_i) - C >= 0（dir='lower'）。
      // 核验：1) Σ x_i = k 存在；2) 所有项同构于 p(x_i)/q(x_i) 且 q(t) 在 [0, k] 系数全正；
      // 3) 切线 L(t) = a0 + a1*t 满足 n*a0 + a1*k <= C（upper）或 >= C（lower）；
      // 4) 一元差式 ±(L(t)*q(t) - p(t)) 在 [0, k] 上由 child（一元 Bernstein/Sturm）严格认证非负！
      if (ctx.domain !== 'R_+') return FAIL('B-ratTan', 'ratTangent 仅在 R_+ 域成立');
      const n = ctx.vars.length;
      if (n < 2 || n > 8) return FAIL('B-ratTan', 'ratTangent 仅支持 2–8 元');
      const kSum = q(String(node.kSum || '0'));
      if (kSum.sign() <= 0) return FAIL('B-ratTan', '和常数 k 须为正');
      let sumP = new Poly(n);
      for (let i = 0; i < n; i++) sumP = sumP.add(Poly.var(n, i));
      const eqT = sumP.sub(Poly.constant(n, kSum));
      const hasEq = (ctx.cons || []).some(c => c.type === 'eq' && c.P && (positiveMultiple(c.P, eqT) || positiveMultiple(c.P, eqT.neg())));
      if (!hasEq) return FAIL('B-ratTan', '缺少精确和约束 Σ x_i = k');
      const dir = node.dir === 'lower' ? 'lower' : 'upper';
      const a0 = q(String(node.a0 || '0')), a1 = q(String(node.a1 || '0'));
      const p1 = polyOfSpec(node.p1), q1 = polyOfSpec(node.q1);
      if (!p1 || !q1 || p1.n !== 1 || q1.n !== 1 || q1.isZero() || !coeffNonneg(q1) || q1.get([0]).sign() <= 0) {
        return FAIL('B-ratTan', '一元有理分子/分母非法或分母非严格正');
      }
      const lift1 = (P1, vi) => {
        let out = new Poly(n);
        for (const { e, c } of P1.terms()) {
          const ev = new Array(n).fill(0); ev[vi] = e[0];
          out = out.add(Poly.mono(n, ev, c));
        }
        return out;
      };
      const terms = []; flatTerms(ctx.ast, 1, terms);
      const seen = new Set();
      let constVal = Q0;
      for (const t of terms) {
        const nd = stripNode(t.node);
        const cp = astPoly(nd, ctx.vars);
        if (cp && cp.deg() === 0) { constVal = constVal.add(t.sign > 0 ? cp.get(new Array(n).fill(0)) : cp.get(new Array(n).fill(0)).neg()); continue; }
        if (nd.type !== 'bin' || nd.op !== '/') return FAIL('B-ratTan', '含非法非分式项');
        if (dir === 'upper' && t.sign > 0) return FAIL('B-ratTan', 'upper 模式分式项符号须为负');
        if (dir === 'lower' && t.sign < 0) return FAIL('B-ratTan', 'lower 模式分式项符号须为正');
        const np = astPoly(nd.l, ctx.vars), dp = astPoly(nd.r, ctx.vars);
        if (!np || !dp) return FAIL('B-ratTan', '分式解析失败');
        let fi = -1;
        for (let i = 0; i < n; i++) {
          if (samePoly(np, lift1(p1, i)) && samePoly(dp, lift1(q1, i))) { fi = i; break; }
        }
        if (fi < 0 || seen.has(fi)) return FAIL('B-ratTan', '分式项与一元模板不匹配');
        seen.add(fi);
      }
      if (seen.size !== n) return FAIL('B-ratTan', '缺少完整变量分式项');
      const tanSum = a0.mul(new Q(BigInt(n), 1n)).add(a1.mul(kSum));
      const margin = dir === 'upper' ? constVal.sub(tanSum) : tanSum.add(constVal);
      if (strict ? margin.sign() <= 0 : margin.sign() < 0) return FAIL('B-ratTan', '切线总和常数未满足目标界');
      const tVar = Poly.var(1, 0);
      const L1 = Poly.constant(1, a0).add(tVar.scale(a1));
      const diff1 = dir === 'upper' ? L1.mul(q1).sub(p1) : p1.sub(L1.mul(q1));
      const subCons = [
        { type: 'ineq', P: tVar, strict: false },
        { type: 'ineq', P: Poly.constant(1, kSum).sub(tVar), strict: false }
      ];
      return checkNode(node.child, diff1, { ...ctx, vars: ['t'], domain: 'R_+', cons: subCons, ast: null, rat: null }, false, depth + 1);
    }
    case 'symOrdered': {
      // 完全对称多项式在 R_+^n 上不妨设 x_1 >= x_2 >= ... >= x_n >= 0 做差量代换
      if (!claim || ctx.domain !== 'R_+') return FAIL('B-symOrd', 'symOrdered 仅适用于 R_+ 域多项式');
      const n = claim.n;
      if (n < 2 || n > 6) return FAIL('B-symOrd', 'symOrdered 仅支持 2–6 元');
      // 逐对相邻置换验证完全对称性
      for (let i = 0; i + 1 < n; i++) {
        const perm = Array.from({ length: n }, (_, k) => Poly.var(n, k === i ? i + 1 : (k === i + 1 ? i : k)));
        const swapped = claim.substitute(perm, n);
        if (!samePoly(claim, swapped)) return FAIL('B-symOrd', '目标式非完全对称，不能假设变量有序');
      }
      const subs = [];
      for (let k = 0; k < n; k++) {
        const poly = new Poly(n);
        for (let m = k; m < n; m++) { const e = new Array(n).fill(0); e[m] = 1; poly.m.set(e.join(','), Q1); }
        subs.push(poly);
      }
      let S;
      try { S = claim.substitute(subs, n); } catch (e) { return FAIL('B-symOrd', '差量代换展开失败'); }
      if (coeffNonneg(S)) {
        if (strict) return FAIL('B-strict', 'symOrdered 未排除等号点');
        return OK();
      }
      if (node.child) {
        const disp = ['u', 'v', 'w', 'z', 's', 't'].slice(0, n);
        const subCons = disp.map((_, i) => ({ type: 'ineq', P: Poly.var(n, i), strict: false }));
        return checkNode(node.child, S, { ...ctx, vars: disp, domain: 'R_+', cons: subCons }, strict, depth + 1);
      }
      return FAIL('B-symOrd', '对称差量代换后存在负系数');
    }
    case 'schurEven': {
      // 全实域偶次 Schur 不等式：Σ_{cyc} x_i^{2k} (x_i - x_j)(x_i - x_k) >= 0 对所有实数 (a,b,c) ∈ R^3 成立
      if (!claim || claim.n !== 3) return FAIL('B-schur', 'schurEven 仅适用于三元多项式');
      const k = Number(node.kPow);
      if (!Number.isInteger(k) || k < 1 || k > 6) return FAIL('B-schur', 'schurEven 偶次参数 k 须为 1–6 的整数');
      const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
      const S = a.pow(2 * k).mul(a.sub(b)).mul(a.sub(c))
        .add(b.pow(2 * k).mul(b.sub(c)).mul(b.sub(a)))
        .add(c.pow(2 * k).mul(c.sub(a)).mul(c.sub(b)));
      if (!samePoly(claim, S) && !positiveMultiple(claim, S)) return FAIL('B-schur', '目标式与偶次 Schur 不恒等');
      if (strict) return FAIL('B-strict', '偶次 Schur 在 a=b=c 处取等');
      return OK();
    }
    case 'prodFactorLift': {
      // 逐因子非负放缩：claim = Π F_i - R，且对每个 i 有 F_i = G_i + D_i（G_i 系数非负，D_i 由 wsos 认证非负），
      // 则 claim >= Π G_i - R，交由 child 递归核验
      if (!claim || ctx.domain !== 'R_+') return FAIL('B-prodLift', 'prodFactorLift 仅在 R_+ 域成立');
      const factors = node.factors || [];
      const Rp = polyOfSpec(node.R);
      if (factors.length < 2 || !Rp) return FAIL('B-prodLift', 'prodFactorLift 参数不完整');
      let prodF = Poly.constant(claim.n, Q1), prodG = Poly.constant(claim.n, Q1);
      for (const f of factors) {
        const Fp = polyOfSpec(f.F), Gp = polyOfSpec(f.G), Dp = polyOfSpec(f.D);
        if (!Fp || !Gp || !Dp) return FAIL('B-prodLift', '因子规格无效');
        if (!coeffNonneg(Gp) || Gp.isZero()) return FAIL('B-prodLift', '下界因子 G_i 须在 R_+ 上系数非负');
        if (!samePoly(Fp, Gp.add(Dp))) return FAIL('B-prodLift', 'F_i ≠ G_i + D_i');
        const dr = checkNode(f.dCert, Dp, ctx, false, depth + 1);
        if (!dr.ok) return dr;
        prodF = prodF.mul(Fp);
        prodG = prodG.mul(Gp);
      }
      const expected = prodF.sub(Rp);
      if (!samePoly(claim, expected) && !positiveMultiple(claim, expected)) return FAIL('B-prodLift', '乘积放缩原式不匹配');
      const lifted = prodG.sub(Rp);
      return checkNode(node.child, lifted, ctx, strict, depth + 1);
    }
    case 'cyc4PairSq': {
      if (ctx.domain !== 'R_+' || ctx.vars.length !== 4) return FAIL('B-cyc4', 'cyc4PairSq 仅适用于四元正域');
      const terms = []; flatTerms(ctx.ast, 1, terms);
      const pairs = [];
      let constVal = Q0;
      for (const t of terms) {
        const nd = stripNode(t.node);
        const cp = astPoly(nd, ctx.vars);
        if (cp && cp.deg() === 0) { constVal = constVal.add(t.sign > 0 ? cp.get([0,0,0,0]) : cp.get([0,0,0,0]).neg()); continue; }
        if (t.sign < 0 || nd.type !== 'bin' || nd.op !== '^') return FAIL('B-cyc4', '项结构须为正平方');
        const er = stripNode(nd.r);
        if (!er || er.type !== 'num' || er.v !== '2') return FAIL('B-cyc4', '指数须为 2');
        const base = stripNode(nd.l);
        if (!base || base.type !== 'bin' || base.op !== '/') return FAIL('B-cyc4', '底数须为分式');
        const np = astPoly(base.l, ctx.vars), dp = astPoly(base.r, ctx.vars);
        if (!np || !dp) return FAIL('B-cyc4', '分子分母解析失败');
        let fi = -1, fj = -1;
        for (let i = 0; i < 4; i++) if (samePoly(np, Poly.var(4, i))) { fi = i; break; }
        if (fi < 0) return FAIL('B-cyc4', '分子须为单变量');
        for (let j = 0; j < 4; j++) if (j !== fi && samePoly(dp, Poly.var(4, fi).add(Poly.var(4, j)))) { fj = j; break; }
        if (fj < 0) return FAIL('B-cyc4', '分母须为 x_i + x_j');
        pairs.push([fi, fj]);
      }
      if (pairs.length !== 4) return FAIL('B-cyc4', '缺少完整四项轮换');
      const mp = new Map(pairs);
      const cyc = [0];
      for (let k = 1; k < 4; k++) cyc.push(mp.get(cyc[k - 1]));
      if (new Set(cyc).size !== 4 || mp.get(cyc[3]) !== 0) return FAIL('B-cyc4', '四项未构成 4-轮换');
      const cmp = constVal.cmp(new Q(-1n));
      if (strict ? cmp <= 0 : cmp < 0) return FAIL('B-cyc4', '下界常数超过 1');
      return OK();
    }
    case 'cyc4DiffTitu': {
      if (ctx.domain !== 'R_+' || ctx.vars.length !== 4) return FAIL('B-cyc4', 'cyc4DiffTitu 仅适用于四元正域');
      const terms = []; flatTerms(ctx.ast, 1, terms);
      const triples = [];
      let constVal = Q0;
      for (const t of terms) {
        const nd = stripNode(t.node);
        const cp = astPoly(nd, ctx.vars);
        if (cp && cp.deg() === 0) { constVal = constVal.add(t.sign > 0 ? cp.get([0,0,0,0]) : cp.get([0,0,0,0]).neg()); continue; }
        if (t.sign < 0 || nd.type !== 'bin' || nd.op !== '/') return FAIL('B-cyc4', '项须为正分式');
        const np = astPoly(nd.l, ctx.vars), dp = astPoly(nd.r, ctx.vars);
        if (!np || !dp) return FAIL('B-cyc4', '分子分母解析失败');
        let hit = null;
        for (let i = 0; i < 4 && !hit; i++) {
          for (let j = 0; j < 4 && !hit; j++) {
            if (j === i || !samePoly(np, Poly.var(4, i).sub(Poly.var(4, j)))) continue;
            for (let k = 0; k < 4; k++) {
              if (k !== i && k !== j && samePoly(dp, Poly.var(4, j).add(Poly.var(4, k)))) { hit = [i, j, k]; break; }
            }
          }
        }
        if (!hit) return FAIL('B-cyc4', '差商结构不匹配 (x_i-x_j)/(x_j+x_k)');
        triples.push(hit);
      }
      if (triples.length !== 4) return FAIL('B-cyc4', '缺少完整四项轮换');
      const nextM = new Map(triples.map(x => [x[0], x[1]]));
      const cyc = [0];
      for (let m = 1; m < 4; m++) cyc.push(nextM.get(cyc[m - 1]));
      if (new Set(cyc).size !== 4 || nextM.get(cyc[3]) !== 0 || !triples.every(([i, j, k]) => nextM.get(j) === k)) {
        return FAIL('B-cyc4', '四项未构成严格 4-轮换');
      }
      if (strict ? constVal.sign() <= 0 : constVal.sign() < 0) return FAIL('B-cyc4', '常数项为负');
      return OK();
    }
    case 'cyc4Prod1Titu': {
      if (ctx.domain !== 'R_+' || ctx.vars.length !== 4) return FAIL('B-cyc4', 'cyc4Prod1Titu 仅适用于四元正域');
      const one4 = Poly.constant(4, Q1);
      const prod4 = Poly.mono(4, [1, 1, 1, 1], Q1).sub(one4);
      const hasEq = (ctx.cons || []).some(c => c.type === 'eq' && c.P && (positiveMultiple(c.P, prod4) || positiveMultiple(c.P, prod4.neg())));
      if (!hasEq) return FAIL('B-cyc4', '缺少 abcd = 1 等式约束');
      const sum4 = Poly.var(4, 0).add(Poly.var(4, 1)).add(Poly.var(4, 2)).add(Poly.var(4, 3));
      const terms = []; flatTerms(ctx.ast, 1, terms);
      const seen = new Set();
      let constVal = Q0;
      for (const t of terms) {
        const nd = stripNode(t.node);
        const cp = astPoly(nd, ctx.vars);
        if (cp && cp.deg() === 0) { constVal = constVal.add(t.sign > 0 ? cp.get([0,0,0,0]) : cp.get([0,0,0,0]).neg()); continue; }
        if (t.sign < 0 || nd.type !== 'bin' || nd.op !== '/') return FAIL('B-cyc4', '项须为正分式');
        const np = astPoly(nd.l, ctx.vars), dp = astPoly(nd.r, ctx.vars);
        if (!np || !dp || !samePoly(np, one4)) return FAIL('B-cyc4', '分子须为 1');
        let fi = -1;
        for (let i = 0; i < 4; i++) {
          const xi = Poly.var(4, i);
          if (samePoly(dp, xi.pow(3).mul(sum4.sub(xi)))) { fi = i; break; }
        }
        if (fi < 0 || seen.has(fi)) return FAIL('B-cyc4', '分母结构不匹配 x_i^3*(S - x_i)');
        seen.add(fi);
      }
      if (seen.size !== 4) return FAIL('B-cyc4', '缺少完整四项');
      const cmp = constVal.cmp(new Q(-4n, 3n));
      if (strict ? cmp <= 0 : cmp < 0) return FAIL('B-cyc4', '下界常数超过 4/3');
      return OK();
    }
    case 'csFracUpper': {
      // C - Σ 1/(x_i^2 + (S - x_i)) >= 0 在 Σ x_i = n (x_i > 0) 上
      // 由 (1 + S - x_i)(x_i^2 + S - x_i) - S^2 = (x_i - 1)^2 (S - x_i) >= 0 得 Σ LHS <= (n + (n-1)n)/n^2 = 1
      if (ctx.domain !== 'R_+') return FAIL('B-csFrac', '仅在 R_+ 域成立');
      const n = ctx.vars.length;
      if (n < 3 || n > 6) return FAIL('B-csFrac', '仅支持 3–6 元');
      let sumP = new Poly(n);
      for (let i = 0; i < n; i++) sumP = sumP.add(Poly.var(n, i));
      const eqTarget = sumP.sub(Poly.constant(n, new Q(BigInt(n), 1n)));
      const hasEq = (ctx.cons || []).some(c => c.type === 'eq' && c.P && (positiveMultiple(c.P, eqTarget) || positiveMultiple(c.P, eqTarget.neg())));
      if (!hasEq) return FAIL('B-csFrac', '缺少等式约束 Σ x_i = n');
      const terms = []; flatTerms(ctx.ast, 1, terms);
      if (!terms || !terms.length) return FAIL('B-csFrac', '无法展平目标式');
      const seen = new Set();
      let constVal = Q0;
      for (const t of terms) {
        const nd = stripNode(t.node);
        const cpConst = astPoly(nd, ctx.vars);
        if (cpConst && cpConst.deg() === 0) {
          const v = cpConst.get(new Array(n).fill(0));
          constVal = constVal.add(t.sign > 0 ? v : v.neg());
          continue;
        }
        if (nd.type === 'bin' && nd.op === '/') {
          if (t.sign > 0) return FAIL('B-csFrac', '分式项符号须为负');
          const np = astPoly(nd.l, ctx.vars), dp = astPoly(nd.r, ctx.vars);
          if (!np || !dp || !samePoly(np, Poly.constant(n, Q1))) return FAIL('B-csFrac', '分子须为 1');
          let fi = -1;
          for (let i = 0; i < n; i++) {
            const xi = Poly.var(n, i);
            const targetD = xi.mul(xi).add(sumP.sub(xi));
            if (samePoly(dp, targetD)) { fi = i; break; }
          }
          if (fi < 0 || seen.has(fi)) return FAIL('B-csFrac', '分母结构不匹配 x_i^2 + (S - x_i)');
          seen.add(fi);
        } else {
          const cp = astPoly(nd, ctx.vars);
          if (!cp || cp.deg() !== 0) return FAIL('B-csFrac', '含非法非分式项');
          const v = cp.get(new Array(n).fill(0));
          constVal = constVal.add(t.sign > 0 ? v : v.neg());
        }
      }
      if (seen.size !== n) return FAIL('B-csFrac', '缺少完整轮换分式项');
      const cmp = constVal.cmp(Q1);
      if (strict ? cmp <= 0 : cmp < 0) return FAIL('B-csFrac', '右端常数小于上界 1');
      return OK();
    }
    case 'ineqMod': {
      // 广义不等式 S-过程：claim ≡ base + Σ Q_i · g_i（或正有理倍），g_i 来自 ctx.cons，
      // Q_i 为正有理常数、平方乘子 c·S²（任意实数域有效）或 R_+ 域系数全非负多项式
      if (!claim) return FAIL('B-ineqMod', '缺少目标式');
      const terms = node.terms || [];
      if (!terms.length) return FAIL('B-ineqMod', 'S-过程约束项为空');
      const base = node.childGoal ? polyOfSpec(node.childGoal) : new Poly(claim.n);
      if (!base) return FAIL('B-ineqMod', 'S-过程子目标式无效');
      let acc = base;
      for (const t of terms) {
        const Gp = polyOfSpec(t.g);
        if (!Gp || Gp.isZero()) return FAIL('B-ineqMod', 'S-过程约束多项式无效');
        const hasG = (ctx.cons || []).some(c => c.type === 'ineq' && c.P && positiveMultiple(Gp, c.P));
        if (!hasG) return FAIL('B-ineqMod', '引用的不等式约束未在前提中声明');
        let Qp = null;
        if (t.sq) {
          const S = polyOfSpec(t.sq);
          const c = t.c != null ? q(t.c) : Q1;
          if (!S || c.sign() <= 0) return FAIL('B-ineqMod', '平方乘子非法');
          Qp = S.mul(S).scale(c);
        } else if (t.mul) {
          Qp = polyOfSpec(t.mul);
          if (!Qp || Qp.isZero()) return FAIL('B-ineqMod', '多项式乘子无效');
          if (Qp.deg() === 0) {
            if (Qp.get(new Array(claim.n).fill(0)).sign() <= 0) return FAIL('B-ineqMod', '常数乘子非正');
          } else {
            if (ctx.domain !== 'R_+' || !coeffNonneg(Qp)) return FAIL('B-ineqMod', '非平方多项式乘子仅允许在 R_+ 域且系数全非负');
          }
        } else return FAIL('B-ineqMod', 'S-过程项缺少乘子');
        acc = acc.add(Qp.mul(Gp));
      }
      if (!samePoly(acc, claim) && !positiveMultiple(acc, claim)) return FAIL('B-ineqMod', 'S-过程恒等式与目标式不匹配');
      if (base.isZero()) {
        if (strict) return FAIL('B-strict', 'S-过程缺少严格性见证');
        return OK();
      }
      return checkNode(node.child, base, ctx, strict, depth + 1);
    }
    case 'wsos': {
      // 加权平方和：Σ c_i·m_i·P_i²，m_i 为系数非负单项式（在 R_+ 上非负）
      if (!claim) return FAIL('B-wsos', '缺少目标式');
      const terms = node.terms || [];
      if (!terms.length) return FAIL('B-wsos', '加权平方项为空');
      let acc = new Poly(claim.n);
      for (const t of terms) {
        const P = polyOfSpec(t.P);
        const e = Array.isArray(t.e) ? t.e : [];
        if (e.length !== claim.n) return FAIL('B-wsos', '乘子单项式维数不一致');
        const coef = t.c != null ? q(t.c) : Q1;
        if (coef.sign() < 0) return FAIL('B-wsos', '加权系数为负');
        if (ctx.domain !== 'R_+' && e.some(x => x % 2 !== 0)) return FAIL('B-domain', '实数域上加权平方和仅允许全偶次单项式权');
        const mono = monoPoly(claim.n, e);
        acc = acc.add(mono.mul(P.mul(P)).scale(coef));
      }
      if (!samePoly(acc, claim) && !positiveMultiple(acc, claim)) return FAIL('B-wsos', '加权平方和与原式不恒等');
      if (strict) return FAIL('B-strict', '加权平方和未给出取等点排除见证');
      return OK();
    }
    case 'combine': {
      // 非负线性组合：G·W ≡ Σ c_i·H_i（可模等式约束），W 在可行域严格为正，H_i ≥ 0
      if (!claim) return FAIL('B-combine', '缺少目标式');
      const Wp = polyOfSpec(node.W);
      if (!Wp || Wp.isZero()) return FAIL('B-combine', '组合权 W 退化');
      const terms = node.terms || [];
      if (!terms.length) return FAIL('B-combine', '组合项为空');
      let acc = new Poly(claim.n), posCoef = false, hasStrictTerm = false;
      for (const t of terms) {
        const coef = q(t.coef != null ? t.coef : '1');
        if (coef.sign() < 0) return FAIL('B-combine', '组合系数为负');
        if (coef.sign() > 0) posCoef = true;
        let g;
        try { g = polyOfSpec(t.goal); } catch (e) { return FAIL('B-combine', '子目标式无法还原'); }
        const sub = checkNode(t.cert, g, ctx, false, depth + 1);
        if (!sub.ok) return FAIL('B-combine', '子证书未通过：' + sub.code);
        if (strict && coef.sign() > 0 && !hasStrictTerm) {
          const subS = checkNode(t.cert, g, ctx, true, depth + 1);
          if (subS.ok) hasStrictTerm = true;
        }
        acc = acc.add(g.scale(coef));
      }
      if (!posCoef) return FAIL('B-combine', '组合系数全为零');
      if (strict && !hasStrictTerm) return FAIL('B-strict', '线性组合中无严格正子项，无法排除取等');
      if (!strictPositiveOnFeasible(Wp, ctx)) return FAIL('B-combine', '组合权 W 未能证明在可行域上严格为正');
      const diff = claim.mul(Wp).sub(acc);
      if (!diff.isZero() && !ctx.cons.some(c => c.type === 'eq' && dividesBy(diff, c.P))) return FAIL('B-combine', '组合恒等式不成立');
      return OK();
    }
    case 'absTri': return checkAbsTriangle(node, ctx, strict, depth);
    case 'absSplit': {
      // 绝对值拆分：R̄ = Σ R_i，且每个 R_i ± E_i ≥ 0 ⇒ Σ|E_i| ≤ R̄
      const pairs = (node.pairs || []).map(p => ({ E: polyOfSpec(p.e), R: polyOfSpec(p.r) }));
      if (!pairs.length) return FAIL('B-abs', '绝对值拆分项为空');
      const ast = ctx.ast;
      if (!ast) return FAIL('B-abs', '缺少原始目标 AST');
      const flat = (n, sign, acc) => {
        const x = stripNode(n);
        if (!x) return acc;
        if (x.type === 'bin' && x.op === '+') { flat(x.l, sign, acc); flat(x.r, sign, acc); return acc; }
        if (x.type === 'bin' && x.op === '-') { flat(x.l, sign, acc); flat(x.r, -sign, acc); return acc; }
        if (x.type === 'neg') { flat(x.a, -sign, acc); return acc; }
        if (x.type === 'call' && x.fn === 'abs') { acc.abs.push({ sign, arg: x.args[0] }); return acc; }
        acc.poly.push({ sign, node: x });
        return acc;
      };
      const F = flat(ast, 1, { abs: [], poly: [] });
      if (!F.abs.length || F.abs.length !== pairs.length) return FAIL('B-abs', '绝对值项数与证书不一致');
      if (F.abs.some(a => a.sign > 0)) return FAIL('B-abs', '绝对值项必须带负号（标准形 R − Σ|E_i|）');
      const Es = F.abs.map(a => astPoly(a.arg, ctx.vars));
      if (Es.some(x => !x)) return FAIL('B-abs', '绝对值参数不是多项式');
      let Psum = new Poly(ctx.vars.length);
      for (const p of F.poly) {
        const P = astPoly(p.node, ctx.vars);
        if (!P) return FAIL('B-abs', '右端不是多项式');
        Psum = Psum.add(P.scale(new Q(B(p.sign))));
      }
      let Rsum = new Poly(ctx.vars.length);
      for (const pr of pairs) Rsum = Rsum.add(pr.R);
      if (!samePoly(Psum, Rsum)) return FAIL('B-abs', '右端多项式与 ΣR_i 不恒等');
      const used = new Array(Es.length).fill(false);
      for (const pr of pairs) {
        let hit = -1;
        for (let i = 0; i < Es.length; i++) {
          if (used[i]) continue;
          if (samePoly(Es[i], pr.E) || samePoly(Es[i].neg(), pr.E)) { hit = i; break; }
        }
        if (hit < 0) return FAIL('B-abs', '证书中的 |E_i| 与目标式不匹配');
        used[hit] = true;
        if (!symbolicallyNonneg(pr.R.add(pr.E), ctx, false)) return FAIL('B-abs', 'R_i + E_i 非负性未获符号认证');
        if (!symbolicallyNonneg(pr.R.sub(pr.E), ctx, false)) return FAIL('B-abs', 'R_i − E_i 非负性未获符号认证');
      }
      if (strict) {
        const hasStrictPair = pairs.some(pr => symbolicallyNonneg(pr.R.add(pr.E), ctx, true) && symbolicallyNonneg(pr.R.sub(pr.E), ctx, true));
        if (!hasStrictPair) return FAIL('B-strict', '绝对值拆分未给出严格大于见证');
      }
      return OK();
    }
    case 'uvw': {
      if (ctx.vars.length !== 3) return FAIL('B-uvw', 'uvw 归约仅适用于三元');
      const p0 = q(node.p0 || '1');
      const sumK = sumConstraintValue(ctx);
      if (sumK) { if (p0.cmp(sumK) !== 0) return FAIL('B-uvw', 'p0 与约束 a+b+c=k 不一致'); }
      else {
        const D = claim.deg();
        if (!isHomogeneous(claim, D)) return FAIL('B-uvw', '非齐次且无和约束：p=1 归一化不成立');
        if (p0.cmp(Q1) !== 0) return FAIL('B-uvw', '齐次归一化只允许 p0=1');
      }
      const F = FmapOf(node.F);
      const id = uvwIdentity(claim, F, p0);
      if (!id.ok) return FAIL('B-uvw', id.reason);
      const rD = rDegOf(F);
      if (rD > 2) return FAIL('B-uvw', 'F 关于 r 次数过高');
      const qmax = p0.mul(p0).div(3);
      const F0 = coeffQ(F, 0), F1 = coeffQ(F, 1), F2 = coeffQ(F, 2);
      const chkQ = (c, ws) => (!c.length ? { ok: true, strict: false } : bernUni(scaleTo01(c, qmax), ws));
      if (rD === 0) {
        if (!chkQ(F0, strict).ok) return FAIL('B-uvw', 'F(q) 在 [0,p²/3] 上非负性不成立');
        return OK();
      }
      if (rD === 1) {
        const plus = chkQ(F1, false), minus = chkQ(F1.map(x => x.neg()), false);
        if (!plus.ok && !minus.ok) return FAIL('B-uvw', 'F 关于 r 的系数在 q 区间内变号，uvw 归约失效');
      } else {
        const concave = chkQ(F2.map(x => x.neg()), false);
        if (!concave.ok) {
          const convex = chkQ(F2, true);
          if (!convex.ok) return FAIL('B-uvw', 'F 关于 r 既非凹也非严格凸');
          const Gc = upolySub(upolyMul(upolyScale(F0, 4), F2), upolyMul(F1, F1));
          if (!chkQ(Gc, false).ok) return FAIL('B-uvw', '4F0F2−F1² 非负性不成立');
          if (strict) return FAIL('B-strict', 'uvw 顶点情形未给出取等排除见证');
          return OK();
        }
      }
      // 端点 b=c（对称式：另一个端点与之同值）
      if (!isSym3(claim)) return FAIL('B-uvw', 'pqr 归约要求目标式对称');
      const half = p0.div(2);
      const subs = [Poly.constant(1, p0).sub(Poly.var(1, 0).scale(new Q(B(2)))), Poly.var(1, 0), Poly.var(1, 0)];
      let g;
      try { g = claim.substitute(subs, 1); } catch (e) { return FAIL('B-uvw', 'b=c 代入失败'); }
      const gc = uniCoeffsOf(g);
      if (!gc) return FAIL('B-uvw', 'b=c 代入后不是单变量多项式');
      const c = bernUni(scaleTo01(gc, half), strict);
      if (!c.ok) return FAIL('B-uvw', 'b=c 端点多项式非负性不成立');
      if (strict && !c.strict) return FAIL('B-strict', '端点多项式非严格正');
      return OK();
    }
    case 'pqrcone': {
      if (ctx.vars.length !== 3) return FAIL('B-pqrcone', 'pqr 锥仅适用于三元');
      const p0 = q(node.p0 || '1');
      const sumK = sumConstraintValue(ctx);
      if (sumK && p0.cmp(sumK) !== 0) return FAIL('B-pqrcone', 'p0 与约束不一致');
      if (!sumK) {
        const D = claim.deg();
        if (!isHomogeneous(claim, D) || p0.cmp(Q1) !== 0) return FAIL('B-pqrcone', '非齐次且无和约束');
      }
      const F = FmapOf(node.F);
      const id = uvwIdentity(claim, F, p0);
      if (!id.ok) return FAIL('B-pqrcone', id.reason);
      const w = (node.w || []).map(x => q(x));
      if (w.length !== 5) return FAIL('B-pqrcone', '锥组合权重个数必须为 5');
      if (w.some(x => x.sign() < 0)) return FAIL('B-pqrcone', '出现负权重');
      const acc = new Map();
      const add = (bb, cc, c) => { if (c.isZero()) return; const key = bb + ',' + cc; acc.set(key, (acc.get(key) || Q0).add(c)); };
      add(0, 0, p0.mul(p0).mul(w[0])); add(1, 0, q('-3').mul(w[0]));
      add(1, 0, p0.mul(w[1])); add(0, 1, q('-9').mul(w[1]));
      add(2, 0, w[2]); add(0, 1, p0.mul(q('-3')).mul(w[2]));
      add(0, 0, p0.pow(3).mul(w[3])); add(0, 1, q('-27').mul(w[3]));
      add(0, 0, w[4]);
      const keys = new Set([...acc.keys(), ...F.keys()]);
      for (const key of keys) {
        const a = acc.get(key) || Q0, b = F.get(key) || Q0;
        if (a.cmp(b) !== 0) return FAIL('B-pqrcone', 'F 不是锥不等式的非负有理组合');
      }
      if (strict) return FAIL('B-strict', 'pqr 锥未给出取等排除见证');
      return OK();
    }
    case 'sosdiff': {
      if (ctx.vars.length !== 3) return FAIL('B-sosdiff', 'SOS 差分形仅适用于三元');
      const Sa = polyOfSpec(node.Sa);
      if (Sa.n !== 3) return FAIL('B-sosdiff', 'S_a 变量数不符');
      const Sb = permuteP(Sa, [1, 2, 0]), Sc = permuteP(Sa, [2, 0, 1]);
      const bc = Poly.var(3, 1).sub(Poly.var(3, 2)).pow(2);
      const ca = Poly.var(3, 2).sub(Poly.var(3, 0)).pow(2);
      const ab = Poly.var(3, 0).sub(Poly.var(3, 1)).pow(2);
      const S = Sa.mul(bc).add(Sb.mul(ca)).add(Sc.mul(ab));
      if (!samePoly(S, claim)) return FAIL('B-sosdiff', 'S_a(b−c)²+S_b(c−a)²+S_c(a−b)² 与原式不逐项相等');
      const cn = (P) => !P.isZero() && coeffNonneg(P);
      const all = cn(Sa) && cn(Sb) && cn(Sc);
      const symCrit = !all && isSym3(claim) && cn(Sb) && coeffNonneg(Sa.add(Sb)) && coeffNonneg(Sb.add(Sc));
      if (!all && !symCrit) return FAIL('B-sosdiff', 'S.O.S 判别法的系数条件不满足');
      if (strict) return FAIL('B-strict', 'SOS 差分形未给出取等排除见证');
      return OK();
    }
    case 'cycsos': {
      if (ctx.vars.length !== 3) return FAIL('B-cycsos', '轮换配方仅适用于三元');
      const coef = q(node.coef || '1');
      if (coef.sign() <= 0) return FAIL('B-cycsos', '平方和系数必须为正');
      const qp = polyOfSpec(node.q);
      const qa = qp, qb = permuteP(qp, [1, 2, 0]), qc = permuteP(qp, [2, 0, 1]);
      const S = qa.mul(qa).add(qb.mul(qb)).add(qc.mul(qc)).scale(coef);
      if (!samePoly(S, claim)) return FAIL('B-cycsos', 'k·Σ_cyc q² 与原式不逐项相等');
      if (strict) return FAIL('B-strict', '轮换平方和未给出取等排除见证');
      return OK();
    }
    case 'titu': {
      // 完全独立于引擎的通分口径：直接从内核解析的目标式里取出正/负分式项与其余项，
      // 逐项核验 A_i²/B_i 与原正分式等价，支持有理右端 R / Rden（Rden > 0），再核验 Rden·(ΣA)² − R·ΣB ≥ 0。
      const vars = ctx.vars;
      const eqCons0 = ctx.cons.filter(c => c.type === 'eq');
      const eqMod0 = (P, Q) => {
        if (samePoly(P, Q)) return true;
        const diff = P.sub(Q);
        return diff.isZero() || eqCons0.some(c => dividesBy(diff, c.P));
      };
      if (!ctx.ast) {
        // 代换子目标（如倒数代换后）无原始语法树时，直接按通分分子与 claim 做精确多项式恒等核验
        if (!claim) return FAIL('B-titu', '缺少目标多项式');
        const As = (node.As || []).map(polyOfSpec), Bs = (node.Bs || []).map(polyOfSpec);
        if (As.length < 2 || As.length !== Bs.length) return FAIL('B-titu', '分式项个数非法');
        const R = polyOfSpec(node.R);
        const Rden = node.Rden ? polyOfSpec(node.Rden) : Poly.constant(vars.length, Q1);
        if (!R || !Rden || Rden.isZero()) return FAIL('B-titu', '右端分母退化');
        if (!(ctx.domain === 'R_+' && coeffNonneg(Rden)) && !symbolicallyNonneg(Rden, ctx, true)) return FAIL('B-titu', '右端分母 Rden 未通过正性核验');
        for (let i = 0; i < As.length; i++) {
          if (!As[i] || !Bs[i] || Bs[i].isZero()) return FAIL('B-titu', `第 ${i + 1} 个分式的 B_i 退化`);
          if (!(ctx.domain === 'R_+' && coeffNonneg(Bs[i])) && !symbolicallyNonneg(Bs[i], ctx, false)) return FAIL('B-titu', `第 ${i + 1} 个分式的 B_i 未通过非负核验`);
        }
        // 通分分子：Rden · Σ_i (A_i² · ∏_{j≠i} B_j) − R · ∏_j B_j ≡ claim（允许正有理倍或模等式）
        let prodB = Poly.constant(vars.length, Q1);
        for (const B of Bs) prodB = prodB.mul(B);
        let sumNum = new Poly(vars.length);
        for (let i = 0; i < As.length; i++) {
          let other = Poly.constant(vars.length, Q1);
          for (let j = 0; j < Bs.length; j++) if (j !== i) other = other.mul(Bs[j]);
          sumNum = sumNum.add(As[i].mul(As[i]).mul(other));
        }
        const cleared = Rden.mul(sumNum).sub(R.mul(prodB));
        let okMatch = eqMod0(cleared, claim);
        if (!okMatch && cleared.m.size === claim.m.size && cleared.m.size > 0) {
          const [k0, v0] = claim.m.entries().next().value;
          const cv = cleared.m.get(k0);
          if (cv && !cv.isZero()) {
            const ratio = cv.div(v0);
            if (ratio.sign() > 0 && samePoly(cleared, claim.scale(ratio))) okMatch = true;
          }
        }
        if (!okMatch) return FAIL('B-titu', '子目标通分分子与 Titu 分式和不一致');
        const sumA = As.reduce((a, b) => a.add(b), new Poly(vars.length));
        const sumB = Bs.reduce((a, b) => a.add(b), new Poly(vars.length));
        if (sumB.isZero()) return FAIL('B-titu', 'ΣB_i 恒为零');
        const T = Rden.mul(sumA.mul(sumA)).sub(R.mul(sumB));
        return checkNode(node.child, T, ctx, strict, depth + 1);
      }
      const terms = termListOf(ctx);
      const fracs = [], negFracs = [], restT = [];
      for (const t of terms) {
        const nd = stripNode(t.node);
        if (nd.type === 'bin' && nd.op === '/') {
          const denP = astPoly(stripNode(nd.r), vars);
          if (denP && denP.deg() > 0) {
            const numP = astPoly(stripNode(nd.l), vars);
            if (!numP) return FAIL('B-titu', '分式分子不是多项式');
            if (t.sign < 0) negFracs.push({ N: numP, D: denP });
            else fracs.push({ N: numP, D: denP });
            continue;
          }
        }
        const Pp = astPoly(t.node, vars);
        if (!Pp) return FAIL('B-titu', '非分式项不是多项式');
        restT.push(t.sign < 0 ? Pp.neg() : Pp);
      }
      if (fracs.length < 2) return FAIL('B-titu', '目标式中可变分母的分式项少于两项');
      const As = (node.As || []).map(polyOfSpec), Bs = (node.Bs || []).map(polyOfSpec);
      if (As.length !== fracs.length || Bs.length !== fracs.length) return FAIL('B-titu', '分式项个数与候选证据不一致');
      const eqCons = ctx.cons.filter(c => c.type === 'eq');
      const eqMod = (P, Q) => {
        if (samePoly(P, Q)) return true;
        const diff = P.sub(Q);
        return diff.isZero() || eqCons.some(c => dividesBy(diff, c.P));
      };
      for (let i = 0; i < fracs.length; i++) {
        if (!As[i] || !Bs[i] || Bs[i].isZero()) return FAIL('B-titu', `第 ${i + 1} 个分式的 B_i 退化`);
        if (!(ctx.domain === 'R_+' && coeffNonneg(Bs[i])) && !symbolicallyNonneg(Bs[i], ctx, false)) return FAIL('B-titu', `第 ${i + 1} 个分式的 B_i 在当前定义域未通过非负核验（需 B_i>0）`);
        const lhs = As[i].mul(As[i]).mul(fracs[i].D);
        const rhs = fracs[i].N.mul(Bs[i]);
        // 允许在等式约束流形上相等（如 a+b+c=1 时 1−a ≡ b+c），差值须被等式严格整除
        if (!eqMod(lhs, rhs)) return FAIL('B-titu', `第 ${i + 1} 个分式项与 A_i²/B_i 不等价`);
      }
      const R = polyOfSpec(node.R);
      const Rden = node.Rden ? polyOfSpec(node.Rden) : Poly.constant(vars.length, Q1);
      if (!R || !Rden || Rden.isZero()) return FAIL('B-titu', '右端分母退化');
      if (!(ctx.domain === 'R_+' && coeffNonneg(Rden)) && !symbolicallyNonneg(Rden, ctx, true)) return FAIL('B-titu', '右端分母 Rden 在当前定义域未通过正性核验');
      let leftNonFrac = new Poly(vars.length);
      for (const Pp of restT) leftNonFrac = leftNonFrac.add(Pp);
      let expNum = leftNonFrac.neg(), expDen = Poly.constant(vars.length, Q1);
      for (const nf of negFracs) {
        if (nf.D.isZero()) return FAIL('B-titu', '负分式分母为零');
        if (!(ctx.domain === 'R_+' && coeffNonneg(nf.D)) && !symbolicallyNonneg(nf.D, ctx, false)) return FAIL('B-titu', '负分式分母在当前定义域未通过正性核验');
        expNum = expNum.mul(nf.D).add(nf.N.mul(expDen));
        expDen = expDen.mul(nf.D);
      }
      if (!eqMod(R.mul(expDen), expNum.mul(Rden))) return FAIL('B-titu', '右端有理式与候选证据 R/Rden 不一致');
      const sumA = As.reduce((a, b) => a.add(b), new Poly(vars.length));
      const sumB = Bs.reduce((a, b) => a.add(b), new Poly(vars.length));
      if (sumB.isZero()) return FAIL('B-titu', 'ΣB_i 恒为零');
      const T = Rden.mul(sumA.mul(sumA)).sub(R.mul(sumB));
      return checkNode(node.child, T, ctx, strict, depth + 1);
    }
    case 'bw': {
      if (ctx.vars.length !== 3) return FAIL('B-bw', 'Buffalo Way 仅适用于三元');
      if (ctx.domain !== 'R_+') return FAIL('B-domain', 'Buffalo Way 差量代换仅适用于非负变量域');
      const D = claim.deg();
      if (!isHomogeneous(claim, D)) return FAIL('B-bw', '非齐次式不适用标准 BW 差量代换');
      const cyclic = (() => { try { return cyclicInvariant(claim, 3); } catch (e) { return false; } })();
      const needOrders = cyclic ? 2 : 6;
      const branches = node.branches || [];
      if (branches.length !== needOrders) return FAIL('B-bw', cyclic ? '轮换式必须覆盖 a 最小的两个分支' : '非对称式必须覆盖全部 6 个全序分支');
      const seenOrders = new Set();
      let minVar0 = null;
      for (const br of branches) {
        const order = br.order;
        if (!Array.isArray(order) || order.length !== 3 || new Set(order).size !== 3 || order.some(x => x < 0 || x > 2)) return FAIL('B-bw', '分支排序不是合法三元置换');
        const okey = order.join(',');
        if (seenOrders.has(okey)) return FAIL('B-bw', '分支排序存在重复置换，未完整覆盖所有序分支');
        seenOrders.add(okey);
        if (cyclic) {
          if (minVar0 === null) minVar0 = order[0];
          else if (order[0] !== minVar0) return FAIL('B-bw', '轮换式两个分支须共享同一最小元以覆盖全部序情形');
        }
        const S = Poly.var(3, 0), U = Poly.var(3, 1), V = Poly.var(3, 2);
        const subs = new Array(3);
        subs[order[0]] = S; subs[order[1]] = S.add(U); subs[order[2]] = S.add(U).add(V);
        let Q;
        try { Q = claim.substitute(subs, 3); } catch (e) { return FAIL('B-bw', '差量代换展开失败'); }
        const ctx2 = {
          vars: ['s', 'u', 'v'], domain: 'R_+', rat: null, ast: null,
          cons: [
            { type: 'ineq', P: Poly.var(3, 0), strict: false },
            { type: 'ineq', P: Poly.var(3, 1), strict: false },
            { type: 'ineq', P: Poly.var(3, 2), strict: false }
          ]
        };
        const rr = checkNode(br.child, Q, ctx2, strict, depth + 1);
        if (!rr.ok) return rr;
      }
      return OK();
    }
    case 'ordered': {
      const n = ctx.vars.length;
      if (n < 2 || n > 6) return FAIL('B-ordered', '有序差量代换仅适用于 2–6 元');
      const order = node.order;
      if (!Array.isArray(order) || order.length !== n || new Set(order).size !== n) return FAIL('B-ordered', '排序不是变量置换');
      // 排序依据：相邻变量的差必须由约束直接给出
      for (let k = 0; k + 1 < n; k++) {
        const d = Poly.var(n, order[k]).sub(Poly.var(n, order[k + 1]));
        if (!justifyNonneg(d, ctx)) return FAIL('B-ordered', `缺少 ${ctx.vars[order[k]]} ≥ ${ctx.vars[order[k + 1]]} 的约束`);
      }
      const subs = new Array(n);
      for (let k = 0; k < n; k++) {
        const poly = new Poly(n);
        for (let m = k; m < n; m++) { const e = new Array(n).fill(0); e[m] = 1; poly.m.set(e.join(','), Q1); }
        subs[order[k]] = poly;
      }
      let S;
      try { S = claim.substitute(subs, n); } catch (e) { return FAIL('B-ordered', '差量代换展开失败'); }
      let usesSmallest = false;
      for (const kk of S.m.keys()) if (Number(kk.split(',')[n - 1]) > 0) { usesSmallest = true; break; }
      const smallestIdx = order[n - 1];
      let smallestStrict = false;
      if (usesSmallest) {
        const just = justifyNonneg(Poly.var(n, smallestIdx), ctx);
        if (!just) return FAIL('B-ordered', '最小元未声明非负，但结论式依赖它');
        smallestStrict = just.strict;
      }
      if (!coeffNonneg(S)) {
        if (node.child) {
          const disp = ['u', 'v', 'w', 'z', 's', 't'].slice(0, n);
          const subCons = disp.map((v, i) => ({ type: 'ineq', P: Poly.var(n, i), strict: false }));
          return checkNode(node.child, S, { ...ctx, vars: disp, domain: 'R_+', cons: subCons }, strict, depth + 1);
        }
        return FAIL('B-ordered', '差量代换后存在负系数');
      }
      if (strict) {
        const sv = new Set();
        for (let i = 0; i < n; i++) {
          const e = new Array(n).fill(0); e[i] = 1;
          const just = i === n - 1 ? (usesSmallest ? { strict: smallestStrict } : null) : justifyNonneg(Poly.var(n, order[i]).sub(Poly.var(n, order[i + 1])), ctx);
          if (just && just.strict) sv.add(i);
        }
        if (!coeffPosWitness(S, sv)) return FAIL('B-strict', '差量代换后没有严格正单项式见证');
      }
      return OK();
    }
    case 'chain': {
      const parts = node.parts || [];
      if (parts.length < 2) return FAIL('B-chain', '链式拆分至少需要两个子目标');
      const vars = ctx.vars;
      const polyOf = (s) => { try { return toPoly(parse(s, 'poly'), vars); } catch (e) { return null; } };
      const rel = (ctx.ir && ctx.ir.rawRelation) || '<=';
      const flip = rel === '<' || rel === '<=';
      const parsed = parts.map(p => ({ L: polyOf(p.lhs), R: polyOf(p.rhs), cert: p.cert }));
      if (parsed.some(x => !x.L || !x.R)) return FAIL('B-chain', '子目标无法解析为多项式');
      // 端点与拼接：L_0 ≡ 原式左端，R_last ≡ 原式右端，R_i ≡ L_{i+1}
      const L0 = polyOf(ctx.ir && ctx.ir.lhs), Rn = polyOf(ctx.ir && ctx.ir.rhs);
      if (!L0 || !Rn || !samePoly(parsed[0].L, L0) || !samePoly(parsed[parsed.length - 1].R, Rn)) {
        return FAIL('B-chain', '链式拆分的端点与原式不一致');
      }
      for (let i = 0; i + 1 < parsed.length; i++) {
        if (!samePoly(parsed[i].R, parsed[i + 1].L)) return FAIL('B-chain', '链式拆分的相邻段不连续');
      }
      for (const p of parsed) {
        if (p.L.n !== p.R.n) return FAIL('B-chain', '子目标不是同一变量集');
        const G = flip ? p.R.sub(p.L) : p.L.sub(p.R);
        const rr = checkNode(p.cert, G, ctx, strict, depth + 1);
        if (!rr.ok) return rr;
      }
      return OK();
    }
    case 'const': return FAIL('B-const', '常数证书由签发入口直接核验');
    case 'atan': return FAIL('B-const', 'atan 恒等证书由签发入口独立重放核验（含折叠分支前提）');
    case 'atanFold': return FAIL('B-const', 'atan 标量折叠节点由签发入口重算核验');
    case 'triPowerAmgm': {
      if (!ctx.ast || !ctx.vars || ctx.vars.length !== 3) return FAIL('B-triPow', '仅支持三元三角形高次分式');
      const vars = ctx.vars;
      const triOk = [0, 1, 2].every(i => {
        const j = (i + 1) % 3, l2 = (i + 2) % 3;
        const tri = Poly.var(3, j).add(Poly.var(3, l2)).sub(Poly.var(3, i));
        return (ctx.cons || []).some(c => c.type === 'ineq' && c.P && c.strict && positiveMultiple(c.P, tri));
      });
      if (!triOk) return FAIL('B-triPow', '缺少三条严格三角形边长约束 a+b-c, b+c-a, c+a-b > 0');
      const pow = Number(node.power);
      if (!Number.isInteger(pow) || pow < 1 || pow > 200) return FAIL('B-triPow', '幂次非法');
      const terms = flatTerms(ctx.ast, 1, []).filter(t => !(t.node.type === 'num' && parseFloat(t.node.v) === 0));
      const seen = new Set();
      let constNeg = Q0;
      const expectNum = (idx) => Poly.var(3, idx);
      const expectDen = (idx) => Poly.var(3, (idx + 1) % 3).add(Poly.var(3, (idx + 2) % 3)).sub(Poly.var(3, idx));
      for (const t of terms) {
        const nd = stripNode(t.node);
        if (t.sign < 0) {
          const cp = astPoly(nd, vars);
          if (!cp || cp.deg() !== 0) return FAIL('B-triPow', '负项必须为常数');
          constNeg = constNeg.add(cp.m.get('0,0,0') || Q0);
          continue;
        }
        if (!nd || nd.type !== 'bin' || nd.op !== '/') return FAIL('B-triPow', '正项必须为分式 a^m/(b+c-a)^m');
        const L = stripNode(nd.l), R = stripNode(nd.r);
        if (!L || !R || L.type !== 'bin' || L.op !== '^' || R.type !== 'bin' || R.op !== '^') return FAIL('B-triPow', '分子分母必须为幂次形式');
        const el = stripNode(L.r), er = stripNode(R.r);
        if (!el || !er || el.type !== 'num' || er.type !== 'num' || parseInt(el.v, 10) !== pow || parseInt(er.v, 10) !== pow) {
          return FAIL('B-triPow', '各分式幂次不一致');
        }
        const lp = astPoly(L.l, vars), rp = astPoly(R.l, vars);
        if (!lp || !rp) return FAIL('B-triPow', '分子分母底数无法解析');
        let matched = -1;
        for (let i = 0; i < 3; i++) {
          if (samePoly(lp, expectNum(i)) && samePoly(rp, expectDen(i))) { matched = i; break; }
        }
        if (matched < 0 || seen.has(matched)) return FAIL('B-triPow', '未匹配轮换三角形分式 a/(b+c-a)');
        seen.add(matched);
      }
      if (seen.size !== 3) return FAIL('B-triPow', '未覆盖全部三项轮换分式');
      const cmp = new Q(3n).cmp(constNeg);
      if (cmp < 0 || (strict && cmp === 0)) return FAIL('B-triPow', '右端常数超过 AM-GM 下界 3');
      return OK();
    }
        case 'radical': return checkRadical(node, ctx, strict, depth);
    case 'sqrtSq': return checkSqrtSquare(node, ctx, strict, depth);
    case 'absEven': return checkAbsEven(node, ctx, strict, depth);
    case 'absSquare': return checkAbsSquare(node, ctx, strict, depth);
    default:
      return FAIL('B-unknown', `未知证书类型 ${node.k}`);
  }
}

// ---------- 根式通道：从内核自己解析的目标式重建引理实例 ----------
// B 侧可含常数根式（如 (a+b)/√2）：平方后 √2² 精确化为 2，仍得到有理系数多项式。
function sqPolyAst(node, vars) {
  const n = stripNode(node);
  if (!n) return null;
  const nn = vars.length;
  switch (n.type) {
    case 'num': { const c = q(n.v); return Poly.constant(nn, c.mul(c)); }
    case 'name': { const i = vars.indexOf(n.name); return i < 0 ? null : Poly.var(nn, i).pow(2); }
    case 'neg': return sqPolyAst(n.a, vars);
    case 'call': return n.fn === 'sqrt' ? astPoly(n.args[0], vars) : null;
    case 'bin': {
      if (n.op === '*' || n.op === '/') {
        const L = sqPolyAst(n.l, vars), R = sqPolyAst(n.r, vars);
        if (!L || !R) return null;
        if (n.op === '*') return L.mul(R);
        if (R.m.size !== 1) return null;
        const only = [...R.m][0];
        if (!/^0(?:,0)*$/.test(only[0]) || only[1].sign() <= 0) return null;
        return L.scale(Q1.div(only[1]));
      }
      if (n.op === '+' || n.op === '-') {
        const L = sqPolyAst(n.l, vars), R = sqPolyAst(n.r, vars);
        const lp = astPoly(n.l, vars), rp = astPoly(n.r, vars);
        if (!L || !R || !lp || !rp) return null; // 交叉项含常数根式时不能静默丢弃
        return n.op === '+' ? L.add(R).add(lp.mul(rp).scale(new Q(B(2)))) : L.add(R).sub(lp.mul(rp).scale(new Q(B(2))));
      }
      if (n.op === '^') {
        const ex = stripNode(n.r);
        if (!ex || ex.type !== 'num' || !/^\d+$/.test(String(ex.v).trim())) return null;
        const p = parseInt(ex.v, 10);
        const base = astPoly(n.l, vars);
        return base ? base.pow(2 * p) : null;
      }
      return null;
    }
    default: return null;
  }
}

function cubePolyAst(node, vars) {
  const n = stripNode(node);
  if (!n) return null;
  const nn = vars.length;
  switch (n.type) {
    case 'num': { const c = q(n.v); return Poly.constant(nn, c.mul(c).mul(c)); }
    case 'name': { const i = vars.indexOf(n.name); return i < 0 ? null : Poly.var(nn, i).pow(3); }
    case 'neg': { const a = cubePolyAst(n.a, vars); return a ? a.neg() : null; }
    case 'call': return n.fn === 'cbrt' ? astPoly(n.args[0], vars) : null;
    case 'bin': {
      if (n.op === '*' || n.op === '/') {
        const L = cubePolyAst(n.l, vars), R = cubePolyAst(n.r, vars);
        if (!L || !R) return null;
        if (n.op === '*') return L.mul(R);
        if (R.m.size !== 1) return null;
        const only = [...R.m][0];
        if (!/^0(?:,0)*$/.test(only[0]) || only[1].sign() <= 0) return null;
        return L.scale(Q1.div(only[1]));
      }
      const p = astPoly(n, vars);
      return p ? p.pow(3) : null;
    }
    default: return null;
  }
}

// 语法级非负/正性（只用于 B ≥ 0 前提；常数根式 √2>0 属显然事实，非数值近似）
function astNonneg(node, ctx, wantPos) {
  const nn = new Set();
  for (const c of ctx.cons || []) {
    if (c.type !== 'ineq' || c.P.m.size !== 1) continue;
    const [kk, vv] = [...c.P.m][0];
    const e = kk.split(',').map(Number);
    if (vv.sign() <= 0 || e.reduce((a, x) => a + x, 0) !== 1) continue;
    const i = e.findIndex(x => x > 0);
    if (i >= 0 && (c.strict || !wantPos)) nn.add(i);
  }
  const rec = (x, pos) => {
    x = stripNode(x);
    if (!x) return false;
    if (x.type === 'num') { const v = parseFloat(x.v); return pos ? v > 0 : v >= 0; }
    if (x.type === 'name') { const i = ctx.vars.indexOf(x.name); return i >= 0 && nn.has(i); }
    if (x.type === 'neg') return false;
    if (x.type === 'call') return (x.fn === 'sqrt' || x.fn === 'cbrt') ? rec(x.args[0], pos) : false;
    if (x.type === 'bin') {
      if (x.op === '+' && rec(x.l, pos) && rec(x.r, pos)) return true;
      if (x.op === '*' && (pos ? (rec(x.l, true) && rec(x.r, true)) : (rec(x.l, false) && rec(x.r, false)))) return true;
      if (x.op === '/' && rec(x.l, pos) && rec(x.r, true)) return true;
      if (x.op === '^') {
        const ex = stripNode(x.r);
        if (ex && ex.type === 'num' && /^\d+$/.test(String(ex.v).trim())) {
          const p = parseInt(ex.v, 10);
          if (p % 2 === 0 && (pos ? rec(x.l, true) : true)) return true;
          if (p % 2 !== 0 && rec(x.l, pos)) return true;
        }
      }
    }
    const pp = astPoly(x, ctx.vars);
    if (pp && symbolicallyNonneg(pp, ctx, pos)) return true;
    return false;
  };
  return rec(node, wantPos);
}
const termListOf = (ctx) => flatTerms(ctx.ast, 1, []).filter(t => !(t.node.type === 'num' && parseFloat(t.node.v) === 0));
const astPoly = (node, vars) => { try { return toPoly(node, vars); } catch (e) { return null; } };
const isSqrtNode = (n) => !!n && n.type === 'call' && n.fn === 'sqrt';
const isRootNode = (n) => !!n && n.type === 'call' && (n.fn === 'sqrt' || n.fn === 'cbrt');

function checkRadical(node, ctx, strict, depth) {
  if (!ctx.ast) return FAIL('B-radical', '缺少原始目标式的语法树，无法重建引理实例');
  const vars = ctx.vars;
  const terms = termListOf(ctx);
  const lemma = node.lemma;
  const mkCtx = { ...ctx };
  const posPremise = (P) => symbolicallyNonneg(P, mkCtx, false);
  const strictPremise = (P) => symbolicallyNonneg(P, mkCtx, true) || (coeffNonneg(P) && !P.isZero());


  if (lemma === 'cbrtHolder') {
    const negRoots = [], rest = [];
    for (const t of terms) {
      const nd = stripNode(t.node);
      if (t.sign < 0 && nd && nd.type === 'call' && nd.fn === 'cbrt') negRoots.push(nd);
      else rest.push(t);
    }
    if (negRoots.length < 2) return FAIL('B-radical', '立方根 Hölder 通道要求至少两个负号立方根项');
    const Xs = negRoots.map(nd => astPoly(nd.args[0], vars));
    if (Xs.some(x => !x || !posPremise(x))) return FAIL('B-radical', '立方根内 X_i ≥ 0 前提未获符号认证');
    let R3 = null;
    const Rp = polyOfTerms(rest, vars);
    if (Rp) {
      if (!posPremise(Rp)) return FAIL('B-radical', '立方根 Hölder 右端非负前提未获符号认证');
      R3 = Rp.pow(3);
    } else if (rest.length === 1 && rest[0].sign > 0) {
      if (!astNonneg(rest[0].node, ctx, false)) return FAIL('B-radical', '立方根 Hölder 含根右端非负前提未获认证');
      R3 = cubePolyAst(rest[0].node, vars);
    }
    if (!R3) return FAIL('B-radical', '立方根 Hölder 右端无法精确立方');
    const m = Xs.length;
    let sumX = new Poly(vars.length);
    for (const x of Xs) sumX = sumX.add(x);
    const expected = R3.sub(sumX.scale(new Q(B(m * m))));
    const cg = node.childGoal ? polyOfSpec(node.childGoal) : null;
    if (!cg || !positiveMultiple(cg, expected)) return FAIL('B-radical', '立方根 Hölder 去根号后的多项式与证书子目标不一致');
    return checkNode(node.child, cg, ctx, strict, depth + 1);
  }

  if (lemma === 'sqrtSubadd') {
    const posRoots = [], rest = [];
    for (const t of terms) {
      const nd = stripNode(t.node);
      if (t.sign > 0 && isSqrtNode(nd)) posRoots.push(nd);
      else rest.push(t);
    }
    if (posRoots.length < 2) return FAIL('B-radical', '平方根次可加通道要求至少两个正号平方根项');
    const Xs = posRoots.map(nd => astPoly(nd.args[0], vars));
    if (Xs.some(x => !x || !posPremise(x))) return FAIL('B-radical', '平方根次可加的 X_i ≥ 0 前提未获符号认证');
    let R2 = null;
    const Rp = polyOfTerms(rest, vars);
    if (Rp) {
      R2 = Rp.neg().pow(2);
    } else if (rest.length === 1 && rest[0].sign < 0) {
      R2 = sqPolyAst(rest[0].node, vars);
    }
    if (!R2) return FAIL('B-radical', '平方根次可加右端无法精确平方');
    let sumX = new Poly(vars.length);
    for (const x of Xs) sumX = sumX.add(x);
    const expected = sumX.sub(R2);
    const cg = node.childGoal ? polyOfSpec(node.childGoal) : null;
    if (!cg || !positiveMultiple(cg, expected)) return FAIL('B-radical', '平方根次可加子目标与引理实例不一致');
    return checkNode(node.child, cg, ctx, strict, depth + 1);
  }

  if (lemma === 'minkowski') {
    const posRoots = [], rest = [];
    for (const t of terms) {
      const nd = stripNode(t.node);
      if (t.sign > 0 && isSqrtNode(nd)) posRoots.push(nd);
      else rest.push(t);
    }
    if (posRoots.length < 2) return FAIL('B-radical', 'Minkowski 通道要求至少两个正号平方根项');
    const Xs = posRoots.map(nd => astPoly(nd.args[0], vars));
    if (Xs.some(x => !x)) return FAIL('B-radical', 'Minkowski 根号内不是多项式');
    const weights = (node.weights || []).map(w => q(String(w)));
    const U = node.U || [];
    if (!weights.length || weights.some(w => w.sign() <= 0) || U.length !== Xs.length) {
      return FAIL('B-radical', 'Minkowski 权重或分解矩阵维度非法');
    }
    const d = weights.length;
    const UPoly = U.map(row => (Array.isArray(row) && row.length === d) ? row.map(polyOfSpec) : null);
    if (UPoly.some(row => !row || row.some(p => !p))) return FAIL('B-radical', 'Minkowski 分解多项式缺失');
    for (let i = 0; i < Xs.length; i++) {
      let acc = new Poly(vars.length);
      for (let k = 0; k < d; k++) acc = acc.add(UPoly[i][k].mul(UPoly[i][k]).scale(weights[k]));
      if (!samePoly(acc, Xs[i])) return FAIL('B-radical', `第 ${i + 1} 项被开方多项式与 Σ c_k u_{ik}² 不恒等`);
    }
    let R2 = null;
    const Rp = polyOfTerms(rest, vars);
    if (Rp) R2 = Rp.neg().pow(2);
    else if (rest.length === 1 && rest[0].sign < 0) R2 = sqPolyAst(rest[0].node, vars);
    if (!R2) return FAIL('B-radical', 'Minkowski 右端无法精确平方');
    let minkSq = new Poly(vars.length);
    for (let k = 0; k < d; k++) {
      let sk = new Poly(vars.length);
      for (let i = 0; i < Xs.length; i++) sk = sk.add(UPoly[i][k]);
      minkSq = minkSq.add(sk.mul(sk).scale(weights[k]));
    }
    const expected = minkSq.sub(R2);
    const cg = node.childGoal ? polyOfSpec(node.childGoal) : null;
    if (!cg || !positiveMultiple(cg, expected)) return FAIL('B-radical', 'Minkowski 子目标与引理实例不一致');
    return checkNode(node.child, cg, ctx, strict, depth + 1);
  }

  if (lemma === 'cauchyRoot') {
    // 含根右端/带系数柯西：R - Σ c_i·√X_i ≥ 0 ⇐ R² - (Σ c_i²)(Σ X_i) ≥ 0
    const extractCoefSqrt = (nd) => {
      nd = stripNode(nd);
      if (!nd) return null;
      if (isSqrtNode(nd)) return { c: Poly.constant(vars.length, Q1), x: astPoly(nd.args[0], vars) };
      if (nd.type === 'bin' && nd.op === '*') {
        const l = stripNode(nd.l), r = stripNode(nd.r);
        if (isSqrtNode(r)) return { c: astPoly(l, vars), x: astPoly(r.args[0], vars) };
        if (isSqrtNode(l)) return { c: astPoly(r, vars), x: astPoly(l.args[0], vars) };
      }
      if (nd.type === 'bin' && nd.op === '/') {
        const l = stripNode(nd.l), r = stripNode(nd.r);
        const rp = astPoly(r, vars);
        if (!rp || rp.deg() !== 0 || rp.m.size !== 1) return null;
        const rv = [...rp.m.values()][0];
        if (rv.sign() <= 0) return null;
        const inner = extractCoefSqrt(l);
        if (inner && inner.c && inner.x) return { c: inner.c.scale(Q1.div(rv)), x: inner.x };
      }
      return null;
    };
    const negItems = [], rest = [];
    for (const t of terms) {
      if (t.sign < 0) {
        const ex = extractCoefSqrt(t.node);
        if (ex && ex.c && ex.x) { negItems.push(ex); continue; }
      }
      rest.push(t);
    }
    if (negItems.length < 2 || rest.length !== 1 || rest[0].sign <= 0) return FAIL('B-radical', 'cauchyRoot 结构不匹配');
    for (const it of negItems) {
      if (!posPremise(it.x)) return FAIL('B-radical', 'cauchyRoot 被开方量非负前提未获认证');
      if (!posPremise(it.c)) return FAIL('B-radical', 'cauchyRoot 系数非负前提未获认证');
    }
    const Rnode = stripNode(rest[0].node);
    const Rp = astPoly(Rnode, vars);
    const Rnonneg = Rp ? posPremise(Rp) : astNonneg(Rnode, ctx, false);
    if (!Rnonneg) return FAIL('B-radical', 'cauchyRoot 右端非负前提未获认证');
    const R2 = sqPolyAst(Rnode, vars);
    if (!R2) return FAIL('B-radical', 'cauchyRoot 右端无法精确平方');
    let sumC2 = new Poly(vars.length), sumX = new Poly(vars.length);
    for (const it of negItems) {
      sumC2 = sumC2.add(it.c.mul(it.c));
      sumX = sumX.add(it.x);
    }
    const expected = R2.sub(sumC2.mul(sumX));
    const cg = node.childGoal ? polyOfSpec(node.childGoal) : null;
    if (!cg || !positiveMultiple(cg, expected)) return FAIL('B-radical', 'cauchyRoot 子目标与 R²-(Σc_i²)(ΣX_i) 不一致');
    return checkNode(node.child, cg, ctx, strict, depth + 1);
  }


  if (lemma === 'holderSqrt') {
    if (ctx.domain !== 'R_+') return FAIL('B-radical', 'holderSqrt 仅在非负变量域 R_+ 上成立');
    const sqRatAst = (nd) => {
      nd = stripNode(nd);
      if (!nd) return null;
      const ratOf = (x) => {
        x = stripNode(x);
        if (!x) return null;
        const p = astPoly(x, vars);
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
      if (isSqrtNode(nd)) return ratOf(nd.args[0]);
      const p = astPoly(nd, vars);
      if (p) return { num: p.mul(p), den: Poly.constant(vars.length, Q1) };
      if (nd.type === 'bin' && nd.op === '*') {
        const a = sqRatAst(nd.l), b = sqRatAst(nd.r);
        if (a && b) return { num: a.num.mul(b.num), den: a.den.mul(b.den) };
      }
      if (nd.type === 'bin' && nd.op === '/') {
        const a = sqRatAst(nd.l), b = sqRatAst(nd.r);
        if (a && b && !b.num.isZero()) return { num: a.num.mul(b.den), den: a.den.mul(b.num) };
      }
      return null;
    };
    const mode = node.mode;
    if (mode !== 'std' && mode !== 'pow32') return FAIL('B-radical', 'holderSqrt 模式非法');
    const posItems = [], negRest = [];
    for (const t of terms) {
      const nd = stripNode(t.node);
      if (t.sign > 0) {
        if (mode === 'std') {
          if (nd.type !== 'bin' || nd.op !== '/' || !isSqrtNode(stripNode(nd.r))) return FAIL('B-radical', 'holderSqrt(std) 项结构不匹配');
          const A = astPoly(nd.l, vars), B = astPoly(stripNode(nd.r).args[0], vars);
          if (!A || !B || A.isZero() || B.isZero() || !posPremise(A) || !posPremise(B)) return FAIL('B-radical', 'holderSqrt(std) 分子分母非负前提未认证');
          posItems.push({ A, B });
        } else {
          if (nd.type !== 'bin' || nd.op !== '*') return FAIL('B-radical', 'holderSqrt(pow32) 项结构不匹配');
          const l1 = stripNode(nd.l), r1 = stripNode(nd.r);
          let A = null, sq = null;
          if (isSqrtNode(r1)) { A = astPoly(l1, vars); sq = r1; }
          else if (isSqrtNode(l1)) { A = astPoly(r1, vars); sq = l1; }
          if (!A || !sq) return FAIL('B-radical', 'holderSqrt(pow32) 根式结构不匹配');
          const inner = stripNode(sq.args[0]);
          if (!inner || inner.type !== 'bin' || inner.op !== '/') return FAIL('B-radical', 'holderSqrt(pow32) 根内必须为分式');
          const A2 = astPoly(inner.l, vars), B = astPoly(inner.r, vars);
          if (!A2 || !B || !samePoly(A, A2) || B.isZero() || !posPremise(A) || !posPremise(B)) return FAIL('B-radical', 'holderSqrt(pow32) 项非负或一致性未认证');
          posItems.push({ A, B });
        }
      } else {
        negRest.push(t);
      }
    }
    if (posItems.length < 2 || negRest.length !== 1) return FAIL('B-radical', 'holderSqrt 项数不匹配');
    const R2 = sqRatAst(negRest[0].node);
    if (!R2 || R2.den.isZero() || !posPremise(R2.num) || !posPremise(R2.den)) return FAIL('B-radical', 'holderSqrt 右端平方有理式未认证');
    let sumA = new Poly(vars.length), sumDen = new Poly(vars.length);
    for (const it of posItems) {
      sumA = sumA.add(it.A);
      sumDen = sumDen.add(mode === 'std' ? it.A.mul(it.B) : it.B);
    }
    const expected = R2.den.mul(sumA.mul(sumA).mul(sumA)).sub(R2.num.mul(sumDen));
    const cg = node.childGoal ? polyOfSpec(node.childGoal) : null;
    if (!cg || (!samePoly(cg, expected) && !positiveMultiple(cg, expected))) return FAIL('B-radical', 'holderSqrt 子目标式与 Hölder 约化不一致');
    return checkNode(node.child, cg, ctx, strict, depth + 1);
  }

  if (lemma === 'fracPowerYoung') {
    if (ctx.domain !== 'R_+') return FAIL('B-radical', 'fracPowerYoung 仅在非负变量域 R_+ 上成立');
    const n = vars.length;
    const parseFracExp = (nd) => {
      nd = stripNode(nd);
      if (!nd || nd.type !== 'bin' || nd.op !== '/') return null;
      const ln = stripNode(nd.l), rn = stripNode(nd.r);
      if (!ln || !rn || ln.type !== 'num' || rn.type !== 'num') return null;
      const p = Q.parse(ln.v), qv = Q.parse(rn.v);
      if (!p.isInt() || !qv.isInt() || p.sign() <= 0 || qv.sign() <= 0) return null;
      return p.div(qv);
    };
    const extractVarFracPow = (nd) => {
      nd = stripNode(nd);
      if (!nd) return null;
      if (nd.type === 'call' && (nd.fn === 'sqrt' || nd.fn === 'cbrt') && nd.args.length === 1) {
        const a0 = stripNode(nd.args[0]);
        if (a0 && a0.type === 'name' && vars.includes(a0.name)) {
          return { name: a0.name, exp: new Q(1n, nd.fn === 'sqrt' ? 2n : 3n) };
        }
      }
      if (nd.type === 'bin' && nd.op === '^') {
        const base = stripNode(nd.l), er = stripNode(nd.r);
        const eq = parseFracExp(er);
        if (base && base.type === 'name' && vars.includes(base.name) && eq) {
          return { name: base.name, exp: eq };
        }
        if (base && base.type === 'call' && (base.fn === 'sqrt' || base.fn === 'cbrt') && base.args.length === 1 && er && er.type === 'num') {
          const a0 = stripNode(base.args[0]);
          const p = Q.parse(er.v);
          if (a0 && a0.type === 'name' && vars.includes(a0.name) && p.isInt() && p.sign() > 0) {
            return { name: a0.name, exp: p.div(new Q(base.fn === 'sqrt' ? 2n : 3n, 1n)) };
          }
        }
      }
      return null;
    };
    if (node.mode === 'sumYoung') {
      const kSum = q(String(node.kSum || '0'));
      if (kSum.sign() <= 0) return FAIL('B-radical', 'sumYoung 和常数必须为正');
      let sumP = new Poly(n);
      for (let i = 0; i < n; i++) sumP = sumP.add(Poly.var(n, i));
      const eqTarget = sumP.sub(Poly.constant(n, kSum));
      const hasSumEq = (ctx.cons || []).some(c => c.type === 'eq' && c.P && (samePoly(c.P, eqTarget) || samePoly(c.P, eqTarget.neg()) || positiveMultiple(c.P, eqTarget) || positiveMultiple(c.P, eqTarget.neg())));
      if (!hasSumEq) return FAIL('B-radical', 'sumYoung 缺少精确等式约束 Σx_i = k');
      const powVars = new Set();
      let expQ = null, powSign = null, constVal = Q0;
      for (const t of terms) {
        const nd = stripNode(t.node);
        const vp = extractVarFracPow(nd);
        if (vp) {
          const eq = vp.exp;
          if (expQ === null) { expQ = eq; powSign = t.sign; }
          else if (expQ.cmp(eq) !== 0 || powSign !== t.sign) return FAIL('B-radical', 'sumYoung 各分数幂指数或符号不一致');
          powVars.add(vp.name);
          continue;
        }
        const cp = astPoly(nd, vars);
        if (!cp || cp.deg() !== 0) return FAIL('B-radical', 'sumYoung 含非法非分数幂项');
        const v = cp.get(new Array(n).fill(0));
        constVal = constVal.add(t.sign > 0 ? v : v.neg());
      }
      if (!expQ || powVars.size !== n || constVal.sign() === 0) return FAIL('B-radical', 'sumYoung 结构不完整');
      const p = Number(expQ.n), qv = Number(expQ.d);
      const Cabs = constVal.abs();
      const nQ = new Q(BigInt(n), 1n);
      const x0 = kSum.div(nQ);
      const lhsPow = Cabs.div(nQ).pow(qv);
      const rhsPow = x0.pow(p);
      const cmp = lhsPow.cmp(rhsPow);
      const okConcave = powSign < 0 && constVal.sign() > 0 && p < qv && (strict ? cmp > 0 : cmp >= 0);
      const okConvex = powSign > 0 && constVal.sign() < 0 && p > qv && (strict ? cmp < 0 : cmp <= 0);
      if (!okConcave && !okConvex) return FAIL('B-radical', 'sumYoung 精确幂常数检验未通过');
      return OK();
    }
    if (node.mode === 'prodYoung') {
      const prodFactors = [];
      let prodSign = null, linPoly = new Poly(n);
      const collectMul = (nd, out) => {
        nd = stripNode(nd);
        if (nd.type === 'bin' && nd.op === '*') { collectMul(nd.l, out); collectMul(nd.r, out); return; }
        out.push(nd);
      };
      for (const t of terms) {
        const nd = stripNode(t.node);
        const fs = []; collectMul(nd, fs);
        const hasFrac = fs.some(f => extractVarFracPow(f));
        if (hasFrac) {
          if (prodSign !== null || t.sign > 0) return FAIL('B-radical', 'prodYoung 乘积项结构非法');
          prodSign = t.sign;
          for (const f of fs) {
            const vp = extractVarFracPow(f);
            if (!vp) return FAIL('B-radical', 'prodYoung 因子底数或指数非法');
            prodFactors.push({ vi: vars.indexOf(vp.name), w: vp.exp });
          }
        } else {
          const p = astPoly(nd, vars);
          if (!p || p.deg() > 1) return FAIL('B-radical', 'prodYoung 线性项非法');
          linPoly = linPoly.add(t.sign > 0 ? p : p.neg());
        }
      }
      if (prodSign !== -1 || prodFactors.length < 2) return FAIL('B-radical', 'prodYoung 缺少分数幂乘积项');
      const wByVar = new Array(n).fill(Q0);
      let wSum = Q0;
      for (const { vi, w } of prodFactors) { wByVar[vi] = wByVar[vi].add(w); wSum = wSum.add(w); }
      if (wSum.cmp(Q1) !== 0) return FAIL('B-radical', 'prodYoung 指数和必须精确等于 1');
      if (linPoly.get(new Array(n).fill(0)).sign() < 0) return FAIL('B-radical', 'prodYoung 常数项为负');
      let hasStrictSurplus = linPoly.get(new Array(n).fill(0)).sign() > 0;
      for (let i = 0; i < n; i++) {
        const ei = new Array(n).fill(0); ei[i] = 1;
        const diffC = linPoly.get(ei).sub(wByVar[i]);
        if (diffC.sign() < 0) return FAIL('B-radical', 'prodYoung 线性系数小于对应权重');
        if (diffC.sign() > 0) hasStrictSurplus = true;
      }
      if (strict && !hasStrictSurplus) return FAIL('B-radical', 'prodYoung 存在全等取等点，严格不等号不成立');
      return OK();
    }
    return FAIL('B-radical', 'fracPowerYoung 模式未知');
  }

  if (lemma === 'weightedAmgm') {
    if (ctx.domain !== 'R_+') return FAIL('B-radical', 'weightedAmgm 仅在 R_+ 域成立');
    const n = vars.length;
    const bounds = node.bounds || [];
    const radTerms = [];
    let linPoly = new Poly(n);
    for (const t of terms) {
      const nd = stripNode(t.node);
      let coef = Q1, rNode = nd;
      if (nd.type === 'bin' && nd.op === '*') {
        const lc = stripNode(nd.l), rc = stripNode(nd.r);
        if (lc.type === 'num' && rc.type === 'call' && (rc.fn === 'sqrt' || rc.fn === 'cbrt')) { coef = q(lc.v); rNode = rc; }
        else if (rc.type === 'num' && lc.type === 'call' && (lc.fn === 'sqrt' || lc.fn === 'cbrt')) { coef = q(rc.v); rNode = lc; }
      }
      if (rNode.type === 'call' && (rNode.fn === 'sqrt' || rNode.fn === 'cbrt') && rNode.args.length === 1) {
        if (t.sign > 0 || coef.sign() <= 0) return FAIL('B-radical', 'weightedAmgm 根式项符号或系数非法');
        const k = rNode.fn === 'sqrt' ? 2 : 3;
        const mp = astPoly(rNode.args[0], vars);
        if (!mp || mp.m.size !== 1) return FAIL('B-radical', 'weightedAmgm 根号内须为单项式');
        const [ek, ev] = [...mp.m][0];
        const e = ek.split(',').map(Number);
        if (ev.cmp(Q1) !== 0 || e.reduce((a, b) => a + b, 0) !== k) return FAIL('B-radical', 'weightedAmgm 根式齐次度不匹配');
        radTerms.push({ k, coef, e });
      } else {
        const p = astPoly(nd, vars);
        if (!p || p.deg() > 1) return FAIL('B-radical', 'weightedAmgm 非根式项须为一次多项式');
        linPoly = linPoly.add(t.sign > 0 ? p : p.neg());
      }
    }
    if (!radTerms.length || radTerms.length !== bounds.length) return FAIL('B-radical', 'weightedAmgm 权数数量与根式项数不匹配');
    let rem = linPoly;
    for (let idx = 0; idx < radTerms.length; idx++) {
      const rt = radTerms[idx], bw = bounds[idx];
      if (!Array.isArray(bw) || bw.length !== rt.k) return FAIL('B-radical', 'weightedAmgm 权项数与根次不符');
      const cnt = new Array(n).fill(0);
      let wProd = Q1;
      const scale = rt.coef.div(new Q(BigInt(rt.k), 1n));
      for (const item of bw) {
        const vi = item.vi, w = q(String(item.w || '0'));
        if (!Number.isInteger(vi) || vi < 0 || vi >= n || w.sign() <= 0) return FAIL('B-radical', 'weightedAmgm 权重非法');
        cnt[vi]++;
        wProd = wProd.mul(w);
        rem = rem.sub(Poly.var(n, vi).scale(w.mul(scale)));
      }
      if (wProd.cmp(Q1) !== 0) return FAIL('B-radical', 'weightedAmgm 权之积必须精确等于 1');
      if (cnt.some((v, i) => v !== rt.e[i])) return FAIL('B-radical', 'weightedAmgm 变量重数与根式不符');
    }
    if (!coeffNonneg(rem)) return FAIL('B-radical', 'weightedAmgm 线性余项存在负系数');
    if (strict && !coeffPosWitness(rem, strictVarSet(vars, ctx.cons))) return FAIL('B-strict', 'weightedAmgm 缺少严格性见证');
    return OK();
  }
  if (lemma === 'sqrtFracAmgm') {
    const n = vars.length;
    if (n < 3) return FAIL('B-radical', 'sqrtFracAmgm 仅适用于 n >= 3');
    const sv = strictVarSet(vars, ctx.cons);
    if (sv.size !== n) return FAIL('B-radical', 'sqrtFracAmgm 要求全部变量严格为正');
    let sumAll = new Poly(n);
    for (let i = 0; i < n; i++) sumAll = sumAll.add(Poly.var(n, i));
    const seen = new Set();
    let constVal = Q0;
    for (const t of terms) {
      const nd = stripNode(t.node);
      if (nd.type === 'call' && nd.fn === 'sqrt' && nd.args.length === 1) {
        if (t.sign < 0) return FAIL('B-radical', 'sqrtFracAmgm 根式项须为正');
        const arg = stripNode(nd.args[0]);
        if (!arg || arg.type !== 'bin' || arg.op !== '/') return FAIL('B-radical', 'sqrtFracAmgm 根号内须为分式');
        const np = astPoly(arg.l, vars), dp = astPoly(arg.r, vars);
        if (!np || !dp) return FAIL('B-radical', 'sqrtFracAmgm 分子分母解析失败');
        let matched = -1;
        for (let i = 0; i < n; i++) {
          const xi = Poly.var(n, i);
          if (samePoly(np, xi) && samePoly(dp, sumAll.sub(xi))) { matched = i; break; }
        }
        if (matched < 0 || seen.has(matched)) return FAIL('B-radical', 'sqrtFracAmgm 项结构不匹配');
        seen.add(matched);
      } else {
        const cp = astPoly(nd, vars);
        if (!cp || cp.deg() !== 0) return FAIL('B-radical', 'sqrtFracAmgm 含非法非根式项');
        const v = cp.get(new Array(n).fill(0));
        constVal = constVal.add(t.sign > 0 ? v : v.neg());
      }
    }
    if (seen.size !== n || constVal.cmp(new Q(-2n)) < 0) return FAIL('B-radical', 'sqrtFracAmgm 常数下界超过 2');
    return OK();
  }
  if (lemma === 'sqrtLinearLower') {
    // Σ sqrt(P_i) - Q >= 0：逐项给定多项式 L_i，核验 P_i - L_i^2 >= 0（由 wsos 认证），且 Σ L_i - Q >= 0
    const n = vars.length;
    const lowers = node.lowers || [];
    const rads = [];
    let qPoly = new Poly(n);
    for (const t of terms) {
      const nd = stripNode(t.node);
      if (nd.type === 'call' && nd.fn === 'sqrt' && nd.args.length === 1) {
        if (t.sign < 0) return FAIL('B-radical', 'sqrtLinearLower 根式项须为正');
        const pp = astPoly(nd.args[0], vars);
        if (!pp) return FAIL('B-radical', 'sqrtLinearLower 根号内解析失败');
        rads.push(pp);
      } else {
        const p = astPoly(nd, vars);
        if (!p) return FAIL('B-radical', 'sqrtLinearLower 多项式项解析失败');
        qPoly = qPoly.add(t.sign > 0 ? p : p.neg());
      }
    }
    if (!rads.length || rads.length !== lowers.length) return FAIL('B-radical', 'sqrtLinearLower 下界项数不匹配');
    let sumL = new Poly(n);
    for (let i = 0; i < rads.length; i++) {
      const Li = polyOfSpec(lowers[i].L);
      if (!Li) return FAIL('B-radical', 'sqrtLinearLower 下界多项式无效');
      const diffI = rads[i].sub(Li.mul(Li));
      const dr = checkNode(lowers[i].cert, diffI, ctx, false, depth + 1);
      if (!dr.ok) return dr;
      sumL = sumL.add(Li);
    }
    const rem = sumL.add(qPoly);
    if (rem.isZero()) {
      if (strict) return FAIL('B-strict', 'sqrtLinearLower 缺少严格性见证');
      return OK();
    }
    return checkNode(node.child, rem, ctx, strict, depth + 1);
  }
  if (lemma === 'sqrtConstTangent') {
    // Σ x_i / (S_2 - x_i^2) >= C*sqrt(D) 在 Σ x_i^2 = k (x_i > 0) 上
    // 由 4k^3 - 27 x^2 (k - x^2)^2 = (3x^2 - k)^2 (3x^2 + 4k) >= 0 得 x/(k-x^2) >= (3*sqrt(3)/(2*k^(3/2))) x^2
    if (ctx.domain !== 'R_+') return FAIL('B-radical', 'sqrtConstTangent 仅在 R_+ 域成立');
    const n = vars.length;
    if (n < 3 || n > 6) return FAIL('B-radical', 'sqrtConstTangent 仅支持 3–6 元');
    const kVal = q(String(node.kVal || '0'));
    if (kVal.sign() <= 0) return FAIL('B-radical', 'k 必须为正');
    let sumSq = new Poly(n);
    for (let i = 0; i < n; i++) sumSq = sumSq.add(Poly.var(n, i).pow(2));
    const eqTarget = sumSq.sub(Poly.constant(n, kVal));
    const hasEq = (ctx.cons || []).some(c => c.type === 'eq' && c.P && (positiveMultiple(c.P, eqTarget) || positiveMultiple(c.P, eqTarget.neg())));
    if (!hasEq) return FAIL('B-radical', 'sqrtConstTangent 缺少等式约束 Σ x_i^2 = k');
    const seen = new Set();
    let cSqSum = null;
    for (const t of terms) {
      const nd = stripNode(t.node);
      if (nd.type === 'bin' && nd.op === '/' && t.sign > 0) {
        const np = astPoly(nd.l, vars), dp = astPoly(nd.r, vars);
        if (np && dp) {
          let fi = -1;
          for (let i = 0; i < n; i++) {
            const xi = Poly.var(n, i);
            if (samePoly(np, xi) && samePoly(dp, sumSq.sub(xi.pow(2)))) { fi = i; break; }
          }
          if (fi >= 0 && !seen.has(fi)) { seen.add(fi); continue; }
        }
      }
      // 负常数根式项 - (p/q)*sqrt(D)
      if (t.sign < 0 && cSqSum === null) {
        // 递归求节点平方的精确有理值（仅允许常数与 sqrt(常数) 乘除）
        const evalSq = (x) => {
          x = stripNode(x);
          if (!x) return null;
          if (x.type === 'num') { const v = q(x.v); return v.mul(v); }
          if (x.type === 'call' && x.fn === 'sqrt' && x.args.length === 1) {
            const a0 = stripNode(x.args[0]);
            if (a0 && a0.type === 'num') { const v = q(a0.v); return v.sign() > 0 ? v : null; }
            return null;
          }
          if (x.type === 'bin' && x.op === '*') { const l = evalSq(x.l), r = evalSq(x.r); return l && r ? l.mul(r) : null; }
          if (x.type === 'bin' && x.op === '/') { const l = evalSq(x.l), r = evalSq(x.r); return l && r && !r.isZero() ? l.div(r) : null; }
          return null;
        };
        cSqSum = evalSq(nd);
        if (cSqSum) continue;
      }
      return FAIL('B-radical', 'sqrtConstTangent 项结构不匹配');
    }
    if (seen.size !== n || !cSqSum) return FAIL('B-radical', 'sqrtConstTangent 项不完整');
    // 需 cSqSum <= 27 / (4 * kVal)
    const bound = new Q(27n, 4n).div(kVal);
    const cmp = bound.cmp(cSqSum);
    if (strict ? cmp <= 0 : cmp < 0) return FAIL('B-radical', 'sqrtConstTangent 常数下界超界');
    return OK();
  }
  if (lemma === 'triMedianLower') {
    if (vars.length !== 3 || ctx.domain !== 'R_+') return FAIL('B-radical', 'triMedianLower 仅适用于三元三角形域');
    const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
    const tris = [a.add(b).sub(c), b.add(c).sub(a), c.add(a).sub(b)];
    for (const tr of tris) {
      const hasT = (ctx.cons || []).some(cc => cc.type === 'ineq' && cc.P && (!strict || cc.strict) && positiveMultiple(cc.P, tr));
      if (!hasT) return FAIL('B-radical', 'triMedianLower 缺少严格三角形约束');
    }
    const meds = [
      b.mul(b).scale(new Q(2n)).add(c.mul(c).scale(new Q(2n))).sub(a.mul(a)),
      c.mul(c).scale(new Q(2n)).add(a.mul(a).scale(new Q(2n))).sub(b.mul(b)),
      a.mul(a).scale(new Q(2n)).add(b.mul(b).scale(new Q(2n))).sub(c.mul(c))
    ];
    const seen = new Set();
    let linPoly = new Poly(3);
    for (const t of terms) {
      const nd = stripNode(t.node);
      if (nd.type === 'call' && nd.fn === 'sqrt' && nd.args.length === 1) {
        if (t.sign < 0) return FAIL('B-radical', 'triMedianLower 根式项须为正');
        const mp = astPoly(nd.args[0], vars);
        if (!mp) return FAIL('B-radical', 'triMedianLower 根号内解析失败');
        const idx = meds.findIndex(m => samePoly(mp, m));
        if (idx < 0 || seen.has(idx)) return FAIL('B-radical', 'triMedianLower 中线项不匹配');
        seen.add(idx);
      } else {
        const p = astPoly(nd, vars);
        if (!p || p.deg() > 1) return FAIL('B-radical', 'triMedianLower 非根式项须为一次多项式');
        linPoly = linPoly.add(t.sign > 0 ? p : p.neg());
      }
    }
    if (seen.size !== 3) return FAIL('B-radical', 'triMedianLower 缺少完整三条中线项');
    // Σ sqrt(2b^2+2c^2-a^2) > (3/2)(a+b+c) => 目标为 Σ sqrt(...) + linPoly，需 linPoly >= -(3/2)(a+b+c)
    const rem = linPoly.add(a.add(b).add(c).scale(new Q(3n, 2n)));
    if (!coeffNonneg(rem)) return FAIL('B-radical', 'triMedianLower 线性下界超过 3/2*(a+b+c)');
    return OK();
  }
  if (lemma === 'mahlerHolder') {
    // cbrt((a1+b1)...(am+bm)) - cbrt(a1...am) - cbrt(b1...bm) >= 0 (m = 3, vars = 2m, R_+)
    if (ctx.domain !== 'R_+' || vars.length !== 6) return FAIL('B-radical', 'mahlerHolder 仅适用于六元正域');
    if (terms.length !== 3) return FAIL('B-radical', 'mahlerHolder 须恰含 3 项立方根');
    let posArg = null;
    const negArgs = [];
    for (const t of terms) {
      const nd = stripNode(t.node);
      if (nd.type !== 'call' || nd.fn !== 'cbrt' || nd.args.length !== 1) return FAIL('B-radical', 'mahlerHolder 每项须为 cbrt');
      const p = astPoly(nd.args[0], vars);
      if (!p) return FAIL('B-radical', 'mahlerHolder 根号内解析失败');
      if (t.sign > 0) { if (posArg) return FAIL('B-radical', 'mahlerHolder 正项多余'); posArg = p; }
      else negArgs.push(p);
    }
    if (!posArg || negArgs.length !== 2) return FAIL('B-radical', 'mahlerHolder 项符号不匹配');
    // 两个负项须分别为三个不相交单变量的乘积 A = x_{i1}x_{i2}x_{i3}, B = x_{j1}x_{j2}x_{j3}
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
    if (!A || !B || new Set([...A, ...B]).size !== 6) return FAIL('B-radical', 'mahlerHolder 负项须为两套不相交三元积');
    // 检查存在配对 π 使 posArg === (x_{A[0]}+x_{B[π0]})(x_{A[1]}+x_{B[π1]})(x_{A[2]}+x_{B[π2]})
    const perms = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
    const okMatch = perms.some(pr => {
      const prod = Poly.var(6, A[0]).add(Poly.var(6, B[pr[0]]))
        .mul(Poly.var(6, A[1]).add(Poly.var(6, B[pr[1]])))
        .mul(Poly.var(6, A[2]).add(Poly.var(6, B[pr[2]])));
      return samePoly(posArg, prod);
    });
    if (!okMatch) return FAIL('B-radical', 'mahlerHolder 右端乘积与左端配对不符');
    if (strict) return FAIL('B-strict', 'Mahler/Hölder 在成比例处取等');
    return OK();
  }
  if (lemma === 'cauchyWtSqrt') {
    // sqrt(R_in) - Σ w_i * sqrt(B_i) >= 0 on R_+：由柯西 (Σ w_i sqrt(B_i))^2 <= (Σ w_i)(Σ w_i B_i)
    if (ctx.domain !== 'R_+') return FAIL('B-radical', 'cauchyWtSqrt 仅在 R_+ 域成立');
    const n = vars.length;
    let rIn = null;
    const lhsTerms = [];
    for (const t of terms) {
      const nd = stripNode(t.node);
      if (t.sign > 0 && nd.type === 'call' && nd.fn === 'sqrt' && nd.args.length === 1) {
        if (rIn) return FAIL('B-radical', 'cauchyWtSqrt 右端根式多余');
        rIn = astPoly(nd.args[0], vars);
        if (!rIn) return FAIL('B-radical', 'cauchyWtSqrt 右端根号内解析失败');
      } else if (t.sign < 0 && nd.type === 'bin' && nd.op === '*') {
        let wNode = stripNode(nd.l), sNode = stripNode(nd.r);
        if (wNode.type === 'call' && wNode.fn === 'sqrt') { const tmp = wNode; wNode = sNode; sNode = tmp; }
        if (sNode.type !== 'call' || sNode.fn !== 'sqrt' || sNode.args.length !== 1) return FAIL('B-radical', 'cauchyWtSqrt 项须为 w_i * sqrt(B_i)');
        const wp = astPoly(wNode, vars), bp = astPoly(sNode.args[0], vars);
        if (!wp || !bp || !coeffNonneg(wp) || !coeffNonneg(bp)) return FAIL('B-radical', 'cauchyWtSqrt 权或被开方数非负性未通过');
        lhsTerms.push({ wp, bp });
      } else return FAIL('B-radical', 'cauchyWtSqrt 项结构非法');
    }
    if (!rIn || lhsTerms.length < 2) return FAIL('B-radical', 'cauchyWtSqrt 项数不足');
    let sumW = new Poly(n), sumWB = new Poly(n);
    for (const { wp, bp } of lhsTerms) { sumW = sumW.add(wp); sumWB = sumWB.add(wp.mul(bp)); }
    const expectedRem = rIn.sub(sumW.mul(sumWB));
    const cg = polyOfSpec(node.childGoal);
    if (!cg || (!samePoly(cg, expectedRem) && !positiveMultiple(cg, expectedRem))) return FAIL('B-radical', 'cauchyWtSqrt 余项不匹配');
    return checkNode(node.child, cg, ctx, strict, depth + 1);
  }
  if (lemma === 'triMedianUpper') {
    if (vars.length !== 3 || ctx.domain !== 'R_+') return FAIL('B-radical', 'triMedianUpper 仅适用于三元三角形域');
    const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
    const tris = [a.add(b).sub(c), b.add(c).sub(a), c.add(a).sub(b)];
    for (const tr of tris) {
      const hasT = (ctx.cons || []).some(cc => cc.type === 'ineq' && cc.P && (!strict || cc.strict) && positiveMultiple(cc.P, tr));
      if (!hasT) return FAIL('B-radical', 'triMedianUpper 缺少严格三角形约束');
    }
    const meds = [
      b.mul(b).scale(new Q(2n)).add(c.mul(c).scale(new Q(2n))).sub(a.mul(a)),
      c.mul(c).scale(new Q(2n)).add(a.mul(a).scale(new Q(2n))).sub(b.mul(b)),
      a.mul(a).scale(new Q(2n)).add(b.mul(b).scale(new Q(2n))).sub(c.mul(c))
    ];
    const seen = new Set();
    let linPoly = new Poly(3);
    for (const t of terms) {
      const nd = stripNode(t.node);
      if (nd.type === 'call' && nd.fn === 'sqrt' && nd.args.length === 1) {
        if (t.sign > 0) return FAIL('B-radical', 'triMedianUpper 根式项须为负');
        const mp = astPoly(nd.args[0], vars);
        if (!mp) return FAIL('B-radical', 'triMedianUpper 根号内解析失败');
        const idx = meds.findIndex(m => samePoly(mp, m));
        if (idx < 0 || seen.has(idx)) return FAIL('B-radical', 'triMedianUpper 中线项不匹配');
        seen.add(idx);
      } else {
        const p = astPoly(nd, vars);
        if (!p || p.deg() > 1) return FAIL('B-radical', 'triMedianUpper 非根式项须为一次多项式');
        linPoly = linPoly.add(t.sign > 0 ? p : p.neg());
      }
    }
    if (seen.size !== 3) return FAIL('B-radical', 'triMedianUpper 缺少完整三条中线项');
    const rem = linPoly.sub(a.add(b).add(c).scale(new Q(2n)));
    if (!coeffNonneg(rem)) return FAIL('B-radical', 'triMedianUpper 线性上界低于 2(a+b+c)');
    return OK();
  }
  if (lemma === 'sqrtTriSum') {
    if (vars.length !== 3 || strict) return FAIL('B-radical', 'sqrtTriSum 仅支持三元非严格不等号');
    const triOk = [0, 1, 2].every(i => {
      const tri = Poly.var(3, (i + 1) % 3).add(Poly.var(3, (i + 2) % 3)).sub(Poly.var(3, i));
      return (ctx.cons || []).some(c => c.type === 'ineq' && c.P && positiveMultiple(c.P, tri));
    });
    if (!triOk) return FAIL('B-radical', 'sqrtTriSum 缺少三条三角形边长约束');
    if (terms.length !== 6) return FAIL('B-radical', 'sqrtTriSum 项数必须为 6');
    const posS = new Set(), negS = new Set();
    for (const t of terms) {
      const nd = stripNode(t.node);
      if (!isSqrtNode(nd)) return FAIL('B-radical', 'sqrtTriSum 每项须为平方根');
      const p = astPoly(nd.args[0], vars);
      if (!p) return FAIL('B-radical', 'sqrtTriSum 根内多项式解析失败');
      if (t.sign > 0) {
        let hit = -1;
        for (let i = 0; i < 3; i++) if (samePoly(p, Poly.var(3, i))) { hit = i; break; }
        if (hit < 0) return FAIL('B-radical', 'sqrtTriSum 正项不匹配 √a,√b,√c');
        posS.add(hit);
      } else {
        let hit = -1;
        for (let i = 0; i < 3; i++) {
          const tri = Poly.var(3, (i + 1) % 3).add(Poly.var(3, (i + 2) % 3)).sub(Poly.var(3, i));
          if (samePoly(p, tri)) { hit = i; break; }
        }
        if (hit < 0) return FAIL('B-radical', 'sqrtTriSum 负项不匹配 √(b+c-a) 等');
        negS.add(hit);
      }
    }
    if (posS.size !== 3 || negS.size !== 3) return FAIL('B-radical', 'sqrtTriSum 项集不完整');
    return OK();
  }

  if (lemma === 'singleCbrt') {
    const top = stripNode(ctx.ast);
    if (!top || top.type !== 'bin' || top.op !== '-') return FAIL('B-radical', '单立方根立方要求顶层差式 L - R');
    const L = stripNode(top.l), R = stripNode(top.r);
    const L3 = cubePolyAst(L, vars), R3 = cubePolyAst(R, vars);
    if (!L3 || !R3) return FAIL('B-radical', '单立方根两侧无法精确立方为多项式');
    const expected = L3.sub(R3);
    const cg = node.childGoal ? polyOfSpec(node.childGoal) : null;
    if (!cg || !positiveMultiple(cg, expected)) return FAIL('B-radical', '单立方根子目标与 L³ - R³ 不一致');
    return checkNode(node.child, cg, ctx, strict, depth + 1);
  }

  if (lemma === 'singleRoot') {
    const top = stripNode(ctx.ast);
    if (!top || top.type !== 'bin' || top.op !== '-') return FAIL('B-radical', '单根式平方要求顶层差式 L - R');
    const L = stripNode(top.l), R = stripNode(top.r);
    // 要求左端 L ≥ 0（则 L² ≥ R² ⇒ L ≥ |R| ≥ R）；且两侧所有 sqrt 被开方量均符号非负
    const collectSqrts = (x, out) => {
      x = stripNode(x);
      if (!x) return;
      if (x.type === 'call' && x.fn === 'sqrt') { out.push(x.args[0]); return; }
      if (x.type === 'neg') collectSqrts(x.a, out);
      else if (x.type === 'bin') { collectSqrts(x.l, out); collectSqrts(x.r, out); }
    };
    const rads = [];
    collectSqrts(L, rads); collectSqrts(R, rads);
    if (!rads.length) return FAIL('B-radical', '单根式平方未检测到根号');
    for (const rad of rads) {
      const rp = astPoly(rad, vars);
      if (!rp || (!posPremise(rp) && !astNonneg(rad, ctx, false))) return FAIL('B-radical', '根号内被开方量非负前提未获符号认证');
    }
    // 分式根号情形 L = A / sqrt(B) ≥ R（B > 0, A ≥ 0）⇒ A² - B·R² ≥ 0
    if (L.type === 'bin' && L.op === '/' && isSqrtNode(stripNode(L.r))) {
      const A = stripNode(L.l), B = stripNode(stripNode(L.r).args[0]);
      const Ap = astPoly(A, vars), Bp = astPoly(B, vars);
      if (!Ap || !Bp || !posPremise(Ap) || !strictPremise(Bp)) return FAIL('B-radical', '分式单根式分子非负或分母严格正前提未获认证');
      const R2 = sqPolyAst(R, vars);
      if (!R2) return FAIL('B-radical', '分式单根式右端无法精确平方');
      const expected = Ap.mul(Ap).sub(Bp.mul(R2));
      const cg = node.childGoal ? polyOfSpec(node.childGoal) : null;
      if (!cg || !positiveMultiple(cg, expected)) return FAIL('B-radical', '分式单根式子目标与 A² - B·R² 不一致');
      return checkNode(node.child, cg, ctx, strict, depth + 1);
    }
    const Lp = astPoly(L, vars);
    const Lnonneg = Lp ? posPremise(Lp) : astNonneg(L, ctx, false);
    if (!Lnonneg) return FAIL('B-radical', '单根式平方要求左端非负前提获符号认证');
    const L2 = sqPolyAst(L, vars), R2 = sqPolyAst(R, vars);
    if (!L2 || !R2) return FAIL('B-radical', '单根式平方无法将两侧精确平方为有理多项式');
    const expected = L2.sub(R2);
    const cg = node.childGoal ? polyOfSpec(node.childGoal) : null;
    if (!cg || !positiveMultiple(cg, expected)) return FAIL('B-radical', '单根式平方子目标与 L² - R² 不一致');
    return checkNode(node.child, cg, ctx, strict, depth + 1);
  }

  if (lemma === 'sqrtLower') {
    const k = q(String(node.k || '2'));
    if (k.cmp(Q.from(2)) < 0) return FAIL('B-radical', '√(X²+Y²) ≥ (X+Y)/√k 要求 k ≥ 2');
    const top = stripNode(ctx.ast);
    if (!top || top.type !== 'bin' || top.op !== '-') return FAIL('B-radical', '目标不是差式，无法重建 √下界实例');
    const L = stripNode(top.l), R = stripNode(top.r);
    if (!isSqrtNode(L)) return FAIL('B-radical', '左端不是根式');
    const inner = stripNode(L.args[0]);
    if (!inner || inner.type !== 'bin' || inner.op !== '+') return FAIL('B-radical', '根号内不是 X²+Y²');
    const sq = (n) => {
      const x = stripNode(n);
      if (!x || x.type !== 'bin' || x.op !== '^') return null;
      const e = stripNode(x.r);
      if (!e || e.type !== 'num' || e.v !== '2') return null;
      return stripNode(x.l);
    };
    const X = astPoly(sq(inner.l), vars), Y = astPoly(sq(inner.r), vars);
    if (!X || !Y) return FAIL('B-radical', '√下界通道要求两个平方项');
    const div = stripNode(R);
    if (!div || div.type !== 'bin' || div.op !== '/' || !isSqrtNode(stripNode(div.r))) return FAIL('B-radical', '右端不是 (X+Y)/√k');
    const dv = stripNode(stripNode(div.r).args[0]);
    if (!dv || dv.type !== 'num') return FAIL('B-radical', '√k 的 k 不是数值');
    let dk; try { dk = q(dv.v); } catch (e) { return FAIL('B-radical', '√k 的 k 不是有理数'); }
    if (dk.cmp(k) !== 0) return FAIL('B-radical', '证书 k 与题面 √k 不一致');
    const S = X.add(Y);
    const XPY = astPoly(div.l, vars);
    if (!XPY || !samePoly(XPY, S)) return FAIL('B-radical', '右端分子与 X+Y 不逐项一致');
    const expected = S.scale(k).sub(S.mul(S));
    const cg = node.childGoal ? polyOfSpec(node.childGoal) : null;
    if (!cg || !positiveMultiple(cg, expected)) return FAIL('B-radical', '√下界去根号后的多项式与证书子目标不一致');
    return checkNode(node.child, cg, ctx, strict, depth + 1);
  }

  if (lemma === 'cauchy' || lemma === 'root') {
    const posRoots = [], negRoots = [], rest = [];
    for (const t of terms) {
      const nd = stripNode(t.node);
      if (isSqrtNode(nd)) (t.sign > 0 ? posRoots : negRoots).push(nd);
      else rest.push(t);
    }
    let Wp = null, Xs = [];
    if (lemma === 'cauchy') {
      if (negRoots.length < 2) return FAIL('B-radical', '柯西通道要求至少两个负号根式项');
      if (rest.some(t => countRoots(t.node) > 0)) return FAIL('B-radical', '柯西通道的剩余项仍含根式');
      Xs = negRoots.map(nd => astPoly(nd.args[0], vars));
      const Rp = polyOfTerms(rest, vars);
      if (!Rp) return FAIL('B-radical', '剩余项不是多项式');
      if (!posPremise(Rp)) return FAIL('B-radical', '右端非负前提未获符号认证（防线 C）');
      Wp = null;
      var _R = Rp, _isRoot = false;
    } else {
      if (posRoots.length !== 1 || negRoots.length < 2 || rest.length) return FAIL('B-radical', '单根式右端通道结构不匹配');
      Xs = negRoots.map(nd => astPoly(nd.args[0], vars));
      Wp = astPoly(posRoots[0].args[0], vars);
      if (!Wp || !posPremise(Wp)) return FAIL('B-radical', '右端根号内非负前提未获符号认证');
      var _R = Wp, _isRoot = true;
    }
    if (Xs.some(x => !x || !posPremise(x))) return FAIL('B-radical', '根号内 X_i ≥ 0 前提未获符号认证（防线 C）');
    const n = Xs.length;
    const num = n; // 占位，下面计算
    const rt = _R;
    let expected;
    const W = (node.W || []).map(s => { try { return toPoly(parse(s, 'poly'), vars); } catch (e) { return null; } });
    if (W.length) {
      if (W.length !== n) return FAIL('B-radical', '加权柯西的权重个数与根式项数不一致');
      if (W.some(w => !w || w.isZero() || !strictPremise(w))) return FAIL('B-radical', '权重 W_i > 0 前提未获符号认证');
      let prodW = Poly.constant(vars.length, 1);
      for (const w of W) prodW = prodW.mul(w);
      const sumW = W.reduce((a, b) => a.add(b), new Poly(vars.length));
      let inner = new Poly(vars.length);
      for (let i = 0; i < n; i++) {
        let t = Xs[i];
        for (let j = 0; j < n; j++) if (j !== i) t = t.mul(W[j]);
        inner = inner.add(t);
      }
      expected = rt.mul(rt).mul(prodW).sub(sumW.mul(inner));
      if (_isRoot) expected = rt.mul(prodW).sub(sumW.mul(inner));
    } else {
      let sX = new Poly(vars.length);
      for (const x of Xs) sX = sX.add(x);
      expected = _isRoot ? rt.sub(sX.scale(new Q(B(n)))) : rt.mul(rt).sub(sX.scale(new Q(B(n))));
    }
    const cg = node.childGoal ? polyOfSpec(node.childGoal) : null;
    if (!cg || !positiveMultiple(cg, expected)) return FAIL('B-radical', '去根号后的目标式与引理实例不逐项一致');
    return checkNode(node.child, cg, ctx, strict, depth + 1);
  }

  if (lemma === 'holder') {
    const fracs = [], rest = [];
    for (const t of terms) {
      const nd = stripNode(t.node);
      if (t.sign > 0 && nd.type === 'bin' && nd.op === '/' && isRootNode(stripNode(nd.r))) fracs.push({ A: stripNode(nd.l), B: stripNode(nd.r) });
      else rest.push(t);
    }
    if (fracs.length < 2) return FAIL('B-radical', 'Hölder 通道要求至少两个分式根式项');
    let constSum = Q0;
    for (const t of rest) {
      const nd = stripNode(t.node);
      if (nd.type !== 'num') return FAIL('B-radical', 'Hölder 通道的剩余项必须是常数');
      const v = parseFloat(nd.v);
      if (!isFinite(v)) return FAIL('B-radical', 'Hölder 常数项无法解析');
      constSum = constSum.add((t.sign > 0 ? q(nd.v) : q(nd.v).neg()));
    }
    const C = constSum.neg();
    if (C.sign() <= 0) return FAIL('B-radical', 'Hölder 常数 C 必须为正');
    const kind = new Set(fracs.map(f => f.B.fn));
    if (kind.size !== 1) return FAIL('B-radical', 'Hölder 根式类型不一致');
    const As = fracs.map(f => astPoly(f.A, vars));
    const Bs = fracs.map(f => astPoly(stripNode(f.B.args[0]), vars));
    if (As.some(x => !x || !strictPremise(x)) || Bs.some(x => !x || !strictPremise(x))) {
      return FAIL('B-radical', 'Hölder 的 A_i>0、B_i>0 前提未获符号认证（防线 C）');
    }
    const sumA = As.reduce((a, b) => a.add(b), new Poly(vars.length));
    const variant = String(node.variant || 'p1');
    let expected;
    if (variant === 'p1') {
      let sAB = new Poly(vars.length);
      for (let i = 0; i < As.length; i++) sAB = sAB.add(As[i].mul(Bs[i]));
      expected = sumA.pow(3).sub(sAB.scale(C.mul(C)));
    } else if (variant === 'p-2') {
      // (ΣA_i/√B_i)²(ΣB_i/A_i²) ≥ n³ ⇒ 清分母：n³·ΠA_i² − C²·Σ(B_i·Π_{j≠i}A_j²)
      let prodA2 = Poly.constant(vars.length, 1);
      for (const a of As) prodA2 = prodA2.mul(a.mul(a));
      let s = new Poly(vars.length);
      for (let i = 0; i < As.length; i++) {
        let t = Bs[i];
        for (let j = 0; j < As.length; j++) if (j !== i) t = t.mul(As[j].mul(As[j]));
        s = s.add(t);
      }
      expected = prodA2.scale(new Q(B(As.length)).pow(3)).sub(s.scale(C.mul(C)));
    } else if (variant === 'cbrt') {
      const sB = Bs.reduce((a, b) => a.add(b), new Poly(vars.length));
      expected = sumA.pow(3).sub(sB.scale(C.pow(3)));
    } else {
      return FAIL('B-radical', `Hölder 变体 ${variant} 尚无微核校验分支`);
    }
    const cgH = node.childGoal ? polyOfSpec(node.childGoal) : null;
    if (!cgH || !positiveMultiple(cgH, expected)) return FAIL('B-radical', 'Hölder 去根式后的目标式与引理实例不一致');
    return checkNode(node.child, cgH, ctx, strict, depth + 1);
  }

  if (lemma === 'mono') {
    const power = node.power === 3 ? 3 : 2;
    const nv = ctx.vars.map((_, i) => 'x y z w'.split(' ')[i]);
    const expsOf = (nd, vs) => {
      const n2 = stripNode(nd);
      if (!n2) return null;
      if (n2.type === 'num') { const v = parseFloat(n2.v); return v === 1 ? new Array(vs.length).fill(0) : null; }
      if (n2.type === 'name') { const i = vs.indexOf(n2.name); if (i < 0) return null; const e = new Array(vs.length).fill(0); e[i] = 1; return e; }
      if (n2.type === 'bin' && n2.op === '*') { const a = expsOf(n2.l, vs), b = expsOf(n2.r, vs); return a && b ? a.map((x, i) => x + b[i]) : null; }
      if (n2.type === 'bin' && n2.op === '^') {
        const base = expsOf(n2.l, vs); const ex = stripNode(n2.r);
        if (!base || !ex || ex.type !== 'num') return null;
        // 只接受非负整数指数；有理指数（1/2、0.5）绝不能被截断成整数后静默继续
        if (!/^\d+$/.test(String(ex.v).trim())) return null;
        const k = parseInt(ex.v, 10);
        if (!isFinite(k) || k < 0) return null;
        return base.map(x => x * k);
      }
      return null;
    };
    const recAst = (nd) => {
      const n2 = stripNode(nd);
      if (!n2) return null;
      if (isRootNode(n2)) { const e = expsOf(stripNode(n2.args[0]), vars); return e ? { k: 'mono', e } : null; }
      if (n2.type === 'num') return { k: 'num', v: n2.v };
      if (n2.type === 'name') { const i = vars.indexOf(n2.name); return i < 0 ? null : { k: 'pow', i }; }
      if (n2.type === 'neg') { const a = recAst(n2.a); return a && { k: 'neg', a }; }
      if (n2.type === 'bin') { const l = recAst(n2.l), r = recAst(n2.r); return l && r ? { k: n2.op, l, r } : null; }
      return null;
    };
    const built = recAst(ctx.ast);
    if (!built) return FAIL('B-radical', '单项式根式代换结构不匹配');
    const nn = nv.length;
    const oneNN = () => Poly.constant(nn, Q1);
    const cancelMono = (r) => {
      if (!r || !r.num || !r.den || r.num.isZero() || r.den.isZero()) return r;
      const minE = new Array(nn).fill(Infinity);
      for (const k of r.num.m.keys()) { const e = k.split(',').map(Number); for (let i = 0; i < nn; i++) if (e[i] < minE[i]) minE[i] = e[i]; }
      for (const k of r.den.m.keys()) { const e = k.split(',').map(Number); for (let i = 0; i < nn; i++) if (e[i] < minE[i]) minE[i] = e[i]; }
      if (!minE.some(v => Number.isFinite(v) && v > 0)) return r;
      const sh = (P) => { const out = new Poly(nn); for (const [k, v] of P.m) { const e = k.split(',').map(Number); for (let i = 0; i < nn; i++) e[i] -= minE[i]; out.m.set(e.join(','), v); } return out; };
      return { num: sh(r.num), den: sh(r.den) };
    };
    const toRatRec = (b) => {
      if (!b || typeof b !== 'object') return null;
      switch (b.k) {
        case 'num': return { num: Poly.constant(nn, q(b.v)), den: oneNN() };
        case 'pow': return { num: Poly.var(nn, b.i).pow(power), den: oneNN() };
        case 'mono': {
          let t = Poly.constant(nn, Q1);
          for (let i = 0; i < b.e.length; i++) {
            if (!Number.isInteger(b.e[i]) || b.e[i] < 0) return null;
            t = t.mul(Poly.var(nn, i).pow(b.e[i]));
          }
          return { num: t, den: oneNN() };
        }
        case 'neg': { const a = toRatRec(b.a); return a ? { num: a.num.neg(), den: a.den } : null; }
        case '+': { const l = toRatRec(b.l), r = toRatRec(b.r); return l && r ? cancelMono({ num: l.num.mul(r.den).add(r.num.mul(l.den)), den: l.den.mul(r.den) }) : null; }
        case '-': { const l = toRatRec(b.l), r = toRatRec(b.r); return l && r ? cancelMono({ num: l.num.mul(r.den).sub(r.num.mul(l.den)), den: l.den.mul(r.den) }) : null; }
        case '*': { const l = toRatRec(b.l), r = toRatRec(b.r); return l && r ? cancelMono({ num: l.num.mul(r.num), den: l.den.mul(r.den) }) : null; }
        case '/': {
          const l = toRatRec(b.l), r = toRatRec(b.r);
          if (!l || !r || r.num.isZero() || !coeffNonneg(r.num) || !coeffNonneg(r.den)) return null;
          return cancelMono({ num: l.num.mul(r.den), den: l.den.mul(r.num) });
        }
        default: return null;
      }
    };
    const expRat = toRatRec(built);
    if (!expRat || !expRat.den || !coeffNonneg(expRat.den)) return FAIL('B-radical', '单项式代换后分母非正，超出微核校验范围');
    const expected = expRat.num;
    const cgM = node.childGoal ? polyOfSpec(node.childGoal) : null;
    if (!cgM || (!positiveMultiple(cgM, expected) && !samePoly(cgM, expected))) return FAIL('B-radical', '单项式代换后的目标式与内核重建结果不一致');
    const powSubs = nv.map((_, i) => Poly.var(nn, i).pow(power));
    const subCons = nv.map((_, i) => ({ type: 'ineq', P: Poly.var(nn, i), strict: false }));
    for (const c of (ctx.cons || [])) {
      if (c.type === 'eq' && c.P) {
        try {
          const ep2 = c.P.substitute(powSubs, nn);
          if (ep2 && !ep2.isZero()) subCons.push({ type: 'eq', P: ep2, strict: false });
        } catch (e) { /* skip */ }
      }
    }
    const ctx2 = { vars: nv, domain: 'R_+', rat: null, ast: null, cons: subCons };
    return checkNode(node.child, cgM, ctx2, strict, depth + 1);
  }
  return FAIL('B-radical', `未知根式引理 ${lemma}`);
}

// ---------- 绝对值 / 单根式平方 ----------
function checkAbsEven(node, ctx, strict, depth) {
  if (!ctx.ast) return FAIL('B-abs', '缺少原始语法树');
  let changed = 0;
  const rec = (nd) => {
    if (!nd || typeof nd !== 'object') return nd;
    if (nd.type === 'paren') return { ...nd, a: rec(nd.a) };
    if (nd.type === 'neg') return { ...nd, a: rec(nd.a) };
    if (nd.type === 'call') return nd.fn === 'abs' ? nd : { ...nd, args: nd.args.map(rec) };
    if (nd.type !== 'bin') return nd;
    if (nd.op === '^') {
      const base = stripNode(nd.l), ex = stripNode(nd.r);
      const even = ex && ex.type === 'num' && /^\d+$/.test(ex.v) && Number(ex.v) % 2 === 0;
      if (base && base.type === 'call' && base.fn === 'abs' && even) { changed++; return { type: 'bin', op: '^', l: rec(base.args[0]), r: nd.r }; }
    }
    return { ...nd, l: rec(nd.l), r: rec(nd.r) };
  };
  const out = rec(ctx.ast);
  if (!changed) return FAIL('B-abs', '目标式中没有 |E|^{2k} 结构');
  let P;
  try { P = toPoly(out, ctx.vars); } catch (e) { return FAIL('B-abs', '消去偶次幂后仍不是多项式'); }
  const cgA = node.childGoal ? polyOfSpec(node.childGoal) : null;
  if (!cgA || !positiveMultiple(cgA, P)) return FAIL('B-abs', '消去偶次幂后的目标式与内核结果不一致');
  return checkNode(node.child, cgA, ctx, strict, depth + 1);
}
// 绝对值三角不等式 |X|+|Y| ≥ |X+Y|：微核独立重解析题面并逐项比对 X、Y、Z。
function checkAbsTriangle(node, ctx, strict, depth) {
  if (!ctx.ast) return FAIL('B-abs', '缺少原始语法树');
  const X = polyOfSpec(node.X), Y = polyOfSpec(node.Y), Z = polyOfSpec(node.Z);
  if (!X || !Y || !Z || !samePoly(X.add(Y), Z)) return FAIL('B-abs', 'X+Y 与 Z 不恒等');
  const top = stripNode(ctx.ast);
  if (!top || top.type !== 'bin' || top.op !== '-') return FAIL('B-abs', '目标不是差式');
  const flatTermsAst = (n, sign, out) => {
    const x = stripNode(n);
    if (!x) return out;
    if (x.type === 'neg') return flatTermsAst(x.a, -sign, out);
    if (x.type === 'bin' && x.op === '+') { flatTermsAst(x.l, sign, out); flatTermsAst(x.r, sign, out); return out; }
    if (x.type === 'bin' && x.op === '-') { flatTermsAst(x.l, sign, out); flatTermsAst(x.r, -sign, out); return out; }
    out.push({ node: x, sign }); return out;
  };
  const ts = flatTermsAst(top, 1, []);
  const absTs = ts.filter(t => t.node.type === 'call' && t.node.fn === 'abs');
  if (absTs.length !== 3) return FAIL('B-abs', '三角不等式要求恰好三个绝对值项');
  const pos = absTs.filter(t => t.sign > 0), neg = absTs.filter(t => t.sign < 0);
  if (pos.length !== 2 || neg.length !== 1) return FAIL('B-abs', '绝对值项符号分布不匹配');
  const argPoly = (t) => astPoly(t.node.args[0], ctx.vars);
  const ps = pos.map(argPoly), ns = argPoly(neg[0]);
  if (ps.some(p => !p) || !ns) return FAIL('B-abs', '绝对值参数不是多项式');
  const claimSet = [X, Y], found = new Array(2).fill(false);
  for (const p of ps) {
    let hit = -1;
    for (let i = 0; i < 2; i++) if (!found[i] && samePoly(p, claimSet[i])) { hit = i; break; }
    if (hit < 0) return FAIL('B-abs', '题面正号绝对值参数与证书 X/Y 不一致');
    found[hit] = true;
  }
  if (!samePoly(ns, Z)) return FAIL('B-abs', '题面负号绝对值参数与证书 Z 不一致');
  return OK();
}
function checkAbsSquare(node, ctx, strict, depth) {
  if (!ctx.ast) return FAIL('B-abs', '缺少原始语法树');
  const top = stripNode(ctx.ast);
  if (!top || top.type !== 'bin' || top.op !== '-') return FAIL('B-abs', '目标式不是差式');
  const L = stripNode(top.l), R = stripNode(top.r);
  const isAbs = (n) => !!n && n.type === 'call' && n.fn === 'abs';
  let E = null, Rn = null, absOnLeft = false;
  if (!isAbs(L) && isAbs(R)) { Rn = L; E = stripNode(R.args[0]); }
  else if (isAbs(L) && !isAbs(R)) { Rn = R; E = stripNode(L.args[0]); absOnLeft = true; }
  else return FAIL('B-abs', '目标式中绝对值不是「一项减一项」结构');
  const Rp = astPoly(Rn, ctx.vars), Ep = astPoly(E, ctx.vars);
  if (!Rp || !Ep) return FAIL('B-abs', '绝对值两侧不是多项式');
  if (!absOnLeft && !symbolicallyNonneg(Rp, ctx, false)) return FAIL('B-abs', 'R ≥ 0 前提未获符号认证（防线 C）');
  const expected = absOnLeft ? Ep.mul(Ep).sub(Rp.mul(Rp)) : Rp.mul(Rp).sub(Ep.mul(Ep));
  const cgS = node.childGoal ? polyOfSpec(node.childGoal) : null;
  if (!cgS || !positiveMultiple(cgS, expected)) return FAIL('B-abs', '平方化后的目标式与内核结果不一致');
  return checkNode(node.child, cgS, ctx, strict, depth + 1);
}
function checkSqrtSquare(node, ctx, strict, depth) {
  if (!ctx.ast) return FAIL('B-sqrt', '缺少原始语法树');
  const top = stripNode(ctx.ast);
  if (!top || top.type !== 'bin' || top.op !== '-') return FAIL('B-sqrt', '目标式不是差式');
  const L = stripNode(top.l), R = stripNode(top.r);
  const varRoots = (n) => {
    const nd = stripNode(n);
    if (!nd) return 0;
    if (isSqrtNode(nd)) { try { return collectVars(nd.args[0]).size > 0 ? 1 : 0; } catch (e) { return 1; } }
    if (nd.type === 'neg') return varRoots(nd.a);
    if (nd.type === 'bin') return varRoots(nd.l) + varRoots(nd.r);
    if (nd.type === 'call') return nd.args.reduce((s, a) => s + varRoots(a), 0);
    return 0;
  };
  let A = null, Bp = null, leftRoot = false;
  if (isSqrtNode(L) && varRoots(R) === 0) { A = stripNode(L.args[0]); Bp = R; leftRoot = true; }
  else if (isSqrtNode(R) && varRoots(L) === 0) { A = stripNode(R.args[0]); Bp = L; }
  else return FAIL('B-sqrt', '单根式平方化结构不匹配');
  const Ap = astPoly(A, ctx.vars);
  if (!Ap) return FAIL('B-sqrt', '根号内不是多项式');
  // 平方化等价前提：A ≥ 0（根号内可定义）且 B ≥ 0（平方在非负侧保序）；两者都必须符号认证
  if (!symbolicallyNonneg(Ap, ctx, false)) return FAIL('B-sqrt', 'A ≥ 0 前提未获符号认证（防线 C）');
  let expected = null;
  const Bpp = astPoly(Bp, ctx.vars);
  if (Bpp) {
    if (!symbolicallyNonneg(Bpp, ctx, false)) return FAIL('B-sqrt', 'B ≥ 0 前提未获符号认证（防线 C）');
    const B2 = Bpp.mul(Bpp);
    expected = leftRoot ? Ap.sub(B2) : B2.sub(Ap);
  } else {
    // B 含常数根式（如 (a+b)/√2）：平方后仍为有理系数多项式
    const Bsq = sqPolyAst(Bp, ctx.vars);
    if (Bsq) {
      if (!astNonneg(Bp, ctx, false)) return FAIL('B-sqrt', 'B ≥ 0 前提未获符号认证（防线 C）');
      expected = leftRoot ? Ap.sub(Bsq) : Bsq.sub(Ap);
    } else {
      // B 为有理式（如 2ab/(a+b)）：分母须可符号定号，再以分母平方通分
      const rb = ratOf(Bp, ctx.vars);
      if (!rb || !rb.num || rb.den.isZero() || !denNonnegOnDomain(rb.den, ctx)) return FAIL('B-sqrt', 'B 不是可定号的有理式');
      if (!symbolicallyNonneg(rb.num, ctx, false)) return FAIL('B-sqrt', 'B ≥ 0 前提未获符号认证（防线 C）');
      const num = rb.num.mul(rb.num), cross = Ap.mul(rb.den.mul(rb.den));
      expected = leftRoot ? cross.sub(num) : num.sub(cross);
    }
  }
  if (!expected) return FAIL('B-sqrt', '无法重建平方化后的目标式');
  const cgQ = node.childGoal ? polyOfSpec(node.childGoal) : null;
  // 子证书只能绑定到平方化后的子目标（A−B² 或 B²−A），绝不允许直接拿 childGoal 撞原目标 G
  if (!cgQ || !positiveMultiple(cgQ, expected)) return FAIL('B-sqrt', '平方化后的目标式与内核结果不一致');
  return checkNode(node.child, cgQ, ctx, strict, depth + 1);
}

// ---------- 防线 D：定向反例自检（纯精确有理求值，不做任何概率判定） ----------
function pointFeasible(pt, ctx) {
  for (const c of ctx.cons) {
    let v;
    try { v = c.P.evaluate(pt); } catch (e) { return false; }
    if (c.type === 'eq') { if (!v.isZero()) return false; }
    else if (c.strict ? v.sign() <= 0 : v.sign() < 0) return false;
    // 有理约束通分时记录的原始分母：必须非零，否则该点不在原约束域内
    if (c.den) {
      let dv;
      try { dv = c.den.evaluate(pt); } catch (e) { return false; }
      if (dv.isZero()) return false;
    }
  }
  return true;
}
function selfAttack(claim, ctx, strict) {
  if (!claim) return null;
  if (claim.isZero()) return strict ? '差式恒等（处处取等），严格不等号不成立' : null;
  const n = ctx.vars.length;
  const P = ['1', '0', '2', '1/2', '3', '1/3', '5/2'];
  const cand = [];
  const mk = (f) => Array.from({ length: n }, (_, i) => q(f(i)));
  cand.push(mk(() => '1'));
  cand.push(mk(() => '0'));
  cand.push(mk(() => '2'));
  cand.push(mk(i => String(i + 1)));
  cand.push(mk(i => (i === 0 ? '1' : '2')));
  for (const s of P) cand.push(mk(() => s));
  for (let i = 0; i < n; i++) { cand.push(mk(k => (k === i ? '0' : '1'))); cand.push(mk(k => (k === i ? '1/2' : '2'))); }
  // a+b+c=0 符号交替超平面（含负坐标）
  cand.push(mk(i => (i === 1 ? '-1' : i === 2 ? '0' : '1')));
  cand.push(mk(i => (i === 0 ? '2' : '-1')));
  cand.push(mk(i => (i % 2 ? '-1' : '1')));
  for (const pt of cand) {
    if (!pointFeasible(pt, ctx)) continue;
    let v;
    try { v = claim.evaluate(pt); } catch (e) { continue; }
    if (v.sign() < 0) return `定向反例：点 (${pt.map(x => x.toString()).join(', ')}) 处差式为负`;
    if (strict && v.isZero()) return `定向反例：点 (${pt.map(x => x.toString()).join(', ')}) 处差式取零，严格不等号不成立`;
  }
  return null;
}

// ---------- 唯一签发入口 ----------
export const CERT_STATS = { signed: 0, intercepted: 0, byCode: {} };

/** 调试用：只跑防线 A + B，返回首个失败码与栈（不参与签发）。 */
export function _debugVerify(rawInput, constraints, cert, opts = {}) {
  const b = bindTarget(rawInput, constraints, opts);
  const ctx = { vars: b.vars, domain: b.domain, cons: b.cons, ast: b.ast, rat: b.rat, ir: b.ir };
  let claim = b.G;
  let cg = claim;
  if (cert && cert.goal) { try { cg = polyOfSpec(cert.goal); } catch (e) { cg = claim; } }
  try { return { ok: true, res: checkNode(cert, cg, ctx, b.relation === '>', 0), vars: b.vars, G: b.G, numTerms: b.G ? b.G.m.size : 0 }; }
  catch (e) { return { ok: false, err: e.message, stack: e.stack }; }
}

function certifyCore(rawInput, constraints, res, opts = {}) {
  if (!res || res.status !== 'proved') return { ok: true, skipped: true };
  const veto = (code, reason) => {
    CERT_STATS.intercepted++;
    CERT_STATS.byCode[code] = (CERT_STATS.byCode[code] || 0) + 1;
    return { ok: false, code, reason };
  };
  // 防线 D-1：远端默认拒绝（白名单放行：必须已由本地精确展开比对通过）
  if (res.source === 'backend') {
    return veto('D-remote', '远端证书未经本地精确展开核验（ok:null / 不可解析 / 仅数值抽检），按白名单拒绝签发');
  }
  // 防线 D-2：五法官一票否决（fail 或 skip 一律禁止签发）
  const js = res.judges || [];
  if (!js.length) return veto('D-judges', '候选缺少法官审计结果');
  const bad = js.find(j => j.verdict !== 'pass');
  if (bad) return veto('D-judges', `法官 ${bad.judge} 判为 ${bad.verdict}（${bad.evidence || ''}）`);
  let b;
  try { b = bindTarget(rawInput, constraints, opts); }
  catch (e) { return veto('A-parse', '独立重解析失败：' + (e && e.message)); }
  if (!b) return veto('A-parse', '独立重解析无结果');
  // 常数类：精确证书（atan / 代数）优先，60 位定点只兜底非零符号
  if (b.taskClass === 'B') {
    const candB = res.cert;
    let exB = null;
    try {
      const termsB = toTerms(parse(b.ir.goal, 'const'));
      exB = exactConstEval(termsB);
    } catch (e) { exB = null; }
    if (candB && candB.k === 'atan') {
      if (!exB || !exB.ok) return veto('B-const', '候选 atan 证书无法被独立重放：' + ((exB && exB.reason) || '重解析失败'));
      const diff = compareAtanCert(candB, exB.cert);
      if (diff) return veto('B-const', diff);
      if (!exB.zero) return veto('A-direction', 'atan 恒等式独立重放后残差不为 0');
      if (b.ir.relation === '>') return veto('A-direction', '严格不等号在精确取等处不成立');
      CERT_STATS.signed++;
      return { ok: true, note: 'atan 恒等式精确证书（Q(i) 乘法 + 标量折叠双路独立重放）' };
    }
    if (exB && exB.ok && exB.zero) {
      if (b.ir.relation === '>') return veto('A-direction', '严格不等号在精确取等处不成立');
      CERT_STATS.signed++;
      return { ok: true, note: '精确代数常数相等证书（Q(√2,√3) 系数全零）' };
    }
    const s = constSign(b.ir);
    if (s.sign === null) return veto('B-const', '常数残差落在精度噪声区间，无法给出精确符号');
    const wantStrict = b.ir.relation === '>';
    const holds = wantStrict ? s.sign > 0 : s.sign >= 0;
    if (!holds) return veto('A-direction', '常数方向与结论相反（方向绑定失败）');
    CERT_STATS.signed++;
    return { ok: true, note: '常数残差符号精确核验' };
  }
  const cand = res.cert;
  if (!cand) return veto('B-missing', '候选未提供结构化证书（引擎仍按旧路径直接签发 proved）');
  // 引擎声明的实际目标式（可能有正有理倍数差异，逐项核验按正比例放行）
  if (!cand.goal && res.claim) cand.goal = res.claim;
  // 防线 A：方向 / 变量集绑定
  if (cand.relation && cand.relation !== b.relation) return veto('A-direction', `方向不一致：候选 ${cand.relation} vs 独立重解析 ${b.relation}`);
  if (cand.vars && cand.goal && cand.vars.join(',') !== b.vars.join(',')) return veto('A-vars', `变量集不一致：候选 [${cand.vars}] vs 重解析 [${b.vars}]`);
  const strict = b.relation === '>';
  const ctx = { vars: b.vars, domain: b.domain, cons: b.cons, ast: b.ast, rat: b.rat, ir: b.ir };
  let claim = b.G;
  if (cand.goal) {
    let cg;
    try { cg = polyOfSpec(cand.goal); } catch (e) { return veto('A-goal', '候选目标式无法还原'); }
    if (!b.G) claim = null;
    else if (!positiveMultiple(cg, b.G)) return veto('A-goal', '候选目标式与独立重解析结果不一致（方向反转或目标被替换）');
    else claim = cg;
  }
  // 防线 B：精确微核
  let r;
  try { r = checkNode(cand, claim, ctx, strict, 0); }
  catch (e) { return { ...veto('B-exception', '微核核验异常：' + (e && e.message)), stack: e && e.stack }; }
  if (!r.ok) return veto(r.code, r.reason);
  // 防线 D-3：定向反例自检
  let atk = null;
  try { atk = selfAttack(claim, ctx, strict); } catch (e) { atk = null; }
  if (atk) return veto('D-counterexample', atk);
  CERT_STATS.signed++;
  return { ok: true, note: r.note || '' };
}

// 微核顶层异常隔离：任何未预期异常都降级为 unsolved 候选（Fail-Closed），绝不抛给调用方造成 crash。
export function certifyOrDowngrade(rawInput, constraints, res, opts = {}) {
  try {
    return certifyCore(rawInput, constraints, res, opts);
  } catch (e) {
    CERT_STATS.intercepted++;
    CERT_STATS.byCode['B-exception'] = (CERT_STATS.byCode['B-exception'] || 0) + 1;
    return { ok: false, code: 'B-exception', reason: '微核核验异常：' + ((e && e.message) || e) };
  }
}

// 可信基身份元数据（仅用于外部可复核与证书签名标识，不参与核验判定）
export const KERNEL_META = Object.freeze({
  name: 'Inequality Studio Fail-Closed Microkernel',
  version: '2.1.0',
  sha256: '9427b3d8f3f89a9b6c34b20f32b839dc4126a601b3e000a5f5473a48cbe57fc5',
  defenses: ['A-绑定与方向', 'B-精确微核重放', 'C-前提与域认证', 'D-五项检查与定向反例']
});
