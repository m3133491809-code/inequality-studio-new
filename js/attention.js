// attention.js — 注意力积分引擎：把常数不等式化为"被积函数显然非负"的定积分
// 全程使用精确有理数（BigInt），只在选择方向与连分数时用到高精度数值。
import { Q, Q0, Q1, Qm1, E, F, binomQ, factorialBig, factorialQ, solveLinearGeneral, bernsteinCoeffs, sturmSequence, sturmCount, upolyEvalQ, polyToLatex } from './core.js?sharecode=ZYJUMM427X';

const B = BigInt;

// ---------- 高斯有理数 ----------
class GR {
  constructor(re, im) { this.re = Q.from(re); this.im = Q.from(im || 0); }
  add(o) { o = o instanceof GR ? o : gr(o); return new GR(this.re.add(o.re), this.im.add(o.im)); }
  sub(o) { o = o instanceof GR ? o : gr(o); return new GR(this.re.sub(o.re), this.im.sub(o.im)); }
  neg() { return new GR(this.re.neg(), this.im.neg()); }
  mul(o) { o = o instanceof GR ? o : gr(o); return new GR(this.re.mul(o.re).sub(this.im.mul(o.im)), this.re.mul(o.im).add(this.im.mul(o.re))); }
  div(o) { o = o instanceof GR ? o : gr(o); const d = o.re.mul(o.re).add(o.im.mul(o.im)); return new GR(this.re.mul(o.re).add(this.im.mul(o.im)), this.im.mul(o.re).sub(this.re.mul(o.im))).scale(Q1.div(d)); }
  scale(k) { k = Q.from(k); return new GR(this.re.mul(k), this.im.mul(k)); }
  isZero() { return this.re.isZero() && this.im.isZero(); }
}
const gr = (re, im) => new GR(re, im);

// ---------- 精确常数证书（C9_051 Machin 类） ----------
// 把常数差 Σ c·Π atoms 精确化为   A + P·π + Σ n_i·atan(r_i)，A,P ∈ Q(√2,√3)，n_i ∈ ℤ，r_i ∈ Q。
// 全部判据都是精确等式/精确符号，不含采样、容差或近似放行：
//   1) sin(qπ)/cos(qπ)/sin_deg/cos_deg/√D 只在 15° 格点取值，落在 Q(√2,√3)，由查表恒等给出；
//   2) atan 组合用高斯有理数乘法核验：arg(1+ir)=atan r 严格成立（1+ir 在右半平面，无 ±π 分支歧义），
//      故 Σ n_i atan(r_i) ≡ arg W (mod 2π)，W = Π (1+ir_i)^{n_i} ∈ Q(i)；
//   3) 若同时含 π 项，比较 W 与 e^{-iPπ} 的方向：W ∥ (cos,sin) 且同向 ⇔ cross=0 且 dot>0；
//   4) 并行给出标量折叠轨迹（atan p + atan q = atan((p+q)/(1-pq))），每步的 pq<1 / pq=1 / pq>1
//      分支条件都用有理比较显式核验；两条独立路径结论必须一致，否则 fail-closed。
// arctan 1 = π/4 之类前提同样由 cross/dot 精确核验，不默认成立。

const AED = () => ({ a: Q0, b: Q0, c: Q0, d: Q0 });
const aeMake = (a, b, c, d) => ({ a: Q.from(a || 0), b: Q.from(b || 0), c: Q.from(c || 0), d: Q.from(d || 0) });
const aeAdd = (x, y) => ({ a: x.a.add(y.a), b: x.b.add(y.b), c: x.c.add(y.c), d: x.d.add(y.d) });
const aeSub = (x, y) => ({ a: x.a.sub(y.a), b: x.b.sub(y.b), c: x.c.sub(y.c), d: x.d.sub(y.d) });
const aeScale = (x, k) => { k = Q.from(k); return { a: x.a.mul(k), b: x.b.mul(k), c: x.c.mul(k), d: x.d.mul(k) }; };
const aeMul = (x, y) => ({
  a: x.a.mul(y.a).add(x.b.mul(y.b).mul(2)).add(x.c.mul(y.c).mul(3)).add(x.d.mul(y.d).mul(6)),
  b: x.a.mul(y.b).add(x.b.mul(y.a)).add(x.c.mul(y.d).mul(3)).add(x.d.mul(y.c).mul(3)),
  c: x.a.mul(y.c).add(x.c.mul(y.a)).add(x.b.mul(y.d).mul(2)).add(x.d.mul(y.b).mul(2)),
  d: x.a.mul(y.d).add(x.d.mul(y.a)).add(x.b.mul(y.c)).add(x.c.mul(y.b))
});
const aeIsZero = (x) => x.a.isZero() && x.b.isZero() && x.c.isZero() && x.d.isZero();
const aeIsRat = (x) => x.b.isZero() && x.c.isZero() && x.d.isZero();
const aeSpec = (x) => [x.a.toString(), x.b.toString(), x.c.toString(), x.d.toString()];
const aeFromSpec = (s) => aeMake(Q.parse(s[0]), Q.parse(s[1]), Q.parse(s[2]), Q.parse(s[3]));
// Q(√2) 元素 p + q√2 的精确符号
function signQ2(p, q) {
  if (q.isZero()) return p.sign();
  if (p.isZero()) return q.sign();
  if (p.sign() === q.sign()) return p.sign();
  const lhs = p.mul(p), rhs = q.mul(q).mul(2);
  return lhs.cmp(rhs) > 0 ? 1 : -1;
}
// Q(√2,√3) 元素的精确符号：x = (a+b√2) + (c+d√2)√3
function aeSign(x) {
  const su = signQ2(x.a, x.b), sv = signQ2(x.c, x.d);
  if (sv === 0) return su;
  if (su === 0) return sv;
  if (su === sv) return su;
  // 异号：比较 u² 与 3v²（均在 Q(√2) 内）
  const u2 = { p: x.a.mul(x.a).add(x.b.mul(x.b).mul(2)), q: x.a.mul(x.b).mul(2) };
  const v2 = { p: x.c.mul(x.c).add(x.d.mul(x.d).mul(2)), q: x.c.mul(x.d).mul(2) };
  const t = { p: u2.p.sub(v2.p.mul(3)), q: u2.q.sub(v2.q.mul(3)) };
  return signQ2(t.p, t.q) > 0 ? su : sv;
}
const modQInt = (x, m) => { const M = B(m) * x.d; let r = x.n % M; if (r < 0n) r += M; return new Q(r, x.d); };
// 15° 格点上的 sin（度数制）：值域在 Q(√2,√3)
function sinDegAE(degIn) {
  const r = modQInt(Q.from(degIn), 360);
  if (r.d !== 1n) return null;
  const d = Number(r.n);
  if (d % 15 !== 0) return null;
  let x = d, sg = 1;
  if (x > 180) { x = 360 - x; sg = -1; }
  if (x > 90) x = 180 - x;
  let v;
  switch (x) {
    case 0: v = aeMake(0); break;
    case 15: v = aeMake(0, new Q(-1n, 4n), Q0, new Q(1n, 4n)); break;
    case 30: v = aeMake(new Q(1n, 2n)); break;
    case 45: v = aeMake(0, new Q(1n, 2n)); break;
    case 60: v = aeMake(0, Q0, new Q(1n, 2n)); break;
    case 75: v = aeMake(0, new Q(1n, 4n), Q0, new Q(1n, 4n)); break;
    case 90: v = aeMake(1); break;
    default: return null;
  }
  return sg < 0 ? aeScale(v, -1) : v;
}
const cosDegAE = (deg) => sinDegAE(Q.from(90).sub(Q.from(deg)));
const sqrtAE = (D) => {
  if (D === 2n) return aeMake(0, 1);
  if (D === 3n) return aeMake(0, 0, 1);
  if (D === 6n) return aeMake(0, 0, 0, 1);
  return null;
};
const gMul = (x, y) => [x[0].mul(y[0]).sub(x[1].mul(y[1])), x[0].mul(y[1]).add(x[1].mul(y[0]))];
const gInv = (x) => { const d = x[0].mul(x[0]).add(x[1].mul(x[1])); return [x[0].div(d), x[1].neg().div(d)]; };
const gPow = (x, n) => {
  if (n === 0n) return [Q1, Q0];
  if (n < 0n) return gPow(gInv(x), -n);
  let r = [Q1, Q0], base = x, e = n;
  while (e > 0n) { if (e & 1n) r = gMul(r, base); base = gMul(base, base); e >>= 1n; }
  return r;
};
// 标量折叠：acc = kπ + atan(t)，k ∈ (1/2)ℤ；每步显式核验 pq 与 1 的大小关系
function atanFold(atans, maxSteps = 40) {
  let t = Q0, k = Q0;
  const steps = [];
  let truncated = false;
  for (const { n, r } of atans) {
    const cnt = n < 0n ? -n : n;
    const rr = n < 0n ? r.neg() : r;
    for (let i = 0n; i < cnt; i++) {
      const tr = t.mul(rr), p = t.add(rr), qd = Q1.sub(tr);
      let cond, tn = null, kn = k;
      if (qd.sign() > 0) { cond = 'pq<1'; tn = p.div(qd); }
      else if (qd.sign() === 0) { cond = 'pq=1'; tn = Q0; kn = k.add(new Q(p.sign(), 2n)); }
      else { cond = 'pq>1'; tn = p.div(qd); kn = k.add(new Q(p.sign())); }
      t = tn; k = kn;
      if (steps.length < maxSteps) steps.push({ add: rr.toString(), t: t.toString(), k: k.toString(), cond, pq: tr.toString() });
      else truncated = true;
    }
  }
  return { t, k, steps, truncated };
}

// 把 atoms 乘积精确化为 Q(√2,√3)；返回 null 表示超出证书范围
function exactAlgOf(atoms, trigNodes) {
  let alg = aeMake(1);
  for (const a of atoms) {
    let v;
    switch (a.t) {
      case 'sqrt': v = sqrtAE(BigInt(a.D)); break;
      case 'sinpi': v = sinDegAE(Q.from(180).mul(Q.from(a.q))); break;
      case 'cospi': v = cosDegAE(Q.from(180).mul(Q.from(a.q))); break;
      case 'sindeg': v = sinDegAE(Q.from(a.q)); break;
      case 'cosdeg': v = cosDegAE(Q.from(a.q)); break;
      default: return null;
    }
    if (!v) return null;
    trigNodes.push({ t: a.t, q: Q.from(a.q || 0).toString(), v: aeSpec(v) });
    alg = aeMul(alg, v);
  }
  return alg;
}

// 常数差 → { A, P, atans, trig }，失败返回 { error }
function exactDecompose(terms) {
  let A = aeMake(0), P = aeMake(0);
  const atans = [], trig = [];
  for (const tm of terms) {
    if (tm.c.isZero()) continue;
    const trigNodes = [];
    const alg0 = exactAlgOf(tm.atoms.filter(a => a.t !== 'pi' && a.t !== 'atan'), trigNodes);
    if (!alg0) return { error: `原子 ${{ sqrt: '√', sinpi: 'sin(qπ)', cospi: 'cos(qπ)', sindeg: 'sin_deg', cosdeg: 'cos_deg' }[tm.atoms.find(a => a.t !== 'pi' && a.t !== 'atan')?.t] || ''} 超出精确证书范围` };
    let piPow = 0, atanR = null;
    for (const a of tm.atoms) {
      if (a.t === 'pi') { if (a.n !== 1) return { error: 'π 的次数不等于 1' }; piPow++; }
      else if (a.t === 'atan') { if (atanR) return { error: '同一项内出现多个 arctan 乘积' }; atanR = Q.from(a.q); }
    }
    const alg = aeMul(alg0, aeMake(tm.c));
    if (atanR) {
      if (!aeIsRat(alg)) return { error: 'arctan 项的系数不是有理数' };
      if (!alg.a.isInt()) return { error: 'arctan 项的系数不是整数（超出有理复数证书范围）' };
      atans.push({ n: alg.a.n, r: atanR });
    } else if (piPow) P = aeAdd(P, alg);
    else A = aeAdd(A, alg);
    for (const n of trigNodes) trig.push(n);
  }
  return { A, P, atans, trig };
}

/**
 * 精确常数判定：Z = A + Pπ + Σ n_i atan(r_i) 是否为零 / 符号。
 * 返回 { ok:true, zero, sign, cert } 或 { ok:false, reason }（fail-closed，调用方可回退高精度定点）。
 */
export function exactConstEval(terms) {
  let D;
  try { D = exactDecompose(terms); } catch (e) { return { ok: false, reason: '常数分解异常：' + (e && e.message) }; }
  if (!D || D.error) return { ok: false, reason: (D && D.error) || '常数分解失败' };
  const { A, P, atans, trig } = D;
  const base = { trig, piCoef: aeIsRat(P) ? P.a.toString() : null, algs: aeSpec(A) };
  if (!atans.length) {
    if (aeIsZero(P)) {
      const z = aeIsZero(A);
      return { ok: true, zero: z, sign: z ? 0 : aeSign(A), cert: { ...base, k: 'alg', zero: z } };
    }
    if (aeIsZero(A)) {
      const s = aeSign(P);
      return { ok: true, zero: false, sign: P.b.isZero() && P.c.isZero() && P.d.isZero() ? s : null, cert: { ...base, k: 'pi', zero: false } };
    }
    // Pπ + A：π 超越 ⇒ 非零，但符号留给高精度定点
    return { ok: true, zero: false, sign: null, cert: { ...base, k: 'pi', zero: false } };
  }
  if (!aeIsZero(A)) return { ok: false, reason: '代数余项未消为零，无法用 atan 恒等式判定' };
  if (!aeIsRat(P)) return { ok: false, reason: 'π 的系数不是有理数（超出可核验的 Gelfond 判据范围）' };
  // 高斯有理数路线
  let W = [Q1, Q0];
  for (const { n, r } of atans) W = gMul(W, gPow([Q1, r], n));
  if (W[0].isZero() && W[1].isZero()) return { ok: false, reason: '高斯乘积退化为 0（右半平面因子不可能，视为异常）' };
  // 标量折叠路线
  const fold = atanFold(atans);
  const Q0t = P.a.neg(); // 目标角度 Q0t·π
  // 路线 A：W 的方向 vs e^{iQ0t·π}
  const dirA = (() => {
    const cosv = cosDegAE(Q.from(180).mul(Q0t)), sinv = sinDegAE(Q.from(180).mul(Q0t));
    if (!cosv || !sinv) return null;
    const cross = aeSub(aeScale(cosv, W[1]), aeScale(sinv, W[0]));
    const dot = aeAdd(aeScale(cosv, W[0]), aeScale(sinv, W[1]));
    return { cosv, sinv, cross, dot, same: aeIsZero(cross) && aeSign(dot) > 0 };
  })();
  // 路线 B：atan(t) vs e^{i(Q0t-k)π}
  const dirB = (() => {
    const rem = Q0t.sub(fold.k);
    const cosv = cosDegAE(Q.from(180).mul(rem)), sinv = sinDegAE(Q.from(180).mul(rem));
    if (!cosv || !sinv) return null;
    const cross = aeSub(sinv, aeScale(cosv, fold.t));       // (1,t) × (cos,sin)
    const dot = aeAdd(cosv, aeScale(sinv, fold.t));         // (1,t) · (cos,sin)
    return { cosv, sinv, cross, dot, same: aeIsZero(cross) && aeSign(dot) > 0 };
  })();
  if (!dirA || !dirB) return { ok: false, reason: 'π 系数分母超出 1/12 精确方向表' };
  if (dirA.same !== dirB.same) return { ok: false, reason: '两条独立精确路径结论不一致（fail-closed）' };
  const cert = {
    ...base, k: 'atan', atans: atans.map(a => ({ n: a.n.toString(), r: a.r.toString() })),
    pi: P.a.toString(), W: [W[0].toString(), W[1].toString()],
    dir: { cos: aeSpec(dirA.cosv), sin: aeSpec(dirA.sinv), cross: aeSpec(dirA.cross), dot: aeSpec(dirA.dot) },
    fold: { t: fold.t.toString(), k: fold.k.toString(), steps: fold.steps, truncated: fold.truncated },
    zero: dirA.same
  };
  return { ok: true, zero: dirA.same, sign: dirA.same ? 0 : null, cert };
}

// ---------- 对数矩：∫_0^1 x^j ln^p(1/x)/(1+x^2) dx = p! Σ_{i≥0} (-1)^i/(j+2i+1)^{p+1} ----------
function logMoment(j, p) {
  const s = p + 1; const pf = factorialQ(p);
  if (j % 2 === 0) { // (-1)^t [β(s) - Σ_{k<t}(-1)^k/(2k+1)^s]
    const t = j / 2; const sign = t % 2 === 0 ? 1n : -1n; let partial = Q0;
    for (let k = 0; k < t; k++) partial = partial.add(new Q(k % 2 === 0 ? 1n : -1n, B(2 * k + 1) ** B(s)));
    return { kind: 'beta', s, coef: new Q(sign).mul(pf), const: new Q(-sign).mul(pf).mul(partial) };
  }
  const t = (j - 1) / 2; const sign = t % 2 === 0 ? 1n : -1n; let sum = Q0;
  for (let k = 1; k <= t; k++) sum = sum.add(new Q(k % 2 === 1 ? 1n : -1n, B(k) ** B(s)));
  const c = new Q(sign, 2n ** B(s)).mul(pf);
  return { kind: 'eta', s, coef: c, const: c.neg().mul(sum) };
}
const EULER = [1n, 1n, 5n, 61n, 1385n, 50521n, 2702765n, 199360981n, 19391512145n, 2404879675441n, 370371188237525n, 693488743931379069n, 15514534163557086905n, 4103154490041807033449n, 113792047318391077257671n, 308909594306275273497879n];
const BERNOULLI = ['1/6', '-1/30', '1/42', '-1/30', '5/66', '-691/2730', '7/6', '-3617/510', '43867/798', '-174611/330', '854513/138', '-236364091/2730', '8553103/6', '-23749461029/870', '8615841276005/14322', '-7709321041217/510', '2577687858367/6', '-26315271553053477373/1919190', '-2929993913841559/6', '-261082718496449122051/13530'];
// β(2m+1) = E_{2m} π^{2m+1}/(4^{m+1}(2m)!)
function betaPi(s) { if (s % 2 === 0) return null; const m = (s - 1) / 2; if (m >= EULER.length) return null; return new Q(EULER[m], 4n ** B(m + 1) * factorialBig(2 * m)); }
// ζ(2m) = (-1)^{m+1} B_{2m} (2π)^{2m} / (2(2m)!)  → π^{2m} 的系数
function zetaPi(s) { if (s % 2 === 1) return null; const m = s / 2; if (m > BERNOULLI.length) return null; const b = Q.parse(BERNOULLI[m - 1]); return b.mul(new Q((m % 2 === 0 ? -1n : 1n) * 2n ** B(2 * m - 1), factorialBig(2 * m))); }
function etaCoef(s) { return Q1.sub(new Q(1n, 2n ** B(s - 1))); }
// 映射到基 [主常数, 1]
function logMomentVec(j, p, mainKind) {
  const L = logMoment(j, p); const v = [Q0, L.const];
  if (L.kind === 'beta') {
    if (L.s === 2 && mainKind.type === 'catalan') v[0] = L.coef;
    else if (L.s % 2 === 1 && mainKind.type === 'pi' && mainKind.n === L.s) v[0] = L.coef.mul(betaPi(L.s));
    else return null;
  } else {
    if (L.s % 2 === 0 && mainKind.type === 'pi' && mainKind.n === L.s) v[0] = L.coef.mul(etaCoef(L.s)).mul(zetaPi(L.s));
    else if (L.s % 2 === 1 && mainKind.type === 'zeta' && mainKind.s === L.s) v[0] = L.coef.mul(etaCoef(L.s));
    else return null;
  }
  return v;
}

// ---------- 非负性证书 ----------
export function nonnegCertificate(P) {
  let d = P.length - 1; while (d >= 0 && P[d].isZero()) d--;
  if (d < 0) return { ok: true, latex: '0', kind: 'zero' };
  const c = P.slice(0, d + 1);
  const L = (x) => (x instanceof E ? x.toLatexCompact() : x.toLatex());
  const sg = (x) => (x.sign() < 0 ? ' - ' : ' + ') + L(x.abs());
  if (d === 1) {
    const [a, b] = c;
    if (a.sign() >= 0 && a.add(b).sign() >= 0) {
      if (b.isZero()) return { ok: true, latex: L(a), kind: 'const' };
      if (b.sign() > 0) return { ok: true, latex: `${L(a)} + ${L(b)}\\,x`, kind: 'linear' };
      return { ok: true, latex: `${L(a.add(b))} + ${L(b.neg())}\\,(1-x)`, kind: 'linear-split', why: '两个系数都非负，且 1-x ≥ 0' };
    }
    return { ok: false };
  }
  if (d === 2) {
    const [a, b, cc] = c; const b2 = b.div(2);
    if (a.sign() >= 0 && a.add(b2).sign() >= 0 && a.add(b).add(cc).sign() >= 0)
      return { ok: true, latex: `${L(a)}(1-x)^2${b.isZero() ? '' : sg(a.mul(2).add(b)) + '\\,x(1-x)'}${cc.isZero() && b.isZero() ? '' : sg(a.add(b).add(cc))}\\,x^2`, kind: 'bern2', why: 'Bernstein 基 (1-x)², x(1-x), x² 在 [0,1] 上均非负' };
    if (cc.sign() <= 0 && a.sign() >= 0 && a.add(b).add(cc).sign() >= 0) {
      const parts = []; if (!a.isZero()) parts.push(`${L(a)}\\,(1-x)`); const be = a.add(b).add(cc); if (!be.isZero()) parts.push(`${L(be)}\\,x`); if (!cc.isZero()) parts.push(`${L(cc.neg())}\\,x(1-x)`);
      return { ok: true, latex: parts.join(' + '), kind: 'endpoints', why: '写成 (1-x)、x、x(1-x) 的非负组合' };
    }
    if (cc.sign() > 0 && b.sign() < 0 && b.add(cc.mul(2)).sign() > 0) {
      const disc = a.mul(cc).mul(4).sub(b.mul(b));
      if (disc.sign() >= 0) {
        const h = b.div(cc.mul(2)).neg(); const k = disc.div(cc.mul(4));
        return { ok: true, latex: `${L(cc)}\\left(x - ${L(h)}\\right)^2 + ${L(k)}`, kind: 'vertex', why: '开口向上且判别式 4ac-b² ≥ 0，配方后两项均非负' };
      }
    }
    return { ok: false };
  }
  for (let D = d; D <= d + 24; D++) {
    const bc = bernsteinCoeffs(c, D);
    if (bc.every(x => x.sign() >= 0)) {
    const terms = bc.map((bk, k) => bk.isZero() ? null : `${L(bk)}\\,\\binom{${D}}{${k}}x^{${k}}(1-x)^{${D - k}}`).filter(Boolean);
    return { ok: true, latex: terms.join(' + '), kind: 'bernstein', why: `升次到 ${D} 次后所有 Bernstein 系数非负` };
    }
  }
  if (c[0] instanceof Q) {
    // 先分离 [0,1] 内的有理根：重数必须为偶数（端点除外），分离后再做 Sturm 判定
    let cur = c.slice(); const factors = [];
    const cand = rationalRootCandidates(cur);
    for (let pass = 0; pass < 8; pass++) {
      let changed = false;
      for (const r of cand) {
        if (r.sign() < 0 || r.cmp(1) > 0) continue;
        let mult = 0;
        while (cur.length > 1) { const q = upolyDivExactQ(cur, upolyFromRoot(r)); if (!q) break; cur = q; mult++; changed = true; }
        if (mult) { const f = factors.find(x => x.r.cmp(r) === 0); if (f) f.mult += mult; else factors.push({ r, mult }); }
      }
      if (!changed) break;
    }
    if (factors.length) {
      const okAll = factors.every(f => f.mult % 2 === 0 || f.r.isZero() || f.r.cmp(1) === 0);
      if (okAll) {
        let d = cur.length - 1; while (d >= 0 && cur[d].isZero()) d--;
        // 总符号 = sign(cur) · (-1)^{奇重因子个数}
        const nOdd = factors.filter(f => f.mult % 2 === 1).length; const flip = nOdd % 2 === 1 ? -1 : 1;
        const constC = d < 0 ? Q1 : cur[0];
        if (d <= 0) {
          if (constC.sign() * flip >= 0) return { ok: true, latex: factorLatex(factors, constC, flip), kind: 'rational-roots', why: '所有有理根的重数与常数因子配合后，多项式在 [0,1] 上不变号' };
        } else {
          const seq = sturmSequence(cur); const n = sturmCount(seq, Q0, Q1);
          const v0 = upolyEvalQ(cur, Q0), v1 = upolyEvalQ(cur, Q1), vm = upolyEvalQ(cur, new Q(1n, 2n));
          const v2 = upolyEvalQ(cur, new Q(1n, 3n));
          const lead = cur[cur.length - 1];
          if (n === 0 && v0.sign() * flip >= 0 && v1.sign() * flip >= 0)
            return { ok: true, latex: factorLatex(factors, null, flip, cur), kind: 'rational-roots', why: `分离出因子 ${factors.map(f => polyToLatex(upolyFromRoot(f.r), 'x')).join(', ')} 后，余下部分在 (0,1) 内无实根，整体在 [0,1] 上不变号且非负` };
        }
      }
    }
    const seq = sturmSequence(c); const n = sturmCount(seq, Q0, Q1);
    const v0 = upolyEvalQ(c, Q0), v1 = upolyEvalQ(c, Q1), vm = upolyEvalQ(c, new Q(1n, 2n));
    if (n === 0 && v0.sign() >= 0 && v1.sign() >= 0 && vm.sign() > 0) return { ok: true, latex: polyToLatex(c, 'x'), kind: 'sturm', sturm: true, why: 'Sturm 序列判定：在 (0,1) 内无实根，端点值非负，且中点值为正' };
  }
  return { ok: false };
}
const upolyFromRoot = (r) => [r.neg(), Q1];
function upolyDivExactQ(a, b) { // a / (x - r) 的精确除法，余数非零返回 null
  const n = a.length; if (n < 2) return null;
  const q = new Array(n - 1).fill(null); let rem = Q0;
  for (let i = n - 1; i >= 1; i--) { const t = (a[i] || Q0).sub(rem); q[i - 1] = t; rem = t.mul(b[0]); }
  if (!(a[0] || Q0).sub(rem).isZero()) return null;
  return q;
}
// 因子分解的 LaTeX：奇重因子用 (r - x)（在 [0,1] 上非负），常数因子吸收符号
const v0sign = (c) => { for (const x of c) if (!x.isZero()) return x.sign(); return 0; };
function factorLatex(factors, constC, flip, cur = null) {
  const parts = []; let oddDone = false;
  for (const f of factors) {
    const useNeg = !oddDone && f.mult % 2 === 1 && flip < 0; if (useNeg) oddDone = true;
    const body = useNeg ? (f.r.cmp(1) === 0 ? '1 - x' : polyToLatex([f.r, Qm1], 'x')) : (f.r.isZero() ? 'x' : polyToLatex(upolyFromRoot(f.r), 'x'));
    parts.push(`\\left(${body}\\right)${f.mult > 1 ? `^{${f.mult}}` : ''}`);
  }
  let mag = Q1, curL = '';
  if (cur && cur.length > 1) { const lead = cur[cur.length - 1]; const sg = v0sign(cur); mag = lead.abs(); curL = `\\left(${polyToLatex(cur.map(x => x.div(sg > 0 ? lead : lead.neg())), 'x')}\\right)`; }
  else if (constC) mag = constC.abs();
  return (mag.cmp(1) === 0 ? '' : `${mag.toLatex()}\\,`) + parts.join('\\,') + curL;
}
function rationalRootCandidates(c) {
  const d = c.length - 1; const out = new Set();
  // 先化为整系数多项式
  let L = 1n; for (const x of c) if (!x.isZero()) L = L * x.d / bgcd(L, x.d);
  const c0 = c[0].abs().mul(L), cd = c[d].abs().mul(L);
  const divisors = (n) => { const r = []; for (let i = 1n; i * i <= n; i++) if (n % i === 0n) { r.push(i); if (i * i !== n) r.push(n / i); } return r; };
  const ps = divisors(c0.n), qs = divisors(cd.n);
  for (const p of ps) for (const q of qs) out.add(new Q(p, q));
  return [...out];
}
const bgcd = (a, b) => { while (b) { const t = a % b; a = b; b = t; } return a; };
const absB = (a) => (a < 0n ? -a : a);
export function commonDenom(P) { let lcm = 1n; for (const x of P) if (!x.isZero()) { if (x instanceof E) { lcm = lcm * x.q.d / bgcd(lcm, x.q.d); lcm = lcm * x.s.d / bgcd(lcm, x.s.d); } else lcm = lcm * x.d / bgcd(lcm, x.d); } return lcm; }
function coefScore(P) {
  const lcm = commonDenom(P); let mx = 0n;
  for (const x of P) { if (x.isZero()) continue; if (x instanceof E) { mx = bigMax(mx, absB(x.q.n * lcm / x.q.d)); mx = bigMax(mx, absB(x.s.n * lcm / x.s.d)); } else mx = bigMax(mx, absB(x.n * lcm / x.d)); }
  return mx;
}
const bigMax = (a, b) => (a > b ? a : b);

// ---------- 通用求解 ----------
function pairsOf(D) { const r = []; for (let m = 0; m <= D; m++) r.push({ m, n: D - m }); r.sort((a, b) => Math.abs(a.m - a.n) - Math.abs(b.m - b.n) || a.m - b.m); return r; }
export function solveFamily(fam, target, opts = {}) {
  const maxD = opts.maxD ?? fam.maxD;
  // 时间上限保护：高精度目标（分母 > 10^6，如 π < 14885392687/4738167652）自适应放宽至 3000ms，其余默认 1200ms
  const highPrec = target.some(x => {
    const d = x instanceof E ? (x.q.d > x.s.d ? x.q.d : x.s.d) : x.d;
    return d > 1000000n;
  });
  const deadline = opts.deadline ?? (Date.now() + (opts.timeBudget ?? (highPrec ? 9500 : 8000)));
  const timedOut = () => Date.now() > deadline;
  // 目标含扩域时，整体转为扩域运算
  const eT = target.find(x => x instanceof E);
  if (eT) { target = target.map(x => x instanceof E ? x : E.rational(x, eT.D)); }
  const toE = (x) => eT ? (x instanceof E ? x : E.rational(x, eT.D)) : x;
  for (let D = fam.minD; D <= maxD; D++) {
    if (timedOut()) break;
    let best = null;
    for (const { m, n } of fam.pairs(D)) {
      if (timedOut()) break;
      for (const s of fam.sValues) {
        if (timedOut()) break;
        const A = target.map((_, j) => { const row = []; for (let i = 0; i < fam.unknowns; i++) row.push(toE(fam.moment(i, m, n, s)[j])); return row; });
        const sol = solveLinearGeneral(A, target);
        if (!sol) continue;
        const cands = [];
        if (sol.basis.length === 0) cands.push(sol.x0);
        else if (sol.basis.length === 1) { const v = sol.basis[0]; for (let t = -400; t <= 400; t++) cands.push(sol.x0.map((x, i) => x.add(v[i].mul(t)))); }
        for (const P of cands) {
          if (P.every(x => x.isZero())) continue;
          const cert = nonnegCertificate(P);
          if (!cert.ok) continue;
          const total = coefScore(P) * 4n + (m === n ? 0n : 1n) + (s > 1 ? 2n : 0n);
          if (!best || total < best.total) best = { m, n, s, P, cert, total };
        }
      }
    }
    if (best) return { ...best, fam };
  }
  return null;
}
const powStr = (b, e) => e === 0 ? '' : e === 1 ? b : `${b}^{${e}}`;
// ---------- GeoGebra 语法辅助 ----------
// 系数：\frac{a}{b} → ((a)/(b))，k\sqrt{n} → k sqrt(n)
const numG = (c) => (c instanceof E ? c.toLatexCompact() : c.toLatex()).replace(/\\sqrt\{(\d+)\}/g, 'sqrt($1)').replace(/\\frac\{([^{}]*)\}\{([^{}]*)\}/g, '(($1)/($2))').replace(/\\,/g, ' ').replace(/\s+/g, ' ').trim();
const termG = (c, k) => { const a = c.abs(); const cs = (a.cmp(1) === 0 && k > 0) ? '' : numG(a); return (c.sign() < 0 ? ' - ' : ' + ') + cs + (cs && k > 0 ? ' ' : '') + (k === 0 ? '' : k === 1 ? 'x' : `x^${k}`); };
const polyG = (P) => { let d = P.length - 1; while (d > 0 && P[d].isZero()) d--; let s = ''; for (let i = d; i >= 0; i--) { if (P[i].isZero()) continue; const t = termG(P[i], i); s += s ? t : (t.startsWith(' - ') ? '-' + t.slice(3) : t.slice(3)); } return `(${s || '0'})`; };
const lin2G = (P) => `(${numG(P[0])}${P[1].isZero() ? '' : (P[1].sign() > 0 ? ' + ' : ' - ') + (P[1].abs().cmp(1) === 0 ? '' : numG(P[1].abs()) + ' ') + 'x^2'})`;
const powG = (b, e) => e === 0 ? '' : e === 1 ? `${b} ` : `${b}^${e} `;
const cxG = (c) => (c.cmp(1) === 0 ? 'x' : `(${numG(c)}) x`);
const eG = (q) => (q.cmp(1) === 0 ? 'ℯ^x' : `ℯ^(${cxG(q)})`);
const ggbBody = (body) => body.replace(/\s+/g, ' ').trim();
const ggbFn = (body) => `f(x) = ${ggbBody(body)}`;
const parenPoly = (P) => { let d = P.length - 1; while (d > 0 && P[d].isZero()) d--; const c = P.slice(0, d + 1); if (c.length === 1 && c[0].cmp(1) === 0) return ''; if (c.length === 1 && c[0].cmp(-1) === 0) return '-'; const st = polyToLatex(c, 'x'); const nz = c.filter(x => !x.isZero()).length; return nz <= 1 && !(c.length === 1 && c[0].sign() < 0) ? st : `\\left(${st}\\right)`; };
const coefLatex = (c) => (c instanceof E ? c.toLatexCompact() : c.toLatex());
// E 系数若为 a+b√D 的和式，乘以 x² 前需加括号
const lin2 = (P) => {
  const c1 = P[1].abs();
  const c1s = (c1 instanceof E && !c1.q.isZero() && !c1.s.isZero()) ? `\\left(${coefLatex(c1)}\\right)` : coefLatex(c1);
  return `\\left(${coefLatex(P[0])}${P[1].isZero() ? '' : (P[1].sign() > 0 ? '+' : '-') + c1s + '\\,x^2'}\\right)`;
};
// 系数 c 乘 x：c=1 时省略系数
const cx = (c) => (c.cmp(1) === 0 ? 'x' : c.cmp(-1) === 0 ? '-x' : `${c.toLatex()}\\,x`);

// ---------- 积分族 ----------
function famExp(qq) {
  const q = Q.from(qq); const iq = Q1.div(q); const ex = q.cmp(1) === 0 ? 'e^{x}' : `e^{${q.toLatex()}x}`; const bx = q.cmp(1) === 0 ? 'e' : `e^{${q.toLatex()}}`;
  const mom = (k) => { let A = iq, C = iq.neg(); for (let i = 1; i <= k; i++) { const nA = iq.sub(A.mul(i).mul(iq)); C = C.mul(i).mul(iq).neg(); A = nA; } return [A, C]; };
  return {
    id: 'exp', basis: [bx, '1'], basisNum: () => [F.fromQ(q).exp().toNumber(), 1], sValues: [1], minD: 1, maxD: 30, unknowns: 2, range: [0, 1],
    pairs: (D) => pairsOf(D).filter(p => p.m >= 1 && p.n >= 1),
    moment: (i, m, n) => mix2(mom, m + i, n),
    integrand: (m, n, s, P) => `${powStr('x', m)}${powStr('(1-x)', n)}${parenPoly(P)}${ex}`,
    ggb: (m, n, s, P) => ggbBody(`${powG('x', m)}${powG('(1 - x)', n)}${polyG(P)} ${eG(q)}`),
    evalAt: (sol, x) => { const p = peval(sol.P, x); return Math.pow(x, sol.m) * Math.pow(1 - x, sol.n) * p * Math.exp(q.toNumber() * x); },
  };
}
function famPi() {
  const memo = new Map();
  const J = (k, s) => {
    const key = k + ',' + s; if (memo.has(key)) return memo.get(key);
    let r;
    if (s === 0) r = [Q0, Q0, new Q(1n, B(k + 1))];
    else if (k >= 2) { const a = J(k - 2, s - 1), b = J(k - 2, s); r = [a[0].sub(b[0]), a[1].sub(b[1]), a[2].sub(b[2])]; }
    else if (k === 1) r = s === 1 ? [Q0, new Q(1n, 2n), Q0] : [Q0, Q0, new Q(1n, 2n * B(s - 1)).mul(Q1.sub(new Q(1n, 2n ** B(s - 1))))];
    else if (s === 1) r = [new Q(1n, 4n), Q0, Q0];
    else { const prev = J(0, s - 1); const f = new Q(2 * s - 3, 2 * (s - 1)); r = [prev[0].mul(f), prev[1].mul(f), prev[2].mul(f).add(new Q(1n, 2n * B(s - 1) * 2n ** B(s - 1)))]; }
    memo.set(key, r); return r;
  };
  return {
    id: 'pi', basis: ['\\pi', '\\ln 2', '1'], basisNum: () => [F.PI().toNumber(), F.LN2().toNumber(), 1], sValues: [1, 2, 3], minD: 2, maxD: 40, unknowns: 3, range: [0, 1],
    pairs: (D) => pairsOf(D).filter(p => p.m >= 1 && p.n >= 1),
    moment: (i, m, n, s) => mixN(3, mom => J(mom, s), m + i, n),
    integrand: (m, n, s, P) => `\\frac{${powStr('x', m)}${powStr('(1-x)', n)}${parenPoly(P)}}{${s === 1 ? '1+x^2' : `\\left(1+x^2\\right)^{${s}}`}}`,
    ggb: (m, n, s, P) => ggbBody(`(${powG('x', m)}${powG('(1 - x)', n)}${polyG(P)}) / (1 + x^2)^${s}`),
    evalAt: (sol, x) => { const p = peval(sol.P, x); return Math.pow(x, sol.m) * Math.pow(1 - x, sol.n) * p / Math.pow(1 + x * x, sol.s); },
  };
}
// 对数矩族：π^n(n≥2, 奇偶皆可), Catalan, ζ(s)
function famLog(mainKind, p, parity) {
  const main = mainKind.type === 'pi' ? `\\pi^{${mainKind.n}}` : mainKind.type === 'catalan' ? 'C' : `\\zeta(${mainKind.s})`;
  return {
    id: 'log', basis: [main, '1'], basisNum: () => [mainKind.type === 'pi' ? F.PI().pow(mainKind.n).toNumber() : mainKind.type === 'catalan' ? 0.915965594177219 : zetaNum(mainKind.s), 1], sValues: [1], minD: 1, maxD: 32, unknowns: 2, range: [0, 1], parity,
    pairs: (D) => { const r = []; for (let m = parity; m <= D; m += 2) r.push({ m, n: D - m }); return r; },
    moment: (i, m, n) => { let v = [Q0, Q0]; for (let j = 0; j <= n; j++) { const w = binomQ(n, j).mul(j % 2 ? -1 : 1); const mv = logMomentVec(m + 2 * (i + j), p, mainKind); if (!mv) return null; v = [v[0].add(mv[0].mul(w)), v[1].add(mv[1].mul(w))]; } return v; },
    integrand: (m, n, s, P) => `\\frac{${powStr('x', m)}${powStr('\\left(1-x^2\\right)', n)}${lin2(P)}\\,${p === 1 ? '\\ln' : `\\ln^{${p}}`}\\dfrac{1}{x}}{1+x^2}`,
    ggb: (m, n, s, P) => ggbBody(`(${powG('x', m)}${powG('(1 - x^2)', n)}${lin2G(P)} ln(1 / x)^${p}) / (1 + x^2)`),
    evalAt: (sol, x) => { if (x <= 0) return 0; const pv = sol.P[0].toNumber() + sol.P[1].toNumber() * x * x; return Math.pow(x, sol.m) * Math.pow(1 - x * x, sol.n) * pv * Math.pow(-Math.log(x), p) / (1 + x * x); },
  };
}
function famLn(qq) {
  const q = Q.from(qq); const c = q.sub(1); const den = (s) => s === 1 ? `1+${c.toLatex()}x` : `\\left(1+${c.toLatex()}x\\right)^{${s}}`;
  const L = (k, s) => {
    let A = Q0, C = Q0;
    for (let j = 0; j <= k; j++) {
      const w = binomQ(k, j).mul((k - j) % 2 ? -1 : 1);
      if (j - s === -1) A = A.add(w); else { const d = j - s + 1; C = C.add(w.mul(q.pow(d).sub(1)).div(d)); }
    }
    const f = Q1.div(c.pow(k + 1)); return [A.mul(f), C.mul(f)];
  };
  return {
    id: 'ln', basis: [`\\ln ${q.toLatex()}`, '1'], basisNum: () => [F.fromQ(q).ln().toNumber(), 1], sValues: [1, 2, 3, 4, 5, 6], minD: 1, maxD: 14, unknowns: 2, range: [0, 1],
    pairs: (D) => pairsOf(D).filter(p => p.m >= 1 && p.n >= 1),
    moment: (i, m, n, s) => mix2(k => L(k, s), m + i, n),
    integrand: (m, n, s, P) => `\\frac{${powStr('x', m)}${powStr('(1-x)', n)}${parenPoly(P)}}{${c.cmp(1) === 0 ? (s === 1 ? '1+x' : `\\left(1+x\\right)^{${s}}`) : den(s)}}`,
    ggb: (m, n, s, P) => ggbBody(`(${powG('x', m)}${powG('(1 - x)', n)}${polyG(P)}) / (1 + ${c.cmp(1) === 0 ? '' : numG(c) + ' '}x)^${s}`),
    evalAt: (sol, x) => { const p = peval(sol.P, x); return Math.pow(x, sol.m) * Math.pow(1 - x, sol.n) * p / Math.pow(1 + c.toNumber() * x, sol.s); },
  };
}
function famLnPow(qq, nPow) {
  const q = Q.from(qq); const c = q.sub(1); const p = nPow - 1;
  // U_{k} = ∫ x^k ln^p(u)/u dx → 基 [ln^n q, ..., ln q, 1]
  const U = (k) => {
    const v = new Array(nPow + 1).fill(null).map(() => Q0);
    for (let j = 0; j <= k; j++) {
      const w = binomQ(k, j).mul((k - j) % 2 ? -1 : 1).div(c.pow(k + 1));
      if (j === 0) { v[0] = v[0].add(w.div(p + 1)); continue; }
      for (let i = 0; i <= p; i++) {
        const coef = factorialQ(p).div(factorialQ(p - i)).mul(i % 2 ? -1 : 1).mul(w);
        v[i + 1] = v[i + 1].add(coef.mul(q.pow(j)).div(B(j) ** B(i + 1)));     // ln^{p-i} q · q^j
        if (i === p) v[nPow] = v[nPow].sub(coef.div(B(j) ** B(p + 1)));       // 下界 u=1 处的贡献
      }
    }
    return v;
  };
  return {
    id: 'lnpow', basis: Array.from({ length: nPow }, (_, i) => (nPow - i === 1 ? `\\ln ${q.toLatex()}` : `\\ln^{${nPow - i}} ${q.toLatex()}`)).concat(['1']), basisNum: () => Array.from({ length: nPow }, (_, i) => Math.pow(F.fromQ(q).ln().toNumber(), nPow - i)).concat([1]), sValues: [1], minD: 0, maxD: 10, unknowns: nPow + 1, range: [0, 1],
    pairs: (D) => pairsOf(D),
    moment: (i, m, n) => mixN(nPow + 1, U, m + i, n),
    integrand: (m, n, s, P) => `\\frac{${powStr('x', m)}${powStr('(1-x)', n)}${parenPoly(P)}\\,${p === 1 ? '\\ln' : `\\ln^{${p}}`}\\left(1+${c.cmp(1) === 0 ? '' : c.toLatex()}x\\right)}{${c.cmp(1) === 0 ? '1+x' : `1+${c.toLatex()}x`}}`,
    ggb: (m, n, s, P) => ggbBody(`(${powG('x', m)}${powG('(1 - x)', n)}${polyG(P)} ln(1 + ${c.cmp(1) === 0 ? '' : numG(c) + ' '}x)^${p}) / (1 + ${c.cmp(1) === 0 ? '' : numG(c) + ' '}x)`),
    evalAt: (sol, x) => { const pp = peval(sol.P, x); return Math.pow(x, sol.m) * Math.pow(1 - x, sol.n) * pp * Math.pow(Math.log(1 + c.toNumber() * x), p) / (1 + c.toNumber() * x); },
  };
}
function famAtan(qq) {
  const q = Q.from(qq); const q2 = q.mul(q); const memo = new Map();
  const A = (j) => { if (memo.has(j)) return memo.get(j); let r; if (j === 0) r = [Q1.div(q), Q0]; else { const pr = A(j - 1); r = [pr[0].neg().div(q2), Q1.div(q2.mul(2 * j - 1)).sub(pr[1].div(q2))]; } memo.set(j, r); return r; };
  return {
    id: 'atan', basis: [`\\arctan ${q.toLatex()}`, '1'], basisNum: () => [F.fromQ(q).atan().toNumber(), 1], sValues: [1], minD: 2, maxD: 16, unknowns: 2, range: [0, 1],
    pairs: (D) => pairsOf(D).filter(p => p.m + p.n >= 1 && p.n >= 1),
    moment: (i, m, n) => { let v = [Q0, Q0]; for (let j = 0; j <= n; j++) { const w = binomQ(n, j).mul(j % 2 ? -1 : 1); const mv = A(m + i + j); v = [v[0].add(mv[0].mul(w)), v[1].add(mv[1].mul(w))]; } return v; },
    integrand: (m, n, s, P) => `\\frac{x^{${2 * m}}${powStr('\\left(1-x^2\\right)', n)}${lin2(P)}}{1+${cx(q2)}^2}`,
    ggb: (m, n, s, P) => ggbBody(`(${powG('x', 2 * m)}${powG('(1 - x^2)', n)}${lin2G(P)}) / (1 + (${numG(q2)}) x^2)`),
    evalAt: (sol, x) => { const p = sol.P[0].toNumber() + sol.P[1].toNumber() * x * x; return Math.pow(x, 2 * sol.m) * Math.pow(1 - x * x, sol.n) * p / (1 + q2.toNumber() * x * x); },
  };
}
function famTrig(qq, which) {
  const q = Q.from(qq); const hyp = which === 'sinh' || which === 'cosh'; const iq = Q1.div(q);
  const name = `\\${which} ${q.toLatex()}`; const other = hyp ? (which === 'sinh' ? 'cosh' : 'sinh') : (which === 'sin' ? 'cos' : 'sin');
  // S_k = -cos q/q + (k/q) C_{k-1},  C_k = sin q/q - (k/q) S_{k-1}（双曲类似）
  const rec = (k) => {
    let s = hyp ? [Q0, iq, iq.neg()] : [Q0, iq.neg(), iq]; let c = [iq, Q0, Q0];
    for (let i = 1; i <= k; i++) {
      const kc = c.map(x => x.mul(i).mul(iq)), ks = s.map(x => x.mul(i).mul(iq));
      // S_k = [x^k w(qx)/q]_0^1 ∓ (k/q) C_{k-1}
      const ns = hyp ? [Q0, iq, Q0].map((x, t) => x.sub(kc[t])) : [Q0, iq.neg(), Q0].map((x, t) => x.add(kc[t]));
      const nc = [iq, Q0, Q0].map((x, t) => x.sub(ks[t]));
      s = ns; c = nc;
    }
    return (which === 'sin' || which === 'sinh') ? s : [c[1], c[0], c[2]]; // cos 族按基 [cos, sin, 1] 排列
  };
  return {
    id: which, basis: [name, `\\${other} ${q.toLatex()}`, '1'], basisNum: () => { const v = F.fromQ(q); const s1 = hyp ? v.sinh() : v.sin(), c1 = hyp ? v.cosh() : v.cos(); return which === 'sin' || which === 'sinh' ? [s1.toNumber(), c1.toNumber(), 1] : [c1.toNumber(), s1.toNumber(), 1]; }, sValues: [1], minD: 1, maxD: 16, unknowns: 3, range: [0, 1],
    pairs: (D) => pairsOf(D).filter(p => p.m >= 1 && p.n >= 1),
    moment: (i, m, n) => mixN(3, rec, m + i, n),
    integrand: (m, n, s, P) => `${powStr('x', m)}${powStr('(1-x)', n)}${parenPoly(P)}\\${which}\\left(${cx(q)}\\right)`,
    ggb: (m, n, s, P) => ggbBody(`${powG('x', m)}${powG('(1 - x)', n)}${polyG(P)} ${which}(${cxG(q)})`),
    evalAt: (sol, x) => { const p = peval(sol.P, x); const t = q.toNumber() * x; const w = which === 'sin' ? Math.sin(t) : which === 'cos' ? Math.cos(t) : which === 'sinh' ? Math.sinh(t) : Math.cosh(t); return Math.pow(x, sol.m) * Math.pow(1 - x, sol.n) * p * w; },
  };
}
function famExpCx(q1, q2, which) {
  const a = Q.from(q1), b = Q.from(q2); const lam = gr(a, b); const inv = gr(1).div(lam);
  const As = [inv], Bs = [inv.neg()];
  const step = (k) => { As[k] = inv.sub(inv.mul(k).mul(As[k - 1])); Bs[k] = inv.mul(k).mul(Bs[k - 1]).neg(); };
  const ea = a.cmp(1) === 0 ? 'e' : `e^{${a.toLatex()}}`;
  return {
    id: 'expcx', basis: [`${ea}\\${which} ${b.toLatex()}`, `${ea}\\${which === 'sin' ? 'cos' : 'sin'} ${b.toLatex()}`, '1'], basisNum: () => { const e1 = F.fromQ(a).exp(), s1 = F.fromQ(b).sin(), c1 = F.fromQ(b).cos(); return which === 'sin' ? [e1.mul(s1).toNumber(), e1.mul(c1).toNumber(), 1] : [e1.mul(c1).toNumber(), e1.mul(s1).toNumber(), 1]; }, sValues: [1], minD: 1, maxD: 12, unknowns: 3, range: [0, 1],
    pairs: (D) => pairsOf(D).filter(p => p.m >= 1 && p.n >= 1),
    moment: (i, m, n) => mixN(3, (k) => { while (As.length <= k) step(As.length); return which === 'sin' ? [As[k].re, As[k].im, Bs[k].im] : [As[k].im.neg(), As[k].re, Bs[k].re]; }, m + i, n),
    integrand: (m, n, s, P) => `${powStr('x', m)}${powStr('(1-x)', n)}${parenPoly(P)}${a.cmp(1) === 0 ? 'e^{x}' : `e^{${cx(a)}}`}\\${which}\\left(${cx(b)}\\right)`,
    ggb: (m, n, s, P) => ggbBody(`${powG('x', m)}${powG('(1 - x)', n)}${polyG(P)} ${eG(a)} ${which}(${cxG(b)})`),
    evalAt: (sol, x) => { const p = peval(sol.P, x); const w = which === 'sin' ? Math.sin(b.toNumber() * x) : Math.cos(b.toNumber() * x); return Math.pow(x, sol.m) * Math.pow(1 - x, sol.n) * p * Math.exp(a.toNumber() * x) * w; },
  };
}
function famPowr(q1, q2) {
  const a = Q.from(q1), r = Q.from(q2); const c = a.sub(1);
  const M = (k) => {
    let A = Q0, C = Q0;
    for (let j = 0; j <= k; j++) { const w = binomQ(k, j).mul((k - j) % 2 ? -1 : 1).div(c.pow(k + 1)).div(r.add(j + 1)); A = A.add(w.mul(a.pow(j + 1))); C = C.sub(w); }
    return [A, C];
  };
  return {
    id: 'powr', basis: [`${a.d === 1n ? a.toLatex() : `\\left(${a.toLatex()}\\right)`}^{${r.toLatex()}}`, '1'], basisNum: () => [F.fromQ(a).pow(r).toNumber(), 1], sValues: [1], minD: 1, maxD: 14, unknowns: 2, range: [0, 1],
    pairs: (D) => pairsOf(D).filter(p => p.m >= 1 && p.n >= 1),
    moment: (i, m, n) => mix2(M, m + i, n),
    integrand: (m, n, s, P) => `${powStr('x', m)}${powStr('(1-x)', n)}${parenPoly(P)}\\left(1+${c.toLatex()}x\\right)^{${r.toLatex()}}`,
    ggb: (m, n, s, P) => ggbBody(`${powG('x', m)}${powG('(1 - x)', n)}${polyG(P)} (1 + (${numG(c)}) x)^(${numG(r)})`),
    evalAt: (sol, x) => { const p = peval(sol.P, x); return Math.pow(x, sol.m) * Math.pow(1 - x, sol.n) * p * Math.pow(1 + c.toNumber() * x, r.toNumber()); },
  };
}
// 反三角/反双曲：∫ x^m(1-x)^n P(x)/√(1+κx²) dx
function famAsin(kind, qq) {
  const q = Q.from(qq); let kappa, Dsq, mainLatex, sqrtLatex, acosMode = false;
  if (kind === 'asin') { kappa = q.mul(q).neg(); Dsq = Q1.sub(q.mul(q)); mainLatex = `\\arcsin ${q.toLatex()}`; sqrtLatex = `\\sqrt{${Dsq.toLatex()}}`; }
  else if (kind === 'acos') { kappa = q.mul(q).sub(1); Dsq = Q1.sub(q.mul(q)); mainLatex = `\\sqrt{${Dsq.toLatex()}}\\,\\arccos ${q.toLatex()}`; sqrtLatex = null; acosMode = true; }
  else if (kind === 'asinh') { kappa = q.mul(q); Dsq = Q1.add(q.mul(q)); mainLatex = `\\operatorname{arsinh} ${q.toLatex()}`; sqrtLatex = `\\sqrt{${Dsq.toLatex()}}`; }
  else { kappa = q.mul(q).sub(1); Dsq = q.mul(q).sub(1); mainLatex = `\\sqrt{${Dsq.toLatex()}}\\,\\operatorname{arcosh} ${q.toLatex()}`; sqrtLatex = null; acosMode = true; }
  // I_k = ∫_0^1 x^k/√(1+κx²) dx，记 k² = |κ|，√(1-k²) 或 √(1+k²) 分别为有理数或根式
  const neg = kappa.sign() < 0; const q2 = kappa.abs(); const memo = new Map();
  const size = (kind === 'acosh' || kind === 'acos') ? 2 : 3;
  const I = (k) => {
    if (memo.has(k)) return memo.get(k);
    let v = new Array(size).fill(null).map(() => Q0);
    if (k === 0) v[0] = kind === 'acos' || kind === 'acosh' ? Q1.div(Dsq) : Q1.div(q);
    else if (k === 1) {
      if (kind === 'asin') { v[1] = Q1.div(q2).neg(); v[2] = Q1.div(q2); }
      else if (kind === 'asinh') { v[1] = Q1.div(q2); v[2] = Q1.div(q2).neg(); }
      else v[1] = Q1.div(q.add(1)); // acos: (1-q)/(1-q²)；acosh: (q-1)/(q²-1)
    } else {
      const p = I(k - 2); const f = Q1.div(q2.mul(k));
      if (neg) { for (let t = 0; t < size; t++) v[t] = p[t].mul(k - 1).mul(f); if (kind === 'asin') v[1] = v[1].sub(f); else v[1] = v[1].sub(q.mul(f)); }
      else if (kind === 'asinh') { for (let t = 0; t < size; t++) v[t] = p[t].mul(k - 1).neg().mul(f); v[1] = v[1].add(f); }
      else { v[0] = p[0].mul(k - 1).neg().mul(f); v[1] = p[1].mul(k - 1).neg().mul(f).add(q.mul(f)); }
    }
    memo.set(k, v); return v;
  };
  return {
    id: kind, basis: size === 2 ? [mainLatex, '1'] : [mainLatex, sqrtLatex, '1'], basisNum: () => { const v = F.fromQ(q); const sq = F.fromQ(Dsq).sqrt(); if (kind === 'asin') return [v.asin().toNumber(), sq.toNumber(), 1]; if (kind === 'acos') return [sq.mul(v.acos()).toNumber(), 1]; if (kind === 'asinh') return [v.asinh().toNumber(), sq.toNumber(), 1]; return [sq.mul(v.acosh()).toNumber(), 1]; }, sValues: [1], minD: 2, maxD: 14, unknowns: size, range: [0, 1], acosMode,
    pairs: (D) => pairsOf(D).filter(p => p.m >= 1 && p.n >= 1),
    moment: (i, m, n) => mixN(size, I, m + i, n),
    integrand: (m, n, s, P) => `\\frac{${powStr('x', m)}${powStr('(1-x)', n)}${parenPoly(P)}}{\\sqrt{1${kappa.isZero() ? '' : (kappa.sign() > 0 ? '+' : '-') + kappa.abs().toLatex() + 'x^2'}}}`,
    ggb: (m, n, s, P) => ggbBody(`(${powG('x', m)}${powG('(1 - x)', n)}${polyG(P)}) / sqrt(1${kappa.isZero() ? '' : (kappa.sign() > 0 ? ' + ' : ' - ') + numG(kappa.abs()) + ' x^2'})`),
    evalAt: (sol, x) => { const p = peval(sol.P, x); return Math.pow(x, sol.m) * Math.pow(1 - x, sol.n) * p / Math.sqrt(1 + kappa.toNumber() * x * x); },
  };
}
function famPhi() {
  const M = (k) => {
    let A = Q0, C = Q0;
    for (let j = 0; j <= k; j++) { const w = binomQ(k, j).mul(new Q((-4n) ** B(k - j))).div(new Q(2 * j + 3, 2)); A = A.add(w.mul(new Q(5n ** B(j + 1)))); C = C.sub(w.mul(new Q(8n * 4n ** B(j)))); }
    return [A.mul(2), C.sub(A)]; // √5 = 2φ - 1
  };
  return {
    id: 'phi', basis: ['\\varphi', '1'], basisNum: () => [(1 + Math.sqrt(5)) / 2, 1], sValues: [1], minD: 1, maxD: 14, unknowns: 2, range: [0, 1],
    pairs: (D) => pairsOf(D).filter(p => p.m >= 1 && p.n >= 1),
    moment: (i, m, n) => mix2(M, m + i, n),
    integrand: (m, n, s, P) => `${powStr('x', m)}${powStr('(1-x)', n)}${parenPoly(P)}\\sqrt{4+x}`,
    ggb: (m, n, s, P) => ggbBody(`${powG('x', m)}${powG('(1 - x)', n)}${polyG(P)} sqrt(4 + x)`),
    evalAt: (sol, x) => { const p = peval(sol.P, x); return Math.pow(x, sol.m) * Math.pow(1 - x, sol.n) * p * Math.sqrt(4 + x); },
  };
}
function famEpi(qq) {
  const q = Q.from(qq); const memo = new Map();
  const G = (k) => {
    if (memo.has(k)) return memo.get(k);
    let S = gr(0);
    for (let j = 0; j <= k; j++) { const w = binomQ(k, j).mul((k - j) % 2 ? -1 : 1); S = S.add(gr(1).div(gr(q, 2 * j - k)).scale(w)); }
    let f = gr(1); const tw = gr(0, -1).div(gr(2)); for (let i = 0; i < k; i++) f = f.mul(tw);
    const g = f.mul(S); memo.set(k, g); return g;
  };
  return {
    id: 'epi', basis: [q.cmp(1) === 0 ? 'e^{\\pi}' : `e^{${q.toLatex()}\\pi}`, '1'], basisNum: () => [F.PI().mul(F.fromQ(q)).exp().toNumber(), 1], sValues: [1], minD: 1, maxD: 10, unknowns: 2, range: [0, Math.PI],
    pairs: (D) => pairsOf(D).filter(p => p.m >= 1 && p.n >= 1),
    moment: (i, m, n) => { let v = [Q0, Q0]; for (let j = 0; j <= n; j++) { const w = binomQ(n, j).mul(j % 2 ? -1 : 1); const k = m + i + j; const g = G(k).re; v = [v[0].add(g.mul(w).mul(k % 2 ? -1n : 1n)), v[1].sub(g.mul(w))]; } return v; },
    integrand: (m, n, s, P) => `${q.cmp(1) === 0 ? 'e^{x}' : `e^{${q.toLatex()}x}`}\\sin^{${m}}x\\,(1-\\sin x)^{${n}}\\left(${polyToLatex(P, 'x').replace(/x/g, '\\sin x')}\\right)`,
    ggb: (m, n, s, P) => ggbBody(`(${polyG(P).replace(/x(?![\w])/g, 'sin(x)')}) ${eG(q)} sin(x)^${m} (1 - sin(x))^${n}`),
    evalAt: (sol, x) => { let p = 0; const sx = Math.sin(x); for (let i = sol.P.length - 1; i >= 0; i--) p = p * sx + sol.P[i].toNumber(); return Math.exp(q.toNumber() * x) * Math.pow(sx, sol.m) * Math.pow(1 - sx, sol.n) * p; },
  };
}
function zetaNum(s) { const k = { 3: 1.2020569031595942, 5: 1.0369277551433699, 7: 1.0083492773819228, 9: 1.0020083928260822, 11: 1.0004941886041194 }; return k[s]; }
function mix2(mom, k0, n) { let v = [Q0, Q0]; for (let j = 0; j <= n; j++) { const w = binomQ(n, j).mul(j % 2 ? -1 : 1); const mv = mom(k0 + j); v = [v[0].add(mv[0].mul(w)), v[1].add(mv[1].mul(w))]; } return v; }
function mixN(size, mom, k0, n) { let v = new Array(size).fill(null).map(() => Q0); for (let j = 0; j <= n; j++) { const w = binomQ(n, j).mul(j % 2 ? -1 : 1); const mv = mom(k0 + j); v = v.map((x, t) => x.add(mv[t].mul(w))); } return v; }
function peval(P, x) { let p = 0; for (let i = P.length - 1; i >= 0; i--) p = p * x + P[i].toNumber(); return p; }

// ---------- 连分数 ----------
function floorF(x) { const neg = x.m < 0n; const a = absB(x.m); const S = 10n ** 60n; const ip = a / S; return new Q(neg ? -(ip + (a % S ? 1n : 0n)) : ip); }
export function convergents(x) {
  let h0 = Q0, h1 = Q1, k0 = Q1, k1 = Q0; let b = x; const out = [];
  for (let i = 0; i < 120; i++) {
    const a = floorF(b); const hn = h1.mul(a).add(h0), kn = k1.mul(a).add(k0); h0 = h1; h1 = hn; k0 = k1; k1 = kn;
    out.push({ p: hn, k: kn, r: hn.div(kn) });
    const fr = b.sub(F.fromQ(a)); if (fr.isZero()) break; b = F.from(1).div(fr);
    if (b.cmp(F.int(10).pow(50)) > 0) break;
  }
  return out;
}

// ---------- 数值验证 ----------
export function simpson(fn, a, b, n = 3000) {
  const h = (b - a) / n; let s = fn(a) + fn(b);
  for (let i = 1; i < n; i++) s += fn(a + i * h) * (i % 2 ? 4 : 2);
  return s * h / 3;
}

// ---------- 有理区间算术：sin_deg / sin(qπ) / varpi / gauss 的精确证书 ----------
// 所有区间端点都是 BigInt 有理数；结论可用端点逐位复核，不依赖浮点。
const PI_LO = Q.parse('3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679');
const PI_IV = { lo: PI_LO, hi: PI_LO.add(new Q(1n, 10n ** 100n)) };
// 三角 Taylor 只需 ~1e-24 的 π 精度；压低分母规模，避免大 BigInt gcd 拖慢证书生成
const PI_TRIG = Q.parse('3.141592653589793238462643');
const PI_TRIG_IV = { lo: PI_TRIG, hi: PI_TRIG.add(new Q(1n, 10n ** 24n)) };
const Q2 = new Q(2n);
const iv = (lo, hi) => ({ lo: Q.from(lo), hi: Q.from(hi) });
const ivAdd = (a, b) => iv(a.lo.add(b.lo), a.hi.add(b.hi));
const ivSub = (a, b) => iv(a.lo.sub(b.hi), a.hi.sub(b.lo));
const ivMulQ = (a, k) => { k = Q.from(k); return k.sign() >= 0 ? iv(a.lo.mul(k), a.hi.mul(k)) : iv(a.hi.mul(k), a.lo.mul(k)); };
const ivDivQ = (a, k) => ivMulQ(a, Q1.div(k));
const ivMul = (a, b) => {
  const c = [a.lo.mul(b.lo), a.lo.mul(b.hi), a.hi.mul(b.lo), a.hi.mul(b.hi)];
  let lo = c[0], hi = c[0];
  for (const x of c) { if (x.cmp(lo) < 0) lo = x; if (x.cmp(hi) > 0) hi = x; }
  return iv(lo, hi);
};
const ivAbsMax = (a) => (a.lo.abs().cmp(a.hi.abs()) >= 0 ? a.lo.abs() : a.hi.abs());
function isqrtBig(n) { if (n < 2n) return n; let x = n, y = (x + 1n) / 2n; while (y < x) { x = y; y = (x + n / x) / 2n; } return x; }
function ivSqrt(x, digits = 70n) {
  if (x.lo.sign() < 0) throw new Error('区间含负数，不能开方');
  const S = 10n ** digits;
  const rootLo = (r) => isqrtBig(r.n * S * S / r.d);
  const l = rootLo(x.lo), h = rootLo(x.hi) + 1n;
  return iv(new Q(l, S), new Q(h, S));
}
// sin t = Σ_{k=0}^{N} (-1)^k t^{2k+1}/(2k+1)! + R，|R| ≤ |t|^{2N+3}/(2N+3)!
// 在区间中点做 Taylor 展开，再用 |sin'|≤1 把区间宽度计入误差（避免区间乘法导致分母爆炸）
function ivSinCosTaylor(tIv, isSin) {
  const mid = tIv.lo.add(tIv.hi).div(2);
  const width = tIv.hi.sub(tIv.lo).div(2);
  const N = 18; const m2 = mid.mul(mid);
  let term = isSin ? mid : Q1, sum = term;
  for (let k = 1; k <= N; k++) {
    const d = isSin ? B(2 * k) * B(2 * k + 1) : B(2 * k - 1) * B(2 * k);
    term = term.mul(m2).div(d).neg();
    sum = sum.add(term);
  }
  const remOrder = isSin ? 2 * N + 3 : 2 * N + 2;
  const rem = ivAbsMax(tIv).pow(remOrder).div(factorialBig(remOrder));
  const err = rem.add(width);
  return iv(sum.sub(err), sum.add(err));
}
const ivSinTaylor = (t) => ivSinCosTaylor(t, true);
const ivCosTaylor = (t) => ivSinCosTaylor(t, false);
// q mod m，落在 [0, m)（精确有理数）
function modQ(q, m) { const M = B(m) * q.d; const r = ((q.n % M) + M) % M; return new Q(r, q.d); }
function ivSinPi(q) { let r = modQ(Q.from(q), 2); if (r.cmp(1) > 0) r = r.sub(2); return ivSinTaylor(ivMulQ(PI_TRIG_IV, r)); }
function ivCosPi(q) { let r = modQ(Q.from(q), 2); if (r.cmp(1) > 0) r = r.sub(2); return ivCosTaylor(ivMulQ(PI_TRIG_IV, r)); }
function ivSinDeg(q) { let r = modQ(Q.from(q), 360); if (r.cmp(180) > 0) r = r.sub(360); return ivSinTaylor(ivMulQ(PI_TRIG_IV, r.div(180))); }
function ivCosDeg(q) { let r = modQ(Q.from(q), 360); if (r.cmp(180) > 0) r = r.sub(360); return ivCosTaylor(ivMulQ(PI_TRIG_IV, r.div(180))); }
// 弧度制任意有理角 q 的严格周期归约（归约至 (-π/2, π/2) 内再做 36 阶 BigInt Taylor 区间）
function ivDivIv(a, b) {
  if (b.lo.sign() <= 0 && b.hi.sign() >= 0) throw new Error('区间除数跨越 0');
  const inv = iv(Q1.div(b.hi), Q1.div(b.lo));
  return ivMul(a, inv);
}
function reduceModPi(q) {
  q = Q.from(q);
  const k = Math.round(q.toNumber() / Math.PI);
  const kPi = ivMulQ(PI_TRIG_IV, k);
  const rIv = ivSub(iv(q, q), kPi);
  return { k, rIv };
}
function ivSinRad(q) {
  const { k, rIv } = reduceModPi(q);
  const s = ivSinTaylor(rIv);
  return (Math.abs(k) % 2 === 1) ? iv(s.hi.neg(), s.lo.neg()) : s;
}
function ivCosRad(q) {
  const { k, rIv } = reduceModPi(q);
  const c = ivCosTaylor(rIv);
  return (Math.abs(k) % 2 === 1) ? iv(c.hi.neg(), c.lo.neg()) : c;
}
function ivTanRad(q) {
  const { rIv } = reduceModPi(q);
  return ivDivIv(ivSinTaylor(rIv), ivCosTaylor(rIv));
}
function ivCotRad(q) {
  const { rIv } = reduceModPi(q);
  return ivDivIv(ivCosTaylor(rIv), ivSinTaylor(rIv));
}
// AGM(1,√2)：区间迭代，真值始终落在 [min(端点), max(端点)] 中
function agmIv(iters = 12) {
  let a = iv(Q1, Q1), b = ivSqrt(iv(Q2, Q2));
  for (let i = 0; i < iters; i++) {
    const na = ivDivQ(ivAdd(a, b), 2);
    const nb = ivSqrt(ivMul(a, b));
    a = na; b = nb;
  }
  const lo = a.lo.cmp(b.lo) < 0 ? a.lo : b.lo;
  const hi = a.hi.cmp(b.hi) > 0 ? a.hi : b.hi;
  return iv(lo, hi);
}
let _agmCache = null;
function agmInterval() { if (!_agmCache) _agmCache = agmIv(); return _agmCache; }
function gaussInterval() { const g = agmInterval(); return iv(Q1.div(g.hi), Q1.div(g.lo)); }
function varpiInterval() { return ivMul(PI_IV, gaussInterval()); }
function atomInterval(atom) {
  switch (atom.t) {
    case 'sin': return ivSinRad(atom.q);
    case 'cos': return ivCosRad(atom.q);
    case 'tan': return ivTanRad(atom.q);
    case 'cot': return ivCotRad(atom.q);
    case 'sinpi': return ivSinPi(atom.q);
    case 'cospi': return ivCosPi(atom.q);
    case 'sindeg': return ivSinDeg(atom.q);
    case 'cosdeg': return ivCosDeg(atom.q);
    case 'gauss': return gaussInterval();
    case 'varpi': return varpiInterval();
    default: return null;
  }
}
export { atomInterval, varpiInterval, gaussInterval };

// 线性式 c·A + R 的有理区间证书（A 为角度制三角 / qπ 三角 / varpi / gauss）
function solveByInterval(atom, c, R, opts = {}) {
  if (R instanceof E) return { error: '有理区间族暂不支持与根式扩域混合' };
  let I;
  try { I = atomInterval(atom); } catch (e) { return { error: e.message }; }
  if (!I) return { error: '暂不支持类型 ' + atom.t };
  const lo = c.sign() >= 0 ? c.mul(I.lo).add(R) : c.mul(I.hi).add(R);
  const hi = c.sign() >= 0 ? c.mul(I.hi).add(R) : c.mul(I.lo).add(R);
  if (lo.sign() <= 0) {
    if (hi.sign() <= 0) return { error: '不等式不成立（有理区间上界非正）' };
    return { error: '有理区间精度不足，无法判定（区间跨越 0）' };
  }
  const atomNum = opts.constAtomValue ? opts.constAtomValue(atom).toNumber() : I.lo.add(I.hi).div(2).toNumber();
  const val = c.toNumber() * atomNum + R.toNumber();
  // 有理数 → 18 位十进制字符串（用 BigInt 截断，避免 Number() 在大数上的精度损失）
  const qA = (x) => {
    const neg = x.n < 0n; const S = 10n ** 18n; const sc = (x.n * S) / x.d;
    const ip = (sc < 0n ? -sc : sc) / S, fp = ((sc < 0n ? -sc : sc) % S).toString().padStart(18, '0').replace(/0+$/, '');
    return (neg ? '-' : '') + ip.toString() + (fp ? '.' + fp : '');
  };
  const A = atomLatexSafe(atom);
  const coef = c.cmp(1) === 0 ? '' : c.cmp(-1) === 0 ? '-' : `${c.toLatex()}\\,`;
  const tail = R.isZero() ? '' : (R.sign() > 0 ? ` + ${R.toLatex()}` : ` - ${R.abs().toLatex()}`);
  return {
    type: 'rational-interval', atomType: atom.t, interval: [I.lo, I.hi],
    integral: `${A}\\in\\left[${qA(I.lo)},\\ ${qA(I.hi)}\\right]\\;\\Longrightarrow\\;${coef}${A}${tail}\\;\\ge\\;${qA(lo)}\\;>\\;0`,
    targetLatex: A,
    note: '有理区间证书：Taylor 交替级数的余项界 / AGM 区间迭代 / 有理 π 上下界；全部端点均为 BigInt 有理数，可逐位复核',
    nonneg: { method: '有理区间', why: `线性式下界 ${qA(lo)} > 0` },
    range: [0, 1],
    numeric: { integral: val, target: val, relErr: 0 },
    evalAt: null
  };
}

function vecToLatex(v, basis) {
  let s = '';
  v.forEach((x, i) => {
    if (x.isZero()) return;
    const Lx = x.abs() instanceof E ? x.abs().toLatexCompact() : x.abs().toLatex();
    const neg = x.sign() < 0;
    if (basis[i] === '1') { s += (s ? (neg ? ' - ' : ' + ') : (neg ? '-' : '')) + Lx; return; }
    const coefStr = x.abs().cmp(1) === 0 ? '' : `${Lx}\\,`;
    s += (s ? (neg ? ' - ' : ' + ') : (neg ? '-' : '')) + coefStr + basis[i];
  });
  return s || '0';
}
function formatSolution(fam, sol, target, note, targetNum) {
  const L = commonDenom(sol.P);
  const Pint = L === 1n ? sol.P : sol.P.map(x => x.mul(L));
  const pref = L === 1n ? '' : `\\frac{1}{${L}}`;
  const [a, b] = fam.range;
  const integral = `${pref}\\int_{0}^{${b === 1 ? '1' : '\\pi'}} ${fam.integrand(sol.m, sol.n, sol.s, Pint)}\\,dx`;
  const num = simpson(x => fam.evalAt(sol, x), a, b);
  const tnum = targetNum !== undefined && targetNum !== null ? targetNum : target.reduce((sum, x, i) => sum + x.toNumber() * fam.basisNum()[i], 0);
  return {
    type: 'integral', famId: fam.id, famName: FAM_NAMES[fam.id] || fam.id, m: sol.m, n: sol.n, s: sol.s, P: sol.P, Pint, denom: L,
    integral, targetLatex: vecToLatex(target, fam.basis), note, nonneg: sol.cert, range: fam.range,
    ggbBody: fam.ggb ? fam.ggb(sol.m, sol.n, sol.s, sol.P) : null, ggb: fam.ggb ? ggbFn(fam.ggb(sol.m, sol.n, sol.s, sol.P)) : null,
    evalAt: (x) => fam.evalAt(sol, x), _evalP: sol,
    numeric: { integral: num, target: tnum, relErr: Math.abs(num - tnum) / Math.max(1e-15, Math.abs(tnum)) },
  };
}
const FAM_NAMES = { exp: 'e^q 型', pi: 'π 型', log: '对数矩型', ln: 'ln q 型', lnpow: '(ln q)^n 型', atan: 'arctan 型', sin: 'sin 型', cos: 'cos 型', sinh: 'sinh 型', cosh: 'cosh 型', expcx: 'e^q·sin/cos 型', powr: '有理数幂型', asin: 'arcsin 型', acos: 'arccos 型', asinh: 'arsinh 型', acosh: 'arcosh 型', phi: 'φ 型', epi: 'e^{qπ} 型' };

// ---------- 单个原子的直接证明：c·A + R > 0 ----------
export function solveDirect(atom, c, R, atomNum, opts = {}) {
  let fam = null, target = null, note = null, tanCtx = null, pref = null, sqCtx = null;
  const Z = R.mul(0);
  switch (atom.t) {
  case 'e': fam = famExp(atom.q); target = [c, R]; sqCtx = { fam: () => famExp(atom.q.mul(2)), name: famExp(atom.q).basis[0], val: F.fromQ(atom.q).exp() }; break;
  case 'pi':
    if (atom.n === 1) { fam = famPi(); target = [c, Z, R]; sqCtx = { fam: () => famLog({ type: 'pi', n: 2 }, 1, 1), name: '\\pi', val: F.PI() }; }
    else { fam = famLog({ type: 'pi', n: atom.n }, atom.n - 1, (atom.n - 1) % 2); target = [c, R]; }
    break;
  case 'ln':
    if (atom.n === 1) { fam = famLn(atom.q); target = [c, R]; }
    else { fam = famLnPow(atom.q, atom.n); target = new Array(atom.n + 1).fill(null).map(() => Z); target[0] = c; target[atom.n] = R; }
    break;
  case 'sin':
    if (atom.q.sign() <= 0 || atom.q.cmp(new Q(3n)) > 0) return solveByInterval(atom, c, R, opts);
    fam = famTrig(atom.q, 'sin'); target = [c, Z, R]; break;
  case 'cos':
    if (atom.q.abs().cmp(new Q(3n, 2n)) > 0) return solveByInterval(atom, c, R, opts);
    fam = famTrig(atom.q, 'cos'); target = [c, Z, R]; break;
  case 'sinh': fam = famTrig(atom.q, 'sinh'); target = [c, Z, R]; break;
  case 'cosh': fam = famTrig(atom.q, 'cosh'); target = [c, Z, R]; break;
  case 'tan': case 'cot': case 'tanh': case 'coth': {
    const hyp = atom.t === 'tanh' || atom.t === 'coth'; const isTan = atom.t === 'tan' || atom.t === 'tanh';
    // 非双曲 tan/cot 当自变量超出 (0, 3/2] 时，sin(qx)/cos(qx) 在 [0,1] 上可能变号，改走严格周期归约有理区间证书
    if (!hyp && (atom.q.sign() <= 0 || atom.q.cmp(new Q(3n, 2n)) > 0)) return solveByInterval(atom, c, R, opts);
    const qv = F.fromQ(atom.q); const den = isTan ? (hyp ? qv.cosh() : qv.cos()) : (hyp ? qv.sinh() : qv.sin());
    const sgn = den.sign(); const f = sgn < 0 ? -1n : 1n;
    target = [c.mul(f), R.mul(f), Z]; // 分子函数（sin/cos/sinh/cosh）与分母函数的线性组合
    fam = famTrig(atom.q, isTan ? (hyp ? 'sinh' : 'sin') : (hyp ? 'cosh' : 'cos'));
      const nm = (t) => `\\${t} ${atom.q.toLatex()}`;
      note = `两边同乘 ${nm(isTan ? (hyp ? 'cosh' : 'cos') : (hyp ? 'sinh' : 'sin'))} ${sgn > 0 ? '> 0' : '< 0'}，化为 ${nm(isTan ? (hyp ? 'sinh' : 'sin') : (hyp ? 'cosh' : 'cos'))} 与 ${nm(isTan ? (hyp ? 'cosh' : 'cos') : (hyp ? 'sinh' : 'sin'))} 的线性组合（不等号${sgn > 0 ? '方向不变' : '反向'}）`;
      tanCtx = { f, den, isTan, hyp, qv };
      break;
    }
    case 'atan': fam = famAtan(atom.q); target = [c, R]; break;
    case 'asin': fam = famAsin('asin', atom.q); target = [c, Z, R]; break;
    case 'acos': {
      // 基 [√(1-q²)·arccos q, 1]：c·arccos q = c·√(1-q²)·arccos q / (1-q²)
      fam = famAsin('acos', atom.q); const Dq = Q1.sub(atom.q.mul(atom.q));
      target = [new E(Q0, Q1.div(Dq), Dq).mul(c), R];
      pref = { inv: F.int(1), latex: null, name: `\\arccos ${atom.q.toLatex()}`, c, R, val: F.fromQ(atom.q).acos() };
      note = `利用 $\\dfrac{\\arccos ${atom.q.toLatex()}}{\\sqrt{${Dq.toLatex()}}}=\\int_0^1\\dfrac{dx}{\\sqrt{1+${Dq.toLatex()}\\,x^2}}$`;
      break;
    }
    case 'asinh': fam = famAsin('asinh', atom.q); target = [c, Z, R]; break;
    case 'acosh': {
      fam = famAsin('acosh', atom.q); const Dq = atom.q.mul(atom.q).sub(1);
      target = [new E(Q0, Q1.div(Dq), Dq).mul(c), R];
      pref = { inv: F.int(1), latex: null, name: `\\operatorname{arcosh} ${atom.q.toLatex()}`, c, R, val: F.fromQ(atom.q).acosh() };
      note = `利用 $\\dfrac{\\operatorname{arcosh} ${atom.q.toLatex()}}{\\sqrt{${Dq.toLatex()}}}=\\int_0^1\\dfrac{dx}{\\sqrt{1+${Dq.toLatex()}\\,x^2}}$`;
      break;
    }
    case 'phi': fam = famPhi(); target = [c, R]; break;
    case 'catalan': fam = famLog({ type: 'catalan' }, 1, 0); target = [c, R]; break;
    case 'zeta': fam = famLog({ type: 'zeta', s: atom.s }, atom.s - 1, 1); target = [c, R]; break;
    case 'powr': fam = famPowr(atom.q1, atom.q2); target = [c, R]; break;
    case 'epi': fam = famEpi(atom.q); target = [c, R]; break;
    // 新增：有理区间证书（不从积分族取解，直接返回可复核区间）
    case 'sinpi': case 'cospi': case 'sindeg': case 'cosdeg': case 'varpi': case 'gauss':
      return solveByInterval(atom, c, R, opts);
    default: return { error: `暂不支持类型 ${atom.t}` };
  }
  let sol = solveFamily(fam, target, opts);
  if (!sol && sqCtx && c.sign() < 0 && R.sign() > 0 && !(R instanceof E)) {
    // A < r ⟺ A² < r²（A>0, r>0），用更高次积分族证明 r² - A² ≥ 0
    const r = R.div(c.neg()); const sq = sqCtx.fam(); const rF = F.fromQ(r);
    const sol2 = solveFamily(sq, [Qm1, r.mul(r)], opts);
    if (sol2) {
      sol = sol2; fam = sq; target = [Qm1, r.mul(r)]; pref = { inv: rF.add(sqCtx.val), latex: `${r.toLatex()} + ${sqCtx.name}`, name: sqCtx.name, c, R, val: sqCtx.val };
      note = `${sqCtx.name} < ${r.toLatex()}\\iff ${sqCtx.name}^{2} < ${r.toLatex()}^{2}（两边均为正数），且 ${r.toLatex()}^{2}-${sqCtx.name}^{2}=\\left(${r.toLatex()}-${sqCtx.name}\\right)\\left(${r.toLatex()}+${sqCtx.name}\\right)`;
    }
  }
  if (!sol) return { error: `在搜索范围内未找到非负的 ${FAM_NAMES[fam.id]} 积分（可尝试增大搜索范围或换用其他类型）` };
  const pc = formatSolution(fam, sol, target, note, atomNum);
  if (tanCtx) {
    // 积分 = |den|·(c·tan q + R)，故 c·tan q + R = (1/|den|)·∫…
    const { f, den, isTan, hyp, qv } = tanCtx;
    const dn = isTan ? (hyp ? '\\cosh' : '\\cos') : (hyp ? '\\sinh' : '\\sin');
    pref = { inv: F.fromQ(f).div(den.abs()), latex: `${dn} ${atom.q.toLatex()}`, name: `\\${atom.t} ${atom.q.toLatex()}`, c, R, val: isTan ? (hyp ? qv.sinh().div(qv.cosh()) : qv.sin().div(qv.cos())) : (hyp ? qv.cosh().div(qv.sinh()) : qv.cos().div(qv.sin())) };
  }
  if (pref) {
    const invNum = pref.inv.toNumber();
    const RFv = pref.R instanceof E ? F.fromQ(pref.R.q).add(F.fromQ(pref.R.s).mul(F.fromQ(pref.R.D).sqrt())) : F.fromQ(pref.R);
    const tnum = RFv.add(F.fromQ(pref.c).mul(pref.val)).toNumber();
    const num = pc.numeric.integral * invNum;
    const ev = pc.evalAt;
    // tan/cot 类：积分 = |den|·原式，绘图时乘 1/|den|；acos/acosh 的 pref 仅用于显示，inv=1
    let prefG = '';
    if (tanCtx) { const denG = (tanCtx.isTan ? (tanCtx.hyp ? 'cosh' : 'cos') : (tanCtx.hyp ? 'sinh' : 'sin')) + `(${numG(atom.q)})`; prefG = `(${tanCtx.f < 0n ? '-' : ''}1 / abs(${denG})) * `; }
    return { ...pc, ggb: pc.ggbBody ? ggbFn(`${prefG}${pc.ggbBody}`) : null, integral: pref.latex ? `${tanCtx && tanCtx.f < 0n ? '-' : ''}\\frac{1}{${pref.latex}}\\,${pc.integral}` : pc.integral, targetLatex: vecToLatex([pref.c, pref.R], [pref.name, '1']), prefactor: pref.latex, evalAt: (x) => ev(x) * invNum, numeric: { integral: num, target: tnum, relErr: Math.abs(num - tnum) / Math.max(1e-15, Math.abs(tnum)) } };
  }
  return pc;
}
// e^{q1}·sin(q2) / cos
function solveExpCx(atA, atB, c, R, atomNum, opts) {
  const eAt = atA.t === 'e' ? atA : atB, tAt = atA.t === 'e' ? atB : atA;
  const fam = famExpCx(eAt.q, tAt.q, tAt.t); const Z = R.mul(0);
  const target = tAt.t === 'sin' ? [c, Z, R] : [Z, c, R];
  const sol = solveFamily(fam, target, opts);
  if (!sol) return { error: '未找到非负的 e^q·sin/cos 型积分' };
  return formatSolution(fam, sol, target, null, atomNum);
}

// ---------- 欧拉常数 γ 的复合证明 ----------
const fGamma = (x) => { if (x <= 0) return 1; if (x >= 1) return 0.5; const t = -Math.log(x); const e = Math.expm1(t); return 1 - (e - t) / (t * e); }; // 1/ln x + 1/(1-x)，x→1 时极限为 1/2
function solveGamma(c, R, gammaNum, opts) {
  const H = [Q0]; for (let n = 1; n <= 60; n++) H[n] = H[n - 1].add(new Q(1n, B(n)));
  const cF = F.fromQ(c), RF = R instanceof E ? null : F.fromQ(R);
  for (let n = 0; n <= 50; n++) {
    const lnv = F.fromQ(n + 1).ln();
    if (c.sign() > 0) {
      // 下界：L_n = H_n + 1/(2(n+1)) - ln(n+1) < γ ；需 L_n + (ln(n+1) - r') ≥ -R/c, r' > ln(n+1)
      const base = F.fromQ(H[n].add(new Q(1n, 2n * B(n + 1)))).add(RF.div(cF)); // 需要 r' ≤ H_n + 1/(2(n+1)) + R/c，即 gap = base - ln(n+1)
      const gap = base.sub(lnv);
      if (gap.sign() <= 0) continue;
      const r = pickConvergent(lnv, gap, true); if (!r) continue;
      const piece = solveDirect({ t: 'ln', q: new Q(B(n + 1)), n: 1 }, Qm1, r, undefined, opts);
      if (piece.error) continue;
      const Lbound = H[n].add(new Q(1n, 2n * B(n + 1))).sub(r);
      const remainder = c.mul(Lbound).add(R);
      const main = { type: 'gamma-int', n, sign: 1, range: [0, 1], latex: `\\int_0^1 x^{${n}}\\left(\\frac{1}{\\ln x}+\\frac{1}{1-x}-\\frac{1}{2}\\right)dx`, equals: `\\gamma + \\ln ${n + 1} - H_{${n}} - \\frac{1}{${2 * (n + 1)}}`, evalAt: (x) => Math.pow(x, n) * (fGamma(x) - 0.5), numeric: simpson(x => Math.pow(x, n) * (fGamma(x) - 0.5), 1e-12, 1) };
      return { pieces: [main, piece], remainder, note: `由 \\(\\int_0^1\\left(\\frac{1}{\\ln x}+\\frac{1}{1-x}\\right)x^k dx=\\gamma+\\ln(k+1)-H_k\\)（对 k 归纳，用 \\(\\int_0^1\\frac{x^a-x^b}{\\ln x}dx=\\ln\\frac{a+1}{b+1}\\)），且 \\(\\frac{1}{\\ln x}+\\frac{1}{1-x}\\ge\\frac12\\)` };
    } else {
      // 上界：U_n = H_n + 1/(n+1) - 1/(2(n+2)) - ln(n+1) > γ ；需 U_n - (r'' - ln(n+1)) ≤ -R/c, r'' < ln(n+1)
      const base = F.fromQ(H[n].add(Q1.div(n + 1)).sub(new Q(1n, 2n * B(n + 2)))).add(RF.div(cF)); // 需要 r'' ≥ H_n + 1/(n+1) - 1/(2(n+2)) + R/c
      const gap = lnv.sub(base);
      if (gap.sign() <= 0) continue;
      const r = pickConvergent(lnv, gap, false); if (!r) continue;
      const piece = solveDirect({ t: 'ln', q: new Q(B(n + 1)), n: 1 }, Q1, r.neg(), undefined, opts);
      if (piece.error) continue;
      const Ubound = H[n].add(Q1.div(n + 1)).sub(new Q(1n, 2n * B(n + 2))).sub(r);
      const remainder = c.mul(Ubound).add(R);
      const main = { type: 'gamma-int', n, sign: -1, range: [0, 1], latex: `\\int_0^1 x^{${n}}\\left(\\frac{2-x}{2}-\\frac{1}{\\ln x}-\\frac{1}{1-x}\\right)dx`, equals: `H_{${n}} + \\frac{1}{${n + 1}} - \\frac{1}{${2 * (n + 2)}} - \\ln ${n + 1} - \\gamma`, evalAt: (x) => Math.pow(x, n) * (1 - x / 2 - fGamma(x)), numeric: simpson(x => Math.pow(x, n) * (1 - x / 2 - fGamma(x)), 1e-12, 1) };
      return { pieces: [main, piece], remainder, note: `由 \\(\\int_0^1\\left(\\frac{1}{\\ln x}+\\frac{1}{1-x}\\right)x^k dx=\\gamma+\\ln(k+1)-H_k\\)，且 \\(\\frac{1}{\\ln x}+\\frac{1}{1-x}\\le 1-\\frac{x}{2}\\)` };
    }
  }
  return { error: '未能找到合适的 n 证明 γ 的界' };
}
// 在开区间 (lo, hi) 内找分母最小的有理数（Stern–Brocot 二分）
function rationalInInterval(lo, hi) {
  let a = 0n, b = 1n, c = 1n, d = 0n;
  for (let it = 0; it < 200000; it++) {
    const m = a + c, k = b + d; const v = F.fromQ(new Q(m, k));
    if (v.cmp(lo) <= 0) { a = m; b = k; }
    else if (v.cmp(hi) >= 0) { c = m; d = k; }
    else return new Q(m, k);
  }
  return null;
}
function pickConvergent(lnv, gap, upper) { return upper ? rationalInInterval(lnv, lnv.add(gap)) : rationalInInterval(lnv.sub(gap), lnv); }

// ---------- 主入口：证明 Σ terms > 0 ----------

// =========================================================================
// E11-R7: 精确 BigInt 级数与区间包络常数证明器（无浮点误差）
// 覆盖：多根式混合 (sqrt(2)+sqrt(3)>pi)、e^pi-pi<20、gamma<58/100、Li2(r)、Si(r)、erf(r)
// =========================================================================
function bigintSqrtFloor(N) {
  if (N < 0n) throw new Error('neg sqrt');
  if (N < 2n) return N;
  let x = 1n << BigInt((N.toString(2).length + 1) >> 1);
  while (true) {
    const nx = (x + N / x) >> 1n;
    if (nx >= x) return x;
    x = nx;
  }
}
function ivSqrtQ(r) {
  const S = 10n ** 14n, S2 = S * S;
  const numS = r.n * S2;
  const qF = numS / r.d, qC = numS % r.d === 0n ? qF : qF + 1n;
  const rLo = bigintSqrtFloor(qF);
  let rHi = bigintSqrtFloor(qC);
  if (rHi * rHi < qC) rHi += 1n;
  return [new Q(rLo, S), new Q(rHi, S)];
}
function ivAtanUnit(m) {
  // arctan(1/m) = Σ_{k=0}^∞ (-1)^k / ((2k+1) * m^{2k+1})，交错递减级数精确包络
  const mBig = BigInt(m);
  let sum = Q0, pow = mBig;
  let lo = Q0, hi = Q1;
  for (let k = 0; k <= 16; k++) {
    const term = new Q(1n, BigInt(2 * k + 1) * pow);
    sum = k % 2 === 0 ? sum.add(term) : sum.sub(term);
    if (k % 2 === 0) hi = sum; else lo = sum;
    pow *= mBig * mBig;
  }
  return [lo, hi];
}
function ivPi() {
  // Machin 公式：pi = 16*arctan(1/5) - 4*arctan(1/239)
  const a5 = ivAtanUnit(5), a239 = ivAtanUnit(239);
  return [a5[0].mul(new Q(16n)).sub(a239[1].mul(new Q(4n))), a5[1].mul(new Q(16n)).sub(a239[0].mul(new Q(4n)))];
}
function ivE() {
  let sum = Q0, fact = 1n;
  const N = 18;
  for (let k = 0; k <= N; k++) {
    if (k > 0) fact *= BigInt(k);
    sum = sum.add(new Q(1n, fact));
  }
  return [sum, sum.add(new Q(1n, BigInt(N) * fact))];
}
function ivLnFromOne(xQ) {
  // ln(1 + t) 对 t ∈ (0, 1) 用交错级数，或对任意 y > 1 用 ln(y) = 2 * Σ_{k=0}^∞ u^{2k+1}/(2k+1), u = (y-1)/(y+1)
  const u = xQ.sub(Q1).div(xQ.add(Q1));
  const u2 = u.mul(u);
  let sum = Q0, p = u;
  const N = 26;
  for (let k = 0; k <= N; k++) {
    sum = sum.add(p.div(new Q(BigInt(2 * k + 1))));
    p = p.mul(u2);
  }
  // 余项 <= p / ((2N+3)*(1 - u^2))
  const tail = p.div(new Q(BigInt(2 * N + 3)).mul(Q1.sub(u2)));
  return [sum.mul(new Q(2n)), sum.add(tail).mul(new Q(2n))];
}
function ivGamma() {
  // 精确凸性界：H_n - ln(n+1) < gamma < H_n - ln(n + 1/2)，取 n = 24
  const n = 24;
  let Hn = Q0;
  for (let k = 1; k <= n; k++) Hn = Hn.add(new Q(1n, BigInt(k)));
  const lnUp = ivLnFromOne(new Q(BigInt(2 * n + 1), 2n));
  const lnLo = ivLnFromOne(new Q(BigInt(n + 1), 1n));
  return [Hn.sub(lnLo[1]), Hn.sub(lnUp[0])];
}
function ivExpPi() {
  // e^pi = Σ_{k=0}^N pi^k / k! + R_N，其中 R_N <= pi_hi^{N+1}/(N+1)! * 25 (因 e^pi < 3^{3.15} < 25 ? 用 32 保守上界)
  const piIv = ivPi();
  const N = 28;
  let lo = Q0, hi = Q0, pLo = Q1, pHi = Q1, fact = 1n;
  for (let k = 0; k <= N; k++) {
    if (k > 0) { fact *= BigInt(k); pLo = pLo.mul(piIv[0]); pHi = pHi.mul(piIv[1]); }
    lo = lo.add(pLo.div(new Q(fact)));
    hi = hi.add(pHi.div(new Q(fact)));
  }
  const rem = pHi.mul(piIv[1]).div(new Q(fact * BigInt(N + 1))).mul(new Q(32n));
  return [lo, hi.add(rem)];
}
function ivLi2(r) {
  if (r.sign() <= 0 || r.cmp(Q1) >= 0) return null;
  const N = 24;
  let sum = Q0, p = Q1;
  for (let k = 1; k <= N; k++) {
    p = p.mul(r);
    sum = sum.add(p.div(new Q(BigInt(k * k))));
  }
  const tail = p.mul(r).div(new Q(BigInt((N + 1) * (N + 1))).mul(Q1.sub(r)));
  return [sum, sum.add(tail)];
}
function ivSi(r) {
  if (r.sign() <= 0 || r.cmp(new Q(2n)) > 0) return null;
  let sum = Q0, fact = 1n, pow = r, lo = Q0, hi = Q0;
  for (let k = 0; k <= 11; k++) {
    const m = 2 * k + 1;
    if (k > 0) { fact *= BigInt(2 * k) * BigInt(2 * k + 1); pow = pow.mul(r).mul(r); }
    const term = pow.div(new Q(BigInt(m) * fact));
    sum = k % 2 === 0 ? sum.add(term) : sum.sub(term);
    if (k % 2 === 0) hi = sum; else lo = sum;
  }
  return [lo, hi];
}
function ivErf(r) {
  if (r.sign() <= 0 || r.cmp(new Q(2n)) > 0) return null;
  let sum = Q0, fact = 1n, pow = r, lo = Q0, hi = Q0;
  for (let k = 0; k <= 17; k++) {
    if (k > 0) { fact *= BigInt(k); pow = pow.mul(r).mul(r); }
    const term = pow.div(new Q(BigInt(2 * k + 1) * fact));
    sum = k % 2 === 0 ? sum.add(term) : sum.sub(term);
    if (k % 2 === 0) hi = sum; else lo = sum;
  }
  const piIv = ivPi();
  const sPiLo = ivSqrtQ(piIv[0])[0], sPiHi = ivSqrtQ(piIv[1])[1];
  return [lo.mul(new Q(2n)).div(sPiHi), hi.mul(new Q(2n)).div(sPiLo)];
}
function ivScaleQ(iv, c) {
  if (c.sign() >= 0) return [iv[0].mul(c), iv[1].mul(c)];
  return [iv[1].mul(c), iv[0].mul(c)];
}
function ivAddQ(a, b) { return [a[0].add(b[0]), a[1].add(b[1])]; }

function proveConstSeriesExact(terms) {
  let acc = [Q0, Q0];
  const desc = [];
  for (const t of terms) {
    const coef = Q.from(t.c);
    const atoms = t.atoms || [];
    if (!atoms.length) {
      acc = ivAddQ(acc, [coef, coef]);
      continue;
    }
    if (atoms.length !== 1) return null;
    const f = atoms[0];
    let iv = null, label = '';
    if (f.t === 'pi' && (f.n == null || f.n === 1)) { iv = ivPi(); label = 'Machin 交错级数包络 \\pi'; }
    else if (f.t === 'e' && (!f.q || Q.from(f.q).cmp(Q1) === 0)) { iv = ivE(); label = 'Taylor 级数包络 e'; }
    else if (f.t === 'epi' && f.q && Q.from(f.q).cmp(Q1) === 0) { iv = ivExpPi(); label = 'Taylor 级数包络 e^{\\pi}'; }
    else if (f.t === 'gamma') { iv = ivGamma(); label = '调和级数凸性界包络 \\gamma'; }
    else if (f.t === 'sqrt' && f.D != null && BigInt(f.D) > 0n) { const dq = new Q(BigInt(f.D), 1n); iv = ivSqrtQ(dq); label = `BigInt 精确开方区间包络 \\sqrt{${f.D}}`; }
    else if (f.t === 'Li2' && f.q) { const aq = Q.from(f.q); iv = ivLi2(aq); label = `正项级数精确包络 \\operatorname{Li}_2(${aq.toLatex()})`; }
    else if (f.t === 'Si' && f.q) { const aq = Q.from(f.q); iv = ivSi(aq); label = `Leibniz 交错级数包络 \\operatorname{Si}(${aq.toLatex()})`; }
    else if (f.t === 'erf' && f.q) { const aq = Q.from(f.q); iv = ivErf(aq); label = `Leibniz 交错级数与 \\sqrt{\\pi} 包络 \\operatorname{erf}(${aq.toLatex()})`; }
    else return null;
    if (!iv) return null;
    acc = ivAddQ(acc, ivScaleQ(iv, coef));
    desc.push(label);
  }
  if (acc[0].sign() > 0) {
    return {
      ok: true, flipped: false, total: acc[0].toNumber(),
      combined: `\\text{BigInt 精确级数区间下界} = ${acc[0].toNumber().toPrecision(8)} > 0`,
      pieces: [{ targetLatex: desc.join('，'), integral: `\\text{精确下界} > 0`, range: [0, 1], nonneg: { method: 'BigInt 精确级数区间认证' } }]
    };
  }
  if (acc[1].sign() < 0) {
    return { ok: true, flipped: true, total: acc[1].toNumber(), pieces: [] };
  }
  return null;
}
export function proveConstant(termsIn, opts = {}) {
  const res = proveConstantCore(termsIn, opts);
  if (res && res.ok) return res;
  try {
    const ser = proveConstSeriesExact(termsIn);
    if (ser && ser.ok) return ser;
  } catch (e) { /* keep original error */ }
  return res;
}
function proveConstantCore(termsIn, opts = {}) {
  // 统一时间上限：search=N 高阶搜索默认 3000ms，避免极大阶数阻塞 Worker；
  // 所有 solveFamily 共享同一个 deadline（不再每次调用重新计时）。
  const highPrecIn = termsIn.some(t => t.c && (t.c instanceof E ? (t.c.q.d > 1000000n || t.c.s.d > 1000000n) : t.c.d > 1000000n));
  const budget = opts.timeBudget ?? (opts.maxD || highPrecIn ? 9500 : 8000);
  opts = { ...opts, deadline: opts.deadline ?? (Date.now() + budget) };
  let terms = termsIn.filter(t => !t.c.isZero());
  if (!terms.length) return { error: '表达式为 0' };
  let R = Q0; const exts = new Map(); const singles = []; const products = [];
  for (const t of terms) {
    if (t.atoms.length === 0) R = R.add(t.c);
    else if (t.atoms.length === 1 && t.atoms[0].t === 'sqrt') { const a = t.atoms[0]; exts.set(a.D, (exts.get(a.D) || Q0).add(t.c)); }
    else if (t.atoms.length === 1) singles.push({ atom: t.atoms[0], c: t.c });
    else if (t.atoms.length === 2) products.push({ A: t.atoms[0], B: t.atoms[1], c: t.c });
    else return { error: '暂不支持三个及以上常数的乘积' };
  }
  if (products.length > 1) return { error: '暂只支持一个乘积项' };
  let RE = R;
  if (exts.size === 1) { const [D, c] = [...exts.entries()][0]; RE = new E(R, c, D); }
  else if (exts.size > 1) return { error: '暂不支持多个不同根式的混合' };
  const neg = (x) => x.neg();
  let SF = opts.valueOfTermsF(terms);
  let flipped = false;
  if (SF.sign() < 0) {
    flipped = true;
    terms = terms.map(t => ({ ...t, c: t.c.neg() })); R = R.neg(); RE = RE.neg();
    for (const s of singles) s.c = s.c.neg(); for (const p of products) p.c = p.c.neg();
    SF = SF.neg();
  } else if (SF.sign() === 0) return { error: '两边数值相等，无法证明严格不等式' };
  const S = SF.toNumber();
  const notes = []; let pieces = [];
  // 合并同类单项
  const merged = new Map();
  for (const s of singles) { const k = JSON.stringify(s.atom, (kk, v) => typeof v === 'bigint' ? v.toString() + 'n' : v); merged.set(k, merged.has(k) ? { atom: s.atom, c: merged.get(k).c.add(s.c) } : s); }
  const singlesM = [...merged.values()].filter(s => !s.c.isZero());
  let Rbase = RE;
  if (products.length === 1) {
    const { A, B, c } = products[0];
    const isECx = (X, Y) => (X.t === 'e' && (Y.t === 'sin' || Y.t === 'cos')) || (Y.t === 'e' && (X.t === 'sin' || X.t === 'cos'));
    if (isECx(A, B) && singlesM.length === 0 && Rbase.isZero()) {
      const pc = solveExpCx(A, B, c, R, undefined, opts); if (pc.error) return pc; pieces.push(pc);
      return finish(pieces, Q0, flipped, S, terms, notes, opts);
    }
    const vA = opts.constAtomValue(A), vB = opts.constAtomValue(B);
    const lower = c.sign() > 0;
    // 由粗到细尝试有理中间值：越粗的中间值对应越容易证明的单个积分
    let lastErr = null;
    for (const lim of [40n, 150n, 600n, 2500n, 10000n]) {
      const pA = bestConvergent(vA, lower, lim), pB = bestConvergent(vB, lower, lim);
      if (!pA || !pB) continue;
      // lower=true 时取下界 p ≤ A，证明 A-p ≥ 0；否则取上界，证明 p-A ≥ 0
      const sg = lower ? 1n : -1n;
      if (opts.debug) console.log('[product] lim', String(lim), 'pA', pA.toLatex(), 'pB', pB.toLatex());
      const pa = solveDirect(A, Q.from(sg), Q.from(sg).mul(pA).neg(), undefined, opts); if (pa.error) { if (opts.debug) console.log('   pa fail', pa.error); lastErr = pa; continue; }
      const pb = solveDirect(B, Q.from(sg), Q.from(sg).mul(pB).neg(), undefined, opts); if (pb.error) { if (opts.debug) console.log('   pb fail', pb.error); lastErr = pb; continue; }
      pa.multiplierLatex = `${c.mul(sg).cmp(1) === 0 ? '' : c.mul(sg).toLatex() + '\\,'}${atomLatexSafe(B)}`; pa.multiplierNum = c.mul(sg).toNumber() * vB.toNumber();
      pb.multiplierLatex = `${c.mul(pA).mul(sg).cmp(1) === 0 ? '' : c.mul(pA).mul(sg).toLatex() + '\\,'}${atomLatexSafe(A)}`; pb.multiplierNum = c.mul(pA).mul(sg).toNumber();
      const Rb = Rbase.add(c.mul(pA).mul(pB));
      const res = solveSingles([pa, pb], Rb, notes, [`乘积恒等式 \\(f_1 f_2-p_1p_2=f_2(f_1-p_1)+p_1(f_2-p_2)\\)，取 \\(p_1=${pA.toLatex()},\\ p_2=${pB.toLatex()}\\)`]);
      if (!res.error) return res;
      if (opts.debug) console.log('   rest fail', res.error);
      lastErr = res;
    }
    return lastErr ? { error: `乘积分解：未能找到合适的有理中间值（最近一次失败：${lastErr.error}）` } : { error: '乘积分解：未能找到合适的有理中间值' };
  }
  return solveSingles([], Rbase, notes, []);
  // 处理余下的单项（线性组合）并收尾
  function solveSingles(pieces, Rbase, notes, extraNotes) {
    const ns = notes.concat(extraNotes);
    if (singlesM.length === 0) {
      if (Rbase.sign() > 0 || (pieces.length && Rbase.sign() >= 0)) return finish(pieces, Rbase, flipped, S, terms, ns, opts);
      return { error: '不等式不成立' };
    }
    if (singlesM.length === 1 && !pieces.length) {
      const { atom, c } = singlesM[0];
      if (atom.t === 'gamma') { const g = solveGamma(c, Rbase, S, opts); if (g.error) return g; return finish(g.pieces, g.remainder, flipped, S, terms, ns.concat([g.note]), opts); }
      const pc = solveDirect(atom, c, Rbase, undefined, opts); if (pc.error) return pc;
      return finish([pc], Q0, flipped, S, terms, ns, opts);
    }
    // 线性组合：Σ c_i(A_i - p_i) + (Σ c_i p_i + R)
    const items = singlesM.map(s => { const v = opts.constAtomValue(s.atom); const lower = s.c.sign() > 0; return { ...s, v, cv: convergents(v).filter(x => lower ? F.fromQ(x.r).cmp(v) < 0 : F.fromQ(x.r).cmp(v) > 0), idx: 0 }; });
    for (let it of items) if (!it.cv.length) return { error: `未能为 ${atomLatexSafe(it.atom)} 找到合适的连分数近似` };
    let remainder = Rbase;
    for (let iter = 0; iter < 400; iter++) {
      let T = Rbase; for (const it of items) { const p = it.cv[Math.min(it.idx, it.cv.length - 1)].r; T = T.add(it.c.mul(p)); }
      if (T.sign() >= 0) break;
      let best = null;
      for (const it of items) { if (it.idx >= it.cv.length - 1) continue; const p = it.cv[it.idx].r; const gap = it.v.sub(F.fromQ(p)).abs().toNumber() * Math.abs(it.c.toNumber()); if (!best || gap > best.gap) best = { it, gap }; }
      if (!best) return { error: '线性组合分解：未能找到合适的有理界' };
      best.it.idx++;
    }
    for (const it of items) {
      const p = it.cv[Math.min(it.idx, it.cv.length - 1)].r;
      const pc = solveDirect(it.atom, it.c, it.c.mul(p).neg(), undefined, opts); if (pc.error) return pc;
      pieces.push(pc); remainder = remainder.add(it.c.mul(p));
    }
    ns.push('线性组合分解：每个常数用其连分数收敛子作为有理中间值，分别证明后相加');
    return finish(pieces, remainder, flipped, S, terms, ns, opts);
  }
}
function atomLatexSafe(a) { try { return ATOM_LATEX(a); } catch (e) { return a.t; } }
import { atomLatex as ATOM_LATEX } from './parser.js?sharecode=ZYJUMM427X';
// 取分母不超过 5000 的最精确的同侧收敛子
function bestConvergent(v, lower, lim = 5000n) {
  const cv = convergents(v).filter(x => (lower ? F.fromQ(x.r).cmp(v) < 0 : F.fromQ(x.r).cmp(v) > 0) && x.k <= lim);
  if (!cv.length) return null;
  return cv[cv.length - 1].r;
}
function finish(pieces, remainder, flipped, S, terms, notes, opts) {
  if (remainder.sign() < 0) return { error: '内部错误：余项为负' };
  for (const p of pieces) if (p.multiplierLatex) { p.integral = p.type === 'rational-interval' ? `\\left(${p.multiplierLatex} > 0\\right),\\quad ${p.integral}` : `${p.multiplierLatex}\\,${p.integral}`; p.numeric = { integral: p.numeric.integral * p.multiplierNum, target: p.numeric.target * p.multiplierNum, relErr: p.numeric.relErr }; if (p.evalAt) p.evalAt = (fn => (x) => fn(x) * p.multiplierNum)(p.evalAt); }
  const allUnit = pieces.every(p => p.range[0] === 0 && p.range[1] === 1 && !p.multiplierLatex && !p.prefactor) && !pieces.some(p => p.type === 'gamma-int');
  let combined = null, evalCombined = null;
  if (pieces.length > 1 || (pieces.length === 1 && !remainder.isZero())) {
    if (allUnit) {
      const parts = pieces.map(p => p.integral.replace(/^\\int_0\^1 /, '').replace(/\\,dx$/, ''));
      if (!remainder.isZero()) parts.push(remainder instanceof E ? remainder.toLatexCompact() : remainder.toLatex());
      combined = `\\int_0^1 \\left[${parts.join(' + ')}\\right] dx`;
      evalCombined = (x) => pieces.reduce((s, p) => s + p.evalAt(x), 0) + remainder.toNumber();
    }
  }
  const total = pieces.reduce((s, p) => s + (typeof p.numeric === 'number' ? p.numeric : p.numeric ? p.numeric.integral : 0), 0) + remainder.toNumber();
  return { ok: true, pieces, remainder, flipped, S, terms, notes, combined, evalCombined, total, target: S };
}

export { famExp, famPi, famLog, famLn, famLnPow, famAtan, famTrig, famExpCx, famPowr, famAsin, famPhi, famEpi, logMoment, logMomentVec, betaPi, zetaPi, fGamma };
