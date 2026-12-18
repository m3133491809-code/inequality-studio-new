// core.js — 精确有理数 / 二次扩域 / 高精度浮点 / 多项式工具
// 全部使用 BigInt，保证证明过程中的每一步系数都是精确的。

export const B = (x) => BigInt(x);
const bgcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) { const t = a % b; a = b; b = t; } return a; };
export const bgcdM = (...xs) => xs.reduce((g, x) => bgcd(g, x), 0n);
const babs = (a) => (a < 0n ? -a : a);

// ---------- 有理数 ----------
export class Q {
  constructor(n, d = 1n) {
    if (typeof n === 'number') n = BigInt(Math.trunc(n));
    if (typeof d === 'number') d = BigInt(Math.trunc(d));
    if (d === 0n) throw new Error('除以 0');
    if (d < 0n) { n = -n; d = -d; }
    if (n !== 0n) {
      const g = bgcd(n, d);
      if (g > 1n) { n /= g; d /= g; }
    } else d = 1n;
    this.n = n; this.d = d;
  }
  static from(x) {
    if (x instanceof Q) return x;
    if (typeof x === 'bigint') return new Q(x);
    if (typeof x === 'number') {
      if (!Number.isInteger(x)) { // 有限小数
        const s = String(x); const i = s.indexOf('.');
        if (i >= 0 && !s.includes('e')) { const f = s.slice(i + 1); return new Q(B(s.slice(0, i) + f), 10n ** B(f.length)); }
        return Q.fromNumberApprox(x);
      }
      return new Q(B(x));
    }
    if (typeof x === 'string') return Q.parse(x);
    throw new Error('无法转换为有理数: ' + x);
  }
  static fromNumberApprox(x) { // 连分数逼近
    if (!isFinite(x)) throw new Error('无法逼近非有限数');
    if (x === 0) return new Q(0n);
    if (Number.isInteger(x)) return new Q(B(x));
    // 标准连分数：p_{-1}=1,p_{-2}=0,q_{-1}=0,q_{-2}=1；p_n=a_n p_{n-1}+p_{n-2}
    let p1 = 1n, p0 = 0n, r1 = 0n, r0 = 1n, b = x;
    for (let i = 0; i < 60; i++) {
      const a = Math.floor(b); const bn = B(a);
      const np = bn * p1 + p0; p0 = p1; p1 = np;
      const nq = bn * r1 + r0; r0 = r1; r1 = nq;
      if (r1 === 0n) break;
      if (b - a < 1e-15) break;
      b = 1 / (b - a);
      if (!isFinite(b)) break;
    }
    return new Q(p1, r1 === 0n ? 1n : r1);
  }
  static parse(s) {
    s = s.trim();
    if (s.includes('/')) { const [a, b] = s.split('/'); return new Q(B(a.trim()), B(b.trim())); }
    if (s.includes('.')) { const [i, f] = s.split('.'); return new Q(B((i || '0') + f), 10n ** B(f.length)); }
    return new Q(B(s));
  }
  add(o) { o = Q.from(o); return new Q(this.n * o.d + o.n * this.d, this.d * o.d); }
  sub(o) { o = Q.from(o); return new Q(this.n * o.d - o.n * this.d, this.d * o.d); }
  mul(o) { o = Q.from(o); return new Q(this.n * o.n, this.d * o.d); }
  div(o) { o = Q.from(o); if (o.n === 0n) throw new Error('除以 0'); return new Q(this.n * o.d, this.d * o.n); }
  neg() { return new Q(-this.n, this.d); }
  abs() { return this.n < 0n ? this.neg() : this; }
  pow(k) { if (k instanceof Q) { if (!k.isInt()) throw new Error('有理数的指数必须是整数'); k = Number(k.n); } if (typeof k !== 'number' || isNaN(k)) throw new Error('指数必须是整数'); k = Math.trunc(k); if (k < 0) return new Q(this.d ** B(-k), this.n ** B(-k)); return new Q(this.n ** B(k), this.d ** B(k)); }
  cmp(o) { o = Q.from(o); const a = this.n * o.d, b = o.n * this.d; return a === b ? 0 : a > b ? 1 : -1; }
  sign() { return this.n < 0n ? -1 : this.n === 0n ? 0 : 1; }
  isZero() { return this.n === 0n; }
  isInt() { return this.d === 1n; }
  toNumber() { return Number(this.n) / Number(this.d); }
  toString() { return this.d === 1n ? this.n.toString() : `${this.n}/${this.d}`; }
  toLatex() { return this.d === 1n ? this.n.toString() : `\\frac{${this.n}}{${this.d}}`; }
  clone() { return this; }
}
export const q = (x) => Q.from(x);
export const Q0 = new Q(0n), Q1 = new Q(1n), Qm1 = new Q(-1n);
export const qadd = (a, b) => Q.from(a).add(b), qsub = (a, b) => Q.from(a).sub(b), qmul = (a, b) => Q.from(a).mul(b), qdiv = (a, b) => Q.from(a).div(b);

// ---------- 二次扩域 q + s√D ----------
export class E {
  constructor(qq, ss, D) { this.q = Q.from(qq); this.s = Q.from(ss); this.D = Q.from(D); }
  static rational(qq, D) { return new E(qq, 0n, D || 1n); }
  cv(o) { return o instanceof E ? (this.chk(o), o) : E.rational(o, this.D); }
  add(o) { o = this.cv(o); return new E(this.q.add(o.q), this.s.add(o.s), this.D); }
  sub(o) { o = this.cv(o); return new E(this.q.sub(o.q), this.s.sub(o.s), this.D); }
  neg() { return new E(this.q.neg(), this.s.neg(), this.D); }
  abs() { return this.sign() < 0 ? this.neg() : this; }
  cmp(o) { o = this.cv(o); const d = this.sub(o); return d.isZero() ? 0 : d.sign(); }
  mul(o) { o = this.cv(o); return new E(this.q.mul(o.q).add(this.s.mul(o.s).mul(this.D)), this.q.mul(o.s).add(this.s.mul(o.q)), this.D); }
  div(o) {
    o = this.cv(o);
    const den = o.q.mul(o.q).sub(o.s.mul(o.s).mul(o.D)); // = (o.q)^2 - D(o.s)^2
    return new E(this.q.mul(o.q).sub(this.s.mul(o.s).mul(this.D)), this.s.mul(o.q).sub(this.q.mul(o.s)), this.D).scaleR(Q1.div(den));
  }
  scaleR(r) { return new E(this.q.mul(r), this.s.mul(r), this.D); }
  chk(o) { if (this.D.cmp(o.D) !== 0) throw new Error('扩域不匹配'); }
  sign() {
    const a = this.q, b = this.s;
    if (b.isZero()) return a.sign();
    if (a.isZero()) return b.sign();
    if (a.sign() > 0 && b.sign() > 0) return 1;
    if (a.sign() < 0 && b.sign() < 0) return -1;
    const c = a.mul(a).cmp(b.mul(b).mul(this.D));
    if (c === 0) return 0;
    return c > 0 ? a.sign() : b.sign();
  }
  isZero() { return this.q.isZero() && this.s.isZero(); }
  toNumber() { return this.q.toNumber() + this.s.toNumber() * Math.sqrt(this.D.toNumber()); }
  // s·√D 的最简根式写法：k√n 或 k√n/m
  // s·√D 的最简根式写法：k√n 或 k√n/m（s 为有理数）
  sqrtLatex(smul) {
    const D = this.D; let n = D.n, d = D.d, kn = 1n, kd = 1n;
    for (let i = 2n; i * i <= n || i * i <= d; i++) { while (n % (i * i) === 0n) { n /= i * i; kn *= i; } while (d % (i * i) === 0n) { d /= i * i; kd *= i; } }
    const S = Q.from(smul || 1n); const sg = S.n < 0n; const sm = S.abs();
    // sm · kn/kd · √(n/d) = (sm.n·kn·d) / (sm.d·kd·d) · √(n·d)
    let cn = sm.n * kn * d, cd = sm.d * kd * d; const g = bgcd(cn, cd); cn /= g; cd /= g;
    const body = `${cn === 1n ? '' : cn + '\\,'}\\sqrt{${n * d}}`;
    return (sg ? '-' : '') + (cd === 1n ? body : `\\frac{${cn === 1n ? '' : cn}\\sqrt{${n * d}}}{${cd}}`);
  }
  // 优雅写法：分子有理化后的正数形式
  toLatex() {
    const sq = this.sqrtLatex();
    if (this.s.isZero()) return this.q.toLatex();
    if (this.q.isZero()) return this.sqrtLatex(this.s);
    return `${this.q.toLatex()} ${this.s.sign() > 0 ? '+' : '-'} ${this.sqrtLatex(this.s.abs())}`;
  }
  toLatexCompact() {
    if (this.s.isZero()) return this.q.toLatex();
    if (this.q.isZero()) return this.sqrtLatex(this.s);
    return `${this.q.toLatex()} ${this.s.sign() > 0 ? '+' : '-'} ${this.sqrtLatex(this.s.abs())}`;
  }
  // 当 q^2 - D s^2 = k (有理)，可写成 k/(q' - s'√D) 的有理化形式
  toLatexRationalized() {
    const k = this.q.mul(this.q).sub(this.s.mul(this.s).mul(this.D));
    if (k.isZero()) return null;
    const den = new E(this.q, this.s.neg(), this.D);
    if (this.s.isZero() || den.sign() <= 0) return null;
    return `\\frac{${k.toLatex()}}{${den.toLatex()}}`;
  }
}
export const eR = (qq, D) => E.rational(qq, D);

// ---------- 高精度定点浮点 (60 位) ----------
const PREC = 60;
const SCALE = 10n ** B(PREC);
export class F {
  constructor(m) { this.m = m; }
  static fromQ(r) { r = Q.from(r); return new F((r.n * SCALE) / r.d); }
  static from(x) { if (x instanceof F) return x; if (x instanceof Q) return F.fromQ(x); if (typeof x === 'number') { if (!isFinite(x)) throw new Error('非有限数'); let s = x.toExponential(20); return F.fromNumber(s); } return F.fromQ(Q.from(x)); }
  static fromNumber(s) {
    // 支持 "2.5e-3" / "2.000" / "123"
    let [mant, expStr] = String(s).toLowerCase().split('e'); let exp = expStr ? parseInt(expStr) : 0;
    let neg = false; if (mant.startsWith('-')) { neg = true; mant = mant.slice(1); }
    const [ip, fp = ''] = mant.split('.');
    let m = B((ip || '0') + fp || '0'); let e = PREC + exp - fp.length;
    if (e >= 0) m = m * 10n ** B(e); else if (-e <= PREC) m = m / 10n ** B(-e); else m = 0n;
    return new F(neg ? -m : m);
  }
  add(o) { return new F(this.m + o.m); }
  sub(o) { return new F(this.m - o.m); }
  neg() { return new F(-this.m); }
  abs() { return this.m < 0n ? this.neg() : this; }
  mul(o) { return new F((this.m * o.m) / SCALE); }
  div(o) { if (o.m === 0n) throw new Error('除以 0'); return new F((this.m * SCALE) / o.m); }
  cmp(o) { return this.m === o.m ? 0 : this.m > o.m ? 1 : -1; }
  sign() { return this.m === 0n ? 0 : this.m > 0 ? 1 : -1; }
  isZero() { return this.m === 0n; }
  static int(k) { return new F(B(k) * SCALE); }
  sqrt() {
    if (this.m < 0n) throw new Error('负数开方');
    if (this.m === 0n) return this.int(0);
    let x = Math.sqrt(Number(this.m) / 1e60);
    let g = F.fromNumber(x.toExponential(20));
    const two = F.int(2);
    for (let i = 0; i < 12; i++) g = g.add(this.div(g)).div(two);
    return g;
  }
  exp() {
    if (this.sign() < 0) return F.from(1).div(this.neg().exp());
    const ln2 = F.LN2();
    let n = 0;
    let x = this;
    // 区间归约 x = r + n ln2, |r| <= ln2/2
    n = Math.round(Number(this.div(ln2).toNumber()));
    x = this.sub(ln2.mul(F.int(n)));
    const sum = F.int(1); let term = F.int(1);
    let s = sum;
    for (let k = 1; k < 160; k++) {
      term = term.mul(x).div(F.int(k));
      s = s.add(term);
      if (term.m === 0n || (term.m < 0n ? -term.m : term.m) < 10n) break;
    }
    return s.mul(F.pow2(n));
  }
  static pow2(n) { return n >= 0 ? new F(SCALE << B(n)) : new F(SCALE / (1n << B(-n))); }
  static LN2() {
    if (F._ln2) return F._ln2;
    // ln2 = 2 atanh(1/3)
    const t = F.fromQ(new Q(1n, 3n)); const t2 = t.mul(t);
    let s = F.int(0), term = t; let k = 0;
    for (k = 0; k < 200; k++) {
      s = s.add(term.div(F.int(2 * k + 1)));
      term = term.mul(t2);
      if (term.m === 0n) break;
    }
    F._ln2 = s.mul(F.int(2));
    return F._ln2;
  }
  ln() {
    if (this.sign() <= 0) throw new Error('ln 非正数');
    // 归约到 [1,2)
    let k = 0; let x = this;
    const two = F.int(2), one = F.int(1);
    while (x.cmp(two) >= 0) { x = x.div(two); k++; }
    while (x.cmp(one) < 0) { x = x.mul(two); k--; }
    const r = x.sub(one).div(x.add(one)); const r2 = r.mul(r);
    let s = F.int(0), term = r;
    for (let i = 0; i < 300; i++) {
      s = s.add(term.div(F.int(2 * i + 1)));
      term = term.mul(r2);
      if (term.m === 0n) break;
    }
    return s.mul(two).add(F.LN2().mul(F.int(k)));
  }
  static PI() {
    if (F._pi) return F._pi;
    const a = F.fromQ(new Q(1n, 5n)), b = F.fromQ(new Q(1n, 239n));
    F._pi = a.atan().mul(F.int(16)).sub(b.atan().mul(F.int(4)));
    return F._pi;
  }
  atan() {
    const zero = F.int(0), one = F.int(1);
    if (this.sign() < 0) return this.neg().atan().neg();
    if (this.cmp(one) > 0) return F.PI().div(F.int(2)).sub(F.from(1).div(this).atan());
    // 若 x > tan(pi/8) 用恒等式
    const tanPi8 = F.from(2).sqrt().sub(one);
    let x = this, add = zero;
    if (x.cmp(tanPi8) > 0) { add = F.PI().div(F.int(4)); x = x.sub(one).div(x.add(one)); }
    const x2 = x.mul(x);
    let s = zero, term = x; let k = 0;
    for (k = 0; k < 400; k++) {
      s = (k % 2 === 0) ? s.add(term.div(F.int(2 * k + 1))) : s.sub(term.div(F.int(2 * k + 1)));
      term = term.mul(x2);
      if (term.m === 0n) break;
    }
    return s.add(add);
  }
  sin() {
    const pi = F.PI(), pi2 = pi.div(F.int(2));
    let x = this;
    // 归约到 [-pi/2, pi/2]
    const n = Math.round(Number(x.div(pi2).toNumber()));
    x = x.sub(pi2.mul(F.int(n)));
    const m = ((n % 4) + 4) % 4; // x 原始 = y + n*pi/2
    const s = x._sinTaylor();
    if (m === 0) return s; if (m === 1) return x._cosTaylor(); if (m === 2) return s.neg(); return x._cosTaylor().neg();
  }
  cos() { return F.PI().div(F.int(2)).sub(this).sin(); }
  _sinTaylor() {
    const x2 = this.mul(this); let s = F.int(0), term = this;
    for (let k = 0; k < 200; k++) {
      s = (k % 2 === 0) ? s.add(term.div(F.factorial(2 * k + 1))) : s.sub(term.div(F.factorial(2 * k + 1)));
      term = term.mul(x2);
      if (term.m === 0n) break;
    }
    return s;
  }
  _cosTaylor() {
    const x2 = this.mul(this); let s = F.int(0), term = F.int(1);
    for (let k = 0; k < 200; k++) {
      s = (k % 2 === 0) ? s.add(term.div(F.factorial(2 * k))) : s.sub(term.div(F.factorial(2 * k)));
      term = term.mul(x2);
      if (term.m === 0n) break;
    }
    return s;
  }
  static factorial(k) { let r = 1n; for (let i = 2; i <= k; i++) r *= B(i); return new F(r * SCALE); }
  sinh() { const e = this.exp(); return e.sub(F.from(1).div(e)).div(F.int(2)); }
  cosh() { const e = this.exp(); return e.add(F.from(1).div(e)).div(F.int(2)); }
  asin() { return this.div(F.from(1).sub(this.mul(this)).sqrt()).atan(); }
  acos() { return F.PI().div(F.int(2)).sub(this.asin()); }
  asinh() { return this.add(this.mul(this).add(F.int(1)).sqrt()).ln(); }
  acosh() { return this.add(this.mul(this).sub(F.int(1)).sqrt()).ln(); }
  atanh() { return F.from(1).add(this).div(F.from(1).sub(this)).ln().div(F.int(2)); }
  pow(r) { // r: Q
    r = Q.from(r);
    if (this.sign() < 0 && r.d % 2n === 0n) throw new Error('负数开偶次方');
    if (this.sign() < 0) return this.neg().pow(r).neg();
    return this.ln().mul(F.fromQ(r)).exp();
  }
  toNumber() {
    // 负数必须先取绝对值再拼字符串，否则 "0." + "-123…" 会得到 NaN（1e-60 量级的负差值触发）
    const neg = this.m < 0n;
    const a = (neg ? -this.m : this.m).toString();
    const v = a.length <= PREC ? Number('0.' + a.padStart(PREC, '0')) : Number(a.slice(0, a.length - PREC) + '.' + a.slice(a.length - PREC));
    return neg ? -v : v;
  }
  toString(digs = 16) {
    const neg = this.m < 0n; const a = babs(this.m).toString().padStart(PREC + 1, '0');
    const ip = a.slice(0, a.length - PREC), fp = a.slice(a.length - PREC).slice(0, digs);
    return (neg ? '-' : '') + ip + '.' + fp;
  }
}
export const f = (x) => F.from(x);
export const F0 = () => F.int(0), F1 = () => F.int(1);

// ---------- 一元多项式 (系数为 Q 或 E) ----------
// 系数数组 c[0..d]，q(x) = Σ c_i x^i
export const upolyDegree = (c) => { let d = c.length - 1; while (d >= 0 && (c[d].isZero())) d--; return d; };
export const upolyTrim = (c) => { const d = upolyDegree(c); return d < 0 ? [] : c.slice(0, d + 1); };
export const upolyAdd = (a, b) => {
  const n = Math.max(a.length, b.length); const r = [];
  const Z = (a.length ? a[0] : b[0]).mul(0);
  for (let i = 0; i < n; i++) r.push((a[i] || Z).add(b[i] || Z));
  return r;
};
export const upolyZero = (c) => c.mul(0);
export const upolyEvalQ = (c, x) => { let r = c[0].mul(0); for (let i = c.length - 1; i >= 0; i--) r = r.mul(x).add(c[i]); return r; };
export const upolyEvalNum = (c, x) => { let r = 0; for (let i = c.length - 1; i >= 0; i--) r = r * x + (c[i].toNumber ? c[i].toNumber() : c[i]); return r; };
export const upolyMulNum = (c, k) => c.map(x => x.mul(k));
export const upolyScale = (c, k) => c.map(x => x.mul(k));

// Bernstein 系数（[0,1] 上，给定次数 D ≥ deg）
export function bernsteinCoeffs(c, D) {
  const d = c.length - 1; const b = [];
  const zero = c[0].isZero() ? c[0] : c[0].mul(0);
  const binom = (n, k) => { let r = 1n; for (let i = 1; i <= k; i++) r = r * B(n - k + i) / B(i); return r; };
  for (let k = 0; k <= D; k++) {
    let s = zero;
    for (let i = 0; i <= Math.min(k, d); i++) {
      if (c[i].isZero()) continue;
      const w = new Q(binom(k, i), binom(D, i));
      s = s.add(c[i].mul(w));
    }
    b.push(s);
  }
  return b;
}

// Sturm 序列与根计数（系数为 Q）
export function sturmSequence(c) {
  const trimZ = (p) => { let d = p.length - 1; while (d >= 0 && p[d].isZero()) d--; return p.slice(0, d + 1); };
  let p0 = trimZ(c.slice()); if (p0.length === 0) return [];
  const der = p0.map((x, i) => x.mul(i)).slice(1);
  let p1 = trimZ(der);
  const seq = [p0];
  if (p1.length) seq.push(p1);
  while (p1.length > 1) {
    // 余式：p0 mod p1，取负
    const r = polyRemainder(p0, p1);
    const nr = trimZ(r.map(x => x.neg()));
    if (nr.length === 0) break;
    seq.push(nr); p0 = p1; p1 = nr;
  }
  return seq;
}
export function polyRemainder(a, b) {
  a = a.slice(); let da = a.length - 1, db = b.length - 1;
  while (db >= 0 && b[db].isZero()) db--;
  if (db < 0) throw new Error('除以零多项式');
  const lead = b[db];
  while (da >= db) {
    const coef = a[da].div(lead);
    if (!coef.isZero()) for (let i = 0; i <= db; i++) a[da - db + i] = a[da - db + i].sub(coef.mul(b[i]));
    da--;
  }
  return a.slice(0, Math.max(db, 0));
}
export function polyDivExact(a, b) { // a/b 精确
  a = a.slice(); let db = b.length - 1; while (db >= 0 && b[db].isZero()) db--;
  const lead = b[db]; const q = new Array(Math.max(a.length - db, 1)).fill(null);
  for (let da = a.length - 1; da >= db; da--) {
    if (a[da].isZero()) continue;
    const coef = a[da].div(lead); q[da - db] = coef;
    for (let i = 0; i <= db; i++) a[da - db + i] = a[da - db + i].sub(coef.mul(b[i]));
  }
  for (let i = 0; i < q.length; i++) if (q[i] === null) q[i] = Q0;
  return q;
}
function signChangesAt(seq, x) {
  let last = 0, changes = 0;
  for (const p of seq) {
    let v = Q0; for (let i = p.length - 1; i >= 0; i--) v = v.mul(x).add(p[i]);
    const s = v.sign();
    if (s !== 0) { if (last !== 0 && s !== last) changes++; last = s; }
  }
  return changes;
}
// (a,b) 内不同实根个数
export function sturmCount(seq, a, b) { return signChangesAt(seq, a) - signChangesAt(seq, b); }
// 隔离 (0,1) 内的根，返回区间列表
export function isolateRoots01(seq, maxIter = 80) {
  const roots = [];
  const rec = (lo, hi, n, depth) => {
    if (n === 0) return;
    if (n === 1 && depth > 30) { roots.push([lo, hi]); return; }
    const mid = lo.add(hi).div(2);
    const cl = sturmCount(seq, lo, mid);
    const cr = n - cl;
    if (depth > maxIter) { roots.push([lo, hi]); return; }
    // 检查中点是否恰为根
    let v = Q0; for (let i = seq[0].length - 1; i >= 0; i--) v = v.mul(mid).add(seq[0][i]);
    if (v.isZero()) { roots.push([mid, mid]); if (cl) rec(lo, mid, cl, depth + 1); if (cr) rec(mid, hi, cr, depth + 1); return; }
    if (cl) rec(lo, mid, cl, depth + 1);
    if (cr) rec(mid, hi, cr, depth + 1);
  };
  const n = sturmCount(seq, Q0, Q1);
  if (n > 0) rec(Q0, Q1, n, 0);
  return roots.sort((x, y) => x[0].cmp(y[0]));
}

// ---------- 展开规模熔断 ----------
// 通分/乘方在多元高次题上会指数膨胀（5 元分式可瞬间吃掉 2 GB 堆并让 V8 直接 OOM 崩溃）。
// 这里给 Poly.mul 加硬上限：超限抛可控异常，由上层优雅回退为「未解」，绝不产出错误结论。
export class ExpansionLimitError extends Error {
  constructor(msg) {
    super(msg);
    this.name = 'ExpansionLimitError';
    this.code = 'EXPANSION_LIMIT';
  }
}
export const POLY_LIMITS = { maxWork: 4000, maxTerms: 1200, enabled: true };

// ---------- 多元多项式：Map "e1,e2,..." -> Q ----------
export class Poly {
  constructor(nvars, map = new Map()) { this.n = nvars; this.m = map; }
  static zero(nvars) { return new Poly(nvars); }
  static constant(nvars, c) { const p = new Poly(nvars); if (!Q.from(c).isZero()) p.m.set(new Array(nvars).fill(0).join(','), Q.from(c)); return p; }
  static mono(nvars, exps, c) { const p = new Poly(nvars); if (!Q.from(c).isZero()) p.m.set(exps.join(','), Q.from(c)); return p; }
  static var(nvars, i) { const e = new Array(nvars).fill(0); e[i] = 1; return Poly.mono(nvars, e, 1); }
  get(e) { return this.m.get(e.join(',')) || Q0; }
  has(e) { return this.m.has(e.join(',')); }
  set(e, c) { const k = e.join(','); if (c.isZero()) this.m.delete(k); else this.m.set(k, c); }
  isZero() { return this.m.size === 0; }
  clone() { return new Poly(this.n, new Map(this.m)); }
  add(o) { const r = this.clone(); for (const [k, v] of o.m) { const c = r.m.get(k); const nv = (c || Q0).add(v); if (nv.isZero()) r.m.delete(k); else r.m.set(k, nv); } return r; }
  sub(o) { return this.add(o.neg()); }
  neg() { const r = new Poly(this.n); for (const [k, v] of this.m) r.m.set(k, v.neg()); return r; }
  scale(c) { if (Q.from(c).isZero()) return new Poly(this.n); const r = new Poly(this.n); for (const [k, v] of this.m) r.m.set(k, v.mul(c)); return r; }
  mul(o) {
    if (POLY_LIMITS.enabled) {
      const work = this.m.size * o.m.size;
      if (work > POLY_LIMITS.maxWork) throw new ExpansionLimitError(`多项式展开规模超限（${this.m.size}×${o.m.size} 项，上限 ${POLY_LIMITS.maxWork}），已中止以避免内存耗尽`);
    }
    const r = new Poly(this.n);
    for (const [ka, va] of this.m) {
      const ea = ka.split(',').map(Number);
      for (const [kb, vb] of o.m) {
        const eb = kb.split(',').map(Number);
        const e = ea.map((x, i) => x + eb[i]);
        const k = e.join(','); const c = r.m.get(k); const nv = (c || Q0).add(va.mul(vb));
        if (nv.isZero()) r.m.delete(k); else r.m.set(k, nv);
      }
      if (POLY_LIMITS.enabled && r.m.size > POLY_LIMITS.maxTerms) throw new ExpansionLimitError(`多项式项数超限（> ${POLY_LIMITS.maxTerms}），已中止以避免内存耗尽`);
    }
    return r;
  }
  pow(k) {
    let r = Poly.constant(this.n, 1); let b = this;
    while (k > 0) {
      if (k & 1) r = r.mul(b);
      b = b.mul(b);
      k >>= 1;
      if (POLY_LIMITS.enabled && b.m.size > POLY_LIMITS.maxTerms) throw new ExpansionLimitError(`多项式乘方规模超限（> ${POLY_LIMITS.maxTerms} 项），已中止`);
    }
    return r;
  }
  deg() { let d = 0; for (const k of this.m.keys()) { const s = k.split(',').reduce((a, x) => a + Number(x), 0); if (s > d) d = s; } return d; }
  terms() { return [...this.m.entries()].map(([k, c]) => ({ e: k.split(',').map(Number), c })); }
  evaluate(nums) { let r = Q0; for (const [k, c] of this.m) { const e = k.split(',').map(Number); let v = c; for (let i = 0; i < this.n; i++) v = v.mul(Q.from(nums[i]).pow(e[i])); r = r.add(v); } return r; }
  evaluateNum(nums) { let r = 0; for (const [k, c] of this.m) { const e = k.split(',').map(Number); let v = c.toNumber(); for (let i = 0; i < this.n; i++) v *= Math.pow(nums[i], e[i]); r += v; } return r; }
  // 变量替换：vars[i] -> Poly (newNvars)
  substitute(subs, newNvars) {
    const r = new Poly(newNvars);
    for (const [k, c] of this.m) {
      const e = k.split(',').map(Number);
      let t = Poly.constant(newNvars, c);
      for (let i = 0; i < this.n; i++) if (e[i] > 0) t = t.mul(subs[i].pow(e[i]));
      for (const [k2, v2] of t.m) { const cur = r.m.get(k2); const nv = (cur || Q0).add(v2); if (nv.isZero()) r.m.delete(k2); else r.m.set(k2, nv); }
    }
    return r;
  }
  // 齐次化到次数 D：每个单项乘 (Σx)^(D-|e|)
  homogenize(D, sumVar) {
    const r = new Poly(this.n);
    const S = sumVar || (() => { const s = new Poly(this.n); for (let i = 0; i < this.n; i++) { const e = new Array(this.n).fill(0); e[i] = 1; s.m.set(e.join(','), Q1); } return s; })();
    for (const [k, c] of this.m) {
      const e = k.split(',').map(Number); const d = e.reduce((a, x) => a + x, 0);
      if (d > D) throw new Error('次数超过目标');
      const t = S.pow(D - d);
      for (const [k2, v2] of t.m) { const e2 = k2.split(',').map(Number); const ne = e.map((x, i) => x + e2[i]); const nk = ne.join(','); const nv = (r.m.get(nk) || Q0).add(c.mul(v2)); if (nv.isZero()) r.m.delete(nk); else r.m.set(nk, nv); }
    }
    return r;
  }
  // 用 p=Σx, q=Σ_{i<j} x_i x_j, r=Πx 表示的对称多项式（仅 3 元）
  toLatex(vars) {
    const items = [...this.m.entries()].map(([k, c]) => { const e = k.split(',').map(Number); return { e, c }; })
      .sort((a, b) => { for (let i = 0; i < this.n; i++) if (a.e[i] !== b.e[i]) return b.e[i] - a.e[i]; return 0; });
    let s = '';
    for (const { e, c } of items) {
      const cs = c.toLatex();
      let mono = ''; for (let i = 0; i < this.n; i++) if (e[i] > 0) mono += (vars || 'abcdefghij')[i] + (e[i] > 1 ? `^{${e[i]}}` : '');
      const neg = c.sign() < 0;
      let coefStr = c.abs().isZero() ? '' : (c.abs().cmp(1) === 0 && mono ? '' : c.abs().toLatex());
      if (!mono) coefStr = c.abs().toLatex();
      s += (s ? (neg ? ' - ' : ' + ') : (neg ? '-' : '')) + coefStr + (coefStr && mono ? '\\,' : '') + mono;
    }
    return s || '0';
  }
}

// 轮换不变判别：P(x_0..x_{n-1}) 在循环移位 x_i -> x_{i+1 mod n} 下不变。
// 放在 core 供 ir.js 与 triples.js 共享，避免二者循环依赖。
export function cyclicInvariant(P, n) {
  if (n < 2) return true;
  const subs = [];
  for (let i = 0; i < n; i++) subs.push(Poly.var(n, (i + 1) % n));
  let shifted;
  try { shifted = P.substitute(subs, n); } catch (e) { return false; }
  if (shifted.m.size !== P.m.size) return false;
  for (const [k, v] of P.m) { const o = shifted.m.get(k); if (!o || o.cmp(v) !== 0) return false; }
  return true;
}

// ---------- 线性方程组 (Q 或 E) ----------
export function solveLinear(A, b) {
  const n = b.length; const M = A.map((row, i) => [...row, b[i]]);
  const zero = Q0;
  let row = 0; const pivCols = [];
  for (let col = 0; col < n && row < n; col++) {
    let p = -1;
    for (let r = row; r < n; r++) if (!M[r][col].isZero()) { p = r; break; }
    if (p < 0) continue;
    [M[row], M[p]] = [M[p], M[row]];
    const pv = M[row][col];
    for (let c = col; c <= n; c++) M[row][c] = M[row][c].div(pv);
    for (let r = 0; r < n; r++) if (r !== row && !M[r][col].isZero()) {
      const k = M[r][col];
      for (let c = col; c <= n; c++) M[r][c] = M[r][c].sub(k.mul(M[row][c]));
    }
    pivCols.push(col); row++;
  }
  // 检查一致性
  for (let r = row; r < n; r++) if (!M[r][n].isZero()) return null;
  if (pivCols.length < n) return { underdetermined: true, M, pivCols };
  const x = new Array(n); for (let i = 0; i < n; i++) x[pivCols[i]] = M[i][n];
  return x;
}
// 一般解：返回特解 + 零空间基
export function solveLinearGeneral(A, b) {
  const m = A.length, n = m ? A[0].length : 0; const M = A.map((row, i) => [...row, b[i]]);
  let row = 0; const piv = [];
  for (let col = 0; col < n && row < M.length; col++) {
    let p = -1; for (let r = row; r < M.length; r++) if (!M[r][col].isZero()) { p = r; break; }
    if (p < 0) continue;
    [M[row], M[p]] = [M[p], M[row]];
    const pv = M[row][col]; for (let c = col; c <= n; c++) M[row][c] = M[row][c].div(pv);
    for (let r = 0; r < M.length; r++) if (r !== row && !M[r][col].isZero()) { const k = M[r][col]; for (let c = col; c <= n; c++) M[r][c] = M[r][c].sub(k.mul(M[row][c])); }
    piv.push(col); row++;
  }
  for (let r = row; r < M.length; r++) if (!M[r][n].isZero()) return null;
  const Z = b[0].mul(0);
  const x0 = new Array(n).fill(null).map(() => Z);
  for (let i = 0; i < piv.length; i++) x0[piv[i]] = M[i][n];
  const free = []; for (let c = 0; c < n; c++) if (!piv.includes(c)) free.push(c);
  const basis = free.map(fc => { const v = new Array(n).fill(null).map(() => Z); v[fc] = Z.add(1); for (let i = 0; i < piv.length; i++) v[piv[i]] = M[i][fc].neg(); return v; });
  return { x0, basis };
}
export const binomQ = (n, k) => { let r = 1n; for (let i = 1; i <= k; i++) r = r * B(n - k + i) / B(i); return new Q(r); };
export const binomBig = (n, k) => { let r = 1n; for (let i = 1; i <= k; i++) r = r * B(n - k + i) / B(i); return r; };
export const factorialBig = (n) => { let r = 1n; for (let i = 2; i <= n; i++) r *= B(i); return r; };
export const factorialQ = (n) => new Q(factorialBig(n));

// LaTeX 辅助
export function latexNumber(qq) { return Q.from(qq).toLatex(); }
export function latexSigned(c, mono = '') {
  const neg = c.sign() < 0; const a = c.abs();
  let cs = (a.cmp(1) === 0 && mono) ? '' : (a instanceof E ? a.toLatexCompact() : a.toLatex());
  if (cs && mono && a instanceof E && !a.q.isZero() && !a.s.isZero()) cs = `\\left(${cs}\\right)`;
  return (neg ? '-' : '') + cs + (cs && mono ? '\\,' : '') + mono;
}
export function polyToLatex(c, varName = 'x', firstNoPlus = true) {
  // c: Q or E array
  let s = ''; const d = c.length - 1;
  for (let i = d; i >= 0; i--) {
    if (c[i].isZero()) continue;
    const neg = c[i].sign() < 0; const a = c[i].abs();
    const pow = i === 0 ? '' : (i === 1 ? varName : `${varName}^{${i}}`);
    let cs = (a.cmp(1) === 0 && pow) ? '' : (a instanceof E ? a.toLatexCompact() : a.toLatex());
    // 扩域系数若为 a+b√D 的和式，乘以单项式前需加括号
    if (cs && pow && a instanceof E && !a.q.isZero() && !a.s.isZero()) cs = `\\left(${cs}\\right)`;
    if (s === '') s = (neg ? '-' : '') + cs + (cs && pow ? '\\,' : '') + pow;
    else s += (neg ? ' - ' : ' + ') + cs + (cs && pow ? '\\,' : '') + pow;
  }
  return s || '0';
}
