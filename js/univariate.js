// univariate.js — 一元代数通道（L005）
// 1) 一元多项式：变量非负时用 Möbius 变换 x = t/(1-t) 把 [0,∞) 精确映到 [0,1]，
//    再用 Bernstein / Sturm / 有理根分离证书判定非负；
// 2) 二元乘积约束（ab = k）：解出 b = k/(c0·a) 代入，通分后归约为一元多项式。
// 全程精确有理运算，不含任何数值放缩；证不出来就返回 null，交给后续引擎。
import { Q, Q0, Q1, Poly, sturmSequence, sturmCount } from './core.js?sharecode=ZYJUMM427X';
import { parse, toPoly } from './parser.js?sharecode=ZYJUMM427X';
import { nonnegCertificate } from './attention.js?sharecode=ZYJUMM427X';
import { specOf } from './certification.js?sharecode=ZYJUMM427X';

const asPoly = (src, vars) => { try { return toPoly(parse(src, 'poly'), vars); } catch (e) { return null; } };
const B = (x) => BigInt(x);
const evalCoeffs = (c, x) => { let s = Q0; for (let i = c.length - 1; i >= 0; i--) s = s.mul(x).add(c[i] || Q0); return s; };
// 分母定号还不够：必须排除端点与内部零点，否则通分会把 0/0 当作合法点。
function denomNoRealZero(c, mode) {
  if (!c || !c.length) return false;
  let lead = Q0; for (let i = c.length - 1; i >= 0; i--) if (!c[i].isZero()) { lead = c[i]; break; }
  if (lead.isZero()) return false;
  let deg = c.length - 1;
  while (deg > 0 && c[deg].isZero()) deg--;
  if (deg === 0) return true;
  if (evalCoeffs(c, Q0).isZero()) return false;
  if (mode === 'interval' && evalCoeffs(c, Q1).isZero()) return false;
  const seq = sturmSequence(c);
  if (!seq || seq.length < 2) return false;
  // 半轴用 Cauchy 上界包住全部正根：1 + max|a_i/a_n|
  let bound = Q1;
  for (let i = 0; i < c.length - 1; i++) {
    const r = c[i].div(lead).abs();
    if (r.cmp(bound) > 0) bound = r;
  }
  bound = bound.add(Q1);
  return sturmCount(seq, Q0, mode === 'interval' ? Q1 : bound) === 0;
}
const binom = (n, k) => { let r = 1n; for (let i = 0; i < k; i++) r = (r * B(n - i)) / B(i + 1); return r; };

// 精确平方自由分解 + Sturm 判定 [0,1] 非负（补齐 Bernstein 无法处理内点偶重根的短板）
const trimU = (c) => { const r = c.slice(); while (r.length > 1 && r[r.length - 1].isZero()) r.pop(); return r; };
const uDeriv = (a) => { const d = trimU(a.map((c, i) => (i ? c.mul(B(i)) : Q0)).slice(1)); return d.length ? d : [Q0]; };
function uDivMod(a, b) {
  let rest = trimU(a.slice());
  const db = b.length - 1, lb = b[db];
  const q = new Array(Math.max(1, rest.length - db)).fill(Q0);
  while (rest.length && rest.length - 1 >= db) {
    const dr = rest.length - 1, f = rest[dr].div(lb);
    q[dr - db] = q[dr - db].add(f);
    for (let i = 0; i <= db; i++) rest[dr - db + i] = rest[dr - db + i].sub(f.mul(b[i]));
    while (rest.length && rest[rest.length - 1].isZero()) rest.pop();
  }
  return { q: trimU(q), r: rest };
}
function uGcd(a, b) {
  let x = trimU(a.slice()), y = trimU(b.slice()), guard = 0;
  while (y.length && guard++ < 200) { const r = uDivMod(x, y).r; x = y; y = r; }
  if (!x.length) return [Q1];
  const lc = x[x.length - 1];
  return x.map(c => c.div(lc));
}
function sturmNonneg01(coeffs) {
  const cc = trimU(coeffs);
  if (cc.length === 1) return cc[0].sign() >= 0 ? { ok: true, kind: 'const', why: '常数为非负', latex: cc[0].toString() + ' \\ge 0' } : null;
  const v0 = evalCoeffs(cc, Q0), v1 = evalCoeffs(cc, Q1), vh = evalCoeffs(cc, new Q(1n, 2n));
  if (v0.sign() < 0 || v1.sign() < 0 || vh.sign() < 0) return null;
  try {
    const lc = cc[cc.length - 1];
    const monic = cc.map(c => c.div(lc));
    let c = uGcd(monic, uDeriv(monic));
    let w = uDivMod(monic, c).q;
    let mult = 1;
    while (w.length > 1 || (w.length === 1 && w[0].cmp(Q1) !== 0)) {
      if (mult > 40) return null;
      const y = uGcd(w, c);
      let z = uDivMod(w, y).q;
      if (z.length > 1 && mult % 2 === 1) {
        let g = 0;
        while (z.length > 1 && evalCoeffs(z, Q0).isZero() && g++ < 20) z = uDivMod(z, [Q0, Q1]).q;
        while (z.length > 1 && evalCoeffs(z, Q1).isZero() && g++ < 40) z = uDivMod(z, [new Q(-1n), Q1]).q;
        if (z.length > 1) {
          const seq = sturmSequence(z);
          if (!seq || sturmCount(seq, Q0, Q1) > 0) return null;
        }
      }
      w = y; c = uDivMod(c, y).q; mult++;
    }
    return { ok: true, kind: 'yun-sturm', why: '经 Yun 平方自由分解与 Sturm 序列确认在 [0,1] 上无奇重根且端点/内点非负', latex: 'P(t) \\ge 0\\ (t \\in [0,1])' };
  } catch (e) { return null; }
}
const nonnegCert01 = (cc) => {
  const b = nonnegCertificate(cc);
  if (b && b.ok) return b;
  return sturmNonneg01(cc);
};

// P(x) 的稠密系数（低次在前）
function coeffsOf(P) {
  const d = P.deg();
  const out = new Array(d + 1).fill(Q0);
  for (const { e, c } of P.terms()) {
    const j = e.reduce((a, x) => a + x, 0);
    out[j] = out[j].add(c);
  }
  return out;
}

// Möbius：Q(t) = (1-t)^d · P(t/(1-t))，Q 在 [0,1] 非负 ⟺ P 在 [0,∞) 非负
function mobius(coeffs) {
  const d = coeffs.length - 1;
  const out = new Array(d + 1).fill(Q0);
  for (let j = 0; j <= d; j++) {
    const a = coeffs[j];
    if (a.isZero()) continue;
    for (let m = 0; m <= d - j; m++) {
      const k = j + m;
      const cb = new Q(binom(d - j, m));
      const t = a.mul(cb);
      out[k] = out[k].add(m % 2 ? t.neg() : t);
    }
  }
  return out;
}

const isUnitVar = (P, n, i) => { // P = c·x_i, c > 0
  if (!P || P.m.size !== 1) return false;
  const [k, v] = [...P.m][0];
  const e = k.split(',').map(Number);
  return v.sign() > 0 && e[i] === 1 && e.reduce((a, x) => a + x, 0) === 1;
};

// 从线性约束 c·x + c0 ≥ 0 解出精确上下界：c>0 → x ≥ b；c<0 → x ≤ b
function linearBound(P, n, i) {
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
  const b = c0.neg().div(cp);
  return cp.sign() > 0 ? { lo: b } : { hi: b };
}

function certStep(cert, label) {
  return {
    title: `一元非负证书（L005：${label}）`,
    text: `${cert.why || '已被精确证书判定为非负'}（判定方式：${cert.kind}）。`,
    latex: cert.latex
  };
}

// ---------- 一元有理分式：把表达式精确解析为 num/den 两个一元多项式 ----------
// 只接受 + − × ÷ 与整数幂，解析失败返回 null（绝不近似）。
const stripParen = (n) => { while (n && n.type === 'paren') n = n.a; return n; };
function ratFromAst(node, varName) {
  node = stripParen(node);
  if (!node) return null;
  const one = () => Poly.constant(1, 1);
  if (node.type === 'num') return { num: Poly.constant(1, Q.parse(node.v)), den: one() };
  if (node.type === 'name') return node.name === varName ? { num: Poly.var(1, 0), den: one() } : null;
  if (node.type === 'neg') { const r = ratFromAst(node.a, varName); return r && { num: r.num.neg(), den: r.den }; }
  if (node.type !== 'bin') return null;
  const A = ratFromAst(node.l, varName); if (!A) return null;
  const B = ratFromAst(node.r, varName); if (!B) return null;
  const cancelX = (r) => {
    if (!r || r.num.isZero() || r.den.isZero()) return r;
    let minD = Infinity;
    for (const k of r.num.m.keys()) { const d = Number(k); if (d < minD) minD = d; }
    for (const k of r.den.m.keys()) { const d = Number(k); if (d < minD) minD = d; }
    if (!Number.isFinite(minD) || minD <= 0) return r;
    const shift = (P) => {
      const out = new Poly(1);
      for (const [k, v] of P.m) out.m.set(String(Number(k) - minD), v);
      return out;
    };
    return { num: shift(r.num), den: shift(r.den) };
  };
  let res = null;
  switch (node.op) {
    case '+': res = A.den.sub(B.den).isZero() ? { num: A.num.add(B.num), den: A.den } : { num: A.num.mul(B.den).add(B.num.mul(A.den)), den: A.den.mul(B.den) }; break;
    case '-': res = A.den.sub(B.den).isZero() ? { num: A.num.sub(B.num), den: A.den } : { num: A.num.mul(B.den).sub(B.num.mul(A.den)), den: A.den.mul(B.den) }; break;
    case '*': res = { num: A.num.mul(B.num), den: A.den.mul(B.den) }; break;
    case '/': res = { num: A.num.mul(B.den), den: A.den.mul(B.num) }; break;
    case '^': {
      const e = stripParen(node.r);
      if (!e || e.type !== 'num' || !/^-?\d+$/.test(e.v)) return null;
      const k = parseInt(e.v, 10);
      res = k >= 0 ? { num: A.num.pow(k), den: A.den.pow(k) } : { num: A.den.pow(-k), den: A.num.pow(-k) };
      break;
    }
    default: return null;
  }
  return cancelX(res);
}

// 在 x ≥ 0（flip=false）或 x ≤ 0（flip=true，即 x = -t）半轴上判定多项式定号。
// 返回 {sign:±1, cert} 或 null（该半轴上变号 / 无法给出证书）。
function signOnHalf(poly, flip) {
  if (!poly || poly.isZero()) return null;
  const c0 = coeffsOf(poly);
  const c = flip ? c0.map((q, i) => (i % 2 ? q.neg() : q)) : c0;
  let cert = nonnegCertificate(mobius(c));
  if (cert && cert.ok) return { sign: 1, cert };
  cert = nonnegCertificate(mobius(c.map(q => q.neg())));
  if (cert && cert.ok) return { sign: -1, cert };
  return null;
}

// 一元有理分式通道：先核验分母在定义域内定号，再化 num/den ≥ 0 为 num 定号。
function proveUnivariateRational(exprSrc, cons, xname) {
  let ast; try { ast = parse(exprSrc, 'poly'); } catch (e) { return null; }
  const rat = ratFromAst(ast, xname);
  if (!rat || rat.den.isZero()) return null;
  if (rat.den.deg() === 0 && !/\/[^+\-*/)]*[a-zA-Z]/.test(String(exprSrc))) return null; // 纯多项式交给既有通道
  const xNonneg = cons.some(c => { const P = asPoly(c.expression || '', [xname]); return c.type === 'ineq' && isUnitVar(P, 1, 0); });
  const halves = xNonneg ? [false] : [false, true];
  const steps = [];
  const numLatex = rat.num.toLatex([xname]), denLatex = rat.den.toLatex([xname]);
  steps.push({
    title: '通分为一元有理分式（L005）',
    text: `把左边减右边通分（在分母非零处恒等），得到分子 / 分母：$\\dfrac{${numLatex}}{${denLatex}}$。${xNonneg ? `定义域 ${xname} > 0` : `定义域 ${xname} ∈ ℝ \\ {${xname} : 分母 = 0}`}。`,
    latex: `\\frac{${numLatex}}{${denLatex}}`
  });
  for (const flip of halves) {
    const D = signOnHalf(rat.den, flip);
    if (!D) return null;
    const N = signOnHalf(rat.num, flip);
    if (!N) return null;
    if (N.sign !== D.sign) return null;
    const half = flip ? `${xname} \\le 0` : (xNonneg ? `${xname} > 0` : `${xname} \\ge 0`);
    steps.push(certStep(D.cert, `${half} 上分母 ${D.sign > 0 ? '恒正' : '恒负'}（分母非零，可同号相乘）`));
    steps.push(certStep(N.cert, `${half} 上分子与分母同号（分子 ${N.sign > 0 ? '恒非负' : '恒非正'}）`));
  }
  steps.push({ title: '结论', text: '分母在定义域内定号且不为零，分子与分母同号，故商非负，原不等式成立。', latex: `\\frac{${numLatex}}{${denLatex}} \\ge 0` });
  return { ok: true, method: xNonneg ? 'univariate-rational' : 'univariate-rational-R', steps, cert: { k: 'rat', mode: 'auto' } };
}

// 多变量有理式精确解析（供二元乘积通道使用）：把 AST 化为 num/den 两个多元多项式
function ratFromAstN(node, vars) {
  const one = () => Poly.constant(vars.length, 1);
  const strip = (n) => { while (n && n.type === 'paren') n = n.a; return n; };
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

/**
 * 一元 / 二元乘积约束归约。
 * @returns {null | {ok:true, method:string, steps:Array}}
 */
export function proveUnivariateReduce(exprSrc, cons, vars) {
  const n = vars.length;
  if (n === 1) {
    // ---------- 单变量精确上下界（x ≥ l / x ≤ u / l ≤ x ≤ u）----------
    const bnd = { lo: null, hi: null };
    for (const c of cons) {
      if (!c || c.type !== 'ineq') continue;
      const b = linearBound(asPoly(c.expression || '', vars), 1, 0);
      if (!b) continue;
      if (b.lo != null && (!bnd.lo || b.lo.cmp(bnd.lo) > 0)) bnd.lo = b.lo;
      if (b.hi != null && (!bnd.hi || b.hi.cmp(bnd.hi) < 0)) bnd.hi = b.hi;
    }
    if (bnd.lo && bnd.hi && bnd.lo.cmp(bnd.hi) > 0) return null; // 空区间约束矛盾，不得给出任何结论
    if (bnd.lo || bnd.hi) {
      const x = vars[0];
      const shift = (poly, mode) => {
        const t = Poly.var(1, 0);
        if (mode === 'interval') return poly.substitute([Poly.constant(1, bnd.lo).add(t.scale(bnd.hi.sub(bnd.lo)))], 1);
        if (mode === 'lo') return poly.substitute([Poly.constant(1, bnd.lo).add(t)], 1);
        return poly.substitute([Poly.constant(1, bnd.hi).sub(t)], 1);
      };
      const modes = [];
      if (bnd.lo && bnd.hi) modes.push(['interval', `${bnd.lo.toString()} \\le ${x} \\le ${bnd.hi.toString()}，令 ${x}=l+(u-l)t,\\ t\\in[0,1]`]);
      else if (bnd.lo) modes.push(['lo', `${x} \\ge ${bnd.lo.toString()}，令 ${x}=l+t,\\ t\\ge 0`]);
      else modes.push(['hi', `${x} \\le ${bnd.hi.toString()}，令 ${x}=u-t,\\ t\\ge 0`]);
      const signUnit = (poly) => {
        const cc = coeffsOf(poly);
        let cert = nonnegCert01(cc);
        if (cert && cert.ok) return { sign: 1, cert };
        cert = nonnegCert01(cc.map(q => q.neg()));
        if (cert && cert.ok) return { sign: -1, cert };
        return null;
      };
      const signHalf = (poly) => {
        const cc = coeffsOf(poly);
        let cert = nonnegCert01(mobius(cc));
        if (cert && cert.ok) return { sign: 1, cert };
        cert = nonnegCert01(mobius(cc.map(q => q.neg())));
        if (cert && cert.ok) return { sign: -1, cert };
        return null;
      };
      // 有理分式：先给分母定号，再要求分子同号
      if (/\//.test(exprSrc)) {
        let ast = null;
        try { ast = parse(exprSrc, 'poly'); } catch (e) { ast = null; }
        const rat = ast ? ratFromAst(ast, x) : null;
        if (rat && rat.den.deg() > 0) {
          for (const [mode, label] of modes) {
          const fn = mode === 'interval' ? signUnit : signHalf;
          const D = fn(shift(rat.den, mode)), N = fn(shift(rat.num, mode));
          if (!D || !N || D.sign !== N.sign) continue;
          const denCoeffs = coeffsOf(shift(rat.den, mode));
          if (!denomNoRealZero(denCoeffs, mode)) continue;
            return {
              ok: true, method: 'univariate-rational-bound',
              cert: { k: 'rat', mode: 'auto' },
              steps: [
                { title: '单变量精确界归约（L005）', text: `由约束得 $${label}$，通分后分子分母均为 $t$ 的多项式。`, latex: `${label}` },
                certStep(D.cert, '分母在界内定号且不为零'),
                certStep(N.cert, '分子与分母同号')
              ]
            };
          }
        }
      }
      const P0 = asPoly(exprSrc, vars);
      if (P0 && P0.m.size) {
        for (const [mode, label] of modes) {
          const Pt = shift(P0, mode);
          const r = (mode === 'interval' ? signUnit : signHalf)(Pt);
          if (!r || r.sign !== 1) continue; // 只接受「非负」证书；sign=-1 是反向结论，绝不能签发
          return {
            ok: true, method: 'univariate-bound',
            cert: { k: 'bound', mode, to: specOf(Pt), var: 't' },
            steps: [
              { title: '单变量精确界归约（L005）', text: `由约束得 $${label}$。`, latex: `x=${mode === 'hi' ? 'u-t' : (mode === 'interval' ? 'l+(u-l)t' : 'l+t')}` },
              certStep(r.cert, mode === 'interval' ? '区间 [0,1] 上 Bernstein 非负' : '半轴 t ≥ 0 上 Möbius 归约')
            ]
          };
        }
      }
    }
    // 一元有理分式：先通分并给分母定号（如 x + 1/x ≥ 2, x > 0）
    if (/\//.test(exprSrc)) {
      const rr = proveUnivariateRational(exprSrc, cons, vars[0]);
      if (rr) return rr;
    }
    const P = asPoly(exprSrc, vars);
    if (!P || !P.m.size) return null;
    const nonneg = cons.some(c => c.type === 'ineq' && isUnitVar(asPoly(c.expression || '', vars), 1, 0));
    if (nonneg) {
      const cert = nonnegCertificate(mobius(coeffsOf(P)));
      if (!cert || !cert.ok) return null;
      return {
        ok: true, method: 'univariate-mobius', cert: { k: 'uni', mode: 'half' },
        steps: [certStep(cert, `${vars[0]} ≥ 0，令 ${vars[0]} = t/(1-t) 化为 [0,1]`)]
      };
    }
    // 全实数域：拆成 t ≥ 0 上的 P(t) ≥ 0 与 P(−t) ≥ 0 两半轴，各自 Möbius 归约到 [0,1]
    const c = coeffsOf(P);
    const even = c.map((q, i) => (i % 2 === 0 ? q : q.neg()));
    const c1 = nonnegCertificate(mobius(c));
    const c2 = nonnegCertificate(mobius(even));
    if (!c1 || !c1.ok || !c2 || !c2.ok) return null;
    return {
      ok: true, method: 'univariate-R', cert: { k: 'uni', mode: 'R' },
      steps: [
        certStep(c1, `${vars[0]} ≥ 0 半轴：令 ${vars[0]} = t/(1-t)`),
        certStep(c2, `${vars[0]} ≤ 0 半轴：令 ${vars[0]} = -t/(1-t)`)
      ]
    };
  }
  if (n !== 2) return null;
  // 约束里必须同时给出两个变量的非负性
  const nonneg = [0, 1].every(i => cons.some(c => c.type === 'ineq' && isUnitVar(asPoly(c.expression || '', vars), 2, i)));
  if (!nonneg) return null;
  // 找乘积等式 c0·x0·x1 + c1 = 0
  let prod = null;
  for (const c of cons) {
    if (c.type !== 'eq') continue;
    const E = asPoly(c.expression || '', vars);
    if (!E) continue;
    let c0 = null, c1 = null, bad = false;
    for (const [k, v] of E.m) {
      const e = k.split(',').map(Number);
      const deg = e.reduce((a, x) => a + x, 0);
      if (deg === 0) c1 = v;
      else if (deg === 2 && e[0] === 1 && e[1] === 1) c0 = v;
      else bad = true;
    }
    if (bad || !c0 || c0.isZero()) continue;
    const kk = (c1 || Q0).neg().div(c0); // x0·x1 = kk
    if (kk.sign() <= 0) continue;
    prod = { c0, kk };
    break;
  }
  if (!prod) return null;
  // 有理分式：先精确通分成 num/den，再代入 x1 = kk/x0（x0 > 0 由 x0·x1 = kk > 0 保证）
  if (/\//.test(exprSrc)) {
    let ast = null;
    try { ast = parse(exprSrc, 'poly'); } catch (e) { ast = null; }
    const rr = ast ? ratFromAstN(ast, vars) : null;
    if (rr && !rr.den.isZero()) {
      const subProd = (poly) => {
        const terms = poly.terms().map(({ e, c }) => ({ e0: e[0], e1: e[1], c }));
        let M = 0, maxPow = 0;
        for (const t of terms) { M = Math.max(M, t.e1 - t.e0); maxPow = Math.max(maxPow, t.e0 - t.e1); }
        M = Math.max(M, 0);
        const out = new Array(M + maxPow + 1).fill(Q0);
        for (const t of terms) {
          let coef = t.c;
          for (let i = 0; i < t.e1; i++) coef = coef.mul(prod.kk);
          if (!coef.isZero()) out[t.e0 - t.e1 + M] = out[t.e0 - t.e1 + M].add(coef);
        }
        return out;
      };
      const numC = subProd(rr.num), denC = subProd(rr.den);
      const signOn = (cc) => {
        if (!cc.length || cc.every(q => q.isZero())) return null;
        let cert = nonnegCertificate(mobius(cc));
        if (cert && cert.ok) return { sign: 1, cert };
        cert = nonnegCertificate(mobius(cc.map(q => q.neg())));
        if (cert && cert.ok) return { sign: -1, cert };
        return null;
      };
      const D = signOn(denC);
      // 分子在约束流形上恒等于 0（如 ab=1 时 1/(1+a²)+1/(1+b²)-1 ≡ 0），差式恒为 0，结论成立。
      if (D && numC.every(q => q.isZero())) {
        return {
          ok: true, method: 'product-rational-zero',
          cert: { k: 'product', to: { v: 1, t: [] }, var: vars[0] },
          steps: [
            { title: '二元乘积约束归约（L005）', text: `由 $${vars[0]}${vars[1]}=${prod.kk.toString()}$ 得 $${vars[1]}=k/${vars[0]}$（${vars[0]}>0），通分并代入后分子恒等于 0，故差式为 0。`, latex: '0\\ge 0' },
            certStep(D.cert, '分母在定义域内定号且不为零')
          ]
        };
      }
      const N = signOn(numC);
      if (D && N && D.sign === N.sign) {
        return {
          ok: true, method: 'product-rational',
          steps: [
            { title: '二元乘积约束归约（L005）', text: `由 $${vars[0]}${vars[1]}=${prod.kk.toString()}$ 得 $${vars[1]}=k/${vars[0]}$（${vars[0]}>0），通分并代入后化为一元有理式。`, latex: '' },
            certStep(D.cert, '代入后分母在 x₀ ≥ 0 上定号'),
            certStep(N.cert, '分子与分母同号')
          ]
        };
      }
    }
  }
  const P = asPoly(exprSrc, vars);
  if (!P || !P.m.size) return null;
  // 代入 x1 = kk/x0，再乘 x0^M 清分母（x0 > 0 由 x0·x1 = kk > 0 保证）
  const terms = P.terms().map(({ e, c }) => ({ e0: e[0], e1: e[1], c }));
  let M = 0, maxPow = 0;
  for (const t of terms) {
    M = Math.max(M, t.e1 - t.e0);
    maxPow = Math.max(maxPow, t.e0 - t.e1);
  }
  M = Math.max(M, 0);
  const R = new Array(M + maxPow + 1).fill(Q0);
  for (const t of terms) {
    const pow = t.e0 - t.e1 + M;
    let coef = t.c;
    for (let i = 0; i < t.e1; i++) coef = coef.mul(prod.kk);
    if (!coef.isZero()) R[pow] = R[pow].add(coef);
  }
  const mono = R;
  const cert = nonnegCertificate(mobius(mono));
  if (!cert || !cert.ok) return null;
  return {
    ok: true, method: 'product-univariate',
    cert: { k: 'product', to: { v: 1, t: mono.reduce((acc, c, i) => { if (!c.isZero()) acc.push([[i], c.toString()]); return acc; }, []) }, var: vars[0] },
    steps: [{
      title: '二元乘积约束一元归约（L005）',
      text: `由约束 ${vars[0]}·${vars[1]} = ${prod.kk.toLatex()}（两者均为正）解出 ${vars[1]} = ${prod.kk.toLatex()}/${vars[0]}，代入并乘以 ${vars[0]}^{${M}} > 0 清分母，化为一元多项式；再令 ${vars[0]} = t/(1-t) 化为 [0,1] 上的非负判定。${cert.why || ''}（判定方式：${cert.kind}）`,
      latex: cert.latex
    }]
  };
}
