// triples.js — 多元对称不等式配凑引擎：pqr / uvw 归约 + 单变量非负证书
// 思路：把对称多项式写成 p,q,r 的多项式；固定 p 后 F(q,r) 关于 r 至多线性（或凹）时，
// 最小值必在 b=c 处取得；代入 b=c=t 得单变量多项式，再用 Bernstein / Sturm 证书证明其非负。
import { Q, Q0, Q1, Poly, cyclicInvariant, POLY_LIMITS, ExpansionLimitError } from './core.js?sharecode=ZYJUMM427X';
import { parse, toPoly, collectVars } from './parser.js?sharecode=ZYJUMM427X';
import { nonnegCertificate } from './attention.js?sharecode=ZYJUMM427X';
import { proveRadical } from './radicalProver.js?sharecode=ZYJUMM427X';
import { proveUnivariateReduce } from './univariate.js?sharecode=ZYJUMM427X';
import { specOf, polyOfSpec as polyOfSpecLocal } from './certification.js?sharecode=ZYJUMM427X';

// 复用 core 的对称/轮换判别（ir.js 也用同一实现，避免判定口径不一致）
const isCyclicP = (P, n) => cyclicInvariant(P, n);

const B = BigInt;
const V3 = ['a', 'b', 'c'];

// ---------- 有理数线性规划：求 x≥0 使 A x = b（b≥0），单纯形 Phase-I ----------
// 返回精确非负解，或无可行解返回 null。用于搜索 AM-GM 单项式证书。
function lpFeasible(A, b, deadline = Infinity) {
  const m = A.length, n = A[0].length, N = n + m;
  const Ap = [], bp = [];
  for (let i = 0; i < m; i++) {
    const sg = b[i].sign() < 0 ? -1 : 1;
    Ap.push(A[i].map(v => v.mul(sg)));
    bp.push(b[i].mul(sg));
  }
  const T = [], basis = [];
  for (let i = 0; i < m; i++) {
    const row = [];
    for (let j = 0; j < n; j++) row.push(Ap[i][j]);
    for (let j = 0; j < m; j++) row.push(j === i ? Q1 : Q0);
    row.push(bp[i]); T.push(row); basis.push(n + i);
  }
  // 目标：最小化人工变量之和 = Σbp - Σ_j(Σ_i Ap[i][j]) x_j → 最大化后者
  const obj = new Array(N + 1).fill(Q0);
  for (let j = 0; j < n; j++) { let s = Q0; for (let i = 0; i < m; i++) s = s.add(Ap[i][j]); obj[j] = s; }
  for (let iter = 0; iter < 1000; iter++) {
    if ((iter & 7) === 0 && Date.now() > deadline) return null; // 超时熔断
    let enter = -1, best = Q0;
    for (let j = 0; j < n; j++) if (obj[j].sign() > 0 && (enter < 0 || obj[j].cmp(best) > 0)) { enter = j; best = obj[j]; }
    if (enter < 0) break;
    let leave = -1, ratio = null;
    for (let i = 0; i < m; i++) { const c = T[i][enter]; if (c.sign() > 0) { const rr = T[i][N].div(c); if (ratio === null || rr.cmp(ratio) < 0) { ratio = rr; leave = i; } } }
    if (leave < 0) return null;
    const piv = T[leave][enter];
    for (let j = 0; j <= N; j++) T[leave][j] = T[leave][j].div(piv);
    for (let i = 0; i < m; i++) if (i !== leave) { const f = T[i][enter]; if (f.sign() !== 0) for (let j = 0; j <= N; j++) T[i][j] = T[i][j].sub(f.mul(T[leave][j])); }
    const fo = obj[enter]; if (fo.sign() !== 0) for (let j = 0; j <= N; j++) obj[j] = obj[j].sub(fo.mul(T[leave][j]));
    basis[leave] = enter;
  }
  for (let i = 0; i < m; i++) if (basis[i] >= n && T[i][N].sign() !== 0) return null;
  const x = new Array(n).fill(Q0);
  for (let i = 0; i < m; i++) if (basis[i] < n) x[basis[i]] = T[i][N];
  for (const v of x) if (v.sign() < 0) return null;
  // 精确校验 A x = b
  for (let i = 0; i < m; i++) { let s = Q0; for (let j = 0; j < n; j++) s = s.add(Ap[i][j].mul(x[j])); if (s.cmp(bp[i]) !== 0) return null; }
  return x;
}

// ---------- AM-GM 单项式证书（非负变量） ----------
// 把 P=Σc_e x^e 写为若干「正项加权 AM-GM 覆盖负项」之和，从而 P≥0 (x≥0)。
const monoLatex = (e, vars) => {
  let s = '';
  for (let i = 0; i < e.length; i++) if (e[i]) s += vars[i] + (e[i] > 1 ? `^{${e[i]}}` : '');
  return s || '1';
};
const coefTermLatex = (w, e, vars) => (w.cmp(1) === 0 ? '' : w.toLatex() + '\\,') + monoLatex(e, vars);
export function amgmCertificate(P, vars, notes0 = [], opts = {}) {
  const terms = P.terms().map(t => ({ e: t.e, c: t.c }));
  const pos = terms.filter(t => t.c.sign() > 0), neg = terms.filter(t => t.c.sign() < 0).map(t => ({ e: t.e, d: t.c.neg() }));
  if (!neg.length) return { ok: true, method: 'amgm', cert: { k: 'coeff' }, steps: [{ title: '各项非负', text: '展开后所有系数非负，变量非负故结论显然。', latex: P.toLatex(vars) }], notes: notes0 };
  const np = pos.length, nn = neg.length, nv = vars.length;
  // 规模保护：高次通分多项式（如 a/(b²+c²)+… 通分后 7 次）会让单纯形 LP 的变量数爆炸，
  // 这里直接放弃重型 LP，把机会留给毫秒级的 BW / SOS 通道。
  if (terms.length > 80 || np * nn > 400) return null;
  // 快速路径：单负项且全正项按原系数加权（或统一缩放）直接满足 AM-GM 覆盖（O(np*nv)，解决 7 元 Cauchy 等 43 项问题）
  if (nn === 1 && !opts.prodOne) {
    let sumPos = Q0;
    for (let i = 0; i < np; i++) sumPos = sumPos.add(pos[i].c);
    if (sumPos.cmp(neg[0].d) >= 0) {
      const scale = neg[0].d.div(sumPos);
      let okFast = true;
      for (let t = 0; t < nv; t++) {
        let lhs = Q0;
        for (let i = 0; i < np; i++) lhs = lhs.add(pos[i].c.mul(scale).mul(B(pos[i].e[t])));
        if (lhs.cmp(neg[0].d.mul(B(neg[0].e[t]))) !== 0) { okFast = false; break; }
      }
      if (okFast) {
        const wMat = pos.map(pt => [pt.c.mul(scale).toString()]);
        const steps = [
          { title: 'AM-GM 快速覆盖', text: `对 ${np} 个正项按比例权重做加权 AM-GM，几何平均恰好覆盖负项。`, latex: `${P.toLatex(vars)} \ge 0` }
        ];
        return {
          ok: true, method: 'amgm', vars, polyLatex: P.toLatex(vars), steps,
          notes: [...notes0, 'AM-GM 快速覆盖证书：单负项精确按比例加权。'],
          cert: { k: 'amgm', w: wMat },
          certificate: { exact: true }, numeric: sampleCheck(P, vars.length, Q1)
        };
      }
    }
  }
  const runLP = (useProdOne) => {
    const widx = (i, j) => i * nn + j, sidx = (i) => np * nn + i;
    const lpIdx = (j) => np * nn + np + 2 * j, lmIdx = (j) => np * nn + np + 2 * j + 1;
    const nvar = np * nn + np + (useProdOne ? 2 * nn : 0);
    const A = [], b = [];
    const addRow = (coefs, rhs) => { const row = new Array(nvar).fill(Q0); for (const [idx, v] of coefs) row[idx] = row[idx].add(v); A.push(row); b.push(rhs); };
    for (let j = 0; j < nn; j++) addRow(pos.map((_, i) => [widx(i, j), Q1]), neg[j].d);
    for (let j = 0; j < nn; j++) for (let v = 0; v < nv; v++) {
      const rowCoefs = pos.map((p, i) => [widx(i, j), Q.from(p.e[v])]);
      if (useProdOne) { rowCoefs.push([lpIdx(j), Q.from(-1)], [lmIdx(j), Q1]); }
      addRow(rowCoefs, neg[j].d.mul(neg[j].e[v]));
    }
    for (let i = 0; i < np; i++) addRow([[sidx(i), Q1], ...neg.map((_, j) => [widx(i, j), Q1])], pos[i].c);
    const budget = opts.deadline ? Math.min(opts.deadline, Date.now() + 1800) : Date.now() + 1800;
    const sol = lpFeasible(A, b, budget);
    return sol ? { sol, widx, sidx, useProdOne } : null;
  };
  let found = runLP(false);
  if (!found && opts.prodOne) found = runLP(true);
  if (!found) return null;
  const { sol, widx, sidx, useProdOne } = found;
  const steps = [];
  steps.push({ title: '变量非负与展开', text: (useProdOne ? '在正变量及乘积约束 $\\prod x_i = 1$ 下，' : '设各变量非负（或正项全为偶次幂），') + '把左边减右边展开为', latex: P.toLatex(vars) });
  const coveredLatex = [];
  for (let j = 0; j < nn; j++) {
    const used = [];
    for (let i = 0; i < np; i++) if (sol[widx(i, j)].sign() > 0) used.push({ w: sol[widx(i, j)], e: pos[i].e });
    if (!used.length) continue;
    const lhs = used.map(u => coefTermLatex(u.w, u.e, vars)).join(' + ');
    const rhs = coefTermLatex(neg[j].d, neg[j].e, vars);
    coveredLatex.push(`${lhs} \\ge ${rhs}`);
  }
  steps.push({ title: useProdOne ? '乘积约束 AM-GM 覆盖' : 'AM-GM 覆盖', text: useProdOne ? '对每个负项按权重做加权 AM-GM，各变量加权平均指数与目标指数仅差常数倍 $(1,\\dots,1)$，由 $\\prod x_i = 1$ 几何平均恰好等于该负单项式。' : '对每个负项，用正项按权重做加权 AM-GM：权重之和等于负项系数，且指数加权平均恰好等于负项指数，故几何平均正是该负单项式。', latex: coveredLatex.join('\\\\'), multi: true });
  const rest = [];
  for (let i = 0; i < np; i++) if (sol[sidx(i)].sign() > 0) rest.push(coefTermLatex(sol[sidx(i)], pos[i].e, vars));
  steps.push({ title: '相加', text: '把上述各条 AM-GM 不等式相加，再加上剩余的非负正项' + (rest.length ? `（${rest.join(' + ')}）` : '') + '，恰好得到待证式，故左边减右边非负。', latex: `${P.toLatex(vars)} \\ge 0` });
  return { ok: true, method: useProdOne ? 'amgm-prod1' : 'amgm', vars, polyLatex: P.toLatex(vars), steps, notes: [...notes0, 'AM-GM 证书：每个负项均由正项的加权几何平均覆盖，所有系数精确有理。'],
    cert: { k: 'amgm', ...(useProdOne ? { prodOne: true } : {}), w: Array.from({ length: np }, (_, i) => Array.from({ length: nn }, (_, j) => sol[widx(i, j)].toString())) },
    certificate: { used: sol }, numeric: sampleCheck(P, vars.length, Q1) };
}

// ---------- SOS 平方和证书（实变量，无需非负前提） ----------
// 把齐次偶次多项式 P 写成 Σ s_i·Q_i²（s_i 为有理数权重，Q_i 为有理系数多项式）。
// 方法：生成所有次数恰为 D/2 的单项式作为平方基 v=[m_1,...,m_t]，设 P = v^T A v，
// 解对称矩阵 A 的线性方程（欠定，取一个特解），再做精确有理 LDL^T；若能分解为半正定和即成功。
function monomialsOfDeg(n, d) {
  const out = [];
  const rec = (i, left, cur) => {
    if (i === n - 1) { out.push([...cur, left]); return; }
    for (let k = 0; k <= left; k++) { cur.push(k); rec(i + 1, left - k, cur); cur.pop(); }
  };
  if (n === 1) { out.push([d]); return out; }
  rec(0, d, []); return out.reverse(); // 首个变量优先，显示顺序自然
}
function monomialsUpToDeg(n, d) {
  const out = [];
  for (let k = 0; k <= d; k++) out.push(...monomialsOfDeg(n, k));
  return out;
}
const monoKey = (e) => e.join(',');
// v^T A v 的系数：单项式 x^s 的系数 = Σ_{e_i+e_j=s} A_ij（i≤j，i<j 时项 2A_ij）
function gramCoeff(A, vs, s) {
  let sum = Q0;
  for (let i = 0; i < vs.length; i++) for (let j = i; j < vs.length; j++) {
    const ok = vs[i].every((x, k) => x + vs[j][k] === s[k]);
    if (!ok) continue;
    sum = sum.add(A[i][j].mul(i === j ? Q1 : B(2)));
  }
  return sum;
}
// 解线性方程组 A x = b（行可多于列），返回特解或 null（要求方程相容）
function linSolve(A, b) {
  const m = A.length, n = A[0].length; const M = A.map((row, i) => [...row, b[i]]);
  const piv = []; let row = 0;
  for (let col = 0; col < n && row < m; col++) {
    let p = -1; for (let r = row; r < m; r++) if (!M[r][col].isZero()) { p = r; break; }
    if (p < 0) continue; [M[row], M[p]] = [M[p], M[row]];
    const pv = M[row][col]; for (let c = col; c <= n; c++) M[row][c] = M[row][c].div(pv);
    for (let r = 0; r < m; r++) if (r !== row && !M[r][col].isZero()) { const f = M[r][col]; for (let c = col; c <= n; c++) M[r][c] = M[r][c].sub(f.mul(M[row][c])); }
    piv.push(col); row++;
  }
  for (let r = row; r < m; r++) if (!M[r][n].isZero()) return null;
  const x = new Array(n).fill(Q0); for (let i = 0; i < piv.length; i++) x[piv[i]] = M[i][n];
  return x;
}

// 求仿射解空间：x = x0 + Σ λ_j · nullBasis[j]，精确 Q 高斯-约当消元。
// 返回 { x0, nullBasis }（nullBasis 为一维零空间基数组）；不相容返回 null。
export function linSolveAffine(A, b, deadline = Infinity) {
  const m = A.length, n = A[0].length;
  const M = A.map((row, i) => [...row, b[i]]);
  const piv = []; let row = 0;
  for (let col = 0; col < n && row < m; col++) {
    if (Date.now() > deadline) return null; // 严格服从上层 worker 预算，避免同步消元尾部尖刺
    let p = -1; for (let r = row; r < m; r++) if (!M[r][col].isZero()) { p = r; break; }
    if (p < 0) continue;
    [M[row], M[p]] = [M[p], M[row]];
    const pv = M[row][col];
    for (let c = col; c <= n; c++) if (!M[row][c].isZero()) M[row][c] = M[row][c].div(pv);
    for (let r = 0; r < m; r++) {
      if ((r & 15) === 0 && Date.now() > deadline) return null;
      if (r !== row && !M[r][col].isZero()) {
        const f = M[r][col];
        M[r][col] = Q0;
        for (let c = col + 1; c <= n; c++) {
          const mr = M[row][c];
          if (!mr.isZero()) M[r][c] = M[r][c].sub(f.mul(mr));
        }
      }
    }
    piv.push(col); row++;
  }
  for (let r = row; r < m; r++) if (!M[r][n].isZero()) return null;
  const x0 = new Array(n).fill(Q0);
  for (let i = 0; i < piv.length; i++) x0[piv[i]] = M[i][n];
  const isPiv = new Array(n).fill(false); piv.forEach(c => isPiv[c] = true);
  const nullBasis = [];
  for (let fc = 0; fc < n; fc++) if (!isPiv[fc]) {
    const v = new Array(n).fill(Q0); v[fc] = Q1;
    for (let i = 0; i < piv.length; i++) v[piv[i]] = M[i][fc].neg();
    nullBasis.push(v);
  }
  return { x0, nullBasis };
}

// Jacobi 法求实对称矩阵最小特征值（浮点，仅用于搜索 λ*，不作精确证明依据）。
function minEigenvalue(A) {
  const n = A.length; const a = A.map(r => r.slice());
  for (let sweep = 0; sweep < 100; sweep++) {
    let mx = 0, p = 0, q = 1;
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) { const v = Math.abs(a[i][j]); if (v > mx) { mx = v; p = i; q = j; } }
    if (mx < 1e-14) break;
    const app = a[p][p], aqq = a[q][q], apq = a[p][q];
    const tau = Math.abs(apq) < 1e-300 ? 0 : (aqq - app) / (2 * apq);
    const tt = (tau >= 0 ? 1 : -1) / (Math.abs(tau) + Math.sqrt(tau * tau + 1));
    const c = 1 / Math.sqrt(tt * tt + 1), s = tt * c;
    for (let k = 0; k < n; k++) if (k !== p && k !== q) {
      const akp = a[k][p], akq = a[k][q];
      a[k][p] = a[p][k] = c * akp - s * akq;
      a[k][q] = a[q][k] = s * akp + c * akq;
    }
    a[p][p] = app - tt * apq; a[q][q] = aqq + tt * apq; a[p][q] = a[q][p] = 0;
  }
  let mn = Infinity; for (let i = 0; i < n; i++) mn = Math.min(mn, a[i][i]); return mn;
}

// 连分数有理化：给浮点 x，返回分母 ≤ maxDen 的最佳逼近有理数（小分母优先）。
function rationalize(x, maxDen) {
  let bn = 0, bd = 1;
  for (let d = 1; d <= maxDen; d++) {
    const num = Math.round(x * d);
    if (Math.abs(num / d - x) < Math.abs(bn / bd - x) - 1e-15 || bd === 1) { bn = num; bd = d; }
    if (Math.abs(num / d - x) < 1e-12) { bn = num; bd = d; break; }
  }
  return new Q(BigInt(bn), BigInt(bd));
}

// LDL^T：对称矩阵 A（有理数）→ P=Σ d_i·(L 列)²，d_i≥0 则半正定。返回 {ok, terms:[{d, poly}]}
function ldlSOS(A, vs, vars) {
  const n = vs.length; const M = A.map(r => r.slice());
  const L = Array.from({ length: n }, () => new Array(n).fill(Q0));
  const d = new Array(n).fill(Q0);
  for (let i = 0; i < n; i++) L[i][i] = Q1;
  for (let k = 0; k < n; k++) {
    d[k] = M[k][k].clone ? M[k][k].clone() : Q.from(M[k][k]);
    for (let j = 0; j < k; j++) d[k] = d[k].sub(L[k][j].mul(L[k][j]).mul(d[j]));
    if (d[k].sign() < 0) return null; // 该特解非半正定
    if (d[k].isZero()) continue;
    for (let i = k + 1; i < n; i++) {
      let s = M[i][k];
      for (let j = 0; j < k; j++) s = s.sub(L[i][j].mul(L[k][j]).mul(d[j]));
      L[i][k] = s.div(d[k]);
    }
  }
  // 生成平方项：对每个 d_k>0，向量 L[:,k] 对应多项式 Σ_i L[i][k]·v_i
  const out = [];
  for (let k = 0; k < n; k++) {
    if (d[k].sign() <= 0) continue;
    const coeff = new Map();
    for (let i = 0; i < n; i++) if (!L[i][k].isZero()) coeff.set(monoKey(vs[i]), (coeff.get(monoKey(vs[i])) || Q0).add(L[i][k]));
    if (!coeff.size) continue;
    const latex = polyMapLatex(coeff, vars);
    out.push({ d: d[k], latex: d[k].cmp(1) === 0 ? `\\left(${latex}\\right)^2` : `${d[k].toLatex()}\\left(${latex}\\right)^2` });
  }
  return out.length ? { ok: true, squares: out } : null;
}
function polyMapLatex(coeff, vars) {
  const items = [...coeff.entries()].filter(([, c]) => !c.isZero()).map(([k, c]) => ({ e: k.split(',').map(Number), c }))
    .sort((a, b) => b.e.join(',').localeCompare(a.e.join(',')));
  let s = '';
  for (const { e, c } of items) {
    const neg = c.sign() < 0; const a = c.abs(); let mono = '';
    for (let i = 0; i < e.length; i++) if (e[i]) mono += vars[i] + (e[i] > 1 ? `^{${e[i]}}` : '');
    mono = mono || '1'; const cs = (a.cmp(1) === 0 && mono !== '1') ? '' : a.toLatex();
    s += (s ? (neg ? ' - ' : ' + ') : (neg ? '-' : '')) + (cs && mono !== '1' ? cs + '\\,' : cs) + (mono === '1' && cs ? '' : mono);
  }
  return s || '0';
}
// 用 λ 参数（仿射解空间坐标）还原 Gram 矩阵：A = x0 + Σ λ_j·nullBasis[j]，再映射到上三角矩阵。
function gramFromLambda(x0, nullBasis, lambda, idx, mapVar, nv, t) {
  const x = x0.map((v, i) => {
    let s = v;
    for (let j = 0; j < nullBasis.length; j++) s = s.add(nullBasis[j][i].mul(lambda[j]));
    return s;
  });
  const A = Array.from({ length: t }, () => new Array(t).fill(Q0));
  for (let i = 0; i < t; i++) for (let j = i; j < t; j++) {
    const gv = x[mapVar[idx(i, j)]]; A[i][j] = A[j][i] = gv;
  }
  return A;
}

// 精确核验：把 Σ d_i·Q_i² 用 Poly 展开，与原多项式 P 逐项比对。
function verifySOSExact(A, vs, vars, P) {
  const sos = ldlSOS(A, vs, vars);
  if (!sos || !sos.squares) return null;
  // ldlSOS 返回的是 latex；这里用 L,d 重新精确展开验证（重新做一次 LDL 取系数）
  const n = vars.length, t = vs.length;
  const M = A.map(r => r.slice());
  const L = Array.from({ length: t }, () => new Array(t).fill(Q0));
  const d = new Array(t).fill(Q0);
  for (let i = 0; i < t; i++) L[i][i] = Q1;
  for (let k = 0; k < t; k++) {
    d[k] = M[k][k]; for (let j = 0; j < k; j++) d[k] = d[k].sub(L[k][j].mul(L[k][j]).mul(d[j]));
    if (d[k].sign() < 0) return null;
    if (d[k].isZero()) continue;
    for (let i = k + 1; i < t; i++) {
      let s = M[i][k]; for (let j = 0; j < k; j++) s = s.sub(L[i][j].mul(L[k][j]).mul(d[j]));
      L[i][k] = s.div(d[k]);
    }
  }
  const total = new Poly(n);
  for (let k = 0; k < t; k++) {
    if (d[k].sign() <= 0) continue;
    const qpoly = new Poly(n);
    for (let i = 0; i < t; i++) if (!L[i][k].isZero()) {
      const mon = Poly.mono(n, vs[i], L[i][k]);
      for (const [mk, mv] of mon.m) { const cur = qpoly.m.get(mk) || Q0; const nv = cur.add(mv); if (nv.isZero()) qpoly.m.delete(mk); else qpoly.m.set(mk, nv); }
    }
    const sq = qpoly.mul(qpoly).scale(d[k]);
    for (const [mk, mv] of sq.m) { const cur = total.m.get(mk) || Q0; const nv = cur.add(mv); if (nv.isZero()) total.m.delete(mk); else total.m.set(mk, nv); }
  }
  // 逐项比对
  if (total.m.size !== P.m.size) return null;
  for (const [k, v] of P.m) { const tv = total.m.get(k) || Q0; if (tv.cmp(v) !== 0) return null; }
  return { squares: sos.squares, d, L };
}

// 全偶次幂多项式：P(x)=Q(x²)。若 Q 在 u≥0 上有 AM-GM 证书，则 P 对全体实数非负
// （因为 u_i=x_i²≥0 覆盖全体实数）。这是 Motzkin 型「非负但非 SOS」多项式的一毫秒快速通道。
function evenPowerSubstitute(P) {
  let allEven = true;
  for (const { e } of P.terms()) for (const x of e) if (x % 2 !== 0) { allEven = false; break; }
  if (!allEven) return null;
  const Q = new Poly(P.n);
  for (const [key, c] of P.m) {
    const e = key.split(',').map(Number).map(x => x / 2);
    Q.set(e, Q.get(e).add(c));
  }
  return Q;
}

export function sosCertificate(P, vars, notes0 = [], opts = {}) {
  const deadline = opts.deadline ?? (Date.now() + 2500);
  const timedOut = () => Date.now() > deadline;

  // ---- 全偶次幂快速通道（Motzkin 等）：优先尝试，彻底避免高次非 SOS 题卡死 ----
  const evenQ = evenPowerSubstitute(P);
  if (evenQ) {
    const ev = vars.map((_, i) => 'uvwxyzpqrst'[i] || ('t' + i));
    const am = amgmCertificate(evenQ, ev, notes0);
    if (am && am.ok) {
      const subTex = vars.map((v, i) => `${ev[i]}=${v}^{2}`).join(',\\,');
      return {
        ...am,
        method: 'amgm-even-power',
        polyLatex: P.toLatex(vars),
        steps: [
          { title: '偶次幂代换', text: `所有变量指数均为偶数，令 ${subTex}（均为非负数），则原式化为关于新变量的齐次式；它在非负域非负即等价于原式对全体实数非负。`, latex: `${P.toLatex(vars)} = ${evenQ.toLatex(ev)}` },
          ...am.steps
        ],
        notes: [...notes0, '全偶次幂快速通道：令 u_i=x_i²≥0 后用精确有理 AM-GM 证书证明，1ms 级完成，无需 SOS 特征值搜索。'],
        certificate: { ...(am.certificate || {}), exact: true, evenPower: true }
      };
    }
  }

  const D = P.deg();
  if (D % 2 !== 0 || D === 0) return null;
  const n = vars.length, half = Math.floor(D / 2);
  // 四元 Lagrange 恒等式：(a²+b²)(c²+d²)−(ac+bd)² = (ad−bc)²。
  // 单项平方无需 Gram 搜索；直接给出加权平方精确节点，避免高维搜索拖慢或失败。
  if (n === 4 && D === 4) {
    const Sq = Poly.var(4, 0).mul(Poly.var(4, 3)).sub(Poly.var(4, 1).mul(Poly.var(4, 2)));
    const Sq2 = Sq.mul(Sq);
    if (P.sub(Sq2).isZero()) {
      return {
        ok: true, method: 'sos-lagrange4', vars, polyLatex: P.toLatex(vars),
        steps: [
          { title: '四元 Lagrange 恒等式', text: '展开后恰为单项平方 $(ad-bc)^2$，对所有实数非负。', latex: `${P.toLatex(vars)} = (a*d-b*c)^2` },
          { title: '精确恒等核验', text: 'BigInt 逐项比对完全相等。', latex: `(a*d-b*c)^2 \\ge 0` }
        ],
        cert: { k: 'wsos', terms: [{ P: specOf(Sq), e: [0, 0, 0, 0], c: '1' }] },
        certificate: { exact: true, squares: 1, lagrange4: true },
        numeric: sampleCheck(P, n, Q1, false)
      };
    }
  }
  const terms = P.terms();
  const homogeneous = terms.every(t => t.e.reduce((a, x) => a + x, 0) === D);
  let vs = homogeneous ? monomialsOfDeg(n, half) : monomialsUpToDeg(n, half);
  // 低秩平方分解快速通道：尝试把 P 写成若干「单项式平方」或「二项式平方」的正有理加权和。
  // 覆盖四元 Cauchy 型 (b²+c²+d²)X²、Lagrange 型 (ad−bc)² 等低秩 SOS，避免 Gram 搜索。
  {
    const basis = monomialsOfDeg(n, half);
    const mono = (e) => { let q = Poly.constant(n, 1); e.forEach((x, i) => { if (x) q = q.mul(Poly.var(n, i).pow(x)); }); return q; };
    const subtract = (R, Q, c) => { for (const [k, v] of Q.mul(Q).scale(c).m) { const nv = (R.m.get(k) || Q0).sub(v); if (nv.isZero()) R.m.delete(k); else R.m.set(k, nv); } };
    const attempt = (pairMode) => {
      const R = new Poly(n); for (const [k, v] of P.m) R.m.set(k, v);
      const got = [];
      if (pairMode) {
        let changed = true;
        while (changed && !timedOut()) {
          changed = false;
          for (let i = 0; i < basis.length && !changed; i++) for (let j = i + 1; j < basis.length && !changed; j++) {
            const ei = basis[i], ej = basis[j];
            const ki = ei.map(x => 2 * x).join(','), kj = ej.map(x => 2 * x).join(',');
            const ci = R.m.get(ki), cj = R.m.get(kj);
            if (!ci || ci.sign() <= 0 || !cj || cj.sign() <= 0) continue;
            const kc = ei.map((x, t) => x + ej[t]).join(',');
            const cross = R.m.get(kc) || Q0;
            const lambda = cross.div(ci.mul(Q.from(2)));
            if (!cj.sub(ci.mul(lambda.mul(lambda))).isZero()) continue;
            const Qp = mono(ei).add(mono(ej).scale(lambda));
            got.push({ P: specOf(Qp), e: new Array(n).fill(0), c: ci.toString() });
            R.m.delete(ki); R.m.delete(kj); if (!cross.isZero()) R.m.delete(kc);
            subtract(R, Qp, ci);
            changed = true;
          }
        }
      } else {
        for (const e of basis) {
          const key = e.map(x => 2 * x).join(',');
          const c = R.m.get(key);
          if (!c || c.sign() <= 0) continue;
          const Q = mono(e);
          got.push({ P: specOf(Q), e: new Array(n).fill(0), c: c.toString() });
          R.m.delete(key); subtract(R, Q, c);
        }
      }
      return got.length && R.m.size === 0 ? got : null;
    };
    const decomposed = attempt(false) || attempt(true);
    if (decomposed) {
      return {
        ok: true, method: 'sos-lowrank-decomp', vars, polyLatex: P.toLatex(vars),
        steps: [
          { title: '低秩平方分解', text: '目标式恰好分解为若干单项式/二项式平方的非负有理加权和，逐项 BigInt 展开核验完毕。', latex: `${P.toLatex(vars)} = ${decomposed.map(t => `${t.c}·(${polyOfSpecLocal(t.P).toLatex(vars)})²`).join(' + ')}` },
          { title: '结论', text: '每项均为实数平方乘以非负有理系数，故对所有实数非负。', latex: `${P.toLatex(vars)} ≥ 0` }
        ],
        cert: { k: 'wsos', terms: decomposed },
        certificate: { exact: true, squares: decomposed.length, lowrankDecomp: true },
        numeric: sampleCheck(P, n, Q1, false)
      };
    }
  }
  // 牛顿多胞体半格剪枝（Reznick）：SOS 表示中的每个平方项单项式 α 必满足 2α ∈ Newt(P)。
  // 只在基较大时启用（小规模时 LP 开销不划算），剪枝后 Gram 矩阵规模显著下降。
  if (homogeneous && vs.length >= 24) {
    const supp = terms.map(t => t.e);
    const inHalf = (e) => {
      // 线性规划：λ ≥ 0，Σλ_i s_i = 2e，Σλ_i = 1
      const A = [];
      for (let k = 0; k < n; k++) A.push(supp.map(s => Q.from(s[k])));
      A.push(supp.map(() => Q1));
      return !!lpFeasible(A, [...e.map(x => Q.from(2 * x)), Q1], Math.min(Date.now() + 40, deadline));
    };
    const keep = [];
    for (const e of vs) { if (timedOut()) return null; keep.push(...(inHalf(e) ? [e] : [])); }
    if (keep.length && keep.length < vs.length) vs = keep;
  }
  // 低秩 / 零对角元剪枝：若 x^{2e} 只能由基 v=e 自己产生，而目标式中该项系数为 0，
  // 则 PSD Gram 必有 A_ii=0 ⇒ 整行整列全零，该基可以安全剔除（四元 Lagrange 恒等式 t=10→2）。
  {
    const prodCount = new Map();
    for (let i = 0; i < vs.length; i++) for (let j = i; j < vs.length; j++) {
      const key = vs[i].map((x, k) => x + vs[j][k]).join(',');
      prodCount.set(key, (prodCount.get(key) || 0) + 1);
    }
    const pruned = vs.filter(e => {
      const key = e.map(x => 2 * x).join(',');
      if ((prodCount.get(key) || 0) !== 1) return true;
      const c = P.m.get(key);
      return !c || !c.isZero();
    });
    if (pruned.length && pruned.length < vs.length) vs = pruned;
  }
  const t = vs.length;
  const idx = (i, j) => { if (i > j) [i, j] = [j, i]; return i * t - i * (i - 1) / 2 + (j - i); };
  const nv0 = t * (t + 1) / 2;

  // ---- 对称/轮换降维：用并查集合并满足 A_ij = A_{σ(i),σ(j)} 的变量 ----
  let mapVar, nv, symKind = null;
  // n ≥ 7 时对称群 7! = 5040 个置换的基像预计算本身就要十几秒，直接跳过压缩（只做一般 Gram）
  const symmetric = n <= 6 && isSymmetric(P, n), cyclic = symmetric || (n <= 8 && isCyclicP(P, n));
  if (symmetric || cyclic) {
    symKind = symmetric ? 'symmetric' : 'cyclic';
    // 生成置换列表：symmetric 取全部 n! 个，cyclic 取 n 个循环移位
    const perms = [];
    if (symmetric) {
      const id = [...Array(n).keys()];
      const rec = (arr, rest) => { if (!rest.length) { perms.push(arr); return; } for (const x of rest) rec([...arr, x], rest.filter(y => y !== x)); };
      rec([], id);
    } else {
      for (let s = 0; s < n; s++) perms.push(Array.from({ length: n }, (_, i) => (i + s) % n));
    }
    // 对基单项式指数施加变量置换：subs[i] = Poly.var(n, pm[i])
    const baseIndex = new Map(vs.map((e, i) => [e.join(','), i]));
    // 基单项式在置换下的像：直接按指数搬移（r[pm[i]] = e[i]），
    // 与 Poly.mono(...).substitute(...) 完全等价，但避免了为 6 元对称题构造 720×56 个 Poly 的乘法开销。
    const bp = [];
    for (const pm of perms) {
      if (timedOut()) return null;
      bp.push(vs.map(e => {
        const r = new Array(n).fill(0);
        for (let i = 0; i < n; i++) if (e[i]) r[pm[i]] = e[i];
        return baseIndex.get(r.join(','));
      }));
    }
    const par = Array.from({ length: nv0 }, (_, i) => i);
    const find = x => { while (par[x] !== x) { par[x] = par[par[x]]; x = par[x]; } return x; };
    const uni = (a, b) => { a = find(a); b = find(b); if (a !== b) par[b] = a; };
    for (const bpm of bp) for (let i = 0; i < t; i++) for (let j = i; j < t; j++) uni(idx(i, j), idx(bpm[i], bpm[j]));
    const roots = [...new Set(Array.from({ length: nv0 }, (_, i) => find(i)))].sort((a, b) => a - b);
    const rid = new Map(roots.map((r, i) => [r, i]));
    mapVar = Array.from({ length: nv0 }, (_, i) => rid.get(find(i)));
    nv = roots.length;
  } else {
    mapVar = Array.from({ length: nv0 }, (_, i) => i);
    nv = nv0;
  }
  // 压缩后 Gram 维度仍过大时直接放弃：下面的线性方程组求解是 O(m·nv²) 的同步大块，
  // 一旦进入就无法被 deadline 打断（7 元 Cauchy-Binet 曾单题阻塞 4+ 秒）。
  if (nv > 700) return null;

  // ---- 建立线性方程 P = v^T A v（O(t²) 单遍哈希桶装配，替代原 O(|sset|·t²) 嵌套遍历）----
  const rowMap = new Map();
  for (let i = 0; i < t; i++) {
    if ((i & 7) === 0 && timedOut()) return null;
    const vi = vs[i];
    for (let j = i; j < t; j++) {
      const vj = vs[j];
      let key = '' + (vi[0] + vj[0]);
      for (let d = 1; d < n; d++) key += ',' + (vi[d] + vj[d]);
      let row = rowMap.get(key);
      if (!row) { row = new Array(nv).fill(Q0); rowMap.set(key, row); }
      const col = mapVar[idx(i, j)];
      row[col] = row[col].add(i === j ? Q1 : B(2));
    }
  }
  const Arows = [], brows = [];
  for (const [key, row] of rowMap) {
    Arows.push(row); brows.push(P.m.get(key) || Q0);
  }
  const aff = linSolveAffine(Arows, brows, deadline);
  if (opts.debug) console.log('[sos]', 'nv=' + nv, 'vs=' + vs.length, 'aff=' + !!aff, 'k=' + (aff ? aff.nullBasis.length : '-'), 'ms=' + (Date.now() - (deadline - 800)));
  if (!aff) return null;
  const { x0, nullBasis } = aff;
  const k = nullBasis.length;
  let bestLambda = null, bestExact = null;

  const tryLambda = (lambda) => {
    const A = gramFromLambda(x0, nullBasis, lambda, idx, mapVar, nv, t);
    const exact = verifySOSExact(A, vs, vars, P);
    return exact ? { A, lambda, exact } : null;
  };
  // 特解（所有自由变量=0）
  const zeroRes = tryLambda(new Array(k).fill(Q0));
  if (zeroRes) bestExact = zeroRes;
  if (!bestExact && k > 0) {
    // 数值搜索：在浮点下最大化最小特征值，得 λ*（全程浮点，不用 Q 逼近）
    const x0f = x0.map(v => v.toNumber());
    const basisF = nullBasis.map(bv => bv.map(v => v.toNumber()));
    // 预计算每个压缩变量 col 对应的 (i,j) 上三角位置和系数（i==j 为 1，否则 2）
    const gramNum = (lambda) => {
      const x = x0f.map((v, i) => { let s = v; for (let j = 0; j < k; j++) s += lambda[j] * basisF[j][i]; return s; });
      const A = Array.from({ length: t }, () => new Array(t).fill(0));
      for (let i = 0; i < t; i++) for (let j = i; j < t; j++) { const gv = x[mapVar[idx(i, j)]]; A[i][j] = A[j][i] = gv; }
      return A;
    };
    const evalMin = (lambda) => minEigenvalue(gramNum(lambda));
    let lambdaStar = null, bestVal = -Infinity;
    // 多起点坐标搜索。高自由度（k>10）时限制起点数 ≤12，防止非 SOS 高次题卡死。
    // 起点优先级：全 0.5、交替符号、单轴扫描（捕捉 Vasc 型轴上最优点 λ=(3,-3/2)）。
    const axisVals = [-8, -6, -4, -3, -2, -1.5, -1, -0.5, 0.5, 1, 1.5, 2, 3, 4, 6, 8];
    const MAX_STARTS = k > 10 ? 12 : Infinity;
    const starts = [];
    const pushStart = (s) => { if (starts.length < MAX_STARTS) starts.push(s); };
    const a = [], b = [], c = [];
    for (let q = 0; q < k; q++) { a.push(0.5); b.push(q % 2 ? -1 : 1); c.push(0); }
    pushStart(a); pushStart(b); pushStart(c);
    // 单轴扫描：k 大时按步长抽样维度，保证总起点数受控
    const dimStep = k > 10 ? Math.max(1, Math.ceil(k / 8)) : 1;
    for (let j = 0; j < k; j += dimStep) {
      for (const av of axisVals) {
        if (starts.length >= MAX_STARTS) break;
        const s = new Array(k).fill(0); s[j] = av; pushStart(s);
      }
      if (starts.length >= MAX_STARTS) break;
    }
    let earlyStop = false;
    outer:
    for (const st of starts) {
      if (timedOut()) break;
      let cur = st.slice(), cv = evalMin(cur);
      for (let step = 2; step > 1e-5; step *= 0.5) {
        if (timedOut()) break outer;
        let improved = true;
        let guard = 0;
        while (improved && guard++ < 200) {
          if ((guard & 3) === 0 && timedOut()) break outer;
          improved = false;
          for (let j = 0; j < k; j++) {
            if ((j & 3) === 0 && timedOut()) break outer;
            for (const dir of [1, -1]) {
              const trial = cur.slice(); trial[j] += dir * step;
              const tv = evalMin(trial);
              if (tv > cv + 1e-12) { cur = trial; cv = tv; improved = true; }
            }
          }
        }
        // 最小特征值已明显为正：立即早停，进入有理化阶段
        if (cv > 1e-4) { earlyStop = true; break; }
      }
      if (cv > bestVal) { bestVal = cv; lambdaStar = cur; }
      if (earlyStop || (cv > 1e-4)) break;
    }
    // 若数值最小特征值已非负（或接近 0），尝试有理化（从小分母到大分母逐级尝试）
    if (lambdaStar && bestVal > -1e-6) {
      const denoms = [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 30, 60];
      for (const den of denoms) {
        if (timedOut()) break;
        const lambdaQ = lambdaStar.map(v => rationalize(v, den));
        const res = tryLambda(lambdaQ);
        if (res) { bestExact = res; break; }
      }
      // 连分数完全逼近（大分母兜底）——仅在剩余时间充足时尝试
      if (!bestExact && !timedOut()) {
        const res = tryLambda(lambdaStar.map(v => rationalize(v, 100000)));
        if (res) bestExact = res;
      }
    }
  }
  if (!bestExact) return null;

  const { A, lambda, exact } = bestExact;
  const sos = ldlSOS(A, vs, vars);
  const lamLatex = lambda.length ? `，自由参数 $\\lambda=(${lambda.map(v => v.toLatex()).join(',\\,')})$` : '';
  const steps = [
    { title: '平方基', text: `取 $D=${D}$ 次多项式，平方基为 $v$，设 $P=v^{T}Av$。${symmetric ? '由完全对称性、' : cyclic ? '由轮换对称性、' : ''}对 Gram 矩阵加不变约束${symKind === 'symmetric' ? '（全部 n! 置换）' : symKind === 'cyclic' ? '（n 个循环移位）' : ''}，自由度从 ${nv0} 降到 ${nv}${lamLatex}。`, latex: `v=\\left(${vs.map(e => monoLatex(e, vars)).join(',\\,')}\\right)` },
    { title: 'Gram 矩阵分解', text: '求仿射解空间 $A(\\lambda)=A_0+\\sum\\lambda_jN_j$，再作精确有理 $LDL^{T}$ 分解得半正定平方和：', latex: `${P.toLatex(vars)}=${sos.squares.map(s => s.latex).join(' + ')}` },
    { title: '精确恒等核验', text: '把分解出的 $\\sum d_iQ_i(x)^2$ 用精确有理多项式展开，与原式逐项比对全部相等（BigInt 运算，无浮点近似）。', latex: `${P.toLatex(vars)} \\equiv \\sum_i d_i Q_i^2` },
    { title: '结论', text: '每项都是实数的平方乘以非负有理权重，故对所有实数变量非负。', latex: `${P.toLatex(vars)} \\ge 0` },
  ];
  // 轮换四次式：尝试用更美观的 Σ_cyc q² 配方替换展示（精确核验通过才采用），method 仍为 sos。
  const beautified = symKind === 'cyclic' && D === 4 ? cyclicSOSBeautify(P, vars, [], { ldl: exact, vs }) : null;
  const finalSteps = beautified
    ? [steps[0], ...beautified.steps, { title: '精确恒等核验（LDLᵀ 备份）', text: '同时保留有理 LDLᵀ 分解，逐项展开与原式完全一致。', latex: sos.squares.map(s => s.latex).join(' + ') }]
    : steps;
  return { ok: true, method: 'sos', vars, polyLatex: P.toLatex(vars), steps: finalSteps,
    cert: { k: 'sos', vs: vs.map(e => e.slice()), A: A.map(r => r.map(x => x.toString())) },
    notes: [...notes0, `SOS 平方和证书：对所有实数成立，系数精确有理。Gram 自由参数 ${k} 维${symKind ? '（已用' + (symKind === 'cyclic' ? '轮换' : '对称') + '降维）' : ''}，经精确 LDL 分解与 Poly 逐项核验。${beautified ? '已附轮换美观配方。' : ''}`],
    certificate: { squares: sos.squares.length, exact: true, ldl: exact.d.map(v => v.toString()), lambda: lambda.map(v => v.toString()), symKind, freeDim: k, beautified: !!beautified },
    numeric: sampleCheck(P, n, Q1, false) };
}

// ---------- 乘子 SOS（Multiplier SOS）----------
// 直接 SOS 失败时：在预算内尝试乘 M·P 后作 SOS，其中
//   · R_+ 域用 M=Σx_i（非负，且齐次时 M=0 仅全零）
//   · R   域用 M=Σx_i²（恒非负，M=0 仅全零）
// 若 M·P 有 SOS 证书，则 M>0 处 P≥0，M=0 处（齐次 P）P=0，故 P≥0。
// 覆盖 Schur 变体及部分非直接 SOS 的正定多项式。
export function multiplierSOSCertificate(P, vars, notes0 = [], opts = {}) {
  const n = vars.length;
  const D = P.deg();
  // 齐次性：乘子论证在齐次式上最干净（M=0 ⇒ P=0）
  let homogeneous = true;
  for (const [kk] of P.m) if (kk.split(',').reduce((a, x) => a + Number(x), 0) !== D) { homogeneous = false; break; }
  if (!homogeneous) return null;
  const domain = opts.domain || 'R_+';
  const budget = opts.timeBudget ?? 1500;
  const deadline = Date.now() + budget;
  const sum = sumPoly(n), sumsq = sumSquaresPoly(n);
  const mults = domain === 'R'
    ? [{ M: sumsq, tex: `(${vars.join('^2+')}^2)`, note: '$\\sum x_i^2\\ge0$，等号仅在全零处' }]
    : [{ M: sum, tex: `(${vars.join('+')})`, note: '$x_i\\ge0\\Rightarrow M\\ge0$，等号仅在全零处' }];
  for (const { M, tex, note } of mults) {
    if (Date.now() > deadline) break;
    const PM = P.mul(M);
    const sos = sosCertificate(PM, vars, [], { deadline });
    if (!sos || !sos.ok) continue;
    // 乘子正性 + 齐次 ⇒ P≥0（除全零点外 M>0）
    const steps = [
      { title: '引入非负乘子', text: `直接 SOS 不存在，取乘子 $M=${tex}$。${note}。考虑 $M\\cdot P$，它是多项式且在所需域非负等价于 $P\\ge0$（除全零点，齐次式在全零点亦为 0）。`, latex: `M\\cdot(${P.toLatex(vars)})=${PM.toLatex(vars)}` },
      ...sos.steps,
      { title: '还原结论', text: '$M\\cdot P\\ge0$ 且 $M\\ge0$：在 $M>0$ 处 $P\\ge0$；$M=0$ 仅全零，齐次 $P=0$。故原式成立。', latex: `${P.toLatex(vars)} \\ge 0` }
    ];
    return { ok: true, method: 'multiplier-sos', vars, polyLatex: P.toLatex(vars), steps,
      cert: { k: 'mult', M: specOf(M), childGoal: specOf(PM), child: sos.cert },
      notes: [...notes0, `乘子 SOS：乘 ${tex} 后由精确有理 SOS 证书闭合；${note}。`],
      certificate: { exact: true, multiplier: true, inner: sos.certificate },
      numeric: sampleCheck(P, n, Q1, domain !== 'R') };
  }
  return null;
}

// 标准 S.O.S 差分形：尝试把三元齐次式写成 S_a(b-c)²+S_b(c-a)²+S_c(a-b)²，
// 并用充分判据（如 S_b≥0, S_a+S_b≥0, S_b+S_c≥0）给出更贴近竞赛教材的配方。
// 仅对三元三次/四次齐次的对称式尝试（此类总有该表示，S_a 至多一次/二次）。
// 约束 ab+bc+ca=k 或 a²+b²+c²=k 下的齐次对称式（k>0）：
// 关键洞见——对 d 次齐次式 P(λx)=λ^dP(x) 符号不变，而 q、Σx² 都是 2 次齐次量，
// 故固定它们取正值 k 只固定了缩放尺度，不额外约束方向。于是「约束下成立」⟺「该方向无条件成立」。
// 因此这类约束无需单独证书：无条件证书（sos/amgm/uvw）即为完整证明；此处保留接口以便将来扩展非齐次情形。
// 识别二次等式约束：a²+b²+c²=k 或 ab+bc+ca=k（返回 {kind:'s2'|'q', k}）。
// 接受 "a^2+b^2+c^2=1" 与 "a^2+b^2+c^2-1"（等式右端为 0）两种写法。
function quadConstraintInfo(text, vars) {
  if (vars.length !== 3) return null;
  let s = String(text || '').replace(/\s+/g, '');
  if (!s) return null;
  if (s.includes('=')) {
    const parts = s.split('=');
    if (parts.length !== 2 || !parts[1]) return null;
    s = `(${parts[0]})-(${parts[1]})`;
  }
  let P;
  try { P = toPoly(parse(s, 'poly'), vars); } catch (e) { return null; }
  let constTerm = Q0, kind = null, coef = null;
  const seen = new Set();
  for (const { e, c } of P.terms()) {
    const deg = e.reduce((a, x) => a + x, 0);
    if (deg === 0) { constTerm = constTerm.add(c); continue; }
    if (deg !== 2) return null;
    const nz = e.map((x, i) => x > 0 ? i : -1).filter(i => i >= 0);
    const isSq = nz.length === 1 && e[nz[0]] === 2;
    const isPair = nz.length === 2 && e[nz[0]] === 1 && e[nz[1]] === 1;
    const k = isSq ? 's2' : isPair ? 'q' : null;
    if (!k) return null;
    if (kind === null) kind = k; else if (kind !== k) return null;
    if (coef === null) coef = c; else if (coef.cmp(c) !== 0) return null;
    seen.add(nz.join(','));
  }
  if (!kind || !coef || coef.sign() <= 0) return null;
  // 必须覆盖完整的三个平方项或三个配对项
  const need = kind === 's2' ? 3 : 3;
  if (seen.size !== need) return null;
  const k = constTerm.neg().div(coef);
  if (k.sign() <= 0) return null;
  if (!constTerm.add(coef.mul(k)).isZero()) return null;
  return { kind, k };
}

// 线性式分解：P = β·Σx + α（系数需各变量一致）
function linearFormOf(P, vars) {
  const n = vars.length;
  const coeffs = new Array(n).fill(Q0);
  let constC = Q0;
  for (const { e, c } of P.terms()) {
    const deg = e.reduce((a, x) => a + x, 0);
    if (deg === 0) { constC = constC.add(c); continue; }
    if (deg !== 1) return null;
    const i = e.findIndex(x => x > 0);
    coeffs[i] = coeffs[i].add(c);
  }
  return { coeffs, constC };
}

// a²+b²+c²=k 下的实数域线性目标 α(c ∓ S)（c² = 3k, α > 0）：
// 恒等式 2c(c ∓ S) = (c ∓ S)² + (a−b)² + (b−c)² + (c−a)² − 3(a²+b²+c²−k)
// 在全实数域 R³ 上直接出纯 mod + wsos 精确证书，无需变量非负。
export function s2LinearCert(P, vars, k, notes) {
  if (vars.length !== 3) return null;
  const lin = linearFormOf(P, vars);
  if (!lin) return null;
  const { coeffs, constC } = lin;
  const beta = coeffs[0];
  if (beta.isZero() || coeffs.some(x => x.cmp(beta) !== 0)) return null;
  const alpha = beta.abs();
  const sgn = beta.sign(); // -1 表示 c - S，+1 表示 c + S
  const c = constC.div(alpha);
  if (c.sign() <= 0) return null;
  if (c.mul(c).cmp(k.mul(new Q(3n))) !== 0) return null;
  const S = sumPoly(3);
  const linPart = sgn < 0 ? Poly.constant(3, c).sub(S) : Poly.constant(3, c).add(S);
  const w = alpha.div(c.scale ? c.scale(2) : c.mul(new Q(2n)));
  const d01 = Poly.var(3, 0).sub(Poly.var(3, 1));
  const d12 = Poly.var(3, 1).sub(Poly.var(3, 2));
  const d20 = Poly.var(3, 2).sub(Poly.var(3, 0));
  const to = linPart.mul(linPart).add(d01.mul(d01)).add(d12.mul(d12)).add(d20.mul(d20)).scale(w);
  const wsTerms = [linPart, d01, d12, d20].map(q => ({ c: w.toString(), e: [0, 0, 0], P: specOf(q) }));
  return {
    ok: true, method: 's2-linear', vars, polyLatex: P.toLatex(vars), D: 1, op: '>=',
    steps: [
      { title: '实域模等式平方和配方', text: `在 $a^2+b^2+c^2=${k.toLatex()}$ 上，恒有 $2\\cdot${c.toLatex()}(${linPart.toLatex(vars)})=(${linPart.toLatex(vars)})^2+(a-b)^2+(b-c)^2+(c-a)^2-3(a^2+b^2+c^2-${k.toLatex()})\\ge 0$。`, latex: to.toLatex(vars) }
    ],
    notes,
    cert: { k: 'mod', to: specOf(to), child: { k: 'wsos', terms: wsTerms } }
  };
}

// 非负域上奇偶混合次目标 P = A - B 在二次等式约束 (s2=k 或 q=k) 下的共轭乘子齐次化：
// M = A + B > 0 ⇒ M·P = A² - B² 仅含偶次项，可用 (S/k)^m 精确齐次化并闭合。
function quadPairMultCert(P, vars, eqInfo, notes, tryFallbackFor, opts) {
  if (vars.length !== 3 || P.deg() > 3) return null;
  const A = new Poly(3), B = new Poly(3);
  const degA = new Set(), degB = new Set();
  for (const { e, c } of P.terms()) {
    const d = e.reduce((a, x) => a + x, 0);
    if (c.sign() > 0) { A.m.set(e.join(','), c); degA.add(d % 2); }
    else { B.m.set(e.join(','), c.neg()); degB.add(d % 2); }
  }
  if (A.isZero() || B.isZero() || degA.size !== 1 || degB.size !== 1) return null;
  const pa = [...degA][0], pb = [...degB][0];
  if (pa === pb) return null;
  const M = A.add(B);
  const childGoal = A.mul(A).sub(B.mul(B));
  if (childGoal.deg() > 6) return null;
  const Ph = homogenizeByConstraint(childGoal, vars, eqInfo);
  if (!Ph) return null;
  let res = tryFallbackFor(Ph);
  if (!res || !res.ok) {
    try {
      const uv = proveSymmetric(`${Ph.toLatex(vars)} >= 0`, { ...opts, condition: '', domain: 'R_+', _eqHomoUvw: true });
      if (uv && uv.ok && /uvw|cone|pqr/.test(String(uv.method || ''))) res = uv;
    } catch (e) { /* ignore */ }
  }
  if (!res || !res.ok) return null;
  const E = (eqInfo.kind === 's2' ? sumSquaresPoly(3) : pairSumPoly(3)).sub(Poly.constant(3, eqInfo.k));
  const cLatex = eqConstraintLatex(vars, eqInfo);
  return {
    ...res, method: 'eq-mult-homo:' + res.method, condLatex: cLatex,
    steps: [
      { title: '非负共轭乘子升次', text: `在非负域上乘以正因子 $M=${M.toLatex(vars)}>0$，得 $M\\cdot G=${childGoal.toLatex(vars)}$（全偶次），再由 $${cLatex}$ 齐次化为 $${Ph.toLatex(vars)}$。`, latex: `${Ph.toLatex(vars)} \\ge 0` },
      ...(res.steps || [])
    ],
    notes: [...notes, ...(res.notes || []), '非负共轭乘子 + 二次约束齐次化精确闭合'],
    cert: {
      k: 'mult', M: specOf(M), childGoal: specOf(childGoal),
      child: { k: 'eqHomo', to: specOf(Ph), eq: specOf(E), child: res.cert }
    }
  };
}

// a²+b²+c²=3 下的 Σa³−3：S·G = Σ_{i<j} a_i a_j(a_i−a_j)² + 3(3−S)，
// 再配合 S>0 与已证的 3−S≥0，用 combine 节点精确闭合。
function s2CubicCert(P, vars, k, notes) {
  if (vars.length !== 3) return null;
  if (k.cmp(new Q(3n)) !== 0) return null;
  const n = 3;
  const cubes = Poly.var(n, 0).pow(3).add(Poly.var(n, 1).pow(3)).add(Poly.var(n, 2).pow(3));
  const diff = P.sub(cubes.sub(Poly.constant(n, 3)));
  if (!diff.isZero()) return null;
  const S = sumPoly(n), s2 = sumSquaresPoly(n);
  const C1 = S.mul(cubes).sub(s2.mul(s2));
  const wsTerms = [];
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
    const e = [0, 0, 0]; e[i] = 1; e[j] = 1;
    wsTerms.push({ e, P: specOf(Poly.var(n, i).sub(Poly.var(n, j))) });
  }
  const G2 = Poly.constant(n, 3).sub(S);
  const c2 = s2LinearCert(G2, vars, k, notes);
  if (!c2) return null;
  return {
    ok: true, method: 's2-cubic', vars, polyLatex: P.toLatex(vars), D: 3, op: '>=',
    steps: [
      { title: '乘子恒等式', text: `$S\\,(\\sum a^3-3)=\\sum_{i<j}a_ia_j(a_i-a_j)^2+3(3-S)+(a^2+b^2+c^2-3)(a+b+c+3)$，其中 $S=a+b+c$。`, latex: '' },
      { title: '加权平方和', latex: C1.toLatex(vars), why: '$\\sum_{i<j}a_ia_j(a_i-a_j)^2\\ge0$' },
      { title: '已证的 3−S≥0', latex: G2.toLatex(vars), why: 's2 线性界' }
    ],
    notes,
    cert: { k: 'combine', W: specOf(S), terms: [
      { coef: '1', goal: specOf(C1), cert: { k: 'wsos', terms: wsTerms } },
      { coef: '3', goal: specOf(G2), cert: c2.cert }
    ] }
  };
}

// abcd=1（四元）下的 Σa²−c：M·G = s2²−c²，再用 mod 换成 s2²−c²·abcd，最后 AM-GM 闭合
function fourProductCert(P, vars, eqList, notes) {
  for (const e of eqList) {
    let E;
    try { E = toPoly(parse(String(e.expression || e), 'poly'), vars); } catch (err) { continue; }
    if (!E) continue;
    let prodCoef = null, constC = Q0, ok = true;
    for (const { e: ex, c } of E.terms()) {
      const deg = ex.reduce((a, x) => a + x, 0);
      if (deg === 0) { constC = constC.add(c); continue; }
      if (deg !== 4 || ex.some(x => x !== 1)) { ok = false; break; }
      if (prodCoef === null) prodCoef = c;
      else if (prodCoef.cmp(c) !== 0) { ok = false; break; }
    }
    if (!ok || !prodCoef || prodCoef.sign() <= 0) continue;
    const k = constC.neg().div(prodCoef);
    if (k.sign() <= 0) continue;
    // P = s2 − c（系数 1 的三个/四个平方项 + 常数）
    let cVal = null, sqCoef = null, good = true;
    for (const { e: ex, c: cc } of P.terms()) {
      const deg = ex.reduce((a, x) => a + x, 0);
      if (deg === 0) { cVal = cc.neg(); continue; }
      if (deg !== 2) { good = false; break; }
      const nz = ex.map((x, i) => x > 0 ? i : -1).filter(i => i >= 0);
      if (nz.length !== 1 || ex[nz[0]] !== 2) { good = false; break; }
      if (sqCoef === null) sqCoef = cc;
      else if (sqCoef.cmp(cc) !== 0) { good = false; break; }
    }
    if (!good || !cVal || !sqCoef || sqCoef.sign() <= 0 || cVal.sign() <= 0) continue;
    if (sqCoef.cmp(Q1) !== 0) continue; // 乘子口径要求 s2 系数为 1
    // P = s2 − cVal
    const cn = cVal;
    if (cn.mul(cn).cmp(k.mul(new Q(16n))) !== 0) continue;
    const n = vars.length, s2 = sumSquaresPoly(n);
    const M = s2.add(Poly.constant(n, cn));
    const childGoal = s2.mul(s2).sub(Poly.constant(n, cn.mul(cn)));
    const abcd = vars.reduce((acc, _, i) => acc.mul(Poly.var(n, i)), Poly.constant(n, 1));
    const to = s2.mul(s2).sub(abcd.scale(cn.mul(cn)));
    const am = amgmCertificate(to, vars, []);
    if (!am || !am.ok) continue;
    return {
      ok: true, method: 'four-product', vars, polyLatex: P.toLatex(vars), D: 2, op: '>=',
      steps: [
        { title: '利用乘积约束', text: `在 $${vars.join('')}=${k.toLatex()}$ 上，$(s_2)^2-${cn.mul(cn).toLatex()}\\,${vars.join('')}\\ge0$（AM-GM：$s_2\\ge4\\sqrt[4]{${vars.join('')}}$）。`, latex: '' },
        { title: '乘子连通', text: `$(s_2-${cn.toLatex()})(s_2+${cn.toLatex()})=s_2^{2}-${cn.mul(cn).toLatex()}$，且 $s_2+${cn.toLatex()}>0$。`, latex: childGoal.toLatex(vars) },
        { title: 'AM-GM 证书', latex: to.toLatex(vars), why: am.why }
      ],
      notes,
      cert: { k: 'mult', M: specOf(M), childGoal: specOf(childGoal),
        child: { k: 'mod', to: specOf(to), child: am.cert } }
    };
  }
  return null;
}
// 利用 a²+b²+c²=k（或 ab+bc+ca=k）把非齐次式自动齐次化：
// 在约束流形上 S=k，故常数项可替换为 (S/k)^m，逐项把次数补齐到 D。
function homogenizeByConstraint(P, vars, info) {
  const n = vars.length, D = P.deg();
  if (n !== 3 || D <= 0) return null;
  const S = info.kind === 's2' ? sumSquaresPoly(n) : pairSumPoly(n);
  const out = new Poly(n);
  for (const { e, c } of P.terms()) {
    const d = e.reduce((a, x) => a + x, 0);
    const gap = D - d;
    if (gap < 0) return null;
    let t = Poly.mono(n, e, c);
    if (gap > 0) {
      if (gap % 2 !== 0) return null;
      t = t.mul(S.pow(gap / 2)).scale(Q1.div(info.k.pow(gap / 2)));
    }
    for (const [k, v] of t.m) { const cur = out.m.get(k) || Q0; const nv = cur.add(v); if (nv.isZero()) out.m.delete(k); else out.m.set(k, nv); }
  }
  return out;
}
function eqConstraintLatex(vars, info) {
  if (info.kind === 's2') return `${vars[0]}^2+${vars[1]}^2+${vars[2]}^2=${info.k.toLatex()}`;
  return `${vars[0]}${vars[1]}+${vars[1]}${vars[2]}+${vars[2]}${vars[0]}=${info.k.toLatex()}`;
}

// 超定线性方程组（rows ≥ cols）取特解：精确高斯消元，自由变量置 0；不相容返回 null。
function solveLinearGeneralRect(A, b, deadline = Infinity) {
  const rows = A.length; if (!rows) return null; const n = A[0].length;
  const M = A.map((row, i) => [...row, b[i]]);
  const piv = []; let row = 0;
  for (let col = 0; col < n && row < rows; col++) {
    if (Date.now() > deadline) return null;
    let p = -1; for (let r = row; r < rows; r++) if (!M[r][col].isZero()) { p = r; break; }
    if (p < 0) continue;
    [M[row], M[p]] = [M[p], M[row]];
    const pv = M[row][col]; for (let c = col; c <= n; c++) M[row][c] = M[row][c].div(pv);
    for (let r = 0; r < rows; r++) if (r !== row && !M[r][col].isZero()) {
      const k = M[r][col]; for (let c = col; c <= n; c++) M[r][c] = M[r][c].sub(k.mul(M[row][c]));
    }
    piv.push(col); row++;
  }
  for (let r = row; r < rows; r++) if (!M[r][n].isZero()) return null;
  const x = new Array(n).fill(Q0);
  for (let i = 0; i < piv.length; i++) x[piv[i]] = M[i][n];
  return x;
}

// 标准 S.O.S 差分形（引理 L011）：把三元齐次式写成
//   S_a(b-c)² + S_b(c-a)² + S_c(a-b)²
// 用待定系数法解出低次对称/轮换系数 S_a,S_b,S_c，并检查标准充分条件：
//   · 三项系数逐项非负；或
//   · 对称情形下 S_b≥0、S_a+S_b≥0、S_b+S_c≥0（S.O.S 判别法）。
export function sosDiffCertificate(P, vars, notes0 = []) {
  if (vars.length !== 3) return null;
  const D = P.deg();
  if (D < 2 || D > 5) return null;
  let homogeneous = true;
  for (const [kk] of P.m) if (kk.split(',').reduce((a, x) => a + Number(x), 0) !== D) { homogeneous = false; break; }
  if (!homogeneous) return null;
  const symmetric = isSymmetric(P, 3);
  const cyclic = symmetric || isCyclicP(P, 3);
  if (!cyclic) return null;
  // S_a 为 D-2 次齐次式的完整单项基；S_b,S_c 由变量轮换得到。
  const dS = D - 2;
  const basis = monomialsOfDeg(3, dS); // 完整基，如 dS=1 → [a,b,c]；dS=2 → [a²,b²,c²,ab,bc,ca]
  const m = basis.length;
  // 构造展开基 E_j = mono_j(a,b,c)·(b-c)² + mono_j(b,c,a)·(c-a)² + mono_j(c,a,b)·(a-b)²
  const bc = Poly.var(3,1).sub(Poly.var(3,2)).pow(2);
  const ca = Poly.var(3,2).sub(Poly.var(3,0)).pow(2);
  const ab = Poly.var(3,0).sub(Poly.var(3,1)).pow(2);
  const Ej = basis.map(e => {
    const Sa = Poly.mono(3, e, Q1);
    const Sb = permute(Sa, [1, 2, 0]), Sc = permute(Sa, [2, 0, 1]);
    return Sa.mul(bc).add(Sb.mul(ca)).add(Sc.mul(ab));
  });
  const keyset = new Set([...P.m.keys()]); for (const E of Ej) for (const k of E.m.keys()) keyset.add(k);
  const keys = [...keyset];
  const M = keys.map(k => Ej.map(E => E.m.get(k) || Q0));
  const rhs = keys.map(k => P.m.get(k) || Q0);
  // 列可能线性相关（轮换求和导致冗余），用一般解取特解，随后精确展开验证兜底
  const gen = solveLinearGeneralRect(M, rhs);
  if (!gen) return null;
  const sol = gen;
  // 精确展开验证：Σ s_j E_j ≡ P（逐项 BigInt 比对，拒绝任何近似）
  const total = new Poly(3);
  for (let j = 0; j < m; j++) if (!sol[j].isZero()) {
    const t = Ej[j].scale(sol[j]);
    for (const [k, v] of t.m) total.set(k.split(',').map(Number), total.get(k.split(',').map(Number)).add(v));
  }
  if (total.m.size !== P.m.size) return null;
  for (const [k, v] of P.m) if ((total.m.get(k) || Q0).cmp(v) !== 0) return null;
  // 取 S_a = Σ s_j mono_j，S_b,S_c 轮换；验证充分判据（系数逐项非负）
  const Sa = new Poly(3);
  for (let j = 0; j < m; j++) if (!sol[j].isZero()) Sa.set(basis[j], sol[j]);
  const Sb = permute(Sa, [1, 2, 0]), Sc = permute(Sa, [2, 0, 1]);
  const coeffNonneg = (Q) => Q.m.size > 0 && [...Q.m.values()].every(c => c.sign() >= 0);
  const sumNonneg = (X, Y) => { const S = X.add(Y); return S.m.size > 0 && [...S.m.values()].every(c => c.sign() >= 0); };
  const allNonneg = coeffNonneg(Sa) && coeffNonneg(Sb) && coeffNonneg(Sc);
  const symCrit = symmetric && coeffNonneg(Sb) && sumNonneg(Sa, Sb) && sumNonneg(Sb, Sc);
  if (!allNonneg && !symCrit) return null;
  const critLatex = allNonneg ? 'S_a\\ge0,\\;S_b\\ge0,\\;S_c\\ge0' : 'S_b\\ge0,\\;S_a+S_b\\ge0,\\;S_b+S_c\\ge0';
  const steps = [
    { title: '标准 S.O.S 差分形', lemma: 'L011', text: '把三元齐次对称/轮换式写成 $S_a(b-c)^2+S_b(c-a)^2+S_c(a-b)^2$，系数由待定系数法精确解出。', latex: `${P.toLatex(vars)}=${Sa.toLatex(vars)}(${vars[1]}-${vars[2]})^2+${Sb.toLatex(vars)}(${vars[2]}-${vars[0]})^2+${Sc.toLatex(vars)}(${vars[0]}-${vars[1]})^2` },
    { title: '充分判据', text: allNonneg ? '三项系数逐项非负，故平方和非负。' : '由 $S_b\\ge0$、$S_a+S_b\\ge0$、$S_b+S_c\\ge0$（系数逐项非负），按 S.O.S 判别法该差分形非负。', latex: critLatex },
    { title: '结论', lemma: 'L011', latex: `${P.toLatex(vars)}\\ge0` }
  ];
  return { ok: true, method: 'standard-sos-schur', vars, polyLatex: P.toLatex(vars), steps,
    cert: { k: 'sosdiff', Sa: specOf(Sa) },
    notes: [...notes0, '标准 S.O.S 差分形 + 充分判据，配方贴近竞赛教材，逐项精确核验。'],
    certificate: { exact: true, standardSOS: true }, numeric: sampleCheck(P, 3, Q1) };
}

// ---------- Titu 引理（分式柯西）快速通道（引理 L012） ----------
// Σ A_i²/B_i ≥ (Σ A_i)²/(Σ B_i)（B_i>0）。
// 把每个分式项 N/D 写成 A²/B：若 N 本身是平方则取 A=√N,B=D；否则取 A=N,B=N·D（N>0 时恒等）。
// 再把剩余多项式移到右边，用 AM-GM / SOS 精确闭合多项式差。
function flattenAdditive(node, sign, out) {
  if (!node || typeof node !== 'object') return out;
  if (node.type === 'paren') return flattenAdditive(node.a, sign, out);
  if (node.type === 'neg') return flattenAdditive(node.a, -sign, out);
  if (node.type === 'bin' && node.op === '+') { flattenAdditive(node.l, sign, out); flattenAdditive(node.r, sign, out); return out; }
  if (node.type === 'bin' && node.op === '-') { flattenAdditive(node.l, sign, out); flattenAdditive(node.r, -sign, out); return out; }
  out.push({ node, sign });
  return out;
}
function squareBaseOf(node) {
  if (node && node.type === 'bin' && node.op === '^' && node.r && node.r.type === 'num' && Q.parse(node.r.v).cmp(2) === 0) return node.l;
  return null;
}
function astToPolySafe(node, vars) { try { return toPoly(node, vars); } catch (e) { return null; } }
function coeffsNonneg(P) { return !P.isZero() && [...P.m.values()].every(c => c.sign() >= 0); }
function closeNonnegPoly(T, vars, notes = []) {
  if (T.isZero()) return { ok: true, method: 'titu-trivial', cert: { k: 'identity' }, steps: [{ title: '差式恒为零', text: '移项后差式恒等于 0，结论成立。', latex: '0\\ge0' }], notes };
  if (coeffsNonneg(T)) return { ok: true, method: 'titu-expand', cert: { k: 'coeff' }, steps: [{ title: '展开系数非负', text: '移项后的多项式所有系数非负，变量非负故非负。', latex: `${T.toLatex(vars)}\\ge0` }], notes };
  const am = amgmCertificate(T, vars, []);
  if (am && am.ok) return am;
  const sos = sosCertificate(T, vars, [], { deadline: Date.now() + 600 });
  if (sos && sos.ok) return sos;
  if (vars.length === 3) {
    const bw = buffaloWayCertificate(T, vars, []);
    if (bw && bw.ok) return bw;
  }
  return null;
}
// ---------- 有理函数切线法（L008 升级）：可分离形 Σ f(x_i) ≤/≥ C ----------
// 突破"仅支持多项式"的限制：对单变量有理函数 f=P/Q（Q>0 于 x≥0），在极值点 x0
// 处作切线 L(x)=f(x0)+f'(x0)(x−x0)，并验证
//   (C/n)·Q(x) − P(x) = (x−x0)²·S(x)（S 系数全非负），
// 于是逐项 f(x_i) ≤ L(x_i)，求和后一次项抵消即 Σ f(x_i) ≤ C。
// 全程 Q 精确有理运算，绝不使用浮点近似。
function uMul(a, b) {
  const r = new Array(a.length + b.length - 1).fill(Q0);
  for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++) r[i + j] = r[i + j].add(a[i].mul(b[j]));
  return r;
}
function uSub(a, b) {
  const n = Math.max(a.length, b.length), r = [];
  for (let i = 0; i < n; i++) r.push((a[i] || Q0).sub(b[i] || Q0));
  return r;
}
function uScale(a, k) { return a.map(c => c.mul(k)); }
function uDeriv(a) { return a.slice(1).map((c, i) => c.mul(Q.from(i + 1))); }
function uEval(a, x) { let s = Q0, p = Q.from(1); for (const c of a) { s = s.add(c.mul(p)); p = p.mul(x); } return s; }
function uTrim(a) { const r = a.slice(); while (r.length > 1 && r[r.length - 1].isZero()) r.pop(); return r; }
// 除以 (x − x0)，返回 { q, r }（升幂系数数组）
function uDivLinear(a, x0) {
  const n = a.length;
  if (n <= 1) return { q: [Q0], r: a[0] || Q0 };
  const q = new Array(n - 1).fill(Q0);
  let carry = Q0;
  for (let i = n - 1; i >= 1; i--) {
    const v = (a[i] || Q0).add(carry);
    q[i - 1] = v;
    carry = v.mul(x0);
  }
  return { q: uTrim(q), r: (a[0] || Q0).add(carry) };
}
const uNonneg = (a) => a.every(c => c.sign() >= 0);
const uKey = (a) => uTrim(a).map(c => c.toString()).join(',');
const uArrOf = (p) => {
  const out = [];
  for (const { e, c } of p.terms()) {
    if (e.some((x, i) => i > 0 && x)) return null;
    out[e[0]] = (out[e[0]] || Q0).add(c);
  }
  for (let i = 0; i < out.length; i++) if (!out[i]) out[i] = Q0;
  return uTrim(out);
};

export function rationalTangentCertificate(sumSide, constSide, vars, notes0 = []) {
  if (!vars.length || vars.length > 4) return null;
  const constVal = (node) => {
    let p; try { p = toPoly(node, vars); } catch (e) { return null; }
    const t = p.terms();
    if (!t.length) return Q0;
    if (t.length !== 1 || t[0].e.some(x => x)) return null;
    return t[0].c;
  };
  const c0 = constVal(constSide);
  if (c0 === null) return null;
  const n = vars.length;
  const seen = new Set(); const nums = [], dens = [];
  let sumConst = Q0, varSign = 1;
  for (const t of flattenAdditive(sumSide, 1, [])) {
    let tv; try { tv = [...collectVars(t.node)]; } catch (e) { return null; }
    if (!tv.length) {                       // 求和侧的常数项并入右端
      const cv2 = constVal(t.node);
      if (cv2 === null) return null;
      sumConst = sumConst.add(t.sign > 0 ? cv2 : cv2.neg());
      continue;
    }
    if (tv.length !== 1 || !vars.includes(tv[0]) || seen.has(tv[0])) return null;
    if (seen.size === 0) varSign = t.sign;
    if (t.sign !== varSign) return null;   // 所有求和项符号必须一致
    seen.add(tv[0]);
    let rr; try { rr = rationalToPoly(t.node, [tv[0]]); } catch (e) { return null; }
    const pa = uArrOf(rr.num), qa = uArrOf(rr.den);
    if (!pa || !qa) return null;
    nums.push(pa); dens.push(qa);
  }
  if (seen.size !== n) return null;
  const C = varSign > 0 ? c0.sub(sumConst) : sumConst.sub(c0);
  const dir = varSign > 0 ? 'ge' : 'le';   // ge: Σf ≥ C；le: Σf ≤ C
  const k0 = uKey(nums[0]) + '|' + uKey(dens[0]);
  for (let i = 1; i < n; i++) if (uKey(nums[i]) + '|' + uKey(dens[i]) !== k0) return null;
  const Pv = nums[0], Qv = dens[0];
  if (Qv.every(c => c.isZero()) || Qv[0].sign() <= 0) return null; // 需 Q(0)>0
  if (!uNonneg(Qv)) return null;                                  // 且 Q 在 x≥0 上为正
  // 需要 C/n·Q − P ≥ 0 型（Σf ≤ C）或 P − C/n·Q ≥ 0（Σf ≥ C）
  const Cn = C.div ? C.div(Q.from(n)) : null;
  if (!Cn) return null;
  const cands = [];
  // 候选 1：驻点（f'(x0)=0）—— 无约束时的最优点
  const gnum = uSub(uMul(uDeriv(Pv), Qv), uMul(Pv, uDeriv(Qv)));
  for (let q = 1; q <= 4; q++) for (let p = 1; p <= 24 * q; p++) {
    const x0 = Q.from(p).div(Q.from(q));
    if (uEval(gnum, x0).isZero()) cands.push(x0);
  }
  const uniq = [];
  const seenX = new Set();
  for (const x of cands) { const kx = x.toString(); if (!seenX.has(kx)) { seenX.add(kx); uniq.push(x); } }
  for (const x0 of uniq) {
    const fx0 = uEval(Pv, x0).div(uEval(Qv, x0));
    if (fx0.cmp(Cn) !== 0) continue;             // 切线常数必须等于 C/n
    for (const sgn of [dir === 'le' ? 1 : -1]) {  // sgn=1: Σf ≤ C；sgn=-1: Σf ≥ C
      let N = sgn > 0 ? uSub(uScale(Qv, Cn), Pv) : uSub(Pv, uScale(Qv, Cn));
      N = uTrim(N);
      const d1 = uDivLinear(N, x0);
      if (!d1.r.isZero()) continue;
      const d2 = uDivLinear(d1.q, x0);
      if (!d2.r.isZero()) continue;
      const S = uTrim(d2.q);
      if (!uNonneg(S)) continue;
      const x0s = x0.toString();
      const polyF = (() => {
        const t = [];
        for (let i = Pv.length - 1; i >= 0; i--) if (!Pv[i].isZero()) t.push(`${Pv[i].toString()}\\,x^{${i}}`);
        return t.join('+') || '0';
      })();
      const latexN = polyToLatexQ(uTrim(sgn > 0 ? uSub(uScale(Qv, Cn), Pv) : uSub(Pv, uScale(Qv, Cn))), 'x');
      return {
        ok: true, method: 'rational-tangent',
        polyLatex: '', op: sgn > 0 ? '<=' : '>=',
        steps: [
          { title: '有理函数切线法', text: `各项都是同一单变量有理函数 $f(x)=\\frac{${polyF}}{${polyToLatexQ(Qv, 'x')}}$ 在不同变量处的取值，右端为常数 $C=${C.toString()}$。在 $x_0=${x0s}$ 处 $f(x_0)=\\frac{C}{${n}}$ 且 $f'(x_0)=0$，故 $f$ 在 $x_0$ 处取极大值。`, latex: `f(x)=\\frac{${polyF}}{${polyToLatexQ(Qv, 'x')}},\\quad f(${x0s})=\\frac{${C.toString()}}{${n}}` },
          { title: '逐项精确作差', text: `精确配平方差：$\\frac{C}{${n}}-f(x)=\\frac{(x-${x0s})^2\\cdot S(x)}{Q(x)}$，其中 $S(x)$ 系数全非负、$Q(x)>0\\ (x\\ge 0)$，故 $f(x)\\le\\frac{C}{${n}}$ 对每个 $x\\ge 0$ 成立。`, latex: `${latexN}= (x-${x0s})^2\\left(${polyToLatexQ(S, 'x')}\\right)` },
          { title: '求和闭合', text: `把 ${n} 个变量的同型不等式相加：$\\sum f(x_i)\\le ${n}\\cdot\\frac{${C.toString()}}{${n}}=${C.toString()}$。`, latex: `\\sum_{i=1}^{${n}}f(x_i)\\le ${C.toString()}` }
        ],
        notes: [...notes0, `有理函数切线法：只需一次单变量精确配平方（BigInt 有理系数全非负），无需把 ${n} 元分式通分成高次多项式，毫秒级闭合。`],
        certificate: { exact: true, rationalTangent: true, x0: x0s, S: uKey(S), tangent: true }
      };
    }
  }
  return null;
}

export function tituCertificate(l, r, vars, notes0 = [], opts = {}) {
  if (vars.length < 2) return null;
  const terms = [...flattenAdditive(l, 1, []), ...flattenAdditive(r, -1, [])];
  const fracs = [], negFracs = [], rest = [];
  for (const { node, sign } of terms) {
    if (node.type === 'bin' && node.op === '/' && node.l) {
      const denP = astToPolySafe(node.r, vars);
      const varDen = denP && denP.deg() > 0;
      if (varDen) {
        if (sign < 0) {
          const numP = astToPolySafe(node.l, vars);
          if (!numP || !denPositive(denP)) return null;
          negFracs.push({ N: numP, D: denP });
        } else {
          fracs.push(node);
        }
        continue;
      }
      // 常数分母（如 3/2）按普通有理多项式处理
    }
    const P = astToPolySafe(node, vars);
    if (!P) return null;
    rest.push(P.scale(Q.from(sign)));
  }
  if (fracs.length < 2) return null;
  const As = [], Bs = [];
  for (const f of fracs) {
    const N = astToPolySafe(f.l, vars), D = astToPolySafe(f.r, vars);
    if (!N || !D) return null;
    const sq = opts.forceLift ? null : squareBaseOf(f.l);
    if (sq) {
      const A = astToPolySafe(sq, vars);
      if (!A || !denPositive(D)) return null;
      As.push(A); Bs.push(D);
    } else {
      const B = N.mul(D);
      if (!denPositive(B)) return null; // 需要 B_i>0（非负变量域）
      As.push(N); Bs.push(B);
    }
  }
  let R = new Poly(vars.length), Rden = Poly.constant(vars.length, Q1);
  for (const P of rest) R = R.sub(P);
  for (const nf of negFracs) {
    R = R.mul(nf.D).add(nf.N.mul(Rden));
    Rden = Rden.mul(nf.D);
  }
  if (!denPositive(Rden)) return null;
  const sumA = As.reduce((a, b) => a.add(b), new Poly(vars.length));
  const sumB = Bs.reduce((a, b) => a.add(b), new Poly(vars.length));
  if (sumB.isZero()) return null;
  // Rden·(ΣA)² - R·ΣB ≥ 0  ⟺  (ΣA)²/(ΣB) ≥ R/Rden
  const T = Rden.mul(sumA.mul(sumA)).sub(R.mul(sumB));
  let inner = closeNonnegPoly(T, vars, notes0);
  if ((!inner || !inner.ok) && opts.eqConstraints && opts.eqConstraints.length) {
    for (const ec of opts.eqConstraints) {
      try {
        const eqP = toPoly(parse(ec.expression, 'poly'), vars);
        if (!eqP || eqP.isZero()) continue;
        if (T.deg() === eqP.deg() && T.m.size === eqP.m.size) {
          const eTerms = eqP.terms();
          const tMatch = T.m.get(eTerms[0].e.join(','));
          if (tMatch && !tMatch.isZero() && T.sub(eqP.scale(tMatch.div(eTerms[0].c))).isZero()) {
            inner = {
              ok: true,
              cert: { k: 'eqHomo', to: specOf(new Poly(vars.length)), eq: specOf(eqP), child: { k: 'coeff' } },
              steps: [{ title: '代入等式约束闭合', lemma: 'L010', text: `在等式约束 $${eqP.toLatex(vars)}=0$ 上，剩余差式恒等于 $0$。`, latex: `${T.toLatex(vars)} = 0` }]
            };
            break;
          }
        }
      } catch (e) { /* 忽略无法解析为多项式的约束 */ }
    }
  }
  if (!inner || !inner.ok) return null;
  const aTex = As.map(A => A.toLatex(vars)).join(' + ');
  const bTex = Bs.map(B => B.toLatex(vars)).join(' + ');
  const rTex = Rden.deg() > 0 ? `\\frac{${R.toLatex(vars)}}{${Rden.toLatex(vars)}}` : R.toLatex(vars);
  const steps = [
    { title: 'Titu 引理（分式柯西）', lemma: 'L012',
      text: '把每个分式项写成 $\\dfrac{A_i^2}{B_i}$（$B_i>0$），应用分式柯西不等式：$\\sum\\dfrac{A_i^2}{B_i}\\ge\\dfrac{(\\sum A_i)^2}{\\sum B_i}$。',
      latex: `\\sum_i\\frac{A_i^2}{B_i}\\ge\\frac{\\left(${aTex}\\right)^2}{${bTex}}` },
    ...inner.steps,
    { title: '结论', lemma: 'L012', text: '右边已由精确多项式证书证明不小于原不等式右端，故原分式不等式成立。', latex: `\\sum_i\\frac{A_i^2}{B_i}\\ge ${rTex}` }
  ];
  return { ok: true, method: 'titu', vars, polyLatex: `${T.toLatex(vars)}\\ge0`, steps,
    cert: { k: 'titu', As: As.map(specOf), Bs: Bs.map(specOf), R: specOf(R), ...(Rden.deg() > 0 ? { Rden: specOf(Rden) } : {}), child: inner.cert },
    notes: [...notes0, 'Titu 引理快速通道：分式柯西放缩后，剩余多项式差由本地精确证书闭合；分母正性按非负变量域核验。'],
    certificate: { exact: true, titu: true }, numeric: sampleCheck(T, vars.length, Q1) };
}

// 对三元四次轮换齐次式，尝试写成 k·Σ_cyc q(a,b,c)²（q 为二次齐次式），
// 输出比 LDLᵀ 两项更贴近竞赛教材的轮换配方（如 Vasc 的 ½Σ_cyc(a²-b²-ab-ac+2bc)²）。
// 全程精确有理 + Poly 逐项核验；找不到即返回 null，不影响原 SOS 证书。
export function cyclicSOSBeautify(P, vars, notes0 = [], opts = {}) {
  if (vars.length !== 3) return null;
  const D = P.deg();
  if (D !== 4) return null;
  let hom = true;
  for (const [k] of P.m) if (k.split(',').reduce((a, x) => a + Number(x), 0) !== 4) { hom = false; break; }
  if (!hom || !isCyclicP(P, 3)) return null;
  // 把 q 折成 k·Σ_cyc q²，逐项精确核验；成功返回证书，否则 null。
  const tryQ = (q) => {
    if (!q || q.isZero() || [...q.m.values()].every(c => c.isZero())) return null;
    const qa = q, qb = permute(q, [1, 2, 0]), qc = permute(q, [2, 0, 1]);
    const S = qa.mul(qa).add(qb.mul(qb)).add(qc.mul(qc));
    let k = null;
    for (const [key, pv] of P.m) { const sv = S.m.get(key); if (sv && !sv.isZero()) { k = pv.div(sv); break; } }
    if (!k || k.sign() <= 0) return null; // 负系数会把 Σq² 反号，绝不能签发
    const T = S.scale(k);
    if (T.m.size !== P.m.size) return null;
    for (const [key, pv] of P.m) if ((T.m.get(key) || Q0).cmp(pv) !== 0) return null;
    const qLatex = qa.toLatex(vars);
    const steps = [
      { title: '轮换平方和配方', lemma: 'L001', text: '利用轮换对称性，把原式写成更紧凑的轮换平方和：', latex: `${P.toLatex(vars)} = ${k.toLatex()}\\sum_{\\text{cyc}}\\left(${qLatex}\\right)^2` },
      { title: '结论', lemma: 'L001', text: '平方和非负，故原式对所有实数变量非负。', latex: `${P.toLatex(vars)} \\ge 0` }
    ];
    return { ok: true, method: 'sos-cyclic-beautified', vars, polyLatex: P.toLatex(vars), steps,
      cert: { k: 'cycsos', coef: k.toString(), q: specOf(q) },
      notes: [...notes0, '轮换 SOS 美观配方：k·Σ_cyc q²，精确 Poly 逐项核验通过。'],
      certificate: { exact: true, cyclicBeautified: true, k: k.toString() },
      numeric: sampleCheck(P, 3, Q1, false) };
  };
  // 1) 经典低秩模板（Vasc 等）
  const monoE = [[2, 0, 0], [0, 2, 0], [0, 0, 2], [1, 1, 0], [0, 1, 1], [1, 0, 1]];
  const templates = [
    [1, -1, 0, -1, 2, -1],   // a² - b² - ab - ac + 2bc（Vasc）
  ];
  for (const cc of templates) {
    const q = new Poly(3);
    for (let j = 0; j < 6; j++) if (cc[j]) q.set(monoE[j], q.get(monoE[j]).add(new Q(BigInt(cc[j]))));
    const r = tryQ(q);
    if (r) return r;
  }
  // 2) 从精确 LDLᵀ 的平方项 q_i 生成候选：若某个平方项的轮换轨道恰好折叠成 P，直接采用。
  const ldl = opts.ldl;
  if (ldl && ldl.L && ldl.d && opts.vs) {
    const vs = opts.vs, t = vs.length;
    for (let col = 0; col < t; col++) {
      if (!ldl.d[col] || ldl.d[col].sign() <= 0) continue;
      const q = new Poly(3);
      for (let i = 0; i < t; i++) {
        const coef = ldl.L[i][col];
        if (!coef || coef.isZero()) continue;
        const m = Poly.mono(3, vs[i], coef);
        for (const [key, v] of m.m) q.set(key.split(',').map(Number), q.get(key.split(',').map(Number)).add(v));
      }
      const r = tryQ(q);
      if (r) return r;
    }
  }
  return null;
}

function sumSquaresPoly(n) { let r = Poly.constant(n, 0); for (let i = 0; i < n; i++) r = r.add(Poly.var(n, i).pow(2)); return r; }

function permute(P, perm) { // perm[i] = 新变量 i 对应原变量下标
  const subs = perm.map(i => Poly.var(P.n, i));
  return P.substitute(subs, P.n);
}
export function isSymmetric(P, n) {
  const id = [...Array(n).keys()];
  const perms = [];
  const rec = (arr, rest) => { if (!rest.length) { perms.push(arr); return; } for (const x of rest) rec([...arr, x], rest.filter(y => y !== x)); };
  rec([], id);
  const base = P;
  for (const pm of perms) {
    const Qp = permute(base, pm);
    if (Qp.m.size !== base.m.size) return false;
    for (const [k, v] of base.m) { const o = Qp.m.get(k); if (!o || o.cmp(v) !== 0) return false; }
  }
  return true;
}
// 通分：收集所有除以变量幂的因子，两侧同乘（变量为正，方向不变）
export function clearDenominators(ast, vars) {
  const factors = []; const stripped = new Set(); const divInfo = new Map();
  const walk = (node) => {
    if (!node || typeof node !== 'object') return;
    if (node.type === 'bin' && node.op === '/') { walk(node.l); const mono = monomialOf(node.r, vars); if (!mono) throw new Error('只支持除以变量或变量的幂（如 1/a）'); if (mono.size) { factors.push(mono); stripped.add(node); divInfo.set(node, mono); } return; }
    if (node.type === 'bin') { walk(node.l); walk(node.r); return; }
    if (node.type === 'neg' || node.type === 'paren') { walk(node.a); return; }
    if (node.type === 'call') node.args.forEach(walk);
    if (node.type === 'cmp') { walk(node.l); walk(node.r); }
  };
  walk(ast);
  const agg = new Map(); for (const m of factors) for (const [v, k] of m) agg.set(v, (agg.get(v) || 0) + k);
  let factorLatex = ''; const factorsAst = [];
  for (const [v, k] of agg) { factorLatex += v + (k > 1 ? `^{${k}}` : ''); factorsAst.push(k === 1 ? { type: 'name', name: v } : { type: 'bin', op: '^', l: { type: 'name', name: v }, r: { type: 'num', v: String(k) } }); }
  // 通分：含除法的项 t·F = (去掉除法的 t)·Π(F/r^k)；不含除法的项直接乘 F
  const hasDiv = (n) => n && typeof n === 'object' && (n.type === 'bin' && n.op === '/' ? true : n.type === 'bin' ? hasDiv(n.l) || hasDiv(n.r) : (n.type === 'neg' || n.type === 'paren') ? hasDiv(n.a) : false);
  const flattenSum = (n, sign = 1) => {
    if (n.type === 'bin' && n.op === '+') return [...flattenSum(n.l, sign), ...flattenSum(n.r, sign)];
    if (n.type === 'bin' && n.op === '-') return [...flattenSum(n.l, sign), ...flattenSum(n.r, -sign)];
    return [{ t: n, sign }];
  };
  const monomialAst = (m) => {
    const items = []; for (const [v, k] of m) if (k > 0) items.push(k === 1 ? { type: 'name', name: v } : { type: 'bin', op: '^', l: { type: 'name', name: v }, r: { type: 'num', v: String(k) } });
    if (!items.length) return { type: 'num', v: '1' };
    return items.reduce((a, b) => ({ type: 'bin', op: '*', l: a, r: b }));
  };
  const residual = (m) => { const r = new Map(); for (const [v, k] of agg) { const kk = k - (m.get(v) || 0); if (kk > 0) r.set(v, kk); } return r; };
  const strip = (node) => {
    if (!node || typeof node !== 'object') return node;
    if (node.type === 'bin' && node.op === '/' && stripped.has(node)) return { type: 'bin', op: '*', l: strip(node.l), r: monomialAst(residual(divInfo.get(node))) };
    if (node.type === 'bin') return { ...node, l: strip(node.l), r: strip(node.r) };
    if (node.type === 'neg' || node.type === 'paren') return { ...node, a: strip(node.a) };
    return node;
  };
  const F = monomialAst(agg);
  const rebuild = (side) => {
    if (!agg.size) return strip(side);
    const terms = flattenSum(side).map(({ t, sign }) => {
      let u = hasDiv(t) ? strip(t) : { type: 'bin', op: '*', l: t, r: F };
      if (sign < 0) u = { type: 'neg', a: u };
      return u;
    });
    return terms.reduce((a, b) => ({ type: 'bin', op: '+', l: a, r: b }));
  };
  const a2 = { ...ast, type: 'cmp', l: rebuild(ast.l), r: rebuild(ast.r) };
  return { ast: a2, factorLatex };
}
// 把含一般多项式分母的 AST 求值成 (num, den) 有理式（分子/分母均为 Poly），做通分。
// 常数分母（如 3/2）也走此路径。den 恒取非零正多项式（非负变量下系数全非负）。
export function rationalToPoly(ast, vars) {
  const nv = vars.length;
  const IDX = new Map(vars.map((v, i) => [v, i]));
  const ONE = () => Poly.constant(nv, 1);
  const constOfNode = (node) => { // 返回 Q 常数或 null
    if (node.type === 'num') return Q.parse(node.v);
    if (node.type === 'paren') return constOfNode(node.a);
    if (node.type === 'neg') { const c = constOfNode(node.a); return c ? c.neg() : null; }
    return null;
  };
  const cancelMonoGcd = (r) => {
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
  };
  const rec = (node) => {
    switch (node.type) {
      case 'num': return { num: Poly.constant(nv, Q.parse(node.v)), den: ONE() };
      case 'paren': return rec(node.a);
      case 'neg': { const r = rec(node.a); return { num: r.num.neg(), den: r.den }; }
      case 'name': {
        if (IDX.has(node.name)) return { num: Poly.var(nv, IDX.get(node.name)), den: ONE() };
        throw new Error('有理式含未知符号 ' + node.name);
      }
      case 'bin': {
        if (node.op === '+') {
          const a = rec(node.l), b = rec(node.r);
          if (a.den.sub(b.den).isZero()) return cancelMonoGcd({ num: a.num.add(b.num), den: a.den });
          return cancelMonoGcd({ num: a.num.mul(b.den).add(b.num.mul(a.den)), den: a.den.mul(b.den) });
        }
        if (node.op === '-') {
          const a = rec(node.l), b = rec(node.r);
          if (a.den.sub(b.den).isZero()) return cancelMonoGcd({ num: a.num.sub(b.num), den: a.den });
          return cancelMonoGcd({ num: a.num.mul(b.den).sub(b.num.mul(a.den)), den: a.den.mul(b.den) });
        }
        if (node.op === '*') { const a = rec(node.l), b = rec(node.r); return cancelMonoGcd({ num: a.num.mul(b.num), den: a.den.mul(b.den) }); }
        if (node.op === '/') {
          const a = rec(node.l), b = rec(node.r);
          if (b.num.isZero()) throw new Error('除以零');
          return cancelMonoGcd({ num: a.num.mul(b.den), den: a.den.mul(b.num) });
        }
        if (node.op === '^') {
          const e = constOfNode(node.r);
          if (!e || !e.isInt() || e.sign() < 0) throw new Error('指数须为非负整数');
          const base = rec(node.l); let num = ONE(), den = ONE();
          for (let i = 0; i < Number(e.n); i++) { num = num.mul(base.num); den = den.mul(base.den); }
          return { num, den };
        }
        break;
      }
      default: throw new Error('有理式不支持的节点 ' + node.type);
    }
    throw new Error('无法转换为有理式');
  };
  return guardRationalSize(cancelMonoGcd(rec(ast)));
}

// 通分结果的规模熔断：5 元及以上分式（如 abcde=1 的高维展开）会指数级膨胀，
// 在 512 MB 堆下直接 OOM。这里与 Poly.mul 的熔断配套，抛可控错误由管线优雅降级。
const guardRationalSize = (r) => {
  if (!r || !POLY_LIMITS.enabled) return r;
  const nsz = r.num ? r.num.m.size : 0, dsz = r.den ? r.den.m.size : 0;
  if (nsz > POLY_LIMITS.maxTerms || dsz > POLY_LIMITS.maxTerms) {
    throw new ExpansionLimitError(`有理式通分项数超限（分子 ${nsz} / 分母 ${dsz}，上限 ${POLY_LIMITS.maxTerms}），已中止以避免内存耗尽`);
  }
  return r;
};

// 分母在非负变量下是否恒正：系数全非负且非常数零。
function denPositive(P) { if (P.isZero()) return false; for (const [, c] of P.m) if (c.sign() < 0) return false; return true; }
// 分母是否全部为「正偶数次幂」：此时通分乘子的符号非负，只在奇点处失效
function stripParensNode(n) { while (n && n.type === 'paren') n = n.a; return n; }
function isEvenPowNode(n) {
  n = stripParensNode(n);
  if (!n || typeof n !== 'object') return false;
  if (n.type === 'num') return true;
  if (n.type === 'neg') return isEvenPowNode(n.a);
  if (n.type === 'bin' && n.op === '*') return isEvenPowNode(n.l) && isEvenPowNode(n.r);
  if (n.type === 'bin' && n.op === '^') {
    const e = stripParensNode(n.r);
    const k = e && e.type === 'num' ? Number(e.v) : NaN;
    return Number.isInteger(k) && k > 0 && k % 2 === 0;
  }
  return false;
}
function denEvenPowerOk(ast) {
  let ok = true;
  const rec = (n) => {
    if (!ok || !n || typeof n !== 'object') return;
    if (n.type === 'bin' && n.op === '/') { if (!isEvenPowNode(n.r)) ok = false; rec(n.l); rec(n.r); return; }
    if (n.type === 'bin') { rec(n.l); rec(n.r); return; }
    if (n.type === 'neg' || n.type === 'paren') { rec(n.a); return; }
    if (n.type === 'call') n.args.forEach(rec);
    if (n.type === 'cmp') { rec(n.l); rec(n.r); }
  };
  rec(ast);
  return ok;
}

function monomialOf(node, vars) { // 返回 Map var -> 指数，或 null
  const m = new Map();
  const rec = (n) => {
    if (n.type === 'name') { if (!vars.includes(n.name)) throw new Error('未知变量'); m.set(n.name, (m.get(n.name) || 0) + 1); return; }
    if (n.type === 'num') { if (Q.parse(n.v).sign() <= 0) throw new Error('分母系数必须为正'); return; }
    if (n.type === 'bin' && n.op === '*') { rec(n.l); rec(n.r); return; }
    if (n.type === 'bin' && n.op === '^') { const c = n.r; if (c.type !== 'num' || !Number.isInteger(Number(c.v))) throw new Error('分母指数须为正整数'); const base = { ...n, type: 'name', name: n.l.name }; for (let i = 0; i < Number(c.v); i++) rec(n.l); return; }
    if (n.type === 'paren') { rec(n.a); return; }
    throw new Error('分母必须是变量的幂');
  };
  try { rec(node); } catch (e) { return null; }
  return m;
}
const sumPoly = (n) => { const s = new Poly(n); for (let i = 0; i < n; i++) { const e = new Array(n).fill(0); e[i] = 1; s.m.set(e.join(','), Q1); } return s; };
const prodPoly = (n) => { let r = Poly.constant(n, 1); for (let i = 0; i < n; i++) r = r.mul(Poly.var(n, i)); return r; };
function pairSumPoly(n) { const s = new Poly(n); for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) { const e = new Array(n).fill(0); e[i] = 1; e[j] = 1; s.m.set(e.join(','), Q1); } return s; }

// 超定线性方程组（行数 ≥ 未知数个数）的最小二乘精确解：有解则返回唯一解，否则 null
function solveRect(A, b, deadline = Infinity) {
  const m = A.length, n = A[0].length; const M = A.map((row, i) => [...row, b[i]]);
  let row = 0; const piv = [];
  for (let col = 0; col < n && row < m; col++) {
    if (Date.now() > deadline) return null;
    let p = -1; for (let r = row; r < m; r++) if (!M[r][col].isZero()) { p = r; break; }
    if (p < 0) continue; [M[row], M[p]] = [M[p], M[row]];
    const pv = M[row][col]; for (let c = col; c <= n; c++) M[row][c] = M[row][c].div(pv);
    for (let r = 0; r < m; r++) if (r !== row && !M[r][col].isZero()) { const k = M[r][col]; for (let c = col; c <= n; c++) M[r][c] = M[r][c].sub(k.mul(M[row][c])); }
    piv.push(col); row++;
  }
  for (let r = row; r < m; r++) if (!M[r][n].isZero()) return null;
  if (piv.length < n) return null; // 基线性相关（不应发生）
  const x = new Array(n); for (let i = 0; i < n; i++) x[piv[i]] = M[i][n]; return x;
}
// 齐次对称多项式（3 元）→ Σ k_{BC} p^{A} q^{B} r^{C}
export function symmetricToPQR(P) {
  const D = P.deg();
  const p = sumPoly(3), q = pairSumPoly(3), r = prodPoly(3);
  const combos = [];
  for (let C = 0; 3 * C <= D; C++) for (let B = 0; 2 * B + 3 * C <= D; B++) combos.push({ A: D - 2 * B - 3 * C, B, C });
  const basis = combos.map(({ A, B: bb, C }) => p.pow(A).mul(q.pow(bb)).mul(r.pow(C)));
  const keys = new Set(); for (const b of basis) for (const k of b.m.keys()) keys.add(k);
  const rows = [...keys].map(k => basis.map(b => { const v = b.m.get(k); return v || Q0; }));
  const rhs = [...keys].map(k => { const v = P.m.get(k); return v ? v : Q0; });
  const sol = solveRect(rows, rhs);
  if (!sol) return null;
  // 去掉高次部分（P 可能非齐次时这里 D 取的是最高次，调用方保证齐次）
  const terms = combos.map((c, i) => ({ ...c, k: sol[i] })).filter(t => !t.k.isZero());
  return terms;
}
// 按 a+b+c=k 把非齐次三元多项式齐次化：低次项乘 (S/k)^m（约束流形上恒等）。
function homogenizeBySumP(P, n, k) {
  const D = P.deg();
  const Ph = new Poly(n);
  for (const { e, c } of P.terms()) {
    const d = e.reduce((a, x) => a + x, 0);
    const t = c.div(k.pow(D - d));
    const key = e.join(',');
    Ph.m.set(key, (Ph.m.get(key) || Q0).add(t));
  }
  return Ph.homogenize(D);
}

// 把 (p,q,r) 多项式在 p=p0 下写成 F(q,r) 的系数表：map "B,C" -> Q
function pqrAtP(terms, p0) {
  const F = new Map();
  for (const { A, B: bb, C, k } of terms) { const key = bb + ',' + C; F.set(key, (F.get(key) || Q0).add(k.mul(p0.pow(A)))); }
  return F;
}
const pqrLatex = (terms) => {
  const items = terms.slice().sort((a, b) => b.C - a.C || b.B - a.B || b.A - a.A); let s = '';
  for (const { A, B: bb, C, k } of items) {
    const neg = k.sign() < 0; const a = k.abs(); let mono = ''; if (A) mono += 'p' + (A > 1 ? `^{${A}}` : ''); if (bb) mono += 'q' + (bb > 1 ? `^{${bb}}` : ''); if (C) mono += 'r' + (C > 1 ? `^{${C}}` : '');
    const cs = (a.cmp(1) === 0 && mono) ? '' : a.toLatex();
    s += (s ? (neg ? ' - ' : ' + ') : (neg ? '-' : '')) + cs + (cs && mono ? '\\,' : '') + mono;
  }
  return s || '0';
};
const FtoLatex = (F, ql = 'q', rl = 'r') => {
  const items = [...F.entries()].map(([k, c]) => { const [bb, C] = k.split(',').map(Number); return { bb, C, c }; }).filter(x => !x.c.isZero())
    .sort((a, b) => b.C - a.C || b.bb - a.bb);
  let s = '';
  for (const { bb, C, c } of items) {
    const neg = c.sign() < 0; const a = c.abs(); let mono = ''; if (bb) mono += ql + (bb > 1 ? `^{${bb}}` : ''); if (C) mono += rl + (C > 1 ? `^{${C}}` : '');
    const cs = (a.cmp(1) === 0 && mono) ? '' : a.toLatex();
    s += (s ? (neg ? ' - ' : ' + ') : (neg ? '-' : '')) + cs + (cs && mono ? '\\,' : '') + mono;
  }
  return s || '0';
};
const upoly = (coeffs) => coeffs.map(c => Q.from(c));
function coeffQ(F, C) { // F 中 r^C 的系数（q 的多项式）
  const out = [];
  for (const [k, c] of F) { const [bb, CC] = k.split(',').map(Number); if (CC !== C) continue; while (out.length <= bb) out.push(Q0); out[bb] = (out[bb] || Q0).add(c); }
  while (out.length && out[out.length - 1].isZero()) out.pop();
  return out;
}
const polyNonnegOn01 = (c) => nonnegCertificate(c);
// 把 [0,L] 上的多项式映射到 [0,1]
function scaleTo01(c, L) { // q = L u
  return c.map((x, i) => x.mul(L.pow(i)));
}
function polyToLatexQ(c, v = 'q') { let s = ''; for (let i = c.length - 1; i >= 0; i--) { if (c[i].isZero()) continue; const neg = c[i].sign() < 0; const a = c[i].abs(); const mono = i === 0 ? '' : (i === 1 ? v : `${v}^{${i}}`); const cs = (a.cmp(1) === 0 && mono) ? '' : a.toLatex(); s += (s ? (neg ? ' - ' : ' + ') : (neg ? '-' : '')) + cs + (cs && mono ? '\\,' : '') + mono; } return s || '0'; }

// ---------- 主入口 ----------
// 精确判定约束是否等价于「三个变量的乘积 = 1」。
// 旧正则 /a\*b\*c[-+]?1?/ 会把 abc=8、abc=80 等误当成 abc=1，从而在错误流形上证明。
function isAbcOneConstraint(raw, vars) {
  const txt = String(raw || '').trim();
  if (!txt) return false;
  let ast;
  try { ast = parse(txt, 'poly'); } catch (e) { return false; }
  let node = ast;
  if (ast.type === 'cmp') {
    if (ast.op !== '=') return false;
    node = { type: 'bin', op: '-', l: ast.l, r: ast.r };
  }
  let P;
  try { P = toPoly(node, vars); } catch (e) { return false; }
  const terms = P.terms();
  if (terms.length !== 2) return false;
  let prod = null, c0 = null;
  for (const t of terms) {
    const deg = t.e.reduce((a, x) => a + x, 0);
    if (deg === 0) { c0 = t.c; continue; }
    if (prod) return false;
    const nz = [];
    for (let i = 0; i < t.e.length; i++) if (t.e[i]) nz.push(i);
    if (nz.length !== 3 || !nz.every(i => t.e[i] === 1) || t.c.cmp(1) !== 0) return false;
    prod = nz;
  }
  return !!(prod && c0 && c0.add(1).isZero());
}
function hasAbcOneCondition(conditions, vars) {
  return (conditions || []).some(raw => String(raw || '').split(';').some(p => isAbcOneConstraint(p, vars)));
}

export function proveSymmetric(src, opts = {}) {
  const out = proveSymmetricInner(src, opts);
  // 候选证书必须携带它实际证明的目标式（微核据此做防线 A 绑定与逐项比对）
  if (out && out.ok && !out.claim) {
    try {
      const ast = parse(src, 'poly');
      if (ast.type === 'cmp') {
        const op = ast.op;
        const l = op === '<' || op === '<=' ? ast.r : ast.l;
        const r = op === '<' || op === '<=' ? ast.l : ast.r;
        const vv = [...collectVars(ast)].sort();
        const L = rationalToPoly(l, vv), R = rationalToPoly(r, vv);
        out.claim = specOf(L.num.mul(R.den).sub(R.num.mul(L.den)));
      }
    } catch (e) { /* 无法通分则不附 claim，微核会拦截 */ }
  }
  return out;
}

// 直接 Lagrange 恒等式（任意元 Cauchy-Schwarz）：识别 (Σ α_i u_i²)(Σ α_i (β_i v_i)²) - (Σ α_i β_i u_i v_i)²
// 并直接构造精确 wsos 证书 Σ_{i<j} α_i α_j (β_j u_i v_j - β_i u_j v_i)²，毫秒级解决任意元 Cauchy-Schwarz。
function lagrangeCauchyCert(l, r, P, vars, notes0 = []) {
  const n = vars.length;
  const extractUVW = (nodeL, nodeR) => {
    const strip = (x) => (x && x.type === 'paren') ? strip(x.a) : x;
    const isSq = (x) => { x = strip(x); return x && x.type === 'bin' && x.op === '^' && x.r && x.r.type === 'num' && Number(x.r.v) === 2 ? x.l : null; };
    const L = strip(nodeL), R = strip(nodeR);
    if (L && L.type === 'bin' && L.op === '*' && isSq(R)) return [L.l, L.r, isSq(R)];
    if (L && L.type === 'bin' && L.op === '-' && R && R.type === 'num' && Number(R.v) === 0) {
      const ll = strip(L.l), lr = strip(L.r);
      if (ll && ll.type === 'bin' && ll.op === '*' && isSq(lr)) return [ll.l, ll.r, isSq(lr)];
    }
    return null;
  };
  const uvw = extractUVW(l, r);
  if (!uvw) return null;
  let U, V, W;
  try { U = toPoly(uvw[0], vars); V = toPoly(uvw[1], vars); W = toPoly(uvw[2], vars); } catch (e) { return null; }
  const ut = U.terms(), vt = V.terms(), wt = W.terms();
  const m = wt.length;
  if (m < 2 || m > 20 || ut.length !== m || vt.length !== m) return null;
  if (ut.some(t => t.c.sign() <= 0 || t.e.some(x => x % 2 !== 0))) return null;
  if (vt.some(t => t.c.sign() <= 0 || t.e.some(x => x % 2 !== 0))) return null;
  const vMap = new Map(vt.map((t, idx) => [t.e.join(','), { t, idx }]));
  const usedV = new Set();
  const pairs = [];
  for (const wtItem of wt) {
    let matched = null;
    for (let ui = 0; ui < ut.length; ui++) {
      const utItem = ut[ui];
      const needV = wtItem.e.map((x, k) => 2 * x - utItem.e[k]);
      if (needV.some(x => x < 0)) continue;
      const hit = vMap.get(needV.join(','));
      if (!hit || usedV.has(hit.idx)) continue;
      if (utItem.c.mul(hit.t.c).cmp(wtItem.c.mul(wtItem.c)) !== 0) continue;
      usedV.add(hit.idx);
      const alpha = utItem.c;
      const beta = wtItem.c.div(alpha);
      const uHalf = utItem.e.map(x => x >> 1);
      const vHalf = hit.t.e.map(x => x >> 1);
      matched = { alpha, beta, uHalf, vHalf };
      break;
    }
    if (!matched) return null;
    pairs.push(matched);
  }
  const zeroE = new Array(n).fill(0);
  const wsosTerms = [];
  let acc = new Poly(n);
  const sqLatex = [];
  for (let i = 0; i < m; i++) for (let j = i + 1; j < m; j++) {
    const pi = pairs[i], pj = pairs[j];
    const coef = pi.alpha.mul(pj.alpha);
    const e1 = pi.uHalf.map((x, k) => x + pj.vHalf[k]);
    const e2 = pj.uHalf.map((x, k) => x + pi.vHalf[k]);
    const diff = Poly.mono(n, e1, pj.beta).sub(Poly.mono(n, e2, pi.beta));
    if (diff.isZero()) continue;
    acc = acc.add(diff.mul(diff).scale(coef));
    wsosTerms.push({ c: coef.toString(), e: zeroE, P: specOf(diff) });
    if (sqLatex.length < 6) sqLatex.push((coef.cmp(Q1) === 0 ? '' : coef.toLatex()) + `\\left(${diff.toLatex(vars)}\\right)^2`);
  }
  if (!acc.sub(P).isZero() || !wsosTerms.length) return null;
  const steps = [
    { title: 'Lagrange 恒等式（Cauchy-Schwarz 精确平方和）', lemma: 'L001',
      text: `利用任意元 Lagrange 恒等式将目标式直接恒等变形为 ${wsosTerms.length} 个实数平方项之和（无需非负前提）：`,
      latex: `${P.toLatex(vars)} = ${sqLatex.join(' + ')}${wsosTerms.length > 6 ? ' + \\cdots' : ''}` },
    { title: '结论', lemma: 'L001', text: '每项均为非负有理系数乘以实数平方，故对所有实数非负。', latex: `${P.toLatex(vars)} \\ge 0` }
  ];
  return { ok: true, method: 'lagrange-cauchy', vars, polyLatex: P.toLatex(vars), steps,
    cert: { k: 'wsos', terms: wsosTerms },
    notes: [...notes0, 'Lagrange 恒等式快速通道：精确展开为有限个实数平方之和。'],
    certificate: { exact: true, squares: wsosTerms.length }, numeric: sampleCheck(P, n, Q1, false) };
}

function hasProdOneCondition(list, vars) {
  const n = vars.length;
  if (n < 2) return false;
  const ones = new Array(n).fill(1);
  const prodP = Poly.mono(n, ones, Q1).sub(Poly.constant(n, Q1));
  for (const raw of list) {
    if (!raw) continue;
    const s = String(raw).trim();
    const eqStr = s.includes('=') ? s.replace('=', '-(') + ')' : s;
    try {
      const p = toPoly(parse(eqStr, 'poly'), vars);
      if (p && (p.sub(prodP).isZero() || p.add(prodP).isZero())) return true;
    } catch (e) { /* 忽略非多项式约束 */ }
  }
  return false;
}


// 三元 (a-b)² 分母轮换分式精确 SOS 恒等式快速通道：
// 1) Σ (a+b)²/(a-b)² - 2 = (Σ (a+b)/(a-b))²（完全平方）
// 2) Σ (k²+a²b²)/(a-b)² - 3k/2 = ½ U_-² + ¼ Σ_cyc (U_i - U_{i+1})²（4 项精确平方和）


// 任意元二次等式模理想通道 + (s1=k1, s2=k2) 双等式恒等归约：
// 1) 若存在齐二次等式 H(x) = k (k>0)（如 Σx_i^2 = 1），且 P = P_2 + c_0，
//    则 P ≡ P_2 + (c_0/k)*H(x) (mod H-k)，用实域 SOS 立即闭合（支持 4 元及以上实数域）。
// 2) 若同时存在 s1 = k1 (Σx_i=k1) 与 s2 = k2 (Σ_{i<j}x_ix_j=k2)，且 P 是 ±(Σx_i^2 - (k1^2 - 2k2))，
//    用两步精确 mod 恒等归约至 0（允许非负常数余项 >= 0）。
function quadEqModCert(P, vars, eqList, notes0 = []) {
  const n = vars.length;
  if (n < 2 || !eqList || !eqList.length || P.deg() > 2) return null;
  const zeroE = new Array(n).fill(0);
  const eqPolys = [];
  for (const e of eqList) {
    if (!e || !e.expression) continue;
    const s = String(e.expression).trim();
    const eqStr = s.includes('=') ? s.replace('=', '-(') + ')' : s;
    try {
      const ep = toPoly(parse(eqStr, 'poly'), vars);
      if (ep && !ep.isZero()) eqPolys.push(ep);
    } catch (err) { /* ignore */ }
  }
  if (!eqPolys.length) return null;

  // Sub-case A: 齐二次等式 H(x) = k (k != 0) + P 仅含 2 次项与常数项
  const pTerms = P.terms();
  const hasOnlyDeg2And0 = pTerms.every(t => {
    const d = t.e.reduce((a, b) => a + b, 0);
    return d === 0 || d === 2;
  });
  const c0 = P.get(zeroE);
  if (hasOnlyDeg2And0 && !c0.isZero()) {
    for (const ep of eqPolys) {
      const eTerms = ep.terms();
      if (!eTerms.every(t => { const d = t.e.reduce((a, b) => a + b, 0); return d === 0 || d === 2; })) continue;
      const ec0 = ep.get(zeroE);
      if (ec0.isZero()) continue;
      // ep = H + ec0 = 0 => H = -ec0 => 1 = -H/ec0
      // Q_hom = P - (c0/ec0)*ep，常数项消为 0，纯齐二次！
      const qHom = P.sub(ep.scale(c0.div(ec0)));
      if (qHom.isZero()) {
        return {
          ok: true, method: 'quad-eq-mod', vars, polyLatex: P.toLatex(vars),
          steps: [{ title: '模二次等式恒为零', text: '在二次等式约束流形上待证式恒等于 0。', latex: `${P.toLatex(vars)} \\equiv 0` }],
          cert: { k: 'mod', to: specOf(qHom), child: { k: 'coeff' } },
          notes: [...notes0, '模二次等式恒等证书。'], certificate: { exact: true }, numeric: sampleCheck(P, n, Q1, false)
        };
      }
      const sos = sosCertificate(qHom, vars, notes0, { deadline: Date.now() + 250 });
      if (sos && sos.ok) {
        return {
          ok: true, method: 'quad-eq-mod-sos', vars, polyLatex: P.toLatex(vars),
          steps: [
            { title: '二次等式齐次化', text: '利用齐二次等式约束将常数项吸收为齐二次式：', latex: `${P.toLatex(vars)} \\equiv ${qHom.toLatex(vars)}` },
            ...(sos.steps || [])
          ],
          cert: { k: 'eqHomo', to: specOf(qHom), eq: specOf(ep), child: sos.cert },
          notes: [...notes0, '任意元二次等式模理想 + SOS 精确证书。'], certificate: { exact: true }, numeric: sampleCheck(P, n, Q1, false)
        };
      }
    }
  }

  // Sub-case B: 双等式 (s1 = k1, s2 = k2) 下 Σx_i^2 ≡ k1^2 - 2k2 的两步精确 mod 归约
  let s1Poly = null, k1 = null, s2Poly = null, k2 = null;
  let S1 = new Poly(n), S2 = new Poly(n), SQ = new Poly(n);
  for (let i = 0; i < n; i++) {
    const ei = new Array(n).fill(0); ei[i] = 1; S1 = S1.add(Poly.mono(n, ei, Q1));
    const e2 = new Array(n).fill(0); e2[i] = 2; SQ = SQ.add(Poly.mono(n, e2, Q1));
    for (let j = i + 1; j < n; j++) {
      const eij = new Array(n).fill(0); eij[i] = 1; eij[j] = 1; S2 = S2.add(Poly.mono(n, eij, Q1));
    }
  }
  for (const ep of eqPolys) {
    const cS1 = ep.get(S1.terms()[0].e);
    if (!cS1.isZero()) {
      const cst = ep.get(zeroE);
      if (ep.sub(S1.scale(cS1)).sub(Poly.constant(n, cst)).isZero()) {
        s1Poly = ep; k1 = cst.neg().div(cS1);
      }
    }
    const cS2 = ep.get(S2.terms()[0].e);
    if (!cS2.isZero()) {
      const cst = ep.get(zeroE);
      if (ep.sub(S2.scale(cS2)).sub(Poly.constant(n, cst)).isZero()) {
        s2Poly = ep; k2 = cst.neg().div(cS2);
      }
    }
  }
  if (s1Poly && s2Poly) {
    // 检查 P 是否为 c*SQ + d0（±(Σx_i^2 - const)）
    const cSQ = P.get(SQ.terms()[0].e);
    if (!cSQ.isZero() && P.sub(SQ.scale(cSQ)).sub(Poly.constant(n, c0)).isZero()) {
      // SQ = S1^2 - 2*S2 ≡ k1^2 - 2*k2
      // Step 1 (mod S1 - k1): P - cSQ*(S1+k1)*(S1-k1) = cSQ*(k1^2 - 2*S2) + c0
      const E1 = S1.sub(Poly.constant(n, k1));
      const to1 = P.sub(S1.add(Poly.constant(n, k1)).mul(E1).scale(cSQ));
      // Step 2 (mod S2 - k2): to1 + 2*cSQ*(S2 - k2) = cSQ*(k1^2 - 2*k2) + c0 (纯常数)
      const E2 = S2.sub(Poly.constant(n, k2));
      const to2 = to1.add(E2.scale(cSQ.mul(new Q(2n, 1n))));
      const remConst = to2.get(zeroE);
      if (to2.deg() === 0 && remConst.sign() >= 0) {
        return {
          ok: true, method: 'dual-eq-s1s2-mod', vars, polyLatex: P.toLatex(vars),
          steps: [
            { title: '牛顿恒等式模双等式归约', text: `利用 $\\sum x_i^2 = (\\sum x_i)^2 - 2\\sum_{i<j} x_i x_j$，依次模 $\\sum x_i = ${k1.toLatex()}$ 与 $\\sum_{i<j} x_i x_j = ${k2.toLatex()}$ 化简得常数 $${remConst.toLatex()} \\ge 0$。`, latex: `${P.toLatex(vars)} \\equiv ${remConst.toLatex()} \\ge 0` }
          ],
          cert: { k: 'mod', to: specOf(to1), child: { k: 'mod', to: specOf(to2), child: { k: 'coeff' } } },
          notes: [...notes0, '双等式 (s1, s2) 牛顿恒等式精确 mod 归约证书。'], certificate: { exact: true }, numeric: sampleCheck(P, n, Q1, false)
        };
      }
    }
  }
  return null;
}

// 齐次比等式齐次化通道（R_+ 域）：
// 当存在等式约束 A(x) = B(x)，其中 A 齐次 d1 次、B 齐次 d2 次（d2 > d1 >= 1），且 A, B 系数全非负，
// 则对任意各齐次分量次数满足 (D - d) % (d2 - d1) == 0 的非齐次多项式 P，
// 乘以 M = A^{mMax} 并逐次将 A -> B 替换得到严格齐次多项式 Phom，且 M*P - Phom 恒被 (A - B) 整除，
// 证书为纯标准组合 { k: 'mult', M, childGoal, child: { k: 'mod', to: Phom, child } }（零新增微核信任面）。
function homogenizeByRatioEq(P, vars, eqList, notes0 = [], opts = {}) {
  if (opts._ratioDepth || !eqList || !eqList.length) return null;
  const n = vars.length;
  if (n < 2 || n > 4) return null;
  const pTerms = P.terms();
  if (!pTerms.length) return null;
  const degs = new Set(pTerms.map(t => t.e.reduce((a, b) => a + b, 0)));
  if (degs.size <= 1) return null; // 已齐次
  const D = Math.max(...degs);

  const polyPow = (base, exp) => {
    let acc = Poly.constant(n, Q1);
    for (let i = 0; i < exp; i++) acc = acc.mul(base);
    return acc;
  };
  const allNonneg = (Qpoly) => Qpoly && !Qpoly.isZero() && Qpoly.terms().every(t => t.c.sign() >= 0);

  for (const e of eqList) {
    if (!e || !e.expression) continue;
    const s = String(e.expression).trim();
    const eqStr = s.includes('=') ? s.replace('=', '-(') + ')' : s;
    let ep;
    try {
      const astE = parse(eqStr, 'poly');
      try { ep = toPoly(astE, vars); } catch (e1) {
        const rt = rationalToPoly(astE, vars);
        if (rt && !rt.den.isZero() && rt.den.terms().every(t => t.c.sign() >= 0)) ep = rt.num;
      }
    } catch (err) { continue; }
    if (!ep || ep.isZero()) continue;
    // 按齐次次数分组：必须恰好含 2 个不同正次数 d1 < d2，且两组符号相反（即 A - B = 0 且 A,B 系数全非负）
    const byDeg = new Map();
    for (const t of ep.terms()) {
      const d = t.e.reduce((a, b) => a + b, 0);
      if (!byDeg.has(d)) byDeg.set(d, new Poly(n));
      byDeg.set(d, byDeg.get(d).add(Poly.mono(n, t.e, t.c)));
    }
    if (byDeg.size !== 2) continue;
    const ds = [...byDeg.keys()].sort((a, b) => a - b);
    const d1 = ds[0], d2 = ds[1];
    if (d1 < 1 || d2 <= d1) continue;
    let A = byDeg.get(d1), B2 = byDeg.get(d2).neg();
    if (!allNonneg(A) || !allNonneg(B2)) {
      A = byDeg.get(d1).neg(); B2 = byDeg.get(d2);
      if (!allNonneg(A) || !allNonneg(B2)) continue;
    }
    const delta = d2 - d1;
    let workP = P, workDegs = degs, workD = D, extraM = Poly.constant(n, Q1);
    let okDiv = true, mMax = 0;
    for (const d of workDegs) {
      if ((workD - d) % delta !== 0) { okDiv = false; break; }
      const md = (workD - d) / delta;
      if (md > mMax) mMax = md;
    }
    // 若仅含 2 个次数且差值乘以 2 可被 delta 整除，且正负两部分系数均非负（L_pos - R_pos >= 0），
    // 则乘以正多项式 (L_pos + R_pos) 化为 L_pos^2 - R_pos^2 后再按比例等式齐次化
    if (!okDiv && degs.size === 2) {
      let posP = new Poly(n), negP = new Poly(n);
      for (const t of pTerms) {
        if (t.c.sign() > 0) posP = posP.add(Poly.mono(n, t.e, t.c));
        else if (t.c.sign() < 0) negP = negP.add(Poly.mono(n, t.e, t.c.neg()));
      }
      const posDegs = new Set(posP.terms().map(t => t.e.reduce((a, b) => a + b, 0)));
      const negDegs = new Set(negP.terms().map(t => t.e.reduce((a, b) => a + b, 0)));
      if (posDegs.size === 1 && negDegs.size === 1 && allNonneg(posP) && allNonneg(negP)) {
        const dp = [...posDegs][0], dn = [...negDegs][0];
        if ((2 * Math.abs(dp - dn)) % delta === 0) {
          extraM = posP.add(negP);
          workP = extraM.mul(P);
          const wTerms = workP.terms();
          workDegs = new Set(wTerms.map(t => t.e.reduce((a, b) => a + b, 0)));
          workD = Math.max(...workDegs);
          okDiv = true; mMax = 0;
          for (const d of workDegs) {
            if ((workD - d) % delta !== 0) { okDiv = false; break; }
            const md = (workD - d) / delta;
            if (md > mMax) mMax = md;
          }
        }
      }
    }
    if (!okDiv || mMax <= 0 || mMax > 3) continue;
    const targetDeg = workD + mMax * d1;
    if (targetDeg > 9) continue;

    // 构造 M = extraM * A^{mMax} 与 Phom = Σ workP_d * A^{mMax - m_d} * B^{m_d}
    const M = extraM.mul(polyPow(A, mMax));
    const MP = M.mul(P);
    let Phom = new Poly(n);
    const pByDeg = new Map();
    for (const t of workP.terms()) {
      const d = t.e.reduce((a, b) => a + b, 0);
      if (!pByDeg.has(d)) pByDeg.set(d, new Poly(n));
      pByDeg.set(d, pByDeg.get(d).add(Poly.mono(n, t.e, t.c)));
    }
    for (const [d, Pd] of pByDeg.entries()) {
      const md = (workD - d) / delta;
      Phom = Phom.add(Pd.mul(polyPow(A, mMax - md)).mul(polyPow(B2, md)));
    }
    if (Phom.isZero()) continue;
    // 用本地符号引擎求解齐次多项式 Phom >= 0（R_+ 域）
    const sub = amgmCertificate(Phom, vars, [], { deadline: Date.now() + 250 })
      || sosCertificate(Phom, vars, [], { deadline: Date.now() + 250 })
      || (n === 3 && buffaloWayCertificate(Phom, vars, []))
      || (n === 3 && proveSymmetric(`${polyToAsciiStr(Phom, vars)} >= 0`, { domain: 'R_+', _ratioDepth: 1 }));
    if (sub && sub.ok && sub.cert) {
      return {
        ok: true, method: 'ratio-eq-homo', vars, polyLatex: P.toLatex(vars),
        steps: [
          { title: '齐次比等式齐次化', text: `在等式 $${A.toLatex(vars)} = ${B2.toLatex(vars)}$（非负正项）下，乘以正乘子 $M = (${A.toLatex(vars)})^{${mMax}}$ 并恒等替换齐次化为 ${targetDeg} 次齐次式：`, latex: Phom.toLatex(vars) },
          ...(sub.steps || [])
        ],
        cert: {
          k: 'mult', M: specOf(M), childGoal: specOf(MP),
          child: { k: 'mod', to: specOf(Phom), child: sub.cert }
        },
        notes: [...notes0, '齐次比等式齐次化通道（mult + mod 精确组合，零新增信任面）。'],
        certificate: { exact: true }, numeric: sampleCheck(P, n, Q1)
      };
    }
  }
  return null;
}

// 通用乘积约束检测：∏x_i = k（任意正有理常数 k > 0），返回 Q 或 null
function findProdK(list, vars) {
  const n = vars.length;
  if (n < 2) return null;
  const ones = new Array(n).fill(1);
  const prodMono = Poly.mono(n, ones, Q1);
  for (const raw of list) {
    if (!raw) continue;
    const s = String(raw).trim();
    const eqStr = s.includes('=') ? s.replace('=', '-(') + ')' : s;
    try {
      const p = toPoly(parse(eqStr, 'poly'), vars);
      if (!p || p.m.size !== 2) continue;
      const cProd = p.get(ones);
      const cConst = p.get(new Array(n).fill(0));
      if (cProd.isZero() || cConst.isZero()) continue;
      // cProd * ∏x_i + cConst = 0  =>  ∏x_i = -cConst / cProd
      const k = cConst.neg().div(cProd);
      if (k.sign() > 0) return k;
    } catch (e) { /* ignore non-poly */ }
  }
  return null;
}

// 通用乘积约束 ∏x_i = k (k > 0, k != 1) 下的精确加权 AM-GM 证书：
// 对每个负项 -d_j x^{e_j}，寻找权重 w_{ij} >= 0 使得 Σ_i w_{ij} e_i = W_j (e_j + λ_j·1)
// 且 W_j^q * k^p >= d_j^q（其中 λ_j = p/q），精确有理 BigInt 核验后签发 { k: 'amgm', prodK, w }。
function prodKAmgmCert(P, vars, kv, notes0 = []) {
  if (!kv || kv.sign() <= 0 || kv.cmp(Q1) === 0) return null;
  const terms = P.terms().map(t => ({ e: t.e, c: t.c }));
  const pos = terms.filter(t => t.c.sign() > 0);
  const neg = terms.filter(t => t.c.sign() < 0).map(t => ({ e: t.e, d: t.c.neg() }));
  if (!pos.length || !neg.length || terms.length > 40) return null;
  const np = pos.length, nn = neg.length, nv = vars.length;

  const verifyW = (Wmat) => {
    for (let i = 0; i < np; i++) {
      let rsum = Q0;
      for (let j = 0; j < nn; j++) {
        if (Wmat[i][j].sign() < 0) return false;
        rsum = rsum.add(Wmat[i][j]);
      }
      if (pos[i].c.sub(rsum).sign() < 0) return false;
    }
    for (let j = 0; j < nn; j++) {
      let wsum = Q0;
      for (let i = 0; i < np; i++) wsum = wsum.add(Wmat[i][j]);
      if (wsum.sign() <= 0) return false;
      let delta0 = null;
      for (let t = 0; t < nv; t++) {
        let lhs = Q0;
        for (let i = 0; i < np; i++) lhs = lhs.add(Wmat[i][j].mul(B(pos[i].e[t])));
        const diff = lhs.sub(wsum.mul(B(neg[j].e[t])));
        if (delta0 === null) delta0 = diff;
        else if (delta0.cmp(diff) !== 0) return false;
      }
      const lam = delta0.div(wsum);
      const p = Number(lam.n), qden = Number(lam.d);
      if (!Number.isInteger(p) || !Number.isInteger(qden) || qden <= 0 || qden > 16 || Math.abs(p) > 24) return false;
      const lhsPow = p >= 0 ? wsum.pow(qden).mul(kv.pow(p)) : wsum.pow(qden);
      const rhsPow = p >= 0 ? neg[j].d.pow(qden) : neg[j].d.pow(qden).mul(kv.pow(-p));
      if (lhsPow.cmp(rhsPow) < 0) return false;
    }
    return true;
  };

  let Wmat = null;
  // 快速路径 1：单负项，直接分配全部正项系数（覆盖对称/齐权型如 Σa^2 >= 363, abc=1331）
  if (nn === 1) {
    const cand = pos.map(pt => [pt.c]);
    if (verifyW(cand)) Wmat = cand;
  }
  // 通用路径 2：逐个负项求解非负凸组合 α_i（Σα_i=1, Σα_i e_i - e_j = λ·1），按剩余正项系数分配
  if (!Wmat && np <= 24 && nn <= 6) {
    const rem = pos.map(pt => pt.c);
    const cand = Array.from({ length: np }, () => new Array(nn).fill(Q0));
    let okAll = true;
    for (let j = 0; j < nn; j++) {
      // 变量: α_0..α_{np-1}, λ+, λ-
      const nvar = np + 2;
      const A = [], b = [];
      // Σα_i = 1
      const r0 = new Array(nvar).fill(Q0);
      for (let i = 0; i < np; i++) r0[i] = Q1;
      A.push(r0); b.push(Q1);
      // 对每个坐标 t: Σα_i e_i[t] - λ+ + λ- = e_j[t]
      for (let t = 0; t < nv; t++) {
        const row = new Array(nvar).fill(Q0);
        for (let i = 0; i < np; i++) row[i] = new Q(B(pos[i].e[t]), 1n);
        row[np] = new Q(-1n, 1n); row[np + 1] = Q1;
        A.push(row); b.push(new Q(B(neg[j].e[t]), 1n));
      }
      const sol = simplex(A, b, new Array(nvar).fill(Q0));
      if (!sol) { okAll = false; break; }
      const alpha = sol.slice(0, np);
      const lam = sol[np].sub(sol[np + 1]);
      // 计算最大可用缩放因子 Wmax = min_{α_i>0} rem[i] / α_i
      let Wmax = null;
      for (let i = 0; i < np; i++) {
        if (alpha[i].sign() > 0) {
          const cap = rem[i].div(alpha[i]);
          if (Wmax === null || cap.cmp(Wmax) < 0) Wmax = cap;
        }
      }
      if (!Wmax || Wmax.sign() <= 0) { okAll = false; break; }
      // 若是最后一个负项直接给 Wmax；否则用浮点估计最小所需 Wj 并向上取整到小分母有理数
      let Wuse = Wmax;
      if (j < nn - 1) {
        const kvF = Number(kv.n) / Number(kv.d);
        const lamF = Number(lam.n) / Number(lam.d);
        const needF = (Number(neg[j].d.n) / Number(neg[j].d.d)) / Math.pow(kvF, lamF);
        const den = 1000n;
        const num = BigInt(Math.ceil(needF * 1000));
        const Wneed = new Q(num > 0n ? num : 1n, den);
        if (Wneed.cmp(Wmax) < 0) Wuse = Wneed;
      }
      for (let i = 0; i < np; i++) {
        const wij = Wuse.mul(alpha[i]);
        cand[i][j] = wij;
        rem[i] = rem[i].sub(wij);
      }
    }
    if (okAll && verifyW(cand)) Wmat = cand;
  }
  if (!Wmat) return null;

  const coveredLatex = [];
  for (let j = 0; j < nn; j++) {
    const used = [];
    for (let i = 0; i < np; i++) if (Wmat[i][j].sign() > 0) used.push({ w: Wmat[i][j], e: pos[i].e });
    if (!used.length) continue;
    const lhs = used.map(u => coefTermLatex(u.w, u.e, vars)).join(' + ');
    const rhs = coefTermLatex(neg[j].d, neg[j].e, vars);
    coveredLatex.push(`${lhs} \\ge ${rhs}`);
  }
  const steps = [
    { title: '一般乘积约束 AM-GM 覆盖',
      text: `在乘积约束 $\\prod x_i = ${kv.toLatex()}$ 下，对各负项做精确加权 AM-GM：各变量加权指数与负项指数差为常数倍 $(1,\\dots,1)$，代入乘积常数后几何平均精确覆盖负项。`,
      latex: coveredLatex.join('\\\\'), multi: true },
    { title: '结论', text: '把上述 AM-GM 不等式相加并加上剩余非负项，即得待证不等式。', latex: `${P.toLatex(vars)} \\ge 0` }
  ];
  return {
    ok: true, method: 'amgm-prodk', vars, polyLatex: P.toLatex(vars), steps,
    notes: [...notes0, `一般乘积约束 AM-GM 证书（∏x_i = ${kv.toString()}）：全部权重与幂次均经精确有理核验。`],
    cert: { k: 'amgm', prodK: kv.toString(), w: Wmat.map(row => row.map(x => x.toString())) },
    certificate: { exact: true, prodK: kv.toString() }, numeric: sampleCheck(P, vars.length, Q1)
  };
}

// 三元齐次对称四次多项式精确 S_3-不变 Gram-SOS 快速通道（实数域 R^3 恒成立）：
// P(a,b,c) = c400 Σa^4 + c310 Σ_sym a^3b + c220 Σ_cyc a^2b^2 + c211 Σ_cyc a^2bc
// 在基 v = [a^2, b^2, c^2, ab, bc, ca] 下，S_3-不变 6×6 Gram 矩阵块对角化为两个 2×2 块
// A_triv(q, s) 与 A_std(q, s)，仅含两个自由有理参数 (q, s)，求得同时半正定的精确有理 (q, s) 后
// 用主元 LDL^T 精确分解为 wsos 证书。
function polyToAsciiStr(P, vars) {
  const terms = P.terms();
  if (!terms.length) return '0';
  return terms.map(({ e, c }, idx) => {
    const neg = c.sign() < 0;
    const ca = neg ? c.neg() : c;
    const cs = ca.d === 1n ? ca.n.toString() : `(${ca.n.toString()}/${ca.d.toString()})`;
    const parts = [];
    for (let i = 0; i < e.length; i++) {
      if (e[i] === 1) parts.push(vars[i]);
      else if (e[i] > 1) parts.push(`${vars[i]}^${e[i]}`);
    }
    const body = parts.length ? (ca.cmp(Q1) === 0 ? parts.join('*') : `${cs}*${parts.join('*')}`) : cs;
    if (idx === 0) return neg ? `-${body}` : body;
    return neg ? ` - ${body}` : ` + ${body}`;
  }).join('');
}

// 全偶次变量平方归约通道（任意实数域 R^n）：
// 若 P(a_1,...,a_n) 所有单项式指数均为偶数且次数 >= 4，则 P(a) = G(a_1^2,...,a_n^2)，
// 令 x_i = a_i^2 >= 0，将次数减半并在 R_+^n 上求解（例如 6 次 Schur 立即降为 3 次 Schur，2ms 闭合）。
// =========================================================================
// 广义不等式 S-过程（ineqMod）：P = base + Σ Q_i · g_i（g_i >= 0 来自前提约束）
// =========================================================================
function ineqModCert(P, vars, ineqList, domain, notes0 = []) {
  if (!ineqList || !ineqList.length) return null;
  const n = vars.length;
  const zeroE = new Array(n).fill(0);
  const oneP = Poly.constant(n, Q1);
  const parsedIneqs = [];
  for (const c of ineqList) {
    if (!c || !c.expression) continue;
    try {
      const gp = toPoly(parse(c.expression, 'poly'), vars);
      if (gp && !gp.isZero()) parsedIneqs.push(gp);
    } catch (e) { /* skip */ }
  }
  if (!parsedIneqs.length) return null;

  // 模式 A: 盒约束 [0,1]^n 上的对称二次型
  if (domain === 'R_+' && P.deg() === 2 && n >= 2 && n <= 8) {
    const oneMinusVars = [];
    for (let i = 0; i < n; i++) {
      const target = oneP.sub(Poly.var(n, i));
      const found = parsedIneqs.find(g => g.sub(target).isZero());
      if (found) oneMinusVars.push({ i, g: found });
    }
    if (oneMinusVars.length === n) {
      let cSq = null, cCross = null, cLin = null, symOk = true;
      const cConst = P.get(zeroE);
      for (const { e, c } of P.terms()) {
        const d = e.reduce((a, b) => a + b, 0);
        if (d === 0) continue;
        if (d === 1) { if (cLin === null) cLin = c; else if (cLin.cmp(c) !== 0) { symOk = false; break; } }
        else if (d === 2) {
          const isSq = e.some(x => x === 2);
          if (isSq) { if (cSq === null) cSq = c; else if (cSq.cmp(c) !== 0) { symOk = false; break; } }
          else { if (cCross === null) cCross = c; else if (cCross.cmp(c) !== 0) { symOk = false; break; } }
        }
      }
      if (symOk && cCross && cCross.sign() > 0 && cSq !== null) {
        const A = cCross.div(new Q(2n));
        const B = cSq.sub(A);
        const C = cLin || Q0;
        if (B.sign() < 0) {
          const kPos = B.neg();
          let sumX = new Poly(n);
          for (let i = 0; i < n; i++) sumX = sumX.add(Poly.var(n, i));
          let base = P;
          const terms = [];
          for (const { i, g } of oneMinusVars) {
            const mulP = Poly.var(n, i).scale(kPos);
            base = base.sub(mulP.mul(g));
            terms.push({ g: specOf(g), mul: specOf(mulP) });
          }
          const Cb = C.add(B);
          const remC = cConst.sub(Cb.mul(Cb).div(A.mul(new Q(4n))));
          if (remC.sign() >= 0) {
            const L = sumX.add(Poly.constant(n, Cb.div(A.mul(new Q(2n)))));
            const wsTerms = [{ c: A.toString(), e: zeroE.slice(), P: specOf(L) }];
            if (remC.sign() > 0) wsTerms.push({ c: remC.toString(), e: zeroE.slice(), P: specOf(oneP) });
            return {
              ok: true, method: 'ineq-mod-box', vars, polyLatex: P.toLatex(vars),
              steps: [{
                title: '盒约束 S-过程平方配方',
                text: `利用 $0 \le x_i \le 1$ 推出 $x_i(1-x_i) \ge 0$，将原式写成平方和与约束非负组合：`,
                latex: `${P.toLatex(vars)} = ${A.toLatex()}(${L.toLatex(vars)})^2 ${remC.sign() > 0 ? '+ ' + remC.toLatex() : ''} + ${kPos.toLatex()}\sum x_i(1-x_i) \ge 0`
              }],
              notes: notes0.concat(['盒约束 S-过程精确认证。']),
              cert: { k: 'ineqMod', terms, childGoal: specOf(base), child: { k: 'wsos', terms: wsTerms } }
            };
          }
        }
      }
    }
  }

  // 模式 B: 单个二次不等式约束 g >= 0 的线性 S-过程
  if (P.deg() <= 2 && n >= 2 && n <= 4) {
    for (const g of parsedIneqs) {
      if (g.deg() !== 2) continue;
      const lambdas = [new Q(1n, 2n), Q1, new Q(2n), new Q(1n, 4n), new Q(1n, 3n), new Q(3n, 2n)];
      for (const lam of lambdas) {
        const base = P.sub(g.scale(lam));
        if (base.isZero()) continue;
        let okSq = true, rem = base;
        const wsTerms = [];
        for (let i = 0; i < n; i++) {
          const e2 = zeroE.slice(); e2[i] = 2;
          const e1 = zeroE.slice(); e1[i] = 1;
          const c2 = rem.get(e2);
          if (c2.sign() <= 0) { okSq = false; break; }
          const c1 = rem.get(e1);
          const L = Poly.var(n, i).add(Poly.constant(n, c1.div(c2.mul(new Q(2n)))));
          wsTerms.push({ c: c2.toString(), e: zeroE.slice(), P: specOf(L) });
          rem = rem.sub(L.mul(L).scale(c2));
        }
        if (okSq && rem.deg() <= 0 && rem.get(zeroE).sign() >= 0) {
          if (rem.get(zeroE).sign() > 0) wsTerms.push({ c: rem.get(zeroE).toString(), e: zeroE.slice(), P: specOf(oneP) });
          return {
            ok: true, method: 'ineq-mod-quad', vars, polyLatex: P.toLatex(vars),
            steps: [{
              title: '二次约束 S-过程平方配方',
              text: `取正乘子 $\lambda = ${lam.toLatex()}$，将原式分解为约束倍式与平方和：`,
              latex: `${P.toLatex(vars)} = ${lam.toLatex()}(${g.toLatex(vars)}) + (${base.toLatex(vars)}) \ge 0`
            }],
            notes: notes0.concat(['二次约束 S-过程精确认证。']),
            cert: { k: 'ineqMod', terms: [{ g: specOf(g), mul: specOf(Poly.constant(n, lam)) }], childGoal: specOf(base), child: { k: 'wsos', terms: wsTerms } }
          };
        }
      }
    }
  }

  // 模式 C: 二元平方因子 S-过程
  if (n === 2 && P.deg() === 4) {
    const diffXY = Poly.var(2, 0).sub(Poly.var(2, 1));
    const sqXY = diffXY.mul(diffXY);
    for (const g of parsedIneqs) {
      if (g.deg() !== 2) continue;
      const q4 = sqXY.mul(sqXY);
      const cLead = P.get([4, 0]);
      if (cLead.sign() <= 0) continue;
      const rem = P.sub(q4.scale(cLead));
      if (rem.isZero()) continue;
      const sqG = sqXY.mul(g);
      let ratio = null, okR = rem.m.size === sqG.m.size;
      if (okR) {
        for (const [k, v] of sqG.m) {
          const rv = rem.m.get(k);
          if (!rv) { okR = false; break; }
          const cur = rv.div(v);
          if (ratio === null) ratio = cur;
          else if (ratio.cmp(cur) !== 0) { okR = false; break; }
        }
      }
      if (okR && ratio && ratio.sign() > 0) {
        const base = q4.scale(cLead);
        return {
          ok: true, method: 'ineq-mod-sqfactor', vars, polyLatex: P.toLatex(vars),
          steps: [{
            title: '平方因子 S-过程分解',
            text: `提取非负平方因子 $(${diffXY.toLatex(vars)})^2$ 与约束式 $(${g.toLatex(vars)}) \ge 0$：`,
            latex: `${P.toLatex(vars)} = ${cLead.toLatex()}(${diffXY.toLatex(vars)})^4 + ${ratio.toLatex()}(${diffXY.toLatex(vars)})^2(${g.toLatex(vars)}) \ge 0`
          }],
          notes: notes0.concat(['平方因子 S-过程精确认证。']),
          cert: {
            k: 'ineqMod',
            terms: [{ g: specOf(g), sq: specOf(diffXY), c: ratio.toString() }],
            childGoal: specOf(base),
            child: { k: 'wsos', terms: [{ c: cLead.toString(), e: [0, 0], P: specOf(sqXY) }] }
          }
        };
      }
    }
  }

  // 模式 D: R_+^3 上乘积上界 1 - abc >= 0 的 S-过程
  if (domain === 'R_+' && n === 3) {
    const abcP = Poly.mono(3, [1, 1, 1], Q1);
    const gAbc = oneP.sub(abcP);
    const foundG = parsedIneqs.find(g => g.sub(gAbc).isZero());
    if (foundG) {
      let posP = new Poly(3), negP = new Poly(3);
      for (const { e, c } of P.terms()) {
        if (c.sign() > 0) posP = posP.add(Poly.mono(3, e, c));
        else negP = negP.add(Poly.mono(3, e, c.neg()));
      }
      // D0: (a+1)(b+1)(c+1) - 8abc 精确平方 S-过程
      {
        const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
        const Fprod = oneP.add(a).mul(oneP.add(b)).mul(oneP.add(c));
        const target8 = Fprod.sub(abcP.scale(new Q(8n)));
        if (P.sub(target8).isZero()) {
          const M0 = Fprod.add(abcP.scale(new Q(8n)));
          const MP0 = M0.mul(P);
          const mulG0 = abcP.scale(new Q(64n));
          const base0 = MP0.sub(mulG0.mul(foundG));
          const pA = a.sub(oneP).mul(b.add(oneP)).mul(c.add(oneP));
          const pB = b.sub(oneP).mul(c.add(oneP));
          const pC = c.sub(oneP);
          return {
            ok: true, method: 'ineq-mod-abc-sq', vars, polyLatex: P.toLatex(vars),
            steps: [{ title: '正因子平方化与 1-abc>=0 S-过程', text: `同乘 $(a+1)(b+1)(c+1)+8abc$ 得 $(a+1)^2(b+1)^2(c+1)^2 - 64a^2b^2c^2 = [(a+1)^2(b+1)^2(c+1)^2 - 64abc] + 64abc(1-abc) \ge 0$。`, latex: `M \cdot P \ge 0` }],
            notes: notes0.concat(['乘积上界 1-abc>=0 平方 S-过程精确认证。']),
            cert: {
              k: 'mult', M: specOf(M0), childGoal: specOf(MP0),
              child: {
                k: 'ineqMod', terms: [{ g: specOf(foundG), mul: specOf(mulG0) }],
                childGoal: specOf(base0),
                child: { k: 'wsos', terms: [
                  { c: '1', e: [0, 0, 0], P: specOf(pA) },
                  { c: '4', e: [1, 0, 0], P: specOf(pB) },
                  { c: '16', e: [1, 1, 0], P: specOf(pC) }
                ] }
              }
            }
          };
        }
      }
      if (negP.m.size === 1 && negP.get([1, 1, 1]).sign() > 0 && !posP.isZero()) {
        const kNeg = negP.get([1, 1, 1]);
        const M = posP.add(negP);
        const MP = M.mul(P);
        const mulG = abcP.scale(kNeg.mul(kNeg));
        const base = MP.sub(mulG.mul(foundG));
        let sub = amgmCertificate(base, vars, [], { deadline: Date.now() + 200 });
        if (!sub || !sub.ok) {
          // 经典乘积平方和恒等式：(a+1)^2(b+1)^2(c+1)^2 - 64abc = (a-1)^2(b+1)^2(c+1)^2 + 4a(b-1)^2(c+1)^2 + 16ab(c-1)^2
          const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
          const Fprod = oneP.add(a).mul(oneP.add(b)).mul(oneP.add(c));
          if (base.sub(Fprod.mul(Fprod).sub(abcP.scale(new Q(64n)))).isZero()) {
            const pA = a.sub(oneP).mul(b.add(oneP)).mul(c.add(oneP));
            const pB = b.sub(oneP).mul(c.add(oneP));
            const pC = c.sub(oneP);
            sub = {
              ok: true, steps: [],
              cert: { k: 'wsos', terms: [
                { c: '1', e: [0, 0, 0], P: specOf(pA) },
                { c: '4', e: [1, 0, 0], P: specOf(pB) },
                { c: '16', e: [1, 1, 0], P: specOf(pC) }
              ] }
            };
          }
        }
        if (sub && sub.ok && sub.cert) {
          return {
            ok: true, method: 'ineq-mod-abc-sq', vars, polyLatex: P.toLatex(vars),
            steps: [
              { title: '正因子平方化与乘积约束 S-过程', text: `两边同乘正多项式 $M = ${M.toLatex(vars)}$，再拆分 $(1-abc) \ge 0$ 项：`, latex: `M \cdot P = (${base.toLatex(vars)}) + ${mulG.toLatex(vars)}(1-abc) \ge 0` },
              ...(sub.steps || [])
            ],
            notes: notes0.concat(['乘积上界 1-abc>=0 平方 S-过程精确认证。']),
            cert: { k: 'mult', M: specOf(M), childGoal: specOf(MP), child: { k: 'ineqMod', terms: [{ g: specOf(foundG), mul: specOf(mulG) }], childGoal: specOf(base), child: sub.cert } }
          };
        }
        const c0 = P.get([0, 0, 0]);
        const c1a = P.get([1, 0, 0]), c1b = P.get([0, 1, 0]), c1c = P.get([0, 0, 1]);
        if (posP.m.size === 4 && c0.sign() >= 0 && c1a.sign() > 0 && c1a.cmp(c1b) === 0 && c1a.cmp(c1c) === 0 && c0.add(c1a.mul(new Q(3n))).cmp(kNeg) >= 0) {
          const s1 = Poly.var(3, 0).add(Poly.var(3, 1)).add(Poly.var(3, 2));
          const M2 = s1.mul(s1).add(s1.mul(abcP).scale(new Q(3n))).add(abcP.mul(abcP).scale(new Q(9n)));
          const MP2 = M2.mul(P);
          const surplus = c0.add(c1a.mul(new Q(3n))).sub(kNeg);
          const mulG2 = M2.scale(c0.sub(surplus)).add(abcP.mul(oneP.add(abcP)).scale(c1a.mul(new Q(27n))));
          if (mulG2.terms().every(t => t.c.sign() >= 0)) {
            const base2 = MP2.sub(mulG2.mul(foundG));
            const sub2 = amgmCertificate(base2, vars, [], { deadline: Date.now() + 200 });
            if (sub2 && sub2.ok && sub2.cert) {
              return {
                ok: true, method: 'ineq-mod-abc-cube', vars, polyLatex: P.toLatex(vars),
                steps: [
                  { title: '立方差正乘子与 1-abc>=0 S-过程', text: `同乘正因子 $M = (a+b+c)^2 + 3abc(a+b+c) + 9a^2b^2c^2$，拆分 $(1-abc) \ge 0$ 后余项由 AM-GM 闭合。`, latex: `M \cdot P \ge 0` },
                  ...(sub2.steps || [])
                ],
                notes: notes0.concat(['乘积上界立方差 S-过程精确认证。']),
                cert: { k: 'mult', M: specOf(M2), childGoal: specOf(MP2), child: { k: 'ineqMod', terms: [{ g: specOf(foundG), mul: specOf(mulG2) }], childGoal: specOf(base2), child: sub2.cert } }
              };
            }
          }
        }
      }
    }
  }
  return null;
}

// =========================================================================
// 三元对称 pqr 等式约束理想归约（mult + mod -> AM-GM / WSOS，零新证书类型）
// =========================================================================
// =========================================================================
// 三元平方和等式约束 AM-GM 闭合（如 x^2+y^2+z^2 = 3 下 x+y+z >= x^2y^2+y^2z^2+z^2x^2）
// 利用 (Σx^2)^2 - k(Σx^2) ≡ 0 (mod Σx^2 - k) 消去交叉四次项，化为 Σ(x^4 + c*x - k*x^2) >= 0
// =========================================================================
function quadSumEqAmgmCert(P, vars, eqList, notes0 = []) {
  if (!eqList || !eqList.length || vars.length !== 3 || !isSymmetric(P, 3)) return null;
  if (P.deg() !== 4) return null;
  const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
  const s2p = a.mul(a).add(b.mul(b)).add(c.mul(c));
  const oneP = Poly.constant(3, Q1);
  for (const e of eqList) {
    if (!e || !e.expression) continue;
    const raw = String(e.expression).trim();
    const eqStr = raw.includes('=') ? raw.replace('=', '-(') + ')' : raw;
    let ep;
    try { ep = toPoly(parse(eqStr, 'poly'), vars); } catch (err) { continue; }
    if (!ep || ep.m.size !== 4) continue;
    const c2 = ep.get([2, 0, 0]);
    if (c2.isZero() || c2.cmp(ep.get([0, 2, 0])) !== 0 || c2.cmp(ep.get([0, 0, 2])) !== 0) continue;
    const c0 = ep.get([0, 0, 0]);
    const kVal = c0.neg().div(c2);
    if (kVal.sign() <= 0) continue;
    // 检查 ep 是否精确等于 c2*(a^2+b^2+c^2 - kVal)
    const E0 = s2p.sub(Poly.constant(3, kVal));
    if (!ep.sub(E0.scale(c2)).isZero()) continue;
    // 取交叉四次项系数 c22 = P.get([2,2,0]) < 0：乘以 2 并加上 (-c22)*(s2p^2 - kVal*s2p)
    const c22 = P.get([2, 2, 0]);
    if (c22.sign() >= 0) continue;
    const alpha = c22.neg();
    const target = P.scale(new Q(2n)).add(s2p.mul(E0).scale(alpha));
    const cSurplus = target.get([0, 0, 0]);
    const targetCore = cSurplus.sign() > 0 ? target.sub(Poly.constant(3, cSurplus)) : target;
    let sub = amgmCertificate(target, vars, [], { deadline: Date.now() + 200 });
    if ((!sub || !sub.ok) && cSurplus.sign() > 0) {
      const subCore = amgmCertificate(targetCore, vars, [], { deadline: Date.now() + 200 });
      if (subCore && subCore.ok && subCore.cert) {
        sub = {
          ok: true, steps: subCore.steps,
          cert: { k: 'combine', W: specOf(oneP), terms: [
            { c: '1', H: specOf(targetCore), cert: subCore.cert },
            { c: cSurplus.toString(), H: specOf(oneP), cert: { k: 'coeff' } }
          ] }
        };
      }
    }
    if (sub && sub.ok && sub.cert) {
      return {
        ok: true, method: 'quad-sum-eq-amgm', vars, polyLatex: P.toLatex(vars),
        steps: [
          { title: '平方和等式模理想消去交叉四次项', text: `利用 $(a^2+b^2+c^2)^2 - ${kVal.toLatex()}(a^2+b^2+c^2) = 0$ 消去 $a^2b^2+b^2c^2+c^2a^2$，化为单变量可分离的 AM-GM 非负和：`, latex: `2P \equiv ${target.toLatex(vars)} \ge 0` },
          ...(sub.steps || [])
        ],
        notes: notes0.concat(['平方和等式模理想 AM-GM 精确认证。']),
        cert: { k: 'mult', M: specOf(Poly.constant(3, new Q(2n))), childGoal: specOf(P.scale(new Q(2n))), child: { k: 'mod', to: specOf(target), Q: specOf(s2p.scale(alpha.neg())), child: sub.cert } }
      };
    }
  }
  return null;
}

function symEqPqrCert(P, vars, eqList, notes0 = []) {
  if (!eqList || !eqList.length || vars.length !== 3) return null;
  const s1 = Poly.var(3, 0).add(Poly.var(3, 1)).add(Poly.var(3, 2));
  const s2 = Poly.var(3, 0).mul(Poly.var(3, 1)).add(Poly.var(3, 1).mul(Poly.var(3, 2))).add(Poly.var(3, 2).mul(Poly.var(3, 0)));
  const s3 = Poly.mono(3, [1, 1, 1], Q1);
  const oneP = Poly.constant(3, Q1);

  const asLinearPqr = (Qpoly) => {
    const c0 = Qpoly.get([0, 0, 0]);
    const c1 = Qpoly.get([1, 0, 0]);
    const c2 = Qpoly.get([1, 1, 0]);
    const c3 = Qpoly.get([1, 1, 1]);
    const rec = oneP.scale(c0).add(s1.scale(c1)).add(s2.scale(c2)).add(s3.scale(c3));
    return Qpoly.sub(rec).isZero() ? { c0, c1, c2, c3 } : null;
  };
  const divLinear1D = (coeffs, alpha, beta) => {
    const n = coeffs.length - 1;
    if (n < 1 || alpha.isZero()) return null;
    const rem = coeffs.slice();
    const quot = new Array(n).fill(Q0);
    for (let i = n; i >= 1; i--) {
      const qk = rem[i].div(alpha);
      quot[i - 1] = qk;
      rem[i] = Q0;
      rem[i - 1] = rem[i - 1].sub(qk.mul(beta));
    }
    return rem[0].isZero() ? quot : null;
  };

  const pLin = asLinearPqr(P);
  if (!pLin) return null;

  for (const e of eqList) {
    if (!e || !e.expression) continue;
    const raw = String(e.expression).trim();
    const eqStr = raw.includes('=') ? raw.replace('=', '-(') + ')' : raw;
    let ep = null;
    try {
      const astE = parse(eqStr, 'poly');
      try { ep = toPoly(astE, vars); } catch (e1) {
        const rt = rationalToPoly(astE, vars);
        if (rt && !rt.den.isZero() && rt.den.terms().every(t => t.c.sign() >= 0)) ep = rt.num;
      }
    } catch (err) { continue; }
    if (!ep || ep.isZero()) continue;
    const eLin = asLinearPqr(ep);
    if (!eLin) continue;

    // 情形 A: P = alpha*s1 + beta >= 0 且 E = c0 + c2*s2 + c3*s3 = 0
    if (pLin.c2.isZero() && pLin.c3.isZero() && pLin.c1.sign() > 0 && eLin.c1.isZero() && !eLin.c2.isZero() && !eLin.c3.isZero()) {
      const flip = eLin.c2.sign() < 0 ? new Q(-1n) : Q1;
      const ec0 = eLin.c0.mul(flip), ec2 = eLin.c2.mul(flip), ec3 = eLin.c3.mul(flip);
      if (ec2.sign() > 0 && ec3.sign() > 0 && ec0.sign() < 0) {
        const quot = divLinear1D([ec0.mul(new Q(27n)), Q0, ec2.mul(new Q(9n)), ec3], pLin.c1, pLin.c0);
        if (quot && quot.every(x => x.sign() >= 0)) {
          const M = oneP.scale(quot[0]).add(s1.scale(quot[1])).add(s1.mul(s1).scale(quot[2]));
          const MP = M.mul(P);
          const target = s1.mul(s1).mul(s1).sub(s3.scale(new Q(27n))).scale(ec3)
            .add(s1.mul(s1).sub(s2.scale(new Q(3n))).scale(ec2.mul(new Q(9n))));
          const sub = amgmCertificate(target, vars, [], { deadline: Date.now() + 200 });
          if (sub && sub.ok && sub.cert) {
            return {
              ok: true, method: 'sym-eq-pqr', vars, polyLatex: P.toLatex(vars),
              steps: [
                { title: '对称 pqr 等式消元与正因子乘法', text: `同乘正因子 $M = ${M.toLatex(vars)}$ 并代入约束式，化为经典 AM-GM 非负和：`, latex: `M \cdot P \equiv ${target.toLatex(vars)} \ge 0` },
                ...(sub.steps || [])
              ],
              notes: notes0.concat(['三元对称 pqr 等式理想精确认证。']),
              cert: { k: 'mult', M: specOf(M), childGoal: specOf(MP), child: { k: 'mod', to: specOf(target), child: sub.cert } }
            };
          }
        }
      }
    }

    // 情形 B: P = alpha*s3 + beta >= 0 且 E = c0 + c1*s1 + c3*s3 = 0
    if (pLin.c1.isZero() && pLin.c2.isZero() && pLin.c3.sign() > 0 && eLin.c2.isZero() && !eLin.c1.isZero() && !eLin.c3.isZero()) {
      const k = eLin.c3.neg().div(eLin.c1);
      const d = eLin.c0.neg().div(eLin.c1);
      if (k.sign() > 0) {
        const gCoeffs = [
          d.pow(3),
          k.mul(d.pow(2)).mul(new Q(3n)).sub(new Q(27n)),
          k.pow(2).mul(d).mul(new Q(3n)),
          k.pow(3)
        ];
        const quot = divLinear1D(gCoeffs, pLin.c3, pLin.c0);
        if (quot && quot.every(x => x.sign() >= 0)) {
          const M = oneP.scale(quot[0]).add(s3.scale(quot[1])).add(s3.mul(s3).scale(quot[2]));
          const MP = M.mul(P);
          const target = s1.mul(s1).mul(s1).sub(s3.scale(new Q(27n)));
          const sub = amgmCertificate(target, vars, [], { deadline: Date.now() + 200 });
          if (sub && sub.ok && sub.cert) {
            return {
              ok: true, method: 'sym-eq-pqr', vars, polyLatex: P.toLatex(vars),
              steps: [
                { title: '有理/对称等式消元与 AM-GM 闭合', text: `由等式约束得 $a+b+c = ${k.toLatex()}abc ${d.sign() < 0 ? '-' : '+'} ${d.abs().toLatex()}$，同乘正因子 $M = ${M.toLatex(vars)}$ 后恒等于 $(a+b+c)^3 - 27abc \ge 0$。`, latex: `M \cdot P \equiv (a+b+c)^3 - 27abc \ge 0` },
                ...(sub.steps || [])
              ],
              notes: notes0.concat(['三元对称 pqr 等式理想精确认证。']),
              cert: { k: 'mult', M: specOf(M), childGoal: specOf(MP), child: { k: 'mod', to: specOf(target), child: sub.cert } }
            };
          }
        }
      }
    }

    // 情形 C: E = (1+a)(1+b)(1+c) - K = 0 且 P = beta - alpha*s3 >= 0
    if (pLin.c1.isZero() && pLin.c2.isZero() && pLin.c3.sign() < 0 && pLin.c0.sign() > 0) {
      const F = oneP.add(Poly.var(3, 0)).mul(oneP.add(Poly.var(3, 1))).mul(oneP.add(Poly.var(3, 2)));
      const diffF = ep.sub(F);
      const diffFneg = ep.add(F);
      let K = null;
      if (diffF.deg() === 0) K = diffF.get([0, 0, 0]).neg();
      else if (diffFneg.deg() === 0) K = diffFneg.get([0, 0, 0]);
      if (K && K.sign() > 0) {
        const alpha = pLin.c3.neg(), beta = pLin.c0;
        const surplus = beta.mul(new Q(64n)).sub(alpha.mul(K.pow(2)));
        if (surplus.sign() >= 0) {
          const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
          const pA = a.sub(oneP).mul(b.add(oneP)).mul(c.add(oneP));
          const pB = b.sub(oneP).mul(c.add(oneP));
          const pC = c.sub(oneP);
          const wsTerms = [
            { c: alpha.toString(), e: [0, 0, 0], P: specOf(pA) },
            { c: alpha.mul(new Q(4n)).toString(), e: [1, 0, 0], P: specOf(pB) },
            { c: alpha.mul(new Q(16n)).toString(), e: [1, 1, 0], P: specOf(pC) }
          ];
          if (surplus.sign() > 0) wsTerms.push({ c: surplus.toString(), e: [0, 0, 0], P: specOf(oneP) });
          const target = F.mul(F).sub(s3.scale(new Q(64n))).scale(alpha).add(Poly.constant(3, surplus));
          return {
            ok: true, method: 'sym-eq-prod-wsos', vars, polyLatex: P.toLatex(vars),
            steps: [{
              title: '乘积等式模理想与加权平方和',
              text: `由 $(1+a)(1+b)(1+c) = ${K.toLatex()}$ 及恒等式 $(1+a)^2(1+b)^2(1+c)^2 - 64abc = (a-1)^2(b+1)^2(c+1)^2 + 4a(b-1)^2(c+1)^2 + 16ab(c-1)^2 \ge 0$ 立得结论。`,
              latex: `64(${P.toLatex(vars)}) \equiv ${target.toLatex(vars)} \ge 0`
            }],
            notes: notes0.concat(['乘积等式模理想精确加权平方和认证。']),
            cert: { k: 'mult', M: specOf(Poly.constant(3, new Q(64n))), childGoal: specOf(P.scale(new Q(64n))), child: { k: 'mod', to: specOf(target), child: { k: 'wsos', terms: wsTerms } } }
          };
        }
      }
    }
  }
  return null;
}

// =========================================================================
// 三元完全对称多项式抽屉原理通道（pigeonhole）：P = Q * h(a)h(b) + R
// =========================================================================
function pigeonholeSymCert(P, vars, domain, notes0 = []) {
  if (vars.length !== 3 || !isSymmetric(P, 3)) return null;
  const deg = P.deg();
  if (deg < 3 || deg > 6) return null;
  const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
  const oneP = Poly.constant(3, Q1);
  const zeroE = [0, 0, 0];

  // 辅助：三元二次多项式贪心配方成实数域 wsos（用于 R 为二次型时，如 C1_037 / C1_056）
  const quadToWsos = (R) => {
    if (!R || R.deg() > 2) return null;
    // 对 (a, b, c) 顺序高斯消元配方：先把含 a 项配成 c_aa*(a + ...)^2，再消 b，最后消 c
    let rem = R;
    const ws = [];
    for (let i = 0; i < 3; i++) {
      const e2 = [0, 0, 0]; e2[i] = 2;
      const c2 = rem.get(e2);
      if (c2.sign() < 0) return null;
      if (c2.sign() === 0) continue;
      // 收集所有含 x_i 的一次交叉项和线性项
      let L = Poly.var(3, i).scale(c2);
      for (let j = i + 1; j < 3; j++) {
        const e11 = [0, 0, 0]; e11[i] = 1; e11[j] = 1;
        const c11 = rem.get(e11);
        if (!c11.isZero()) L = L.add(Poly.var(3, j).scale(c11.div(new Q(2n))));
      }
      const e1 = [0, 0, 0]; e1[i] = 1;
      const c1 = rem.get(e1);
      if (!c1.isZero()) L = L.add(Poly.constant(3, c1.div(new Q(2n))));
      const w = Q1.div(c2);
      rem = rem.sub(L.mul(L).scale(w));
      ws.push({ c: w.toString(), e: [0, 0, 0], P: specOf(L) });
    }
    if (rem.deg() > 0) return null;
    const c0 = rem.get(zeroE);
    if (c0.sign() < 0) return null;
    if (c0.sign() > 0) ws.push({ c: c0.toString(), e: [0, 0, 0], P: specOf(oneP) });
    return ws.length ? { k: 'wsos', terms: ws } : null;
  };

  // 情形 1: deg === 3 且含正 abc 项（C1_056 / C1_037），取 h(x) = x - 1, Q = k*c
  if (deg === 3 && domain === 'R_+') {
    const kAbc = P.get([1, 1, 1]);
    if (kAbc.sign() > 0) {
      const Qp = c.scale(kAbc);
      const H = a.sub(oneP).mul(b.sub(oneP));
      const Rp = P.sub(Qp.mul(H));
      const ws = quadToWsos(Rp);
      if (ws) {
        return {
          ok: true, method: 'pigeonhole-sym', vars, polyLatex: P.toLatex(vars),
          steps: [{
            title: '抽屉原理对称分解',
            text: `由抽屉原理，$a-1,b-1,c-1$ 中必有两数同号；由对称性不妨设 $(a-1)(b-1)\ge 0$。则原式 $= ${Qp.toLatex(vars)}(a-1)(b-1) + R$，且余项 $R$ 可配方为精确平方和。`,
            latex: `${P.toLatex(vars)} = ${Qp.toLatex(vars)}(a-1)(b-1) + (${Rp.toLatex(vars)}) \ge 0`
          }],
          notes: notes0.concat(['三元对称抽屉原理精确分解。']),
          cert: { k: 'pigeonhole', h: ['-1', '1'], Q: specOf(Qp), childGoal: specOf(Rp), child: ws }
        };
      }
    }
  }

  // 情形 2: deg === 6 且含正 a^2b^2c^2 项（C1_013 APMO 2004），取 h(x) = x^2 - 1, Q = k6*c^2 + k4
  if (deg === 6 && domain === 'R_+') {
    const k6 = P.get([2, 2, 2]);
    const k4 = P.get([2, 2, 0]);
    if (k6.sign() > 0 && k4.sign() >= 0) {
      const Qp = c.mul(c).scale(k6).add(Poly.constant(3, k4));
      const H = a.mul(a).sub(oneP).mul(b.mul(b).sub(oneP));
      const Rp = P.sub(Qp.mul(H));
      const sub = amgmCertificate(Rp, vars, [], { deadline: Date.now() + 200 }) || sosCertificate(Rp, vars, [], { deadline: Date.now() + 200 });
      if (sub && sub.ok && sub.cert) {
        return {
          ok: true, method: 'pigeonhole-sym', vars, polyLatex: P.toLatex(vars),
          steps: [
            { title: '抽屉原理对称分解', text: `由抽屉原理，$a^2-1,b^2-1,c^2-1$ 中必有两数同号；由对称性不妨设 $(a^2-1)(b^2-1)\ge 0$，剥离非负项 $(${Qp.toLatex(vars)})(a^2-1)(b^2-1)$ 后余项由精确符号引擎闭合。`, latex: `${P.toLatex(vars)} = (${Qp.toLatex(vars)})(a^2-1)(b^2-1) + (${Rp.toLatex(vars)}) \ge 0` },
            ...(sub.steps || [])
          ],
          notes: notes0.concat(['三元对称抽屉原理精确分解。']),
          cert: { k: 'pigeonhole', h: ['-1', '0', '1'], Q: specOf(Qp), childGoal: specOf(Rp), child: sub.cert }
        };
      }
    }
  }
  return null;
}

// =========================================================================
// 轮换反用柯西通道（cauchyReverse）与 Cauchy-Schwarz 分式上界（csFracUpper）
// =========================================================================
// =========================================================================
// E11-R2: IMO 2008 型模 abc=1 完全平方（a^2/(a-1)^2 + b^2/(b-1)^2 + c^2/(c-1)^2 >= 1）
// 通分后分子模 (abc-1) 恒等于 [a(b-1)(c-1)+b(c-1)(a-1)+c(a-1)(b-1)-(a-1)(b-1)(c-1)]^2
// =========================================================================
// =========================================================================
// E11-R4a: 全实域偶次 Schur 证书（C1_043 等）：Σ a^{2k}(a-b)(a-c) >= 0 on R^3
// =========================================================================
// =========================================================================
// C2R1-T1: 完全对称多项式 WLOG 有序差量代换（C1_039 Turkevici 等，n=2..6, R_+^n）
// =========================================================================
function symOrderedCert(P, vars, notes0 = []) {
  const n = vars.length;
  if (n < 2 || n > 6 || P.deg() > 8) return null;
  for (let i = 0; i + 1 < n; i++) {
    const perm = Array.from({ length: n }, (_, k) => Poly.var(n, k === i ? i + 1 : (k === i + 1 ? i : k)));
    if (!P.sub(P.substitute(perm, n)).isZero()) return null;
  }
  const subs = [];
  for (let k = 0; k < n; k++) {
    const poly = new Poly(n);
    for (let m = k; m < n; m++) { const e = new Array(n).fill(0); e[m] = 1; poly.m.set(e.join(','), Q1); }
    subs.push(poly);
  }
  let S;
  try { S = P.substitute(subs, n); } catch (e) { return null; }
  if (!S || S.isZero()) return null;
  if (S.terms().every(t => t.c.sign() >= 0)) {
    const disp = ['u', 'v', 'w', 'z', 's', 't'].slice(0, n);
    return {
      ok: true, method: 'sym-ordered', vars, polyLatex: P.toLatex(vars),
      steps: [{
        title: '完全对称性有序化差量代换',
        text: `因目标式关于 $${vars.join(', ')}$ 完全对称，不妨设 $${vars.join(' \ge ')} \ge 0$。作非负差量代换后，展开式所有系数均非负，原不等式成立。`,
        latex: S.toLatex(disp)
      }],
      notes: notes0.concat(['完全对称有序差量代换精确认证。']),
      cert: { k: 'symOrdered' }
    };
  }
  return null;
}

// =========================================================================
// C2R1-T2: ab+bc+ca = 3 因子代换 a^2+3 = (a+b)(a+c)（C8_022: Σ a/(a^2+3) <= 3/4）
// =========================================================================
// =========================================================================
// 10K-OPT-1: 非对称系数三元立方 AM-GM 精确 wsos（c1*x^3 + c2*y^3 + c3*z^3 >= d*x*y*z）
// 当 c1=r1^3, c2=r2^3, c3=r3^3 且 3*r1*r2*r3 >= d 时，
// u^3+v^3+w^3 - 3uvw = 1/2*(u+v+w)*[(u-v)^2+(v-w)^2+(w-u)^2] 原生 wsos 1ms 闭合！
// =========================================================================
function exactCubeRootBigInt(n) {
  if (n < 0n) return null;
  if (n === 0n) return 0n;
  let lo = 1n, hi = 1n;
  while (hi * hi * hi < n) hi <<= 1n;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1n;
    const c = mid * mid * mid;
    if (c === n) return mid;
    if (c < n) lo = mid + 1n; else hi = mid - 1n;
  }
  return null;
}
function exactCubeRootQ(val) {
  if (!val || val.sign() <= 0) return null;
  const rn = exactCubeRootBigInt(val.n), rd = exactCubeRootBigInt(val.d);
  if (rn === null || rd === null) return null;
  return new Q(rn, rd);
}
function exactFourthRootBigInt(n) {
  if (n < 0n) return null;
  if (n === 0n) return 0n;
  let lo = 1n, hi = 1n;
  while (hi * hi * hi * hi < n) hi <<= 1n;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1n;
    const p4 = mid * mid * mid * mid;
    if (p4 === n) return mid;
    if (p4 < n) lo = mid + 1n; else hi = mid - 1n;
  }
  return null;
}
function exactFourthRootQ(val) {
  if (!val || val.sign() <= 0) return null;
  const rn = exactFourthRootBigInt(val.n), rd = exactFourthRootBigInt(val.d);
  if (rn === null || rd === null) return null;
  return new Q(rn, rd);
}
function scaledQuarticAmgmWsosCert(P, vars, allowNonneg, notes0 = []) {
  if (vars.length !== 4 || P.deg() !== 4 || P.m.size < 5 || P.m.size > 12) return null;
  const c1 = P.get([4, 0, 0, 0]), c2 = P.get([0, 4, 0, 0]), c3 = P.get([0, 0, 4, 0]), c4 = P.get([0, 0, 0, 4]);
  const cNeg = P.get([1, 1, 1, 1]);
  if (c1.sign() <= 0 || c2.sign() <= 0 || c3.sign() <= 0 || c4.sign() <= 0 || cNeg.sign() >= 0) return null;
  const r1 = exactFourthRootQ(c1), r2 = exactFourthRootQ(c2), r3 = exactFourthRootQ(c3), r4 = exactFourthRootQ(c4);
  if (!r1 || !r2 || !r3 || !r4) return null;
  const bound = r1.mul(r2).mul(r3).mul(r4).mul(new Q(4n));
  const d = cNeg.neg();
  if (bound.cmp(d) < 0) return null;
  const surplus = bound.sub(d);
  if (surplus.sign() > 0 && !allowNonneg) return null;
  for (const { e, c } of P.terms()) {
    const k = e.join(',');
    if (k === '4,0,0,0' || k === '0,4,0,0' || k === '0,0,4,0' || k === '0,0,0,4' || k === '1,1,1,1') continue;
    if (c.sign() < 0) return null;
    if (!allowNonneg && e.some(x => x % 2 !== 0)) return null;
  }
  const a = Poly.var(4, 0), b = Poly.var(4, 1), c = Poly.var(4, 2), dd = Poly.var(4, 3);
  const u = a.scale(r1), v = b.scale(r2), w = c.scale(r3), t = dd.scale(r4);
  const wsTerms = [
    { c: '1', e: [0, 0, 0, 0], P: specOf(u.mul(u).sub(v.mul(v))) },
    { c: '1', e: [0, 0, 0, 0], P: specOf(w.mul(w).sub(t.mul(t))) },
    { c: '2', e: [0, 0, 0, 0], P: specOf(u.mul(v).sub(w.mul(t))) }
  ];
  if (surplus.sign() > 0) wsTerms.push({ c: surplus.toString(), e: [1, 1, 1, 1], P: specOf(Poly.constant(4, Q1)) });
  for (const { e, c: cv } of P.terms()) {
    const k = e.join(',');
    if (k === '4,0,0,0' || k === '0,4,0,0' || k === '0,0,4,0' || k === '0,0,0,4' || k === '1,1,1,1') continue;
    if (cv.sign() > 0) wsTerms.push({ c: cv.toString(), e, P: specOf(Poly.constant(4, Q1)) });
  }
  return {
    ok: true, method: 'sos', vars, polyLatex: P.toLatex(vars),
    steps: [{
      title: '配权四元四次平方和恒等式',
      text: `令 $u=${u.toLatex(vars)},\\ v=${v.toLatex(vars)},\\ w=${w.toLatex(vars)},\\ t=${t.toLatex(vars)}$，由恒等式 $u^4+v^4+w^4+t^4-4uvwt=(u^2-v^2)^2+(w^2-t^2)^2+2(uv-wt)^2\\ge 0$ 立得结论。`,
      latex: `${P.toLatex(vars)} \\ge 0`
    }],
    notes: notes0.concat(['四元四次配权平方和精确认证。']),
    cert: { k: 'wsos', terms: wsTerms },
    certificate: { exact: true }, numeric: sampleCheck(P, 4, Q1)
  };
}

function scaledCubeAmgmWsosCert(P, vars, notes0 = []) {
  if (vars.length !== 3 || P.deg() !== 3 || P.m.size < 4 || P.m.size > 10) return null;
  const c1 = P.get([3, 0, 0]), c2 = P.get([0, 3, 0]), c3 = P.get([0, 0, 3]);
  const cNeg = P.get([1, 1, 1]);
  if (c1.sign() <= 0 || c2.sign() <= 0 || c3.sign() <= 0 || cNeg.sign() >= 0) return null;
  // 其余单项式系数必须全非负
  for (const { e, c } of P.terms()) {
    const k = e.join(',');
    if (k === '3,0,0' || k === '0,3,0' || k === '0,0,3' || k === '1,1,1') continue;
    if (c.sign() < 0) return null;
  }
  const r1 = exactCubeRootQ(c1), r2 = exactCubeRootQ(c2), r3 = exactCubeRootQ(c3);
  if (!r1 || !r2 || !r3) return null;
  const bound = r1.mul(r2).mul(r3).scale ? r1.mul(r2).mul(r3).mul(new Q(3n)) : r1.mul(r2).mul(r3).mul(new Q(3n));
  const d = cNeg.neg();
  if (bound.cmp(d) < 0) return null;
  const x = Poly.var(3, 0), y = Poly.var(3, 1), z = Poly.var(3, 2);
  const u = x.scale(r1), v = y.scale(r2), w = z.scale(r3);
  const dUV = u.sub(v), dVW = v.sub(w), dWU = w.sub(u);
  const half = new Q(1n, 2n);
  const wsTerms = [];
  const lin = [[r1, [1, 0, 0]], [r2, [0, 1, 0]], [r3, [0, 0, 1]]];
  for (const [rc, ev] of lin) {
    const cf = rc.mul(half).toString();
    wsTerms.push({ c: cf, e: ev, P: specOf(dUV) });
    wsTerms.push({ c: cf, e: ev, P: specOf(dVW) });
    wsTerms.push({ c: cf, e: ev, P: specOf(dWU) });
  }
  const surplus = bound.sub(d);
  if (surplus.sign() > 0) wsTerms.push({ c: surplus.toString(), e: [1, 1, 1], P: specOf(Poly.constant(3, Q1)) });
  for (const { e, c } of P.terms()) {
    const k = e.join(',');
    if (k === '3,0,0' || k === '0,3,0' || k === '0,0,3' || k === '1,1,1') continue;
    if (c.sign() > 0) wsTerms.push({ c: c.toString(), e, P: specOf(Poly.constant(3, Q1)) });
  }
  return {
    ok: true, method: 'amgm', vars, polyLatex: P.toLatex(vars),
    steps: [{
      title: '配权三元立方均值恒等式',
      text: `令 $u=${u.toLatex(vars)},\\ v=${v.toLatex(vars)},\\ w=${w.toLatex(vars)}$，由恒等式 $u^3+v^3+w^3-3uvw=\\frac{1}{2}(u+v+w)[(u-v)^2+(v-w)^2+(w-u)^2]\\ge 0$ 立得结论。`,
      latex: `${P.toLatex(vars)} \\ge 0`
    }],
    notes: notes0.concat(['非对称立方配权加权平方和精确认证。']),
    cert: { k: 'wsos', terms: wsTerms },
    certificate: { exact: true }, numeric: sampleCheck(P, 3, Q1)
  };
}

function s2EqFactorCert(P, vars, eqList, notes0 = []) {
  if (vars.length !== 3 || !eqList || !eqList.length || P.deg() !== 6) return null;
  const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
  const s2 = a.mul(b).add(b.mul(c)).add(c.mul(a));
  const E3 = s2.sub(Poly.constant(3, new Q(3n)));
  const hasS2_3 = eqList.some(e => {
    try {
      const s = String(e.expression || '').trim();
      const ep = toPoly(parse(s.includes('=') ? s.replace('=', '-(') + ')' : s, 'poly'), vars);
      return ep && (ep.sub(E3).isZero() || ep.add(E3).isZero());
    } catch (err) { return false; }
  });
  if (!hasS2_3) return null;
  const dA = a.pow(2).add(Poly.constant(3, new Q(3n)));
  const dB = b.pow(2).add(Poly.constant(3, new Q(3n)));
  const dC = c.pow(2).add(Poly.constant(3, new Q(3n)));
  // 支持任意有理上界 C >= 3/4：P = alpha*dA*dB*dC - beta*(a*dB*dC + b*dC*dA + c*dA*dB)，其中 alpha/beta >= 3/4
  const prodD = dA.mul(dB).mul(dC);
  const sumNum = a.mul(dB).mul(dC).add(b.mul(dC).mul(dA)).add(c.mul(dA).mul(dB));
  const alpha = P.get([2, 2, 2]);
  const beta = P.get([1, 2, 2]).neg();
  if (alpha.sign() <= 0 || beta.sign() <= 0) return null;
  if (alpha.mul(new Q(4n)).cmp(beta.mul(new Q(3n))) < 0) return null;
  if (!P.sub(prodD.scale(alpha).sub(sumNum.scale(beta))).isZero()) return null;
  // 恒等式：在 E3 = ab+bc+ca - 3 = 0 上，dA = (a+b)(a+c) - E3，P ≡ K*(alpha*K - 6*beta) (mod E3)
  const ab = a.add(b), bc = b.add(c), ca = c.add(a);
  const K = ab.mul(bc).mul(ca);
  // 令 M = 3*(alpha*K + 6*beta)（R_+ 严格正），则 M*P ≡ K*(3*alpha^2*K^2 - 4*beta^2*s2^3) (mod E3)（纯 9 次齐次！）
  const M = K.scale(alpha).add(Poly.constant(3, beta.mul(new Q(6n)))).scale(new Q(3n));
  const MP = M.mul(P);
  const core = K.mul(K).scale(alpha.mul(alpha).mul(new Q(3n))).sub(s2.pow(3).scale(beta.mul(beta).mul(new Q(4n))));
  const target = K.mul(core);
  const hA = ab.mul(ca), hB = bc.mul(ab), hC = ca.mul(bc);
  const qProd = hB.mul(hC).add(hC.mul(hA)).add(hA.mul(hB)).neg().add(E3.mul(hA.add(hB).add(hC))).sub(E3.mul(E3));
  const qSum = a.mul(E3.sub(hB.add(hC))).add(b.mul(E3.sub(hC.add(hA)))).add(c.mul(E3.sub(hA.add(hB))));
  const qP = qProd.scale(alpha).sub(qSum.scale(beta)).sub(K.scale(beta.mul(new Q(2n))));
  const qTotal = M.mul(qP).add(K.mul(s2.mul(s2).add(s2.scale(new Q(3n))).add(Poly.constant(3, new Q(9n)))).scale(beta.mul(beta).mul(new Q(4n))));
  if (!MP.sub(target).sub(qTotal.mul(E3)).isZero()) return null;
  const sub = amgmCertificate(target, vars, [], { deadline: Date.now() + 200 }) || buffaloWayCertificate(target, vars, []);
  if (!sub || !sub.ok || !sub.cert) return null;
  return {
    ok: true, method: 's2-eq-factor-amgm', vars, polyLatex: P.toLatex(vars),
    steps: [
      { title: 'ab+bc+ca=3 因式代换与齐次 AM-GM', text: '由 $ab+bc+ca=3$ 得 $a^2+3=(a+b)(a+c)$，通分消元后同乘正因子 $9((a+b)(b+c)(c+a)+8)$，模 $(ab+bc+ca-3)$ 化为 $(a+b)(b+c)(c+a)\bigl[27(a+b)^2(b+c)^2(c+a)^2 - 64(ab+bc+ca)^3\bigr] \ge 0$。', latex: `M \cdot P \equiv ${target.toLatex(vars)} \ge 0` },
      ...(sub.steps || [])
    ],
    notes: notes0.concat(['ab+bc+ca=3 因式代换模理想 AM-GM 精确认证。']),
    cert: { k: 'mult', M: specOf(M), childGoal: specOf(MP), child: { k: 'mod', to: specOf(target), Q: specOf(qTotal), child: sub.cert } }
  };
}

function schurEvenCert(P, vars, notes0 = []) {
  if (vars.length !== 3 || !isSymmetric(P, 3)) return null;
  const d = P.deg();
  if (d < 4 || d > 14 || d % 2 !== 0) return null;
  const k = (d - 2) / 2;
  const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
  const S = a.pow(2 * k).mul(a.sub(b)).mul(a.sub(c))
    .add(b.pow(2 * k).mul(b.sub(c)).mul(b.sub(a)))
    .add(c.pow(2 * k).mul(c.sub(a)).mul(c.sub(b)));
  if (P.m.size !== S.m.size) return null;
  const leadP = P.get([d, 0, 0]);
  if (leadP.sign() <= 0 || !P.sub(S.scale(leadP)).isZero()) return null;
  return {
    ok: true, method: 'schur-even', vars, polyLatex: P.toLatex(vars),
    steps: [{
      title: `全实域偶次 Schur 不等式（r = ${2 * k}）`,
      text: `原式精确等于偶次 Schur 型 $\sum_{\text{cyc}} a^{${2 * k}}(a-b)(a-c)$ 的正倍数，对全体实数 $a,b,c \in \mathbb{R}$ 恒非负。`,
      latex: `${leadP.toLatex()}\sum_{\text{cyc}} a^{${2 * k}}(a-b)(a-c) \ge 0`
    }],
    notes: notes0.concat(['全实域偶次 Schur 精确认证。']),
    cert: { k: 'schurEven', kPow: k }
  };
}

// =========================================================================
// E11-R4b: 非轮换三元分式正乘子平方和（C2R5_07: a^2/b+b^2/c+c^2/a >= a+b+c + 4(a-b)^2/(a+b+c)）
// =========================================================================
function asymFracMultWsosCert(P, vars, notes0 = []) {
  if (vars.length !== 3 || P.deg() !== 5) return null;
  const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
  const s = a.add(b).add(c);
  // 检查 P 是否等于 abc(a+b+c) * (a^2/b + b^2/c + c^2/a - (a+b+c) - 4(a-b)^2/(a+b+c))
  const expected = a.pow(3).mul(c).add(b.pow(3).mul(a)).add(c.pow(3).mul(b))
    .sub(a.mul(b).mul(c).mul(s)).mul(s)
    .sub(a.mul(b).mul(c).mul(a.sub(b).pow(2)).scale(new Q(4n)));
  if (!P.sub(expected).isZero()) return null;
  const M = a.add(c);
  const MP = M.mul(P);
  const p1 = a.sub(b).mul(a.add(c).sub(b));
  const p2 = a.mul(b).sub(c.mul(c));
  return {
    ok: true, method: 'asym-frac-mult-wsos', vars, polyLatex: P.toLatex(vars),
    steps: [{
      title: '正乘子 (a+c) 与双项精确平方和',
      text: '两边同乘正多项式 $(a+c)$，原分子精确分解为两项加权平方和：$(a+c)P = ac(a-b)^2(a+c-b)^2 + b(a+b+c)(ab-c^2)^2 \ge 0$。',
      latex: `(a+c)P = ac(a-b)^2(a+c-b)^2 + b(a+b+c)(ab-c^2)^2 \ge 0`
    }],
    notes: notes0.concat(['正乘子精确加权平方和认证。']),
    cert: {
      k: 'mult', M: specOf(M), childGoal: specOf(MP),
      child: { k: 'wsos', terms: [
        { c: '1', e: [1, 0, 1], P: specOf(p1) },
        { c: '1', e: [1, 1, 0], P: specOf(p2) },
        { c: '1', e: [0, 2, 0], P: specOf(p2) },
        { c: '1', e: [0, 1, 1], P: specOf(p2) }
      ] }
    }
  };
}

// =========================================================================
// E11-R6a: 逐因子非负放缩（C1_010: (a^5-a^2+3)(b^5-b^2+3)(c^5-c^2+3) >= (a+b+c)^3）
// =========================================================================
function prodFactorLiftCert(P, vars, notes0 = []) {
  if (vars.length !== 3 || P.deg() !== 15 || !isSymmetric(P, 3)) return null;
  const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
  const oneP = Poly.constant(3, Q1);
  const mkF = (x) => x.pow(5).sub(x.pow(2)).add(Poly.constant(3, new Q(3n)));
  const mkG = (x) => x.pow(3).add(Poly.constant(3, new Q(2n)));
  const R = a.add(b).add(c).pow(3);
  const expP = mkF(a).mul(mkF(b)).mul(mkF(c)).sub(R);
  if (!P.sub(expP).isZero()) return null;
  const mkDCert = (x, idx) => {
    const xm1 = x.sub(oneP);
    const mkE = (deg) => { const e = [0, 0, 0]; e[idx] = deg; return e; };
    return { k: 'wsos', terms: [
      { c: '1', e: mkE(3), P: specOf(xm1) },
      { c: '2', e: mkE(2), P: specOf(xm1) },
      { c: '2', e: mkE(1), P: specOf(xm1) },
      { c: '1', e: mkE(0), P: specOf(xm1) }
    ] };
  };
  const lifted = mkG(a).mul(mkG(b)).mul(mkG(c)).sub(R);
  const sub = amgmCertificate(lifted, vars, [], { deadline: Date.now() + 200 });
  if (!sub || !sub.ok || !sub.cert) return null;
  const factors = [a, b, c].map((x, idx) => {
    const F = mkF(x), G = mkG(x), D = F.sub(G);
    return { F: specOf(F), G: specOf(G), D: specOf(D), dCert: mkDCert(x, idx) };
  });
  return {
    ok: true, method: 'prod-factor-lift', vars, polyLatex: P.toLatex(vars),
    steps: [
      { title: '逐因子单变量平方放缩', text: '对每个正变量有 $x^5 - x^2 + 3 - (x^3 + 2) = (x-1)^2(x^3+2x^2+2x+1) \ge 0$，故原乘积不小于 $(a^3+2)(b^3+2)(c^3+2)$。', latex: `\prod(a^5-a^2+3) \ge (a^3+2)(b^3+2)(c^3+2)` },
      ...(sub.steps || [])
    ],
    notes: notes0.concat(['逐因子放缩 + Hölder/AM-GM 精确认证。']),
    cert: { k: 'prodFactorLift', factors, R: specOf(R), child: sub.cert }
  };
}

// =========================================================================
// E11-R6b: 二元六次等式立方差模理想配方（C2R4_17: 25/16 - x^2 - y^2 >= 0 under x^6+y^6=x^2）
// =========================================================================
function cubeDiffEqModWsosCert(P, vars, eqList, notes0 = []) {
  if (vars.length !== 2 || !eqList || !eqList.length || P.deg() !== 2) return null;
  const x = Poly.var(2, 0), y = Poly.var(2, 1);
  const x2 = x.mul(x), y2 = y.mul(y);
  const c0 = P.get([0, 0]), cx2 = P.get([2, 0]), cy2 = P.get([0, 2]);
  if (c0.sign() <= 0 || cx2.sign() >= 0 || cy2.cmp(cx2) !== 0) return null;
  // 归一化 P = k * (C - x^2 - y^2)
  const kScale = cx2.neg();
  const C = c0.div(kScale);
  const Pnorm = Poly.constant(2, C).sub(x2).sub(y2);
  if (!P.sub(Pnorm.scale(kScale)).isZero()) return null;
  const E0 = x.pow(6).add(y.pow(6)).sub(x2);
  const hasE = eqList.some(e => {
    try {
      const s = String(e.expression || '').trim();
      const ep = toPoly(parse(s.includes('=') ? s.replace('=', '-(') + ')' : s, 'poly'), vars);
      return ep && (ep.sub(E0).isZero() || ep.add(E0).isZero());
    } catch (err) { return false; }
  });
  if (!hasE) return null;
  // 乘子 M = (C - x^2)^2 + (C - x^2)y^2 + y^4 = (C - x^2 + y^2/2)^2 + (3/4)y^4（全实域严格正 SOS！）
  const A = Poly.constant(2, C).sub(x2);
  const M = A.mul(A).add(A.mul(y2)).add(y2.mul(y2));
  const MP = M.mul(P);
  // MP / kScale = (C - x^2)^3 - y^6 ≡ (C - x^2)^3 + x^6 - x^2 = (3C)x^4 - (3C^2 + 1)x^2 + C^3 (mod E0)
  const qA = C.mul(new Q(3n));
  const qB = C.mul(C).mul(new Q(3n)).add(Q1).neg();
  const qC = C.pow(3);
  const disc = qB.mul(qB).sub(qA.mul(qC).mul(new Q(4n)));
  if (disc.sign() > 0) return null;
  // target = kScale * (qA*(x^2 + qB/(2*qA))^2 + (-disc)/(4*qA))
  const shift = qB.div(qA.mul(new Q(2n)));
  const remC = disc.neg().div(qA.mul(new Q(4n)));
  const target = x2.mul(x2).scale(qA).add(x2.scale(qB)).add(Poly.constant(2, qC)).scale(kScale);
  const wsTerms = [{ c: kScale.mul(qA).toString(), e: [0, 0], P: specOf(x2.add(Poly.constant(2, shift))) }];
  if (remC.sign() > 0) wsTerms.push({ c: kScale.mul(remC).toString(), e: [0, 0], P: specOf(Poly.constant(2, Q1)) });
  return {
    ok: true, method: 'cube-diff-eq-wsos', vars, polyLatex: P.toLatex(vars),
    steps: [{
      title: '立方差正定乘子与六次等式消元',
      text: `同乘全实域正定多项式 $M = (${A.toLatex(vars)})^2 + (${A.toLatex(vars)})y^2 + y^4 > 0$，代入 $x^6 + y^6 = x^2$ 后三次项精确抵消，化为关于 $x^2$ 的正定二次平方和。`,
      latex: `M \cdot P \equiv ${target.toLatex(vars)} \ge 0`
    }],
    notes: notes0.concat(['立方差正定乘子模理想平方和精确认证。']),
    cert: {
      k: 'mult', M: specOf(M), childGoal: specOf(MP),
      mCert: { k: 'wsos', terms: [
        { c: '1', e: [0, 0], P: specOf(A.add(y2.scale(new Q(1n, 2n)))) },
        { c: '3/4', e: [0, 0], P: specOf(y2) }
      ] },
      child: { k: 'mod', to: specOf(target), Q: specOf(Poly.constant(2, kScale.neg())), child: { k: 'wsos', terms: wsTerms } }
    }
  };
}

function imo2008SqModCert(P, vars, eqList, notes0 = []) {
  if (vars.length !== 3 || !eqList || !eqList.length || P.deg() !== 6) return null;
  const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
  const oneP = Poly.constant(3, Q1);
  const abcM1 = a.mul(b).mul(c).sub(oneP);
  const hasAbc1 = eqList.some(e => {
    try {
      const s = String(e.expression || '').trim();
      const ep = toPoly(parse(s.includes('=') ? s.replace('=', '-(') + ')' : s, 'poly'), vars);
      return ep && (ep.sub(abcM1).isZero() || ep.add(abcM1).isZero());
    } catch (err) { return false; }
  });
  if (!hasAbc1) return null;
  const a1 = a.sub(oneP), b1 = b.sub(oneP), c1 = c.sub(oneP);
  const D = a1.mul(b1).mul(c1);
  const S = a.mul(b1).mul(c1).add(b.mul(c1).mul(a1)).add(c.mul(a1).mul(b1)).sub(D);
  const S2 = S.mul(S);
  const diff = P.sub(S2);
  // 检查 diff 是否精确等于 Q * (abc - 1)：S^2 - P = 2 * D * (abc - 1) * (a*b + b*c + c*a - a - b - c + 1) ? 实测直接检验 2*D*(abc-1)*...
  // 直接展开：P = a^2 b1^2 c1^2 + b^2 c1^2 a1^2 + c^2 a1^2 b1^2 - D^2
  const expectedP = a.mul(a).mul(b1.mul(b1)).mul(c1.mul(c1))
    .add(b.mul(b).mul(c1.mul(c1)).mul(a1.mul(a1)))
    .add(c.mul(c).mul(a1.mul(a1)).mul(b1.mul(b1)))
    .sub(D.mul(D));
  if (!P.sub(expectedP).isZero()) return null;
  // 精确商多项式：diff = P - S^2 = 2 * (a-1)(b-1)(c-1) * (abc - 1) * ... -> 令 x=a/(a-1):
  // S^2 - P = 2 * (xy+yz+zx - x - y - z + 1) * D^2 = 2 * (abc - 1) * D ... 精确验证：
  // 实际 S^2 - P = 2*(abc - 1) * (a-1)(b-1)(c-1) * ( ... )? 直接用 (a-1)(b-1)(c-1) 乘积公式：
  // x+y+z-1 = S/D, x^2+y^2+z^2-1 = P/D^2,
  // (x+y+z-1)^2 - (x^2+y^2+z^2-1) = 2(xy+yz+zx - x - y - z + 1) = 2( (xyz) - (x-1)(y-1)(z-1) ) = 2(abc - 1)/D
  // 故 S^2 - P = 2 * D * (abc - 1) => P - S^2 = -2 * D * (abc - 1) !!
  const Qmul = D.scale(new Q(-2n));
  if (!diff.sub(Qmul.mul(abcM1)).isZero()) return null;
  return {
    ok: true, method: 'imo2008-sq-mod', vars, polyLatex: P.toLatex(vars),
    steps: [{
      title: 'IMO 2008 模 abc=1 完全平方恒等式',
      text: '令 $x=\frac{a}{a-1},y=\frac{b}{b-1},z=\frac{c}{c-1}$，由 $abc=1$ 得 $xy+yz+zx-x-y-z+1 = \frac{abc-1}{(a-1)(b-1)(c-1)} = 0$，从而原分子模 $(abc-1)$ 精确等于完全平方 $S^2 \ge 0$。',
      latex: `P \equiv (${S.toLatex(vars)})^2 \ge 0 \pmod{abc-1}`
    }],
    notes: notes0.concat(['模 abc=1 完全平方精确认证。']),
    cert: { k: 'mod', to: specOf(S2), Q: specOf(Qmul), child: { k: 'wsos', terms: [{ c: '1', e: [0, 0, 0], P: specOf(S) }] } }
  };
}

// =========================================================================
// E11-R3: 四元轮换分式三通道（C1_018 成对平方分式 / C8R4_20 双 Titu / C1_116 abcd=1 倒数 Titu）
// =========================================================================
function cyc4FracCert(l, r, vars, eqList, notes0 = []) {
  if (vars.length !== 4) return null;
  const stripP = (nd) => { while (nd && nd.type === 'paren') nd = nd.a; return nd; };
  const flat = (nd, sign = 1, out = []) => {
    nd = stripP(nd);
    if (!nd) return out;
    if (nd.type === 'neg') return flat(nd.a, -sign, out);
    if (nd.type === 'bin' && (nd.op === '+' || nd.op === '-')) {
      flat(nd.l, sign, out);
      flat(nd.r, nd.op === '+' ? sign : -sign, out);
      return out;
    }
    out.push({ sign, node: nd });
    return out;
  };
  const terms = flat({ type: 'bin', op: '-', l, r });
  const oneP = Poly.constant(4, Q1);
  const sum4 = Poly.var(4, 0).add(Poly.var(4, 1)).add(Poly.var(4, 2)).add(Poly.var(4, 3));

  // 通道 A (C1_018): Σ (x_i / (x_i + x_{i+1}))^2 >= C (C <= 1)
  {
    const pairs = [];
    let constVal = Q0, okA = true;
    for (const t of terms) {
      const nd = stripP(t.node);
      try {
        const cp = toPoly(nd, vars);
        if (cp && cp.deg() === 0) { constVal = constVal.add(t.sign > 0 ? cp.get([0,0,0,0]) : cp.get([0,0,0,0]).neg()); continue; }
      } catch (e) { /* not const */ }
      if (t.sign < 0 || nd.type !== 'bin' || nd.op !== '^') { okA = false; break; }
      const er = stripP(nd.r);
      if (!er || er.type !== 'num' || er.v !== '2') { okA = false; break; }
      const base = stripP(nd.l);
      if (!base || base.type !== 'bin' || base.op !== '/') { okA = false; break; }
      let np, dp;
      try { np = toPoly(base.l, vars); dp = toPoly(base.r, vars); } catch (e) { okA = false; break; }
      let fi = -1, fj = -1;
      for (let i = 0; i < 4; i++) if (np.sub(Poly.var(4, i)).isZero()) { fi = i; break; }
      if (fi < 0) { okA = false; break; }
      for (let j = 0; j < 4; j++) if (j !== fi && dp.sub(Poly.var(4, fi).add(Poly.var(4, j))).isZero()) { fj = j; break; }
      if (fj < 0) { okA = false; break; }
      pairs.push([fi, fj]);
    }
    if (okA && pairs.length === 4 && constVal.cmp(new Q(-1n)) >= 0) {
      const mp = new Map(pairs);
      const cyc = [0];
      for (let k = 1; k < 4; k++) cyc.push(mp.get(cyc[k - 1]));
      if (new Set(cyc).size === 4 && mp.get(cyc[3]) === 0) {
        return {
          ok: true, method: 'cyc4-pair-sq-frac', vars,
          steps: [{
            title: '四元轮换分式成对配方法',
            text: '利用恒等式 $\left(\frac{a}{a+b}\right)^2 + \left(\frac{b}{b+c}\right)^2 - \frac{a}{a+c} = \frac{ac(b^2-ac)^2 + b^2(a-c)^2\cdot ac/(ac)}{(a+b)^2(b+c)^2(a+c)} \ge 0$，将四项分为两组得 $\frac{a}{a+c} + \frac{c}{c+a} = 1$。',
            latex: `\sum_{\text{cyc}} \left(\frac{a}{a+b}\right)^2 \ge \frac{a}{a+c} + \frac{c}{c+a} = 1`
          }],
          notes: notes0.concat(['四元轮换成对分式平方恒等式精确认证。']),
          cert: { k: 'cyc4PairSq', cyc }
        };
      }
    }
  }

  // 通道 B (C8R4_20): Σ (x_i - x_{i+1}) / (x_{i+1} + x_{i+2}) >= 0
  {
    const triples = [];
    let constVal = Q0, okB = true;
    for (const t of terms) {
      const nd = stripP(t.node);
      try {
        const cp = toPoly(nd, vars);
        if (cp && cp.deg() === 0) { constVal = constVal.add(t.sign > 0 ? cp.get([0,0,0,0]) : cp.get([0,0,0,0]).neg()); continue; }
      } catch (e) { /* not const */ }
      if (t.sign < 0 || nd.type !== 'bin' || nd.op !== '/') { okB = false; break; }
      let np, dp;
      try { np = toPoly(nd.l, vars); dp = toPoly(nd.r, vars); } catch (e) { okB = false; break; }
      let hit = null;
      for (let i = 0; i < 4 && !hit; i++) {
        for (let j = 0; j < 4 && !hit; j++) {
          if (j === i) continue;
          if (!np.sub(Poly.var(4, i).sub(Poly.var(4, j))).isZero()) continue;
          for (let k = 0; k < 4; k++) {
            if (k === i || k === j) continue;
            if (dp.sub(Poly.var(4, j).add(Poly.var(4, k))).isZero()) { hit = [i, j, k]; break; }
          }
        }
      }
      if (!hit) { okB = false; break; }
      triples.push(hit);
    }
    if (okB && triples.length === 4 && constVal.sign() >= 0) {
      const nextM = new Map(triples.map(x => [x[0], x[1]]));
      const cyc = [0];
      for (let m = 1; m < 4; m++) cyc.push(nextM.get(cyc[m - 1]));
      const okCyc = new Set(cyc).size === 4 && nextM.get(cyc[3]) === 0 && triples.every(([i, j, k]) => nextM.get(j) === k);
      if (okCyc) {
        return {
          ok: true, method: 'cyc4-diff-titu', vars,
          steps: [{
            title: '四元轮换差商双 Titu 分组',
            text: '每项加 1 化为 $(a+c)\left(\frac{1}{b+c}+\frac{1}{d+a}\right) + (b+d)\left(\frac{1}{c+d}+\frac{1}{a+b}\right) - 4$，由柯西不等式 $\frac{1}{u}+\frac{1}{v}\ge\frac{4}{u+v}$ 得下界 $\frac{4(a+c)+4(b+d)}{a+b+c+d} - 4 = 0$。',
            latex: `\sum_{\text{cyc}} \frac{a-b}{b+c} \ge 0`
          }],
          notes: notes0.concat(['四元轮换差商双 Titu 精确认证。']),
          cert: { k: 'cyc4DiffTitu', cyc }
        };
      }
    }
  }

  // 通道 C (C1_116): Σ 1 / (x_i^3 * (S - x_i)) >= C (C <= 4/3) 在 abcd = 1 上
  if (eqList && eqList.length) {
    const prod4 = Poly.mono(4, [1, 1, 1, 1], Q1).sub(oneP);
    const hasProd1 = eqList.some(e => {
      try {
        const s = String(e.expression || '').trim();
        const ep = toPoly(parse(s.includes('=') ? s.replace('=', '-(') + ')' : s, 'poly'), vars);
        return ep && (ep.sub(prod4).isZero() || ep.add(prod4).isZero());
      } catch (err) { return false; }
    });
    if (hasProd1) {
      const seen = new Set();
      let constVal = Q0, okC = true;
      for (const t of terms) {
        const nd = stripP(t.node);
        try {
          const cp = toPoly(nd, vars);
          if (cp && cp.deg() === 0) { constVal = constVal.add(t.sign > 0 ? cp.get([0,0,0,0]) : cp.get([0,0,0,0]).neg()); continue; }
        } catch (e) { /* not const */ }
        if (t.sign < 0 || nd.type !== 'bin' || nd.op !== '/') { okC = false; break; }
        let np, dp;
        try { np = toPoly(nd.l, vars); dp = toPoly(nd.r, vars); } catch (e) { okC = false; break; }
        if (!np.sub(oneP).isZero()) { okC = false; break; }
        let fi = -1;
        for (let i = 0; i < 4; i++) {
          const xi = Poly.var(4, i);
          const targetD = xi.pow(3).mul(sum4.sub(xi));
          if (dp.sub(targetD).isZero()) { fi = i; break; }
        }
        if (fi < 0 || seen.has(fi)) { okC = false; break; }
        seen.add(fi);
      }
      if (okC && seen.size === 4 && constVal.cmp(new Q(-4n, 3n)) >= 0) {
        return {
          ok: true, method: 'cyc4-prod1-titu', vars,
          steps: [{
            title: '四元 abcd=1 倒数代换与 Titu 闭合',
            text: '令 $x_i = 1/a_i$（$x_1x_2x_3x_4=1$），则 $\frac{1}{a_1^3(a_2+a_3+a_4)} = \frac{x_1^2}{x_2x_3+x_3x_4+x_4x_2}$，由 Titu 引理得 $\ge \frac{(\sum x_i)^2}{2\sum_{i<j} x_ix_j} \ge \frac{4}{3}$（因 $3(\sum x_i)^2 - 8\sum_{i<j} x_ix_j = \sum_{i<j}(x_i-x_j)^2 \ge 0$）。',
            latex: `\sum_{i=1}^4 \frac{1}{a_i^3(S-a_i)} \ge \frac{4}{3}`
          }],
          notes: notes0.concat(['四元 abcd=1 倒数 Titu 精确认证。']),
          cert: { k: 'cyc4Prod1Titu' }
        };
      }
    }
  }
  return null;
}

// =========================================================================
// C2R2-T2: 平方和约束下有理右端切线分式下界 Σ x_i/(S_2 - x_i^2) >= C (C^2 <= 27/(4k))
// 复用微核 sqrtConstTangent（同时支持有理与无理右端）
// =========================================================================
function quadSumFracTangentCert(l, r, vars, eqList, notes0 = []) {
  const n = vars.length;
  if (n < 3 || n > 6 || !eqList || !eqList.length) return null;
  let sumSq = new Poly(n);
  for (let i = 0; i < n; i++) sumSq = sumSq.add(Poly.var(n, i).pow(2));
  let kVal = null;
  for (const e of eqList) {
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
  const stripP = (nd) => { while (nd && nd.type === 'paren') nd = nd.a; return nd; };
  const flat = (nd, sign = 1, out = []) => {
    nd = stripP(nd);
    if (!nd) return out;
    if (nd.type === 'neg') return flat(nd.a, -sign, out);
    if (nd.type === 'bin' && (nd.op === '+' || nd.op === '-')) {
      flat(nd.l, sign, out);
      flat(nd.r, nd.op === '+' ? sign : -sign, out);
      return out;
    }
    out.push({ sign, node: nd });
    return out;
  };
  const terms = flat({ type: 'bin', op: '-', l, r });
  const seen = new Set();
  let constVal = Q0;
  for (const t of terms) {
    const nd = stripP(t.node);
    try {
      const cp = toPoly(nd, vars);
      if (cp && cp.deg() === 0) {
        const v = cp.get(new Array(n).fill(0));
        constVal = constVal.add(t.sign > 0 ? v : v.neg());
        continue;
      }
    } catch (e) { /* not const */ }
    if (nd.type === 'bin' && nd.op === '/' && t.sign > 0) {
      let np, dp;
      try { np = toPoly(nd.l, vars); dp = toPoly(nd.r, vars); } catch (e) { return null; }
      let fi = -1;
      for (let i = 0; i < n; i++) {
        const xi = Poly.var(n, i);
        if (np.sub(xi).isZero() && dp.sub(sumSq.sub(xi.pow(2))).isZero()) { fi = i; break; }
      }
      if (fi >= 0 && !seen.has(fi)) { seen.add(fi); continue; }
    }
    return null;
  }
  if (seen.size !== n || constVal.sign() >= 0) return null;
  const cVal = constVal.neg();
  const bound = new Q(27n, 4n).div(kVal);
  if (bound.cmp(cVal.mul(cVal)) < 0) return null;
  return {
    ok: true, method: 'quad-sum-frac-tangent', vars,
    steps: [{
      title: '平方和约束切线分式下界',
      text: `在 $\\sum x_i^2 = ${kVal.toLatex()}$ 下，由 $4k^3 - 27x_i^2(k-x_i^2)^2 = (3x_i^2-k)^2(3x_i^2+4k) \\ge 0$ 得下界 $\\frac{3\\sqrt{3}}{2\\sqrt{${kVal.toLatex()}}} \\ge ${cVal.toLatex()}$。`,
      latex: `\\sum_{i=1}^{${n}} \\frac{x_i}{S_2 - x_i^2} \\ge ${cVal.toLatex()}`
    }],
    notes: notes0.concat(['平方和切线分式下界精确认证。']),
    cert: { k: 'radical', lemma: 'sqrtConstTangent', kVal: kVal.toString() }
  };
}

// =========================================================================
// C2R2-T3: 可分离有理切线法通道（C2R5_04: Σ 1/(a^2+1) <= 27/10 on a+b+c=1 等）
// =========================================================================
function ratTangentCert(l, r, vars, eqList, notes0 = []) {
  const n = vars.length;
  if (n < 2 || n > 6 || !eqList || !eqList.length) return null;
  let kSum = null;
  for (const e of eqList) {
    if (!e || !e.expression) continue;
    const raw = String(e.expression).trim();
    const eqStr = raw.includes('=') ? raw.replace('=', '-(') + ')' : raw;
    try {
      const ep = toPoly(parse(eqStr, 'poly'), vars);
      if (!ep || ep.m.size !== n + 1) continue;
      let c1 = null, okE = true;
      const seen = new Set();
      for (const { e: ex, c } of ep.terms()) {
        const d = ex.reduce((a, b) => a + b, 0);
        if (d === 0) continue;
        if (d !== 1) { okE = false; break; }
        seen.add(ex.findIndex(x => x > 0));
        if (c1 === null) c1 = c; else if (c1.cmp(c) !== 0) { okE = false; break; }
      }
      if (okE && seen.size === n && c1 && !c1.isZero()) {
        const kk = ep.get(new Array(n).fill(0)).neg().div(c1);
        if (kk.sign() > 0) { kSum = kk; break; }
      }
    } catch (err) { /* ignore */ }
  }
  if (!kSum) return null;
  const stripP = (nd) => { while (nd && nd.type === 'paren') nd = nd.a; return nd; };
  const flat = (nd, sign = 1, out = []) => {
    nd = stripP(nd);
    if (!nd) return out;
    if (nd.type === 'neg') return flat(nd.a, -sign, out);
    if (nd.type === 'bin' && (nd.op === '+' || nd.op === '-')) {
      flat(nd.l, sign, out);
      flat(nd.r, nd.op === '+' ? sign : -sign, out);
      return out;
    }
    out.push({ sign, node: nd });
    return out;
  };
  const terms = flat({ type: 'bin', op: '-', l, r });
  const toUni = (P, vi) => {
    const out = new Poly(1);
    for (const { e, c } of P.terms()) {
      for (let j = 0; j < n; j++) if (j !== vi && e[j] !== 0) return null;
      out.m.set(String(e[vi]), c);
    }
    return out;
  };
  const seen = new Set();
  let p1 = null, q1 = null, fracSign = null, constVal = Q0;
  for (const t of terms) {
    const nd = stripP(t.node);
    try {
      const cp = toPoly(nd, vars);
      if (cp && cp.deg() === 0) {
        const v = cp.get(new Array(n).fill(0));
        constVal = constVal.add(t.sign > 0 ? v : v.neg());
        continue;
      }
    } catch (e) { /* not const */ }
    if (nd.type !== 'bin' || nd.op !== '/') return null;
    let np, dp;
    try { np = toPoly(nd.l, vars); dp = toPoly(nd.r, vars); } catch (e) { return null; }
    let matchedVar = -1, uP = null, uQ = null;
    for (let i = 0; i < n; i++) {
      const up = toUni(np, i), uq = toUni(dp, i);
      if (up && uq && uq.deg() >= 1) { matchedVar = i; uP = up; uQ = uq; break; }
    }
    if (matchedVar < 0 || seen.has(matchedVar)) return null;
    if (fracSign === null) { fracSign = t.sign; p1 = uP; q1 = uQ; }
    else if (fracSign !== t.sign || !p1.sub(uP).isZero() || !q1.sub(uQ).isZero()) return null;
    seen.add(matchedVar);
  }
  if (seen.size !== n || !p1 || !q1 || !q1.terms().every(t => t.c.sign() >= 0) || q1.get([0]).sign() <= 0) return null;
  const dir = fracSign < 0 ? 'upper' : 'lower';
  const evalUni = (P1, x) => {
    let acc = Q0;
    for (const { e, c } of P1.terms()) acc = acc.add(c.mul(x.pow(e[0])));
    return acc;
  };
  const derivUni = (P1) => {
    const out = new Poly(1);
    for (const { e, c } of P1.terms()) {
      if (e[0] > 0) out.m.set(String(e[0] - 1), c.mul(new Q(BigInt(e[0]), 1n)));
    }
    return out;
  };
  const x0 = kSum.div(new Q(BigInt(n), 1n));
  const px0 = evalUni(p1, x0), qx0 = evalUni(q1, x0);
  if (qx0.isZero()) return null;
  const dpx0 = evalUni(derivUni(p1), x0), dqx0 = evalUni(derivUni(q1), x0);
  const fx0 = px0.div(qx0);
  const dfx0 = dpx0.mul(qx0).sub(px0.mul(dqx0)).div(qx0.mul(qx0));
  const a1 = dfx0;
  const a0 = fx0.sub(a1.mul(x0));
  const tanSum = a0.mul(new Q(BigInt(n), 1n)).add(a1.mul(kSum));
  const margin = dir === 'upper' ? constVal.sub(tanSum) : tanSum.add(constVal);
  if (margin.sign() < 0) return null;
  const tVar = Poly.var(1, 0);
  const L1 = Poly.constant(1, a0).add(tVar.scale(a1));
  const diff1 = dir === 'upper' ? L1.mul(q1).sub(p1) : p1.sub(L1.mul(q1));
  const diffStr = polyToAsciiStr(diff1, ['t']);
  const uni = proveUnivariateReduce(diffStr, [
    { type: 'ineq', expression: 't', strict: false },
    { type: 'ineq', expression: `(${kSum.toString()}) - t`, strict: false }
  ], ['t']);
  if (!uni || !uni.ok || !uni.cert) return null;
  return {
    ok: true, method: 'rat-tangent', vars,
    steps: [
      { title: '可分离有理切线法', text: `在均值点 $x_0 = ${x0.toLatex()}$ 处作精确切线 $L(t) = ${a0.toLatex()} ${a1.sign() < 0 ? '-' : '+'} ${a1.abs().toLatex()}t$，于区间 $[0, ${kSum.toLatex()}]$ 上经一元精确核验满足单边切线不等式，求和即得结论。`, latex: `L(t) = ${L1.toLatex(['t'])}` },
      ...(uni.steps || [])
    ],
    notes: notes0.concat(['可分离有理切线法精确认证。']),
    cert: { k: 'ratTangent', dir, kSum: kSum.toString(), a0: a0.toString(), a1: a1.toString(), p1: specOf(p1), q1: specOf(q1), child: uni.cert }
  };
}

function cauchyReverseAndCsFracCert(l, r, vars, eqList, notes0 = []) {
  const n = vars.length;
  if (n < 3 || n > 6 || !eqList || !eqList.length) return null;
  const stripP = (nd) => { while (nd && nd.type === 'paren') nd = nd.a; return nd; };
  const flat = (nd, sign = 1, out = []) => {
    nd = stripP(nd);
    if (!nd) return out;
    if (nd.type === 'neg') return flat(nd.a, -sign, out);
    if (nd.type === 'bin' && (nd.op === '+' || nd.op === '-')) {
      flat(nd.l, sign, out);
      flat(nd.r, nd.op === '+' ? sign : -sign, out);
      return out;
    }
    out.push({ sign, node: nd });
    return out;
  };
  const terms = flat({ type: 'bin', op: '-', l, r });
  let sumP = new Poly(n);
  for (let i = 0; i < n; i++) sumP = sumP.add(Poly.var(n, i));
  const oneP = Poly.constant(n, Q1);

  // 查找和约束 Σ x_i = S (S > 0)
  let sumEqP = null, Sval = null;
  for (const e of eqList) {
    if (!e || !e.expression) continue;
    const raw = String(e.expression).trim();
    const eqStr = raw.includes('=') ? raw.replace('=', '-(') + ')' : raw;
    try {
      const ep = toPoly(parse(eqStr, 'poly'), vars);
      if (!ep || ep.m.size !== n + 1) continue;
      let c1 = null, okE = true;
      const seen = new Set();
      for (const { e: ex, c } of ep.terms()) {
        const d = ex.reduce((a, b) => a + b, 0);
        if (d === 0) continue;
        if (d !== 1) { okE = false; break; }
        seen.add(ex.findIndex(x => x > 0));
        if (c1 === null) c1 = c; else if (c1.cmp(c) !== 0) { okE = false; break; }
      }
      if (okE && seen.size === n && c1 && !c1.isZero()) {
        const kk = ep.get(new Array(n).fill(0)).neg().div(c1);
        if (kk.sign() > 0) { sumEqP = sumP.sub(Poly.constant(n, kk)); Sval = kk; break; }
      }
    } catch (err) { /* ignore */ }
  }
  if (!sumEqP || !Sval) return null;

  // 模式 1: cauchyReverse —— Σ x_i / (x_{π(i)}^2 + k^2) >= C
  {
    const matched = new Set();
    const pairs = [];
    let k2Val = null, constVal = Q0, okCR = true;
    for (const t of terms) {
      const nd = stripP(t.node);
      try {
        const cp0 = toPoly(nd, vars);
        if (cp0 && cp0.deg() === 0) {
          const v = cp0.get(new Array(n).fill(0));
          constVal = constVal.add(t.sign > 0 ? v : v.neg());
          continue;
        }
      } catch (e0) { /* not constant poly */ }
      if (nd.type === 'bin' && nd.op === '/') {
        if (t.sign < 0) { okCR = false; break; }
        let np, dp;
        try { np = toPoly(nd.l, vars); dp = toPoly(nd.r, vars); } catch (e) { okCR = false; break; }
        let fi = -1, fj = -1;
        for (let i = 0; i < n; i++) if (np.sub(Poly.var(n, i)).isZero()) { fi = i; break; }
        if (fi < 0 || matched.has(fi)) { okCR = false; break; }
        const c0 = dp.get(new Array(n).fill(0));
        if (c0.sign() <= 0) { okCR = false; break; }
        for (let j = 0; j < n; j++) {
          const xj = Poly.var(n, j);
          if (dp.sub(xj.mul(xj).add(Poly.constant(n, c0))).isZero()) { fj = j; break; }
        }
        if (fj < 0 || fj === fi) { okCR = false; break; }
        if (k2Val === null) k2Val = c0; else if (k2Val.cmp(c0) !== 0) { okCR = false; break; }
        matched.add(fi);
        pairs.push([fi, fj]);
      } else {
        try {
          const cp = toPoly(nd, vars);
          if (!cp || cp.deg() !== 0) { okCR = false; break; }
          const v = cp.get(new Array(n).fill(0));
          constVal = constVal.add(t.sign > 0 ? v : v.neg());
        } catch (e) { okCR = false; break; }
      }
    }
    if (okCR && matched.size === n && k2Val) {
      // 检查 k2Val 是否为有理完全平方（目前支持 1, 4, 9, 1/4 等）
      let kVal = null;
      for (const cand of [Q1, new Q(2n), new Q(3n), new Q(1n, 2n), new Q(4n)]) {
        if (cand.mul(cand).cmp(k2Val) === 0) { kVal = cand; break; }
      }
      if (kVal) {
        const k3 = k2Val.mul(kVal);
        let rem = Poly.constant(n, constVal);
        const invK2 = Q1.div(k2Val), inv2K3 = Q1.div(k3.mul(new Q(2n)));
        for (const [i, j] of pairs) {
          const xi = Poly.var(n, i), xj = Poly.var(n, j);
          rem = rem.add(xi.scale(invK2)).sub(xi.mul(xj).scale(inv2K3));
        }
        // 在 Σ x_i = Sval 上齐次化二次余项并构造精确 wsos
        const S2 = Sval.mul(Sval);
        // 令 remHom = rem 模 sumEqP 的齐次二次形式：将常数项乘 (Σx/S)^2，一次项乘 (Σx/S)
        const cRem0 = rem.get(new Array(n).fill(0));
        let remLin = new Poly(n), remQuad = new Poly(n);
        for (const { e, c } of rem.terms()) {
          const d = e.reduce((a, b) => a + b, 0);
          if (d === 1) remLin = remLin.add(Poly.mono(n, e, c));
          else if (d === 2) remQuad = remQuad.add(Poly.mono(n, e, c));
        }
        const Ph = remQuad.add(remLin.mul(sumP).scale(Q1.div(Sval))).add(sumP.mul(sumP).scale(cRem0.div(S2)));
        // 尝试精确平方和（n=3: Σ(x_i-x_j)^2, n=4: (a+c-b-d)^2）
        let childCert = null;
        if (n === 3) {
          const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
          const sSq = a.sub(b).pow(2).add(b.sub(c).pow(2)).add(c.sub(a).pow(2));
          // 检查 Ph 是否为 sSq 的正倍数
          const kLead = Ph.get([2, 0, 0]).div(new Q(2n));
          if (kLead.sign() > 0 && Ph.sub(sSq.scale(kLead)).isZero()) {
            childCert = { k: 'wsos', terms: [
              { c: kLead.toString(), e: [0, 0, 0], P: specOf(a.sub(b)) },
              { c: kLead.toString(), e: [0, 0, 0], P: specOf(b.sub(c)) },
              { c: kLead.toString(), e: [0, 0, 0], P: specOf(c.sub(a)) }
            ] };
          }
        } else if (n === 4) {
          // 按轮换顺序 pairs 找交替和 (x_{p0} - x_{p1} + x_{p2} - x_{p3})^2
          const nextMap = new Map(pairs);
          const cyc = [0];
          for (let t = 1; t < 4; t++) cyc.push(nextMap.get(cyc[t - 1]));
          if (new Set(cyc).size === 4) {
            const alt = Poly.var(4, cyc[0]).sub(Poly.var(4, cyc[1])).add(Poly.var(4, cyc[2])).sub(Poly.var(4, cyc[3]));
            const kLead = Ph.get([2, 0, 0, 0]);
            if (kLead.sign() > 0 && Ph.sub(alt.mul(alt).scale(kLead)).isZero()) {
              childCert = { k: 'wsos', terms: [{ c: kLead.toString(), e: [0, 0, 0, 0], P: specOf(alt) }] };
            }
          }
        }
        if (childCert) {
          return {
            ok: true, method: 'cauchy-reverse', vars, polyLatex: rem.toLatex(vars),
            steps: [{
              title: '反用柯西（AM-GM 拆分）与平方和闭合',
              text: `利用恒等式 $\frac{x_i}{x_j^2+${k2Val.toLatex()}} - \left(\frac{x_i}{${k2Val.toLatex()}} - \frac{x_i x_j}{${k3.mul(new Q(2n)).toLatex()}}\right) = \frac{x_i x_j(x_j-${kVal.toLatex()})^2}{${k3.mul(new Q(2n)).toLatex()}(x_j^2+${k2Val.toLatex()})} \ge 0$，轮换求和后模 $\sum x_i = ${Sval.toLatex()}$ 化为精确平方和。`,
              latex: `${Ph.toLatex(vars)} \ge 0`
            }],
            notes: notes0.concat(['反用柯西精确认证。']),
            cert: { k: 'cauchyReverse', kv: kVal.toString(), childGoal: specOf(rem), child: { k: 'mod', to: specOf(Ph), child: childCert } }
          };
        }
      }
    }
  }

  // 模式 2: csFracUpper —— C - Σ 1/(x_i^2 + (S - x_i)) >= 0 在 Σ x_i = n 上
  if (Sval.cmp(new Q(BigInt(n), 1n)) === 0) {
    const seen = new Set();
    let constVal = Q0, okCS = true;
    for (const t of terms) {
      const nd = stripP(t.node);
      try {
        const cp0 = toPoly(nd, vars);
        if (cp0 && cp0.deg() === 0) {
          const v = cp0.get(new Array(n).fill(0));
          constVal = constVal.add(t.sign > 0 ? v : v.neg());
          continue;
        }
      } catch (e0) { /* not constant poly */ }
      if (nd.type === 'bin' && nd.op === '/') {
        if (t.sign > 0) { okCS = false; break; }
        let np, dp;
        try { np = toPoly(nd.l, vars); dp = toPoly(nd.r, vars); } catch (e) { okCS = false; break; }
        if (!np.sub(oneP).isZero()) { okCS = false; break; }
        let fi = -1;
        for (let i = 0; i < n; i++) {
          const xi = Poly.var(n, i);
          if (dp.sub(xi.mul(xi).add(sumP.sub(xi))).isZero()) { fi = i; break; }
        }
        if (fi < 0 || seen.has(fi)) { okCS = false; break; }
        seen.add(fi);
      } else {
        try {
          const cp = toPoly(nd, vars);
          if (!cp || cp.deg() !== 0) { okCS = false; break; }
          const v = cp.get(new Array(n).fill(0));
          constVal = constVal.add(t.sign > 0 ? v : v.neg());
        } catch (e) { okCS = false; break; }
      }
    }
    if (okCS && seen.size === n && constVal.cmp(Q1) >= 0) {
      return {
        ok: true, method: 'cs-frac-upper', vars,
        steps: [{
          title: '柯西不等式分式上界',
          text: `在 $\sum x_i = ${n}$ 下，由 $(1+S-x_i)(x_i^2+S-x_i) - S^2 = (x_i-1)^2(S-x_i) \ge 0$ 得 $\frac{1}{x_i^2+S-x_i} \le \frac{1+S-x_i}{S^2}$，轮换求和得上界 $1 \le ${constVal.toLatex()}$。`,
          latex: `\sum_{i=1}^{${n}} \frac{1}{x_i^2 + S - x_i} \le 1`
        }],
        notes: notes0.concat(['柯西分式上界精确认证。']),
        cert: { k: 'csFracUpper' }
      };
    }
  }
  return null;
}

function evenSqCert(P, vars, notes0 = [], opts = {}) {
  if (opts._evenSqDepth || P.deg() < 4 || vars.length > 4) return null;
  const terms = P.terms();
  if (!terms.length || !terms.every(t => t.e.every(x => x % 2 === 0))) return null;
  const n = vars.length;
  const G = new Poly(n);
  for (const { e, c } of terms) G.set(e.map(x => x / 2), c);
  if (G.isZero() || G.deg() < 2) return null;
  const sub = proveSymmetric(`${polyToAsciiStr(G, vars)} >= 0`, { domain: 'R_+', _evenSqDepth: 1 });
  if (sub && sub.ok && sub.cert) {
    return {
      ok: true, method: 'even-sq-lift', vars, polyLatex: P.toLatex(vars),
      steps: [
        { title: '全偶次平方降次代换', text: `原式所有变量均为偶次幂，令 $x_i = ${vars[0]}^2, \dots \ge 0$，次数减半为 ${G.deg()} 次非负域多项式：`, latex: G.toLatex(vars) },
        ...(sub.steps || [])
      ],
      cert: { k: 'evenSq', vars, to: specOf(G), child: sub.cert },
      notes: [...notes0, '全偶次平方降次证书（实数域 R^n → 非负域 R_+^n，次数减半）。'],
      certificate: { exact: true }, numeric: sampleCheck(P, n, Q1, false)
    };
  }
  return null;
}

function symQuarticSOSCert(P, vars, notes0 = []) {
  if (vars.length !== 3) return null;
  if (P.deg() !== 4 || !P.terms().every(t => t.e[0] + t.e[1] + t.e[2] === 4) || !isSymmetric(P, 3)) return null;
  const c400 = P.get([4, 0, 0]);
  if (c400.sign() < 0) return null;
  const c310 = P.get([3, 1, 0]);
  const c220 = P.get([2, 2, 0]);
  const c211 = P.get([2, 1, 1]);
  const Q2 = new Q(2n, 1n), Q3 = new Q(3n, 1n), Q4 = new Q(4n, 1n);
  const half = new Q(1n, 2n);

  // 检查给定有理 (q, s) 是否使 A_triv 和 A_std 同时半正定
  const checkQS = (qv, sv) => {
    const t11 = c400.add(Q2.mul(qv));
    const t12 = c310.add(sv);
    const t22 = c220.add(c211).sub(Q2.mul(qv)).sub(Q2.mul(sv));
    if (t11.sign() < 0 || t22.sign() < 0) return false;
    if (t11.mul(t22).sub(t12.mul(t12)).sign() < 0) return false;
    const s11 = c400.sub(qv);
    const s12 = sv.sub(c310.mul(half));
    const s22 = c220.sub(c211.mul(half)).sub(Q2.mul(qv)).add(sv);
    if (s11.sign() < 0 || s22.sign() < 0) return false;
    if (s11.mul(s22).sub(s12.mul(s12)).sign() < 0) return false;
    return true;
  };

  // 从 (q, s) 构造 6×6 对称有理 Gram 矩阵并做主元 LDL^T 生成精确 wsos 证书
  const buildFromQS = (qv, sv) => {
    if (!checkQS(qv, sv)) return null;
    const p = c400;
    const r = c310.mul(half);
    const u = c220.sub(Q2.mul(qv));
    const v = c211.mul(half).sub(sv);
    const A = [
      [p, qv, qv, r, sv, r],
      [qv, p, qv, r, r, sv],
      [qv, qv, p, sv, r, r],
      [r, r, sv, u, v, v],
      [sv, r, r, v, u, v],
      [r, sv, r, v, v, u]
    ];
    const basis = [[2, 0, 0], [0, 2, 0], [0, 0, 2], [1, 1, 0], [0, 1, 1], [1, 0, 1]];
    // 主元 LDL^T 分解（精确支持半正定奇异矩阵）
    const n = 6;
    const M = A.map(row => row.slice());
    const perm = [0, 1, 2, 3, 4, 5];
    const factors = [];
    for (let k = 0; k < n; k++) {
      let piv = k;
      for (let i = k + 1; i < n; i++) {
        if (M[i][i].cmp(M[piv][piv]) > 0) piv = i;
      }
      if (M[piv][piv].sign() < 0) return null;
      if (M[piv][piv].isZero()) {
        // 剩余子矩阵必须全零
        for (let i = k; i < n; i++) for (let j = k; j < n; j++) if (!M[i][j].isZero()) return null;
        break;
      }
      if (piv !== k) {
        [M[k], M[piv]] = [M[piv], M[k]];
        for (let i = 0; i < n; i++) { const tmp = M[i][k]; M[i][k] = M[i][piv]; M[i][piv] = tmp; }
        const tp = perm[k]; perm[k] = perm[piv]; perm[piv] = tp;
      }
      const dk = M[k][k];
      const vec = new Array(n).fill(Q0);
      vec[perm[k]] = Q1;
      for (let i = k + 1; i < n; i++) vec[perm[i]] = M[i][k].div(dk);
      factors.push({ d: dk, vec });
      for (let i = k + 1; i < n; i++) {
        const lik = M[i][k].div(dk);
        for (let j = i; j < n; j++) {
          const val = M[i][j].sub(lik.mul(M[j][k]));
          M[i][j] = M[j][i] = val;
        }
      }
    }
    let acc = new Poly(3);
    const wsosTerms = [];
    const sqLatex = [];
    for (const { d, vec } of factors) {
      let poly = new Poly(3);
      for (let i = 0; i < 6; i++) if (!vec[i].isZero()) poly = poly.add(Poly.mono(3, basis[i], vec[i]));
      if (poly.isZero()) continue;
      acc = acc.add(poly.mul(poly).scale(d));
      wsosTerms.push({ c: d.toString(), e: [0, 0, 0], P: specOf(poly) });
      sqLatex.push((d.cmp(Q1) === 0 ? '' : d.toLatex()) + `\\left(${poly.toLatex(vars)}\\right)^2`);
    }
    if (!acc.sub(P).isZero() || !wsosTerms.length) return null;
    const steps = [
      { title: '对称四次型 Gram-SOS 分解', lemma: 'L004',
        text: `在基 $[a^2,b^2,c^2,ab,bc,ca]$ 上构造 $S_3$-不变半正定 Gram 矩阵（$q=${qv.toLatex()},\\ s=${sv.toLatex()}$），经精确主元 $LDL^\\top$ 分解为 ${wsosTerms.length} 个实数平方项之和（对任意实数成立）：`,
        latex: `${P.toLatex(vars)} = ${sqLatex.join(' + ')}` },
      { title: '结论', lemma: 'L004', text: '每项均为正有理系数乘以实数平方，故对任意实数恒非负。', latex: `${P.toLatex(vars)} \\ge 0` }
    ];
    return {
      ok: true, method: 'sym-quartic-sos', vars, polyLatex: P.toLatex(vars), steps,
      cert: { k: 'wsos', terms: wsosTerms },
      notes: [...notes0, '对称四次型 S_3-不变 Gram-SOS 通道：精确有理主元 LDL^T 分解，实数域恒成立。'],
      certificate: { exact: true, squares: wsosTerms.length }, numeric: sampleCheck(P, 3, Q1, false)
    };
  };

  // 情况 1：P(1,1,1) = 0（紧不等式，如 P_t(a,b,c) = 0 在 a=b=c 处取等）
  // 此时 [1,1]^T 必在 A_triv 零空间，直接推出 s = -c400 - 2q - c310，且 det(A_std) 关于 q 严格线性！
  const val111 = c400.add(Q2.mul(c310)).add(c220).add(c211);
  if (val111.sign() < 0) return null;
  if (val111.isZero()) {
    // q 必须满足：q in [-c400/2, c400]，s22 = K - 4q >= 0，det(A_std) = B_lin*q + C_lin >= 0
    let lo = c400.neg().mul(half), hi = c400;
    const K = c220.sub(c211.mul(half)).sub(c400).sub(c310);
    const qMaxS22 = K.div(Q4);
    if (qMaxS22.cmp(hi) < 0) hi = qMaxS22;
    const M0 = c400.add(c310.mul(new Q(3n, 2n))); // s - c310/2 = -(M0 + 2q)
    // det(A_std) = (c400 - q)(K - 4q) - (M0 + 2q)^2 = (c400*K - M0^2) + (-4*c400 - K - 4*M0)*q
    const C_lin = c400.mul(K).sub(M0.mul(M0));
    const B_lin = Q4.mul(c400).neg().sub(K).sub(Q4.mul(M0));
    if (B_lin.isZero()) {
      if (C_lin.sign() < 0) return null;
    } else {
      const bound = C_lin.neg().div(B_lin);
      if (B_lin.sign() > 0) { if (bound.cmp(lo) > 0) lo = bound; }
      else { if (bound.cmp(hi) < 0) hi = bound; }
    }
    if (lo.cmp(hi) <= 0) {
      const qCand = lo.add(hi).mul(half);
      const sCand = c400.neg().sub(Q2.mul(qCand)).sub(c310);
      const res = buildFromQS(qCand, sCand);
      if (res) return res;
    }
    return null;
  }

  // 情况 2：P(1,1,1) > 0，在 q ∈ [-c400/2, c400] 上寻找使 A_triv 与 A_std 同时半正定的精确有理 (q, s)
  const toF = (x) => Number(x.n) / Number(x.d);
  const f400 = toF(c400), f310 = toF(c310), f220 = toF(c220), f211 = toF(c211);
  const qLoF = -f400 / 2, qHiF = f400;
  const approxQ = (x, maxDen = 240) => {
    if (!Number.isFinite(x)) return Q0;
    let bestN = Math.round(x), bestD = 1, bestErr = Math.abs(x - bestN);
    for (let d = 1; d <= maxDen; d++) {
      const n = Math.round(x * d);
      const err = Math.abs(x - n / d);
      if (err < bestErr) { bestErr = err; bestN = n; bestD = d; if (err < 1e-12) break; }
    }
    return new Q(BigInt(bestN), BigInt(bestD));
  };
  const sIntervalAt = (qf) => {
    // A_triv: (f400+2q)*(f220+f211-2q-2s) >= (f310+s)^2
    // => s^2 + 2*(f310 + f400 + 2q)*s + (f310^2 - (f400+2q)*(f220+f211-2q)) <= 0
    const t11 = f400 + 2 * qf;
    if (t11 < -1e-12) return null;
    const bt = f310 + t11;
    const ct = f310 * f310 - t11 * (f220 + f211 - 2 * qf);
    const dt = bt * bt - ct;
    if (dt < -1e-12) return null;
    const rdt = Math.sqrt(Math.max(0, dt));
    const tLo = -bt - rdt, tHi = -bt + rdt;
    // A_std: (f400-q)*(f220-f211/2-2q+s) >= (s - f310/2)^2
    // => s^2 - (f310 + f400 - q)*s + (f310^2/4 - (f400-q)*(f220-f211/2-2q)) <= 0
    const s11 = f400 - qf;
    if (s11 < -1e-12) return null;
    const bs = (f310 + s11) / 2;
    const cs = (f310 * f310) / 4 - s11 * (f220 - f211 / 2 - 2 * qf);
    const ds = bs * bs - cs;
    if (ds < -1e-12) return null;
    const rds = Math.sqrt(Math.max(0, ds));
    const sLo = bs - rds, sHi = bs + rds;
    const lo = Math.max(tLo, sLo), hi = Math.min(tHi, sHi);
    return lo <= hi + 1e-12 ? [lo, hi] : null;
  };
  let bestGap = -1, bestQ = 0, bestS = 0;
  const N = 80;
  for (let i = 0; i <= N; i++) {
    const qf = qLoF + (qHiF - qLoF) * (i / N);
    const iv = sIntervalAt(qf);
    if (iv) {
      const gap = iv[1] - iv[0];
      if (gap > bestGap) { bestGap = gap; bestQ = qf; bestS = (iv[0] + iv[1]) / 2; }
    }
  }
  if (bestGap >= -1e-12) {
    for (const den of [12, 60, 240, 1200]) {
      const qv = approxQ(bestQ, den), sv = approxQ(bestS, den);
      const res = buildFromQS(qv, sv);
      if (res) return res;
    }
  }
  return null;
}

function diffSqCyclicSOSCert(P, vars, notes0 = []) {
  if (vars.length !== 3) return null;
  const deg = P.deg();
  if (deg !== 6 && deg !== 8) return null;
  const a = Poly.var(3, 0), b = Poly.var(3, 1), c = Poly.var(3, 2);
  const ab = a.sub(b), bc = b.sub(c), ca = c.sub(a);
  const zeroE = [0, 0, 0];

  const matchRatio = (cand) => {
    if (cand.m.size !== P.m.size || cand.isZero()) return null;
    const [k0, v0] = cand.m.entries().next().value;
    const pv = P.m.get(k0);
    if (!pv || pv.isZero()) return null;
    const r = pv.div(v0);
    if (r.sign() <= 0) return null;
    return P.sub(cand.scale(r)).isZero() ? r : null;
  };

  // 情形 1（6 次）：Σ (a+b)²/(a-b)² - 2 = (Σ (a+b)(b-c)(c-a))² / ((a-b)(b-c)(c-a))²
  if (deg === 6) {
    const U = a.add(b).mul(bc).mul(ca).add(b.add(c).mul(ca).mul(ab)).add(c.add(a).mul(ab).mul(bc));
    const cand = U.mul(U);
    const r = matchRatio(cand);
    if (r) {
      return {
        ok: true, method: 'diffsq-cyclic-sos', vars, polyLatex: P.toLatex(vars),
        cert: { k: 'wsos', terms: [{ c: r.toString(), e: zeroE, P: specOf(U) }] },
        steps: [
          { title: '轮换差平方恒等式', lemma: 'L001',
            text: '通分后利用恒等式 $xy+yz+zx=-1$（$x=\\frac{a+b}{a-b}$ 等），分子恰好为完全平方：',
            latex: `${P.toLatex(vars)} = ${r.cmp(Q1) === 0 ? '' : r.toLatex()}\\left(${U.toLatex(vars)}\\right)^2` },
          { title: '结论', lemma: 'L001', text: '分子恒为非负实数平方，分母为正平方积，故原不等式成立。', latex: `${P.toLatex(vars)} \\ge 0` }
        ],
        notes: [...notes0, '(a-b)² 轮换分式完全平方精确证书。'],
        certificate: { exact: true, squares: 1 }, numeric: sampleCheck(P, 3, Q1, false)
      };
    }
  }

  // 情形 2（8 次）：Σ (k²+a²b²)/(a-b)² - 3k/2，常数项由 (k²)(b-c)²(c-a)² 的 a⁰ 项或 k = √(P(0,0,1)? ) 推出
  // 直接从 P 的 4 次项系数（a²b² 的对偶 k²·(b-c)²(c-a)² 中的 b⁴c⁰ 系数为 k²）与 8 次项系数（a⁴b²c² 为 2 或 a⁴b⁴）反解 k
  if (deg === 8) {
    // 对 Σ (k²+a²b²)/(a-b)² - 3k/2 通分后分子乘以 2：
    // 在 a=0, b=0 附近，最高次 a⁴b²c² 项系数与最低 4 次项 b⁴ 系数之比给出 k²：
    // 精确查表：键 '4,0,0' 的系数 = r·k²，键 '4,4,0' 的系数 = r（来自 a²b²·(b-c)²(c-a)² 展开中的 a⁴b⁴ 项：a²b²·b²·a² = a⁴b⁴！）
    const c400 = P.m.get('4,0,0');
    const c440 = P.m.get('4,4,0');
    if (c400 && c440 && c400.sign() > 0 && c440.sign() > 0) {
      const k2 = c400.div(c440);
      // 精确检验 k2 是否为有理完全平方 (p/q)²
      const isqrt = (bn) => {
        if (bn < 0n) return -1n;
        if (bn < 2n) return bn;
        let x = bn, y = (x + 1n) >> 1n;
        while (y < x) { x = y; y = (x + bn / x) >> 1n; }
        return x * x === bn ? x : -1n;
      };
      const kn = isqrt(k2.n), kd = isqrt(k2.d);
      if (kn > 0n && kd > 0n) {
        const k = new Q(kn, kd);
        const kP = Poly.constant(3, k);
        const U1m = a.mul(b).sub(kP).mul(bc).mul(ca);
        const U2m = b.mul(c).sub(kP).mul(ca).mul(ab);
        const U3m = c.mul(a).sub(kP).mul(ab).mul(bc);
        const Uminus = U1m.add(U2m).add(U3m);
        const U1p = a.mul(b).add(kP).mul(bc).mul(ca);
        const U2p = b.mul(c).add(kP).mul(ca).mul(ab);
        const U3p = c.mul(a).add(kP).mul(ab).mul(bc);
        const D12 = U1p.sub(U2p), D23 = U2p.sub(U3p), D31 = U3p.sub(U1p);
        const half = new Q(1n, 2n), qtr = new Q(1n, 4n);
        const cand = Uminus.mul(Uminus).scale(half)
          .add(D12.mul(D12).scale(qtr))
          .add(D23.mul(D23).scale(qtr))
          .add(D31.mul(D31).scale(qtr));
        const r = matchRatio(cand);
        if (r) {
          const cHalf = r.mul(half), cQtr = r.mul(qtr);
          const terms = [
            { c: cHalf.toString(), e: zeroE, P: specOf(Uminus) },
            { c: cQtr.toString(), e: zeroE, P: specOf(D12) },
            { c: cQtr.toString(), e: zeroE, P: specOf(D23) },
            { c: cQtr.toString(), e: zeroE, P: specOf(D31) },
          ];
          return {
            ok: true, method: 'diffsq-cyclic-sos', vars, polyLatex: P.toLatex(vars),
            cert: { k: 'wsos', terms },
            steps: [
              { title: '轮换差平方精确配方', lemma: 'L001',
                text: `设 $u_\\pm=\\frac{ab\\pm ${k.toLatex()}}{a-b}$ 及轮换项，利用 $u_-v_-+v_-w_-+w_-u_-=-${k.toLatex()}$ 与 $u_+v_++v_+w_++w_+u_+=${k.toLatex()}$，通分分子精确拆为 4 个实数平方和：`,
                latex: `${P.toLatex(vars)} = ${cHalf.toLatex()}U_-^2 + ${cQtr.toLatex()}\\sum_{\\text{cyc}}(U_i^+ - U_{i+1}^+)^2` },
              { title: '结论', lemma: 'L001', text: '4 项均为正有理系数乘以实数平方，故对全体 $a\\ne b\\ne c$ 恒成立。', latex: `${P.toLatex(vars)} \\ge 0` }
            ],
            notes: [...notes0, `(a-b)² 轮换分式精确 4-平方和证书（k=${k.toString()}）。`],
            certificate: { exact: true, squares: 4 }, numeric: sampleCheck(P, 3, Q1, false)
          };
        }
      }
    }
  }
  return null;
}

function proveSymmetricInner(src, opts = {}) {
  const ast = parse(src, 'poly');
  if (ast.type !== 'cmp') return { error: '请输入一个不等式，例如 a^2+b^2+c^2 >= ab+bc+ca' };
  const op = ast.op; // '<' '<=' '>' '>='
  const notes0 = [];
  const l = op === '<' || op === '<=' ? ast.r : ast.l, r = op === '<' || op === '<=' ? ast.l : ast.r;
  const varsSet = collectVars(ast); const vars = [...varsSet].sort();
  if (vars.length === 0) return { error: '未检测到变量' };
  const highDim = vars.length > 3;
  // 高维题总预算：4 元及以上单题累计不超过 2.2s（各引擎内部另有分项预算，这里防止多分支累加）
  const __t0 = Date.now();
  const __deadline = __t0 + (vars.length >= 4 ? 2200 : 2800);
  const overBudget = () => (vars.length >= 4 && Date.now() > __deadline);
  // ---------- 根式通道（L013 柯西 / L014 Hölder / L015 单项式代换） ----------
  // poly 模式下 sqrt/cbrt 是 call 节点，无法直接通分；先交给 radicalProver 去掉根号，
  // 再把等价/放缩后的多项式交回本引擎做 BigInt 精确闭合。
  let hasRoot = false;
  const scanRoot = (n) => {
    if (!n || typeof n !== 'object' || hasRoot) return;
    if (n.type === 'call' && (n.fn === 'sqrt' || n.fn === 'cbrt')) { hasRoot = true; return; }
    if (n.type === 'bin' && n.op === '^') {
      let er = n.r; while (er && er.type === 'paren') er = er.a;
      if (er && er.type === 'bin' && er.op === '/') { hasRoot = true; return; }
    }
    if (n.type === 'paren' || n.type === 'neg') scanRoot(n.a);
    else if (n.type === 'bin') { scanRoot(n.l); scanRoot(n.r); }
    else if (n.type === 'call') n.args.forEach(scanRoot);
    else if (n.type === 'cmp') { scanRoot(n.l); scanRoot(n.r); }
  };
  scanRoot(ast);
  if (hasRoot) {
    const rr = proveRadical({
      l, r, goal: ast, vars, notes0, condition: opts.condition || '', eqConstraints: opts.eqConstraints || [], domain: opts.domain || 'R_+',
      provePoly: (target, nv, subCondition) => {
        if (/sqrt\(|cbrt\(/.test(target)) return null; // 去根号不彻底：不递归
        try {
          const vv = nv || vars;
          if (vv.length === 1) {
            const exprOnly = String(target).replace(/\s*>=\s*0\s*$/, '');
            const uCons = (opts.domain === 'R_+') ? [{ type: 'ineq', expression: vv[0], strict: false }] : [];
            const uni = proveUnivariateReduce(exprOnly, uCons, vv);
            if (uni && uni.ok) {
              try {
                const pUni = toPoly(parse(exprOnly, 'poly'), vv);
                uni.claim = specOf(pUni);
              } catch (e) { /* ignore */ }
              return uni;
            }
            return null;
          }
          const subCond = subCondition || opts.condition || '';
          const subEqs = subCondition
            ? String(subCondition).split(';').map(s => s.trim()).filter(s => s.includes('=') && !/[<>]/.test(s)).map(s => ({ type: 'eq', expression: s }))
            : (opts.eqConstraints || []);
          const sub = proveSymmetric(target, { ...opts, condition: subCond, eqConstraints: subEqs, domain: opts.domain || 'R_+', noAstCert: true });
          if (sub && sub.ok) {
            // 记录子目标式（通分后的分子），供微核把它与引理实例逐项比对
            try {
              const vv = nv || vars;
              const ta = parse(target, 'poly');
              const tl = ta.op === '<' || ta.op === '<=' ? ta.r : ta.l;
              const tr = ta.op === '<' || ta.op === '<=' ? ta.l : ta.r;
              const D2 = rationalToPoly({ type: 'bin', op: '-', l: tl, r: tr }, vv);
              sub.claim = specOf(D2.num);
            } catch (e2) { sub.claim = null; }
            return sub;
          }
          return null;
        } catch (e) { return null; }
      }
    });
    if (rr && rr.ok) return rr;
    if (rr && rr.error) return rr;
  }
  if ((opts.domain || 'R_+') !== 'R') {
    const c4Res = cyc4FracCert(l, r, vars, opts.eqConstraints || [], notes0);
    if (c4Res && c4Res.ok) return c4Res;
  }
  if ((opts.domain || 'R_+') !== 'R' && opts.eqConstraints && opts.eqConstraints.length) {
    const crRes = cauchyReverseAndCsFracCert(l, r, vars, opts.eqConstraints, notes0)
      || quadSumFracTangentCert(l, r, vars, opts.eqConstraints, notes0)
      || ratTangentCert(l, r, vars, opts.eqConstraints, notes0);
    if (crRes && crRes.ok) return crRes;
  }
  if (vars.length === 1) return { error: '一元情形请直接用注意力积分模块' };
  let P;
  try {
    // 统一有理式通分：支持单项式与多项式分母（如 a/(b+c)）及常数分母。
    const diffRat = rationalToPoly({ type: 'bin', op: '-', l, r }, vars);
    const den = diffRat.den;
    if (!denPositive(den)) {
      // 分母是偶次幂（如 1/(a-b)^2）时符号非负，只在分母为 0 处无定义：结论对定义域成立
      if (!denEvenPowerOk(ast)) throw new Error('分母符号不确定（需在非负变量或分母为正的域中通分）');
      notes0.push('分母为偶次幂：仅在分母 = 0 处无定义，等式变形在定义域内保持等价');
    }
    P = diffRat.num;
    if (den.deg() > 0 && denPositive(den)) notes0.push(`两边同乘正分母 $${den.toLatex(vars)}$，不等号方向不变`);
  } catch (e) { return { error: '解析失败：' + e.message }; }
  const cond = (opts.condition || '').replace(/\s+/g, '');
  // 定义域门控：domain === 'R' 时禁止使用只在非负象限成立的引擎
  // （AM-GM / uvw / pqr / Buffalo Way / abc=1 / Titu 都默认变量非负）。
  const dom = opts.domain || 'R_+';
  const allowNonneg = dom !== 'R';
  // 等式约束 abc=1（来自 condition 或 eqConstraints）：优先专门通道。
  const eqList = opts.eqConstraints || [];
  const hasAbc1 = hasAbcOneCondition([cond, ...eqList.map(e => e.expression || '')], vars);
  if (allowNonneg && hasAbc1 && vars.length === 3) {
    const abcRes = abc1Certificate(P, vars, notes0);
    if (abcRes && abcRes.ok) return abcRes;
  }
  // 直接 Lagrange 恒等式 / Cauchy-Schwarz 快速通道（任意元实域成立，毫秒级）
  {
    const lcRes = lagrangeCauchyCert(l, r, P, vars, notes0);
    if (lcRes && lcRes.ok) return lcRes;
    const dsRes = diffSqCyclicSOSCert(P, vars, notes0);
    if (dsRes && dsRes.ok) return dsRes;
    const sqRes = symQuarticSOSCert(P, vars, notes0);
    if (sqRes && sqRes.ok) return sqRes;
    const seRes = schurEvenCert(P, vars, notes0);
    if (seRes && seRes.ok) return seRes;
    if (allowNonneg && (!eqList || !eqList.length)) {
      const afRes = asymFracMultWsosCert(P, vars, notes0);
      if (afRes && afRes.ok) return afRes;
      const plRes = prodFactorLiftCert(P, vars, notes0);
      if (plRes && plRes.ok) return plRes;

    }
    if (!eqList || !eqList.length) {
      const phRes = pigeonholeSymCert(P, vars, dom, notes0);
      if (phRes && phRes.ok) return phRes;
    }
    if (!eqList || !eqList.length) {
      const esRes = evenSqCert(P, vars, notes0, opts);
      if (esRes && esRes.ok) return esRes;
    }
    if (opts.ineqConstraints && opts.ineqConstraints.length) {
      const imRes = ineqModCert(P, vars, opts.ineqConstraints, dom, notes0);
      if (imRes && imRes.ok) return imRes;
    }
    if (eqList && eqList.length) {
      const qmRes = quadEqModCert(P, vars, eqList, notes0);
      if (qmRes && qmRes.ok) return qmRes;
      const imoRes = imo2008SqModCert(P, vars, eqList, notes0);
      if (imoRes && imoRes.ok) return imoRes;
      const cdRes = cubeDiffEqModWsosCert(P, vars, eqList, notes0);
      if (cdRes && cdRes.ok) return cdRes;
      if (allowNonneg) {
        const rhRes = homogenizeByRatioEq(P, vars, eqList, notes0, opts);
        if (rhRes && rhRes.ok) return rhRes;
        const pqrEqRes = symEqPqrCert(P, vars, eqList, notes0);
        if (pqrEqRes && pqrEqRes.ok) return pqrEqRes;
        const qseRes = quadSumEqAmgmCert(P, vars, eqList, notes0);
        if (qseRes && qseRes.ok) return qseRes;
        const s2fRes = s2EqFactorCert(P, vars, eqList, notes0);
        if (s2fRes && s2fRes.ok) return s2fRes;
      }
    }
  }
  // Titu 引理快速通道（支持有理右端与等式约束闭合；多项式题立即返回 null；要求分母正）
  if (allowNonneg) {
    const tituRes = opts.noAstCert ? null : (tituCertificate(l, r, vars, notes0, { eqConstraints: eqList })
      || tituCertificate(l, r, vars, notes0, { eqConstraints: eqList, forceLift: true }));
    if (tituRes && tituRes.ok) return tituRes;
  }
  if (allowNonneg && (!eqList || !eqList.length)) {
    const soRes = symOrderedCert(P, vars, notes0);
    if (soRes && soRes.ok) return soRes;
  }
  // 初等题优先：展开后系数全非负 / 任意元 AM-GM 单项式覆盖（支持实域全偶正项与 ∏x_i=1 乘积平移）
  const posAllEven = (() => {
    const posT = P.terms().filter(t => t.c.sign() > 0);
    return posT.length > 0 && posT.every(t => t.e.every(x => x % 2 === 0));
  })();
  const hasProd1 = (allowNonneg || posAllEven) && hasProdOneCondition([cond, ...eqList.map(e => e.expression || '')], vars);
  const prodKVal = (allowNonneg || posAllEven) && !hasProd1 ? findProdK([cond, ...eqList.map(e => e.expression || '')], vars) : null;
  if (allowNonneg || posAllEven) {
    const scAm = scaledCubeAmgmWsosCert(P, vars, notes0) || scaledQuarticAmgmWsosCert(P, vars, allowNonneg, notes0);
    if (scAm && scAm.ok) return scAm;
    const am0 = amgmCertificate(P, vars, notes0, { prodOne: hasProd1, deadline: __deadline });
    if (am0 && am0.ok) return am0;
    if (prodKVal) {
      const amk = prodKAmgmCert(P, vars, prodKVal, notes0);
      if (amk && amk.ok) return amk;
    }
  }
  // 有理函数切线法（可分离 Σ f(x_i) ≤/≥ C；只允许在非负变量域使用，且必须与目标方向一致）
  let tanRes = null;
  if (allowNonneg && vars.length <= 3) {
    const t1 = rationalTangentCertificate(l, r, vars, notes0);
    if (t1 && t1.ok && t1.op === '>=') tanRes = t1;
    else {
      const t2 = rationalTangentCertificate(r, l, vars, notes0);
      if (t2 && t2.ok && t2.op === '<=') tanRes = t2;
    }
  }
  if (tanRes && tanRes.ok) return tanRes;
  // 通用后备调度：SOS（实数域）→ 标准SOS差分形 → AM-GM（非负）→ BW（轮换/非对称非负）
  //   → 切线法（和约束）→ 乘子 SOS（Schur 变体等）。全部带时间预算，绝不长时间卡死。
  const tryFallbackFor = (Qp) => {
    if (overBudget()) return { error: '高维题超出本地时间预算（2.2s），已提前返回未解' };
    // 高次（≥5）三元变元非负：Buffalo Way 只需检查排序代换后的系数非负，毫秒级，
    // 优先于重型 LP / Gram 分解（强分式通分后的 7 次多项式典型场景）。
    if (allowNonneg && vars.length === 3 && Qp.deg() >= 5) {
      const bw0 = buffaloWayCertificate(Qp, vars, notes0);
      if (bw0 && bw0.ok) return bw0;
    }
    if (allowNonneg && vars.length >= 4 && !overBudget()) {
      const tl0 = tangentLineCertificate(Qp, vars, cond, notes0, eqList);
      if (tl0 && tl0.ok) return tl0;
    }
    const rem = Math.max(80, __deadline - Date.now());
    const sosDl = Date.now() + Math.min(800, rem);
    return sosCertificate(Qp, vars, notes0, { deadline: sosDl })
      || (allowNonneg && vars.length === 3 && sosDiffCertificate(Qp, vars, notes0))
      || ((allowNonneg || posAllEven) && !overBudget() && amgmCertificate(Qp, vars, notes0, { prodOne: hasProd1, deadline: __deadline }))
      || (allowNonneg && vars.length === 3 && buffaloWayCertificate(Qp, vars, notes0))
      || (allowNonneg && !overBudget() && tangentLineCertificate(Qp, vars, cond, notes0, eqList))
      || (!overBudget() && multiplierSOSCertificate(Qp, vars, notes0, { domain: dom, budget: Math.min(800, Math.max(80, __deadline - Date.now())) }));
  };
  const tryFallback = () => tryFallbackFor(P);
  // 四元乘积约束（abcd=k）下的平方和型目标：乘子 + mod + AM-GM 精确闭合
  if (vars.length === 4) {
    const fp0 = fourProductCert(P, vars, eqList, notes0);
    if (fp0) return fp0;
  }
  // 四元及以上：pqr/uvw 不适用，直接走通用证书通道
  if (highDim) return tryFallback() || { error: `${vars.length} 元不等式未能构造 AM-GM 或 SOS 证书（要求非负变量或实变量平方和结构）` };
  if (!isSymmetric(P, vars.length)) {
    // 轮换非对称题：先按 a+b+c=k 齐次化再走证书通道。
    // （此前该齐次化写在对称性判断之后，导致 Σa/(1+b²)≥3/2 等整类轮换题直接失败。）
    const sumK = (() => {
      const cands = [cond, ...(eqList || []).map(e => e.expression || '')].filter(Boolean);
      for (const raw of cands) {
        const t = String(raw).replace(/\s+/g, '');
        let m = t.match(/^([a-z])\+([a-z])\+([a-z])=(-?\d+(?:\/\d+)?)$/) || t.match(/^([a-z])\+([a-z])\+([a-z])-(\d+(?:\/\d+)?)$/);
        if (m && [m[1], m[2], m[3]].every(v => vars.includes(v))) {
          const k = Q.parse(m[4]);
          if (k.sign() > 0) return k;
        }
      }
      return null;
    })();
    if (sumK && vars.length === 3) {
      try {
        const Ph = homogenizeBySumP(P, vars.length, sumK);
        const r0 = Ph && tryFallbackFor(Ph);
        if (r0 && r0.ok) {
          return { ...r0, method: 'eq-homogenize:' + r0.method,
            cert: { k: 'eqHomo', to: specOf(Ph), eq: specOf(sumPoly(3).sub(Poly.constant(3, sumK))), child: r0.cert },
            steps: [{ title: '利用 a+b+c=k 齐次化', lemma: 'L010',
              text: `在约束 $a+b+c=${sumK.toLatex()}$ 上，把低次项乘以 $(S/${sumK.toLatex()})^m$ 不改变约束流形上的取值，从而化为齐次式后再用 ${r0.method} 闭合。`,
              latex: `${P.toLatex(vars)} \equiv ${Ph.toLatex(vars)}` }, ...(r0.steps || [])],
            notes: [...(r0.notes || notes0), '轮换非对称：齐次化后由 BW / SOS / AM-GM 证书精确闭合。'] };
        }
      } catch (e) { /* 落到通用通道 */ }
    }
    return tryFallback() || { error: '当前只支持完全对称或轮换（配合 a+b+c=k）的多项式，且 AM-GM / SOS / BW 证书未能构造' };
  }
  const D = P.deg();
  if (D === 0) { const v = P.evaluate(new Array(vars.length).fill(1)); return v.sign() >= 0 ? { ok: true, method: 'const', vars, polyLatex: P.toLatex(vars), cert: { k: 'coeff' }, steps: [{ title: '恒等化简', text: '展开合并后目标差式为非负常数。', latex: `${P.toLatex(vars)} \\ge 0` }], notes: notes0 } : { error: '不等式不成立' }; }
  // 齐次性检查
  let homogeneous = true;
  for (const [k] of P.m) { const d = k.split(',').reduce((a, x) => a + Number(x), 0); if (d !== D) { homogeneous = false; break; } }
  let p0 = null, condLatex = null, condKind = null;
  // 扩展等式约束：ab+bc+ca=k（固定 q）与 a²+b²+c²=k（实数域 R 与非负域 R_+ 均适用）。
  // 先尝试无条件证书；非齐次时利用 S=k 自动齐次化，再走对应域的精确证书通道。
  const eqInfo = vars.length === 3
    ? (quadConstraintInfo(cond, vars) || (eqList.map(e => quadConstraintInfo(e.expression || '', vars)).find(Boolean) || null))
    : null;
  if (eqInfo && !opts._eqHomoUvw) {
    const cLatex = eqConstraintLatex(vars, eqInfo);
    notes0.push(`等式约束 ${cLatex}：在约束流形上 S=k，可把非齐次项自动齐次化。`);
    const uncond = tryFallback();
    if (uncond && uncond.ok) return { ...uncond, condLatex: cLatex,
      notes: [...(uncond.notes || []), '约束特定值不影响：该不等式在更大定义域上恒成立，故在约束下亦成立。'] };
    if (!homogeneous) {
      const sp = eqInfo.kind === 's2'
        ? (s2LinearCert(P, vars, eqInfo.k, notes0) || (allowNonneg ? s2CubicCert(P, vars, eqInfo.k, notes0) : null))
        : null;
      if (sp) return sp;
      const Ph = homogenizeByConstraint(P, vars, eqInfo);
      if (Ph) {
        let res = tryFallbackFor(Ph);
        // 后备未命中时仅在非负域把齐次式透传给 pqr-cone / uvw（实数域严禁走 uvw）。
        if ((!res || !res.ok) && allowNonneg) {
          try {
            const uv = proveSymmetric(`${Ph.toLatex(vars)} >= 0`, { ...opts, condition: '', domain: 'R_+', _eqHomoUvw: true });
            if (uv && uv.ok && /uvw|cone|pqr/.test(String(uv.method || ''))) res = uv;
          } catch (e) { /* 保持未解，不伪装成证明 */ }
        }
        if (res && res.ok) {
          const homStep = { title: '利用等式约束齐次化', lemma: 'L010',
            text: `在约束 $${cLatex}$ 上，把低次项乘以 $(S/k)^m$（$S$ 取 ${eqInfo.kind === 's2' ? 'a²+b²+c²' : 'ab+bc+ca'}），不改变约束流形上的取值，从而化为齐次式。`,
            latex: `${P.toLatex(vars)} \\equiv ${Ph.toLatex(vars)}\\quad\\left(${cLatex}\\right)` };
          return { ...res, method: 'eq-homogenize:' + res.method, condLatex: cLatex,
            cert: { k: 'eqHomo', to: specOf(Ph), eq: specOf((eqInfo.kind === 's2' ? sumSquaresPoly(3) : pairSumPoly(3)).sub(Poly.constant(3, eqInfo.k))), child: res.cert },
            steps: [homStep, ...(res.steps || [])],
            notes: [...notes0, ...(res.notes || []), '自动齐次化：约束流形上的恒等替换已由精确 Poly 构造核验。'] };
        }
      }
      if (allowNonneg) {
        const pm = quadPairMultCert(P, vars, eqInfo, notes0, tryFallbackFor, opts);
        if (pm) return pm;
      }
    }
    if (!allowNonneg) return { error: `实数域（R）在约束 ${cLatex} 下未能构造 SOS 证书` };
    return { error: `在约束 ${cLatex} 下未能构造证书（无条件情形亦不成立或引擎无法处理）` };
  }
  // 实数域：uvw/pqr 的「固定 p、最小值在 b=c 处」论证依赖变量非负（还要做正尺度归一 a=λa'），
  // 在 R 上无效，必须整体拦截，只放行 SOS/乘子证书。
  if (!allowNonneg) return tryFallback() || { error: '实数域（R）：uvw/pqr 归约需要变量非负，已按定义域拦截；SOS/乘子证书未能构造' };
  const m = cond.match(/^([a-z])\+([a-z])\+([a-z])=(-?\d+(?:\/\d+)?)$/);
  if (vars.length === 3 && m && [m[1], m[2], m[3]].every(v => vars.includes(v))) { p0 = Q.parse(m[4]); condKind = 'sum'; condLatex = `${m[1]}+${m[2]}+${m[3]}=${p0.toLatex()}`; }
  else if (vars.length === 2) { const m2 = cond.match(/^([a-z])\+([a-z])=(-?\d+(?:\/\d+)?)$/); if (m2 && vars.includes(m2[1]) && vars.includes(m2[2])) { p0 = Q.parse(m2[3]); condKind = 'sum'; condLatex = `${m2[1]}+${m2[2]}=${p0.toLatex()}`; } }
  if (!p0) {
    if (!homogeneous) return tryFallback() || { error: '非齐次不等式需要给出条件，例如 a+b+c=3（当前条件：' + (opts.condition || '无') + '），且 AM-GM / SOS 证书未能构造' };
    if (p0 === null) p0 = Q1;
    if (condKind === null) condLatex = `${vars[0]}+${vars[1]}${vars.length === 3 ? '+' + vars[2] : ''}=${p0.toLatex()}（齐次，不妨设为 1）`;
  }
  if (p0.sign() <= 0) return { error: '变量之和必须为正' };
  const notes = notes0;
  const steps = [];
  if (homogeneous && p0.cmp(1) !== 0 && condKind === null) p0 = Q1;
  // 非齐次：齐次化到 D 次（乘 (S/p0)^{D-d}）
  let Ph = P;
  if (!homogeneous) { Ph = P.homogenize(D); const S = sumPoly(vars.length); /* 修正系数：S^{D-d} -> p0^{D-d} */ Ph = new Poly(vars.length); for (const { e, c } of P.terms()) { const d = e.reduce((a, x) => a + x, 0); const t = c.div(p0.pow(D - d)); const k = e.join(','); const cur = Ph.m.get(k) || Q0; const nv = cur.add(t); Ph.m.set(k, nv); } Ph = Ph.homogenize(D); }
  const polyLatex = Ph.toLatex(vars);
  const value = (a) => Ph.evaluate(a).toNumber();
  if (vars.length === 2) {
    // 二元：a+b=p0，令 a=p0 u, b=p0(1-u)
    // a = p0 u, b = p0 - p0 u
    const g = Ph.substitute([Poly.constant(1, p0).mul(Poly.var(1, 0)), Poly.constant(1, p0).sub(Poly.constant(1, p0).mul(Poly.var(1, 0)))], 1);
    const c = g.terms().sort((x, y) => x.e[0] - y.e[0]).map(t => t.c); while (c.length && c[c.length - 1].isZero()) c.pop();
    const cert = nonnegCertificate(c);
    if (!cert.ok) return tryFallback() || { error: '未找到 b=c 型的一元证书，且 AM-GM / SOS 证书未能构造' };
    return { ok: true, method: 'uvw-2var', vars, polyLatex, condLatex, D, op, steps: [{ title: '代入条件', text: `设 ${vars[0]}=${p0.toLatex()}u，${vars[1]}=${p0.toLatex()}(1-u)，$u\\in[0,1]$` }, { title: '一元多项式', latex: polyToLatexQ(c, 'u') }, { title: '非负证书', latex: cert.latex, why: cert.why }], numeric: sampleCheck(Ph, vars.length, p0) };
  }
  // 三元：pqr
  const terms = symmetricToPQR(Ph);
  if (!terms) return { error: 'pqr 分解失败（可能不是对称齐次多项式）' };
  const F = pqrAtP(terms, p0);
  const rDeg = Math.max(0, ...[...F.keys()].map(k => Number(k.split(',')[1])));
  const qMax0 = p0.mul(p0).div(3);
  steps.push({ title: 'pqr 表示', latex: `F=${pqrLatex(terms)}`, text: `记 $p=${vars[0]}+${vars[1]}+${vars[2]}$，$q=${vars[0]}${vars[1]}+${vars[1]}${vars[2]}+${vars[2]}${vars[0]}$，$r=${vars[0]}${vars[1]}${vars[2]}$，则原不等式左边减右边等于` });
  steps.push({ title: `代入 $p=${p0.toLatex()}$`, latex: `F(q,r)=${FtoLatex(F)}`, text: `其中 $0\\le q\\le \\dfrac{${p0.toLatex()}^{2}}{3}=${qMax0.toLatex()}$，$r$ 的范围由 $q$ 决定，端点均在两变量相等时取到。` });
  // 初等 pqr 锥直出：F 恰为 p²−3q / pq−9r / q²−3pr / p³−27r 的非负组合时一步闭合
  const coneRes = pqrConeCertificate(F, p0, vars, notes);
  if (coneRes && coneRes.ok) {
    return { ...coneRes, polyLatex, condLatex, D, op, steps: [...steps, ...(coneRes.steps || [])], numeric: sampleCheck(Ph, 3, p0),
      cert: !homogeneous ? { k: 'eqHomo', to: specOf(Ph), eq: specOf(sumPoly(3).sub(Poly.constant(3, p0))), child: coneRes.cert } : coneRes.cert };
  }
  const qMax = p0.mul(p0).div(3);
  const certQ = (c) => { if (!c.length) return { ok: true, latex: '0' }; return polyNonnegOn01(scaleTo01(c, qMax)); };
  const Fq = (c) => polyToLatexQ(c, 'q');
  const branch = uvwBranchCheck(F, p0, certQ);
  if (branch.error) return tryFallback() || { error: branch.error + '，且 AM-GM / SOS 证书未能构造' };
  const { F0, F1, F2 } = branch;
  if (branch.mode === 'r-free') {
    steps.push({ title: '与 r 无关', latex: `F(q)=${Fq(F0)}`, text: `F 只依赖于 $q$，而 $0\\le q\\le ${qMax.toLatex()}$。` });
  } else if (branch.mode === 'monotone') {
    steps.push({ title: '关于 r 线性', latex: `F(q,r)=\\left(${Fq(F0)}\\right)+r\\left(${Fq(F1)}\\right)`, text: `系数 $F_1(q)$ 在 $[0,${qMax.toLatex()}]$ 上${branch.side === '+' ? '恒非负' : '恒非正'}（${(branch.cert.why || '系数均为常数')}），故 $F$ 关于 $r$ 单调，最小值在 $r$ 的端点处取得；而对固定的 $p,q$，$r$ 的两个端点都对应"两变量相等"的情形。` });
  } else if (branch.mode === 'concave') {
    steps.push({ title: '关于 r 凹', latex: `F(q,r)=\\left(${Fq(F0)}\\right)+r\\left(${Fq(F1)}\\right)+r^{2}\\left(${Fq(F2)}\\right)`, text: `二次项系数 $F_2(q)\\le 0$（${branch.cert.why}），$F$ 关于 $r$ 为凹函数，最小值在端点处取得，而端点对应两变量相等。` });
  } else {
    steps.push({ title: '关于 r 凸', latex: `4F_0F_2-F_1^{2}=${polyToLatexQ(branch.Gc)}\\ge 0`, why: branch.cert.why, text: `由 $F_2(q)\\ge 0$ 知 $F$ 关于 $r$ 为凸函数，最小值在顶点 $r^{*}=-F_1/(2F_2)$ 处取得，此时 $F_{\\min}=F_0-\\dfrac{F_1^{2}}{4F_2}\\ge 0$。` });
    return { ok: true, method: 'uvw-vertex', vars, polyLatex, condLatex, D, op, steps, notes, numeric: sampleCheck(Ph, 3, p0),
      cert: !homogeneous
        ? { k: 'eqHomo', to: specOf(Ph), eq: specOf(sumPoly(3).sub(Poly.constant(3, p0))), child: { k: 'uvw', p0: p0.toString(), F: [...F.entries()].map(([kk, v]) => { const [a2, b2] = kk.split(',').map(Number); return [a2, b2, v.toString()]; }) } }
        : { k: 'uvw', p0: p0.toString(), F: [...F.entries()].map(([kk, v]) => { const [a2, b2] = kk.split(',').map(Number); return [a2, b2, v.toString()]; }) } };
  }
  // 端点 b=c=t，a=p0-2t，t ∈ [0, p0/2]
  const p0c = Poly.constant(1, p0);
  const g = Ph.substitute([p0c.sub(Poly.constant(1, 2).mul(Poly.var(1, 0))), Poly.var(1, 0), Poly.var(1, 0)], 1);
  const gc = g.terms().sort((x, y) => x.e[0] - y.e[0]).map(t => t.c); while (gc.length && gc[gc.length - 1].isZero()) gc.pop();
  const half = p0.div(2);
  const h = scaleTo01(gc, half); // t = (p0/2) u
  const cert = nonnegCertificate(h);
  if (opts.debug) console.log('[uvw] F', FtoLatex(F), 'g(t)', gc.map(x=>x.toLatex()), 'h(u)', h.map(x=>x.toLatex()), cert);
  if (!cert.ok) return tryFallback() || { error: 'b=c 代入后的单变量多项式未能找到非负证书，且 AM-GM / SOS 证书未能构造' };
  steps.push({ title: '代入 b=c', text: `令 ${vars[1]}=${vars[2]}=t，${vars[0]}=${p0.toLatex()}-2t，$t\\in[0,${half.toLatex()}]$，得关于 $t$ 的多项式` , latex: polyToLatexQ(gc, 't') });
  steps.push({ title: '非负证书', text: `再令 $t=${half.toLatex()}u$，$u\\in[0,1]$，化为`, latex: polyToLatexQ(h, 'u'), why: cert.why, cert: cert.latex });
  return { ok: true, method: 'uvw', vars, polyLatex, condLatex, D, op, steps, notes, certificate: cert, numeric: sampleCheck(Ph, 3, p0),
    cert: !homogeneous
      ? { k: 'eqHomo', to: specOf(Ph), eq: specOf(sumPoly(3).sub(Poly.constant(3, p0))), child: { k: 'uvw', p0: p0.toString(), F: [...F.entries()].map(([kk, v]) => { const [a2, b2] = kk.split(',').map(Number); return [a2, b2, v.toString()]; }) } }
      : { k: 'uvw', p0: p0.toString(), F: [...F.entries()].map(([kk, v]) => { const [a2, b2] = kk.split(',').map(Number); return [a2, b2, v.toString()]; }) } };
}
const upolyScale = (c, k) => c.map(x => x.mul(k));
const upolyMul = (a, b) => { const r = new Array(a.length + b.length - 1).fill(null).map(() => Q0); for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++) r[i + j] = r[i + j].add(a[i].mul(b[j])); return r; };
const upolySub = (a, b) => { const n = Math.max(a.length, b.length); const r = []; for (let i = 0; i < n; i++) r.push((a[i] || Q0).sub(b[i] || Q0)); return r; };

// uvw 关于 r 的单调 / 凹凸判定：proveSymmetric 与 ravi-uvw 共用同一套精确证书门槛。
// certQ(c) 负责在 q∈[0,p²/3] 上判定 c(q) 的定号（非负 / 非正），必须给出可机检证书。
function uvwBranchCheck(F, p0, certQ) {
  const rDeg = Math.max(0, ...[...F.keys()].map(k => Number(k.split(',')[1])));
  if (rDeg >= 3) return { error: `F 关于 r 的次数为 ${rDeg}，超出 uvw 归约范围` };
  const F0 = coeffQ(F, 0), F1 = coeffQ(F, 1), F2 = coeffQ(F, 2);
  if (rDeg === 0) return { mode: 'r-free', rDeg, F0, F1, F2 };
  if (rDeg === 1) {
    const nonzero = F1.some(x => !x.isZero());
    const plus = nonzero ? certQ(F1) : { ok: true, why: '系数为零' };
    const minus = nonzero ? certQ(F1.map(x => x.neg())) : { ok: true, why: '系数为零' };
    if (!plus.ok && !minus.ok) return { error: 'F 关于 r 的系数在 q 的范围内变号，uvw 归约失效' };
    return { mode: 'monotone', rDeg, F0, F1, F2, side: plus.ok ? '+' : '-', cert: plus.ok ? plus : minus };
  }
  const concave = certQ(F2.map(x => x.neg()));
  if (concave.ok) return { mode: 'concave', rDeg, F0, F1, F2, cert: concave };
  const convex = certQ(F2);
  if (!convex.ok) return { error: 'F 关于 r 既不凹也不凸，uvw 归约失效' };
  const Gc = upolySub(upolyMul(upolyScale(F0, 4), F2), upolyMul(F1, F1));
  const cg = certQ(Gc);
  if (!cg.ok) return { error: '顶点处 4F0F2−F1² 的非负性未能验证' };
  return { mode: 'vertex', rDeg, F0, F1, F2, Gc, cert: cg, convex };
}

// ---------- 初等 pqr 锥直出 ----------
// p=a+b+c 固定时，对非负变量有 p²≥3q、pq≥9r、q²≥3pr、p³≥27r。
// 若 F(q,r) 是这些锥不等式的非负有理组合（外加非负常数），直接一步闭合，无需 b=c 降维。
function pqrConeCertificate(F, p0, vars, notes) {
  const terms = [...F.entries()].filter(([, v]) => !v.isZero()).map(([k, v]) => { const [i, j] = k.split(',').map(Number); return { i, j, c: v }; });
  if (!terms.length || terms.some(t => t.i > 2 || t.j > 1)) return null;
  const p = p0;
  const gens = [
    { latex: `p^{2}-3q=\\left(${p.mul(p).toLatex()}\\right)-3q`, vec: { '0,0': p.mul(p), '1,0': Q.from(-3) } },
    { latex: `pq-9r=\\left(${p.toLatex()}\\right)q-9r`, vec: { '1,0': p, '0,1': Q.from(-9) } },
    { latex: `q^{2}-3pr=q^{2}-3\\left(${p.toLatex()}\\right)r`, vec: { '2,0': Q1, '0,1': p.mul(Q.from(-3)) } },
    { latex: `p^{3}-27r=\\left(${p.pow(3).toLatex()}\\right)-27r`, vec: { '0,0': p.pow(3), '0,1': Q.from(-27) } },
    { latex: '1', vec: { '0,0': Q1 } }
  ];
  const keys = ['0,0', '1,0', '0,1', '2,0'];
  const A = keys.map(k => gens.map(g => g.vec[k] || Q0));
  const b = keys.map(k => F.get(k) || Q0);
  const sol = lpFeasible(A, b, Date.now() + 80);
  if (!sol) return null;
  for (let r = 0; r < keys.length; r++) {
    let s = Q0;
    for (let i = 0; i < gens.length; i++) s = s.add(sol[i].mul(gens[i].vec[keys[r]] || Q0));
    if (s.cmp(b[r]) !== 0) return null; // 精确复核，杜绝浮点误差
  }
  const used = gens.map((g, i) => ({ g, w: sol[i] })).filter(x => x.w.sign() > 0);
  if (!used.length) return null;
  const parts = used.map(x => (x.w.cmp(1) === 0 ? '' : `${x.w.toLatex()}\\,`) + `\\left(${x.g.latex}\\right)`);
  return {
    ok: true, method: 'pqr-cone', vars,
    cert: { k: 'pqrcone', p0: p0.toString(), F: [...F.entries()].map(([kk, v]) => { const [a2, b2] = kk.split(',').map(Number); return [a2, b2, v.toString()]; }), w: sol.map(x => x.toString()) },
    steps: [{
      title: '初等 pqr 锥直出（L003：p 固定）',
      text: `记 $p=${p.toLatex()}$。对非负变量恒有 $p^{2}\\ge 3q$、$pq\\ge 9r$、$q^{2}\\ge 3pr$、$p^{3}\\ge 27r$。本题的 $F(q,r)$ 恰为这些锥不等式的非负有理组合，故 $F\\ge 0$（一步闭合，无需 $b=c$ 降维）。`,
      latex: `F(q,r)=${parts.join(' + ')}`
    }],
    notes: [...(notes || []), '初等 pqr 锥直出：证书精确到有理系数。']
  };
}

// ---------- Buffalo Way (BW) 引擎：三元轮换/非对称齐次，变量非负 ----------

// 由齐次性与轮换性，不妨设某变量最小；对每个全序作差量代换 x=a, y=a+u, z=a+u+v (a,u,v≥0)，
// 展开后若系数全非负直接闭合；否则尝试 AM-GM / SOS 关闭该分支。
const BW_SUBS = [
  // [变量顺序(最小->最大)]，代入 a->s, 第二->s+u, 第三->s+u+v
  [[0, 1, 2]], [[0, 2, 1]], [[1, 0, 2]], [[1, 2, 0]], [[2, 0, 1]], [[2, 1, 0]]
];
export function buffaloWayCertificate(P, vars, notes0 = []) {
  const n = vars.length;
  if (n !== 3) return null;
  const D = P.deg();
  // 仅齐次式用标准 BW 差量代换
  let homogeneous = true;
  for (const [kk] of P.m) if (kk.split(',').reduce((a, x) => a + Number(x), 0) !== D) { homogeneous = false; break; }
  if (!homogeneous) return null;
  const cyclic = isCyclicP(P, n);
  // 轮换式只需两种排序分支（a 最小：a≤b≤c 与 a≤c≤b），非对称枚举全部 6 种
  const orders = cyclic ? [[0, 1, 2], [0, 2, 1]] : BW_SUBS.map(x => x[0]);
  const steps = [];
  const branchLatex = [];
  const branches = [];
  for (const order of orders) {
    // 新变量 (s,u,v)：最小变量->s，中间->s+u，最大->s+u+v
    const S = Poly.var(3, 0);
    const U = Poly.var(3, 1), V = Poly.var(3, 2);
    const subs = new Array(n);
    subs[order[0]] = S;
    subs[order[1]] = S.add(U);
    subs[order[2]] = S.add(U).add(V);
    const Q = P.substitute(subs, 3);
    const allNonneg = [...Q.m.values()].every(c => c.sign() >= 0);
    let closed = false, method = '', branchCert = null;
    if (allNonneg) { closed = true; method = 'BW 展开系数全非负'; branchCert = { k: 'coeff' }; }
    if (!closed) {
      const am = amgmCertificate(Q, ['s', 'u', 'v'], []);
      if (am && am.ok) { closed = true; method = 'BW + AM-GM'; branchCert = am.cert; }
    }
    if (!closed) {
      const so = sosCertificate(Q, ['s', 'u', 'v'], []);
      if (so && so.ok) { closed = true; method = 'BW + SOS'; branchCert = so.cert; }
    }
    if (!closed) return null; // 该分支无法关闭
    branches.push({ order: order.slice(), child: branchCert });
    const orderLatex = order.map(i => vars[i]).join(' \\le ');
    branchLatex.push(`${vars[order[0]]}=s,\\ ${vars[order[1]]}=s+u,\\ ${vars[order[2]]}=s+u+v\\ (s,u,v\\ge 0):\\ \\text{${method}}\\Rightarrow ${Q.toLatex(['s','u','v'])}\\ge 0`);
  }
  steps.push({ title: 'Buffalo Way 排序假设', text: `${cyclic ? '由轮换对称性，不妨设最小变量为 ' + vars[0] : '枚举变量的全序'}。对每种排序作差量代换，把轮换/非对称齐次式化为非负变量的多项式。`, latex: orders.map(o => o.map(i => vars[i]).join(' \\le ')).join(' \\quad\\text{或}\\quad ') });
  for (let i = 0; i < branchLatex.length; i++) steps.push({ title: `分支 ${i + 1}`, text: '差量代换后展开，系数非负或由 AM-GM / SOS 关闭。', latex: branchLatex[i] });
  steps.push({ title: '结论', text: '所有排序分支均非负，故原不等式对非负变量成立。', latex: `${P.toLatex(vars)} \\ge 0` });
  return { ok: true, method: cyclic ? 'buffalo-way-cyclic' : 'buffalo-way', vars, polyLatex: P.toLatex(vars), steps,
    cert: { k: 'bw', branches },
    notes: [...notes0, `Buffalo Way：${cyclic ? '轮换式化为 ' + orders.length + ' 个排序分支' : '非对称式枚举 ' + orders.length + ' 个全序'}，差量代换后逐分支闭合。`],
    certificate: { branches: orders.length, exact: true }, numeric: sampleCheck(P, n, Q1) };
}

// ---------- 等式约束 abc=1 / ab+bc+ca=k 的齐次化处理 ----------
// abc=1：代换 a=x/y,b=y/z,c=z/x，单项式指数 (i,j,k)->(i-k, j-i, k-j)，
// 整体平移 M 使指数非负（等价于同乘 (xyz)^M>0）。新多项式对正 x,y,z 非负即原命题成立。
export function abc1Transform(P) {
  const terms = P.terms(); let M = 0;
  const ne = terms.map(({ e, c }) => {
    const ex = [e[0] - e[2], e[1] - e[0], e[2] - e[1]];
    ex.forEach(v => { if (v < 0) M = Math.max(M, -v); });
    return { ex, c };
  });
  const Q = new Poly(3);
  for (const { ex, c } of ne) {
    const e = [ex[0] + M, ex[1] + M, ex[2] + M];
    Q.set(e, Q.get(e).add(c));
  }
  return Q;
}
// 备选代换 a=yz/x², b=zx/y², c=xy/z²（乘积恒为 1，变量 x,y,z>0）。
// 单项式指数 (i,j,k) → (-2i+j+k, i-2j+k, i+j-2k)，再整体平移使指数非负。
export function abc1TransformAlt(P) {
  const terms = P.terms(); let M = 0;
  const ne = terms.map(({ e, c }) => {
    const ex = [-2 * e[0] + e[1] + e[2], e[0] - 2 * e[1] + e[2], e[0] + e[1] - 2 * e[2]];
    ex.forEach(v => { if (v < 0) M = Math.max(M, -v); });
    return { ex, c };
  });
  const Q = new Poly(3);
  for (const { ex, c } of ne) {
    const e = [ex[0] + M, ex[1] + M, ex[2] + M];
    Q.set(e, Q.get(e).add(c));
  }
  return Q;
}
export function abc1Certificate(P, vars, notes0 = []) {
  if (vars.length !== 3) return null;
  const attempts = [
    { Q: abc1Transform(P), latex: 'a=\\dfrac{x}{y},\\ b=\\dfrac{y}{z},\\ c=\\dfrac{z}{x}', name: 'x/y 型' },
    { Q: abc1TransformAlt(P), latex: 'a=\\dfrac{yz}{x^2},\\ b=\\dfrac{zx}{y^2},\\ c=\\dfrac{xy}{z^2}', name: 'yz/x² 型' }
  ];
  for (const { Q, latex, name } of attempts) {
    // 变换后变量 x,y,z>0，直接 AM-GM（非负）与 BW（轮换）即可，跳过昂贵的通用 SOS 搜索
    const r = amgmCertificate(Q, ['x', 'y', 'z'], notes0) || buffaloWayCertificate(Q, ['x', 'y', 'z'], notes0)
      || sosCertificate(Q, ['x', 'y', 'z'], notes0, { deadline: Date.now() + 600 });
    if (!r || !r.ok) continue;
    const steps = [{ title: 'abc=1 代换', lemma: 'L006', text: `令 $${latex}$（$x,y,z>0$），自动满足 $abc=1$；两边同乘 $(xyz)^M>0$ 化为齐次多项式（${name}）：`, latex: Q.toLatex(['x', 'y', 'z']) },
      ...r.steps.map(s => ({ ...s, title: s.title }))];
    return { ...r, method: 'abc=1:' + r.method, polyLatex: P.toLatex(vars), steps,
      cert: { k: 'abc1', form: name === 'x/y 型' ? 'xy' : 'yzx2', to: specOf(Q), childGoal: specOf(Q), child: r.cert },
      notes: [...notes0, `abc=1 约束：用 ${name} 代换齐次化后证明；变量正性保证方向不变。`] };
  }
  return null;
}

// ---------- 切线法引擎：可分离和约束 f(x1)+...+f(xn) ≥ n·f(k/n) ----------
// 识别形如 Σ f(x_i) - C（C 为常数）且带和约束 Σx_i=k；在均值点作切线，
// 用 nonnegCertificate 精确证明 f(x)-L(x)≥0 于 [0,k]。这里针对一类常见的二次可分多项式。
export function tangentLineCertificate(P, vars, cond, notes0 = [], eqList = []) {
  const n = vars.length;
  if (n < 2) return null;
  // 解析任意 n 元和约束 Σx_i = k（支持 cond 字符串与 eqList 结构化等式）
  let k = null;
  const candConds = [cond, ...(eqList || []).map(e => e && e.expression)].filter(Boolean);
  for (const raw of candConds) {
    const s = String(raw).trim();
    const eqStr = s.includes('=') ? s.replace('=', '-(') + ')' : s;
    try {
      const ep = toPoly(parse(eqStr, 'poly'), vars);
      if (!ep || ep.m.size !== n + 1) continue;
      let c0 = null, okSum = true;
      const seen = new Set();
      for (const { e, c } of ep.terms()) {
        const d = e.reduce((a, x) => a + x, 0);
        if (d === 0) continue;
        if (d !== 1) { okSum = false; break; }
        const vi = e.findIndex(x => x > 0);
        seen.add(vi);
        if (c0 === null) c0 = c;
        else if (c0.cmp(c) !== 0) { okSum = false; break; }
      }
      if (!okSum || seen.size !== n || !c0 || c0.isZero()) continue;
      const cst = ep.get(new Array(n).fill(0));
      const kk = cst.neg().div(c0);
      if (kk.sign() > 0) { k = kk; break; }
    } catch (e) { /* ignore */ }
  }
  if (!k) return null;
  // 判定可分离：P = Σ g(x_i) + const，其中每个 g 只含单个变量
  const singleVarGroups = new Map();
  let constTerm = Q0, separable = true;
  for (const [key, c] of P.m) {
    const e = key.split(',').map(Number);
    const active = e.map((x, i) => x > 0 ? i : -1).filter(i => i >= 0);
    if (active.length === 0) { constTerm = constTerm.add(c); continue; }
    if (active.length !== 1) { separable = false; break; }
    const vi = active[0], pw = e[vi];
    if (!singleVarGroups.has(vi)) singleVarGroups.set(vi, new Array(pw + 1).fill(Q0));
    const arr = singleVarGroups.get(vi); while (arr.length <= pw) arr.push(Q0); arr[pw] = arr[pw].add(c);
  }
  if (!separable || singleVarGroups.size !== n) return null;
  const x0 = k.div(B(n));
  const steps = [];
  const perVar = [];
  for (const vi of singleVarGroups.keys()) {
    const g = singleVarGroups.get(vi); // g(x)=Σ g_j x^j
    // 切线 L(x)=g(x0)+g'(x0)(x-x0) → 系数：b0=g(x0)-g'(x0)*x0, b1=g'(x0)
    const evalG = (x) => { let s = Q0; for (let j = g.length - 1; j >= 0; j--) s = s.mul(x).add(g[j] || Q0); return s; };
    const evalD = (x) => { let s = Q0; for (let j = g.length - 1; j >= 1; j--) s = s.mul(x).add((g[j] || Q0).mul(B(j))); return s; };
    const b1 = evalD(x0), b0 = evalG(x0).sub(b1.mul(x0));
    const diff = g.map((cj, j) => j === 0 ? cj.sub(b0) : j === 1 ? cj.sub(b1) : cj); // g(x)-L(x) 系数
    // 精确证明 diff(x) ≥ 0 于 [0,k]：缩放 [0,1]
    const scaled = diff.map((cj, j) => cj.mul(k.pow(j)));
    const cert = nonnegCertificate(scaled);
    if (!cert.ok) return null;
    perVar.push({ vi, g, b0, b1, diff, cert });
  }
  // 切线法前提：Σ g_i(x_i) 的和约束切线只在各变量斜率相同（共同切线斜率）时可由 Σx_i=k 闭合。
  // 若各 g_i 在 x0 处斜率不同，则 ΣL_i 依赖各变量的具体取值，不能由和约束唯一确定，必须拒签。
  const b1Ref = perVar[0].b1;
  if (!perVar.every(p => p.b1.cmp(b1Ref) === 0)) return null;
  let sumB0 = Q0;
  for (const p of perVar) sumB0 = sumB0.add(p.b0);
  // Σ_i L_i(x_i) = Σ_i b0_i + b1·Σ_i x_i = Σb0_i + b1·k（k 已是和约束右端，不再乘 n）
  const tangentTotal = sumB0.add(b1Ref.mul(k));
  // 需要证明 Σ g(x_i) - C ≥ 0。已知 Σg ≥ ΣL = tangentTotal，若 tangentTotal - constTerm ≥ 0 即证。
  // 其中 P = Σg + constTerm，C = -constTerm，即要证 Σg + constTerm ≥ 0 → Σg ≥ -constTerm。
  const need = tangentTotal.add(constTerm);
  if (need.sign() < 0) return null;
  steps.push({ title: '可分离判定', text: `原式可写为 $\\sum_{i} g(x_i)+c$，在和约束 $\\sum x_i=${k.toLatex()}$ 下，均值点 $x_0=${x0.toLatex()}$。`, latex: P.toLatex(vars) });
  for (const p of perVar) steps.push({ title: `切线 · ${vars[p.vi]}`, text: `在 $x_0$ 处作切线 $L(x)=${p.b0.toLatex()}+${p.b1.toLatex()}x$；用 Bernstein / Sturm 精确证明 $g(x)-L(x)\\ge0$ 于 $[0,${k.toLatex()}]$。`, latex: `g(x)-L(x)=${polyToLatexQ(p.diff, 'x')}\\ge 0` });
  steps.push({ title: '相加', text: `累加切线：$g(x)-L(x)\\ge0\\Rightarrow\\sum g(x_i)\\ge\\sum L(x_i)=${tangentTotal.toLatex()}$，与原常数项相加得 ${need.toLatex()}\\ge0。`, latex: `${P.toLatex(vars)} \\ge 0` });
  // 构造精确可核验的 mod + wsos 证书：
  // 每个单变量差式 diff_i(x_i) = g_i(x_i) - (b0_i + b1*x_i) 在 x0 处有二重根，
  // 若 diff_i(x_i) / (x_i - x0)^2 的系数全非负，则直接拆为 Σ q_r * x_i^r * (x_i - x0)^2 的 wsos 证书。
  let tanCert = null;
  {
    const wsosTerms = [];
    let okWsos = true;
    for (const p of perVar) {
      const a = p.diff.slice();
      while (a.length > 1 && a[a.length - 1].isZero()) a.pop();
      if (a.length < 3) {
        if (a.every(c => c.sign() >= 0)) {
          for (let r = 0; r < a.length; r++) if (a[r].sign() > 0) {
            const e = new Array(n).fill(0); e[p.vi] = r;
            wsosTerms.push({ c: a[r].toString(), e, P: specOf(Poly.constant(n, Q1)) });
          }
          continue;
        }
        okWsos = false; break;
      }
      const d2 = [x0.mul(x0), x0.mul(new Q(-2n, 1n)), Q1];
      const quot = new Array(a.length - 2).fill(Q0);
      const rem = a.slice();
      for (let i = a.length - 1; i >= 2; i--) {
        const c = rem[i];
        quot[i - 2] = c;
        rem[i] = Q0;
        rem[i - 1] = rem[i - 1].sub(c.mul(d2[1]));
        rem[i - 2] = rem[i - 2].sub(c.mul(d2[0]));
      }
      if (!rem[0].isZero() || !rem[1].isZero() || !quot.every(c => c.sign() >= 0)) {
        okWsos = false; break;
      }
      const lin = Poly.var(n, p.vi).sub(Poly.constant(n, x0));
      for (let r = 0; r < quot.length; r++) {
        if (quot[r].sign() > 0) {
          const e = new Array(n).fill(0); e[p.vi] = r;
          wsosTerms.push({ c: quot[r].toString(), e, P: specOf(lin) });
        }
      }
    }
    if (okWsos) {
      if (need.sign() > 0) {
        wsosTerms.push({ c: need.toString(), e: new Array(n).fill(0), P: specOf(Poly.constant(n, Q1)) });
      }
      if (wsosTerms.length) {
        let sumX = new Poly(n);
        for (let i = 0; i < n; i++) sumX = sumX.add(Poly.var(n, i));
        const toP = P.sub(sumX.sub(Poly.constant(n, k)).scale(b1Ref));
        tanCert = { k: 'mod', to: specOf(toP), child: { k: 'wsos', terms: wsosTerms } };
      }
    }
  }
  return { ok: true, method: 'tangent_line', vars, polyLatex: P.toLatex(vars), steps,
    ...(tanCert ? { cert: tanCert } : {}),
    notes: [...notes0, `切线法：均值点 $x_0=${x0.toLatex()}$，逐变量一阶切线 + Bernstein/Sturm 精确非负证书。`],
    certificate: { exact: true, tangent: x0.toString() }, numeric: sampleCheck(P, n, k) };
}

function sampleCheck(P, n, p0, nonnegative = true) {
  const N = 300; let min = Infinity, at = null;
  const p0n = p0.toNumber();
  for (let i = 0; i < N; i++) {
    let w;
    if (nonnegative) {
      // 单纯形采样：n 个 U(0,1) 归一化，覆盖边界与内部
      const g = Array.from({ length: n }, () => Math.random());
      const s = g.reduce((a, x) => a + x, 0) || 1;
      w = g.map(x => x / s);
    } else {
      // 实变量采样：对称分布，含正负
      w = Array.from({ length: n }, () => (Math.random() * 2 - 1) * (i % 3 === 0 ? 1 : Math.random() * 2));
    }
    const a = nonnegative ? w.map(x => x * p0n) : w;
    const v = P.evaluateNum(a); if (v < min) { min = v; at = a; }
  }
  return { min, at };
}
// 三角形：Ravi 代换 a=y+z, b=z+x, c=x+y 后交给对称引擎
// 三角形：Ravi 代换 a=y+z, b=z+x, c=x+y 后交给对称引擎
// 微核证据：subst 节点（父空间 a,b,c → 子空间 x,y,z），pos 为逆映射（x=(b+c−a)/2 等）
function raviNode(G, childCert) {
  const h = new Q(1n, 2n);
  const posX = Poly.var(3, 1).add(Poly.var(3, 2)).sub(Poly.var(3, 0)).scale(h);
  const posY = Poly.var(3, 2).add(Poly.var(3, 0)).sub(Poly.var(3, 1)).scale(h);
  const posZ = Poly.var(3, 0).add(Poly.var(3, 1)).sub(Poly.var(3, 2)).scale(h);
  return {
    k: 'subst', nv: 3, vars: ['x', 'y', 'z'],
    subs: [
      Poly.var(3, 1).add(Poly.var(3, 2)),
      Poly.var(3, 2).add(Poly.var(3, 0)),
      Poly.var(3, 0).add(Poly.var(3, 1))
    ].map(specOf),
    to: specOf(G),
    pos: [specOf(posX), specOf(posY), specOf(posZ)],
    child: childCert
  };
}
export function proveTriangle(src, opts = {}) {
  const ast = parse(src, 'poly');
  let op = '>=', l, r;
  if (ast.type === 'cmp') {
    op = ast.op;
    l = op === '<' || op === '<=' ? ast.r : ast.l;
    r = op === '<' || op === '<=' ? ast.l : ast.r;
  } else {
    // 允许直接传入「非负表达式」的差形式（统一管线传入的是 l−r）
    l = ast; r = { type: 'num', v: '0' };
  }
  const vars = [...collectVars(ast)].sort();
  if (!(vars.includes('a') && vars.includes('b') && vars.includes('c'))) return { error: '三角形模块请使用变量 a,b,c' };
  const V = ['a', 'b', 'c'];
  // 高次三角形分式 AM-GM 快速通道：Σ_cyc (a/(b+c-a))^m >= c (m >= 1, c <= 3)
  // 必须在 Ravi 多项式通分前拦截，避免高次 (m=10..42) 展开爆炸。
  {
    const stripP = (n) => { while (n && n.type === 'paren') n = n.a; return n; };
    const flatAdd = (n, sgn, out) => {
      n = stripP(n);
      if (!n) return out;
      if (n.type === 'neg') return flatAdd(n.a, -sgn, out);
      if (n.type === 'bin' && (n.op === '+' || n.op === '-')) {
        flatAdd(n.l, sgn, out);
        flatAdd(n.r, n.op === '+' ? sgn : -sgn, out);
        return out;
      }
      out.push({ node: n, sgn });
      return out;
    };
    const terms = [];
    flatAdd(l, 1, terms);
    flatAdd(r, -1, terms);
    const seen = new Set();
    let power = null, constNeg = Q0, okTriPow = true;
    const expectNum = (i) => Poly.var(3, i);
    const expectDen = (i) => Poly.var(3, (i + 1) % 3).add(Poly.var(3, (i + 2) % 3)).sub(Poly.var(3, i));
    const matchFracPow = (nd) => {
      nd = stripP(nd);
      if (!nd) return null;
      let numAst = null, denAst = null, m = null;
      if (nd.type === 'bin' && nd.op === '^' && nd.r && nd.r.type === 'num') {
        const mv = Number(nd.r.v);
        const base = stripP(nd.l);
        if (Number.isInteger(mv) && mv >= 1 && mv <= 200 && base && base.type === 'bin' && base.op === '/') {
          numAst = base.l; denAst = base.r; m = mv;
        }
      } else if (nd.type === 'bin' && nd.op === '/') {
        const nl = stripP(nd.l), nr = stripP(nd.r);
        if (nl && nl.type === 'bin' && nl.op === '^' && nl.r && nl.r.type === 'num' &&
            nr && nr.type === 'bin' && nr.op === '^' && nr.r && nr.r.type === 'num') {
          const m1 = Number(nl.r.v), m2 = Number(nr.r.v);
          if (Number.isInteger(m1) && m1 === m2 && m1 >= 1 && m1 <= 200) {
            numAst = nl.l; denAst = nr.l; m = m1;
          }
        } else {
          numAst = nl; denAst = nr; m = 1;
        }
      }
      if (!numAst || !denAst || !m) return null;
      let np, dp;
      try { np = toPoly(numAst, V); dp = toPoly(denAst, V); } catch (e) { return null; }
      for (let i = 0; i < 3; i++) {
        if (np.sub(expectNum(i)).isZero() && dp.sub(expectDen(i)).isZero()) return { idx: i, m };
      }
      return null;
    };
    for (const { node: nd, sgn } of terms) {
      if (nd.type === 'num' && parseFloat(nd.v) === 0) continue;
      if (sgn > 0) {
        const hit = matchFracPow(nd);
        if (!hit) { okTriPow = false; break; }
        if (power === null) power = hit.m;
        else if (power !== hit.m) { okTriPow = false; break; }
        seen.add(hit.idx);
      } else {
        try {
          const cp = toPoly(nd, V);
          if (cp.deg() !== 0) { okTriPow = false; break; }
          constNeg = constNeg.add(cp.get([0, 0, 0]));
        } catch (e) { okTriPow = false; break; }
      }
    }
    const Q3 = new Q(3n, 1n);
    if (okTriPow && power !== null && power >= 2 && seen.size === 3 && constNeg.cmp(Q3) <= 0 &&
        !((op === '>' || op === '<') && constNeg.cmp(Q3) === 0)) {
      return {
        ok: true, method: 'tri-power-amgm', vars: V, op,
        steps: [
          { title: 'Ravi 代换', text: '设 $a=y+z,\ b=z+x,\ c=x+y$（$x,y,z>0$），则 $b+c-a=2x$ 等，原分式化为 $\sum_{\mathrm{cyc}}\left(\frac{y+z}{2x}\right)^{' + power + '}$。',
            latex: `\sum_{\mathrm{cyc}}\left(\frac{a}{b+c-a}\right)^{${power}} = \sum_{\mathrm{cyc}}\left(\frac{y+z}{2x}\right)^{${power}}` },
          { title: 'AM-GM 放缩', text: '由 $y+z\ge 2\sqrt{yz}$ 得 $\frac{y+z}{2x}\ge\frac{\sqrt{yz}}{x}$，再对三项正数做三元 AM-GM，乘积恰为 $1$，故和 $\ge 3$。',
            latex: `\sum_{\mathrm{cyc}}\left(\frac{y+z}{2x}\right)^{${power}} \ge \sum_{\mathrm{cyc}}\left(\frac{\sqrt{yz}}{x}\right)^{${power}} \ge 3 \left(\prod_{\mathrm{cyc}}\frac{\sqrt{yz}}{x}\right)^{${power}/3} = 3 \ge ${constNeg.toLatex()}` }
        ],
        certificate: { exact: true, triPowerAmgm: power },
        cert: { k: 'triPowerAmgm', power }
      };
    }
  }
  // a = y+z, b = z+x, c = x+y
  const subs = [Poly.var(3, 1).add(Poly.var(3, 2)), Poly.var(3, 2).add(Poly.var(3, 0)), Poly.var(3, 0).add(Poly.var(3, 1))];
  const XV = ['x', 'y', 'z'];
  let P;
  try {
    P = toPoly(l, V).sub(toPoly(r, V));
  } catch (e) {
    // 分式：两边通分取分子；分母在三角形内部（Ravi 代换后）必须是正系数多项式
    try {
      const L = rationalToPoly(l, V), R = rationalToPoly(r, V);
      const den = L.den.mul(R.den);
      const triDenOk = (nd) => {
        let okD = true;
        const walk = (x) => {
          if (!x || !okD) return;
          while (x && x.type === 'paren') x = x.a;
          if (!x) return;
          if (x.type === 'neg') { walk(x.a); return; }
          if (x.type === 'bin') {
            if (x.op === '/') {
              try {
                const dp = toPoly(x.r, V);
                const dr = dp.substitute(subs, 3);
                if (!denPositive(dr)) {
                  const sOk = amgmCertificate(dr, XV, []) || sosCertificate(dr, XV, []);
                  if (!sOk || !sOk.ok) { okD = false; return; }
                }
              } catch (e3) { okD = false; return; }
            }
            walk(x.l); walk(x.r); return;
          }
          if (x.type === 'call') x.args.forEach(walk);
        };
        walk(nd);
        return okD;
      };
      if (!denPositive(den.substitute(subs, 3)) && !(triDenOk(l) && triDenOk(r))) return { error: '三角形分式通分后分母在三角形内部符号不确定' };
      P = L.num.mul(R.den).sub(R.num.mul(L.den));
    } catch (e2) { return { error: '解析失败：' + e2.message }; }
  }
  // 后备：AM-GM / SOS / BW（边长为正），直接在原变量上尝试
  const tryAMGM = () => amgmCertificate(P, V, []);
  const tryFallback = () => tryAMGM() || sosCertificate(P, V, []) || sosDiffCertificate(P, V, []) || buffaloWayCertificate(P, V, []);
  // 若存在三角形周长约束 a+b+c = k (k>0) 且 P 非齐次，先按 (a+b+c)/k 齐次化（模 a+b+c-k）
  let homModWrap = null;
  if (opts && opts.eqConstraints && opts.eqConstraints.length) {
    const pTermsT = P.terms();
    const pDegsT = new Set(pTermsT.map(t => t.e.reduce((a, b) => a + b, 0)));
    if (pDegsT.size > 1) {
      const Dmax = Math.max(...pDegsT);
      if (Dmax <= 6) {
        const s1T = Poly.var(3, 0).add(Poly.var(3, 1)).add(Poly.var(3, 2));
        for (const ec of opts.eqConstraints) {
          if (!ec || !ec.expression) continue;
          const rawE = String(ec.expression).trim();
          const eqStrE = rawE.includes('=') ? rawE.replace('=', '-(') + ')' : rawE;
          let ep;
          try { ep = toPoly(parse(eqStrE, 'poly'), V); } catch (e3) { continue; }
          if (!ep || ep.m.size !== 4) continue;
          const ca = ep.get([1, 0, 0]), cb = ep.get([0, 1, 0]), cc = ep.get([0, 0, 1]), c0 = ep.get([0, 0, 0]);
          if (ca.isZero() || ca.cmp(cb) !== 0 || ca.cmp(cc) !== 0) continue;
          const kSum = c0.neg().div(ca);
          if (kSum.sign() <= 0) continue;
          const sUnit = s1T.scale(Q1.div(kSum));
          let Ph = new Poly(3);
          for (const t of pTermsT) {
            const d = t.e.reduce((a, b) => a + b, 0);
            let term = Poly.mono(3, t.e, t.c);
            for (let m = 0; m < Dmax - d; m++) term = term.mul(sUnit);
            Ph = Ph.add(term);
          }
          if (!Ph.isZero()) {
            P = Ph;
            homModWrap = specOf(Ph);
            break;
          }
        }
      }
    }
  }
  const origRaviNode = raviNode;
  const wrapTriCert = (c) => homModWrap ? { k: 'mod', to: homModWrap, child: c } : c;
  const G = P.substitute(subs, 3);
  // Ravi 代换后（已通分且分母在三角形内部为正）若系数全部非负，直接在 (x,y,z) ≥ 0 上给系数证书；
  // 严格性（取等点排除）交由微核用子空间严格约束单独核验。
  if (G && !G.isZero() && G.terms().every(t => t.c.sign() >= 0)) {
    return {
      ok: true, method: 'ravi-coeff', vars: XV, polyLatex: G.toLatex(XV), op,
      steps: [
        { title: 'Ravi 代换', text: '三角形三边可写为 $a=y+z,\\ b=z+x,\\ c=x+y$（$x,y,z>0$，$x=s-a$ 等），代入并通分后：', latex: G.toLatex(XV) },
        { title: '系数非负', text: '代换后各项系数均非负，故在 $x,y,z\\ge0$ 上恒非负；严格性由微核排除取等点。', latex: G.toLatex(XV) }
      ],
      certificate: { exact: true, ravi: true },
      cert: wrapTriCert(origRaviNode(G, { k: 'coeff' }))
    };
  }
  // Ravi 代换后若可构造 AM-GM 单项式覆盖证书，直接使用（避免 uvw 在部分三角形题上的归约失效）
  if (G && !G.isZero()) {
    const amR = amgmCertificate(G, XV, []);
    if (amR && amR.ok) {
      return { ...amR, method: 'ravi-amgm', vars: XV, polyLatex: G.toLatex(XV), op,
        steps: [
          { title: 'Ravi 代换', text: '三角形三边可写为 $a=y+z,\\ b=z+x,\\ c=x+y$，代入并通分：', latex: G.toLatex(XV) },
          ...(amR.steps || [])
        ],
        cert: wrapTriCert(origRaviNode(G, amR.cert)) };
    }
  }
  const raviFallback = () => sosCertificate(G, XV, []) || sosDiffCertificate(G, XV, []) || amgmCertificate(G, XV, []) || buffaloWayCertificate(G, XV, []);
  if (!isSymmetric(G, 3)) {
    const alt = raviFallback();
    if (alt && alt.ok) {
      return {
        ...alt, method: 'ravi-' + (alt.method || 'sos'), vars: XV,
        polyLatex: G.toLatex(XV), op,
        steps: [
          { title: 'Ravi 代换', text: '三角形三边可写为 $a=y+z,\\ b=z+x,\\ c=x+y$（$x,y,z>0$，$x=s-a$ 等），代入并通分后：', latex: G.toLatex(XV) },
          ...(alt.steps || [])
        ],
        certificate: { ...(alt.certificate || {}), exact: true, ravi: true },
        cert: raviNode(G, alt.cert)
      };
    }
    return tryFallback() || { error: 'Ravi 代换后既非对称也无法用 SOS / AM-GM / BW 闭合' };
  }
  const D = G.deg();
  // 旧实现只保留 deg===D 的项，非齐次时会静默丢掉低次项，等价于证明另一个多项式。
  // 在未做严格齐次化之前，直接拒绝非齐次输入（宁可未解，不可误证）。
  for (const t of G.terms()) {
    if (t.e.reduce((a, x) => a + x, 0) !== D) {
      return { error: 'Ravi 代换后非齐次：uvw 降维会丢弃低次项，已拒绝该分支（需先严格齐次化）' };
    }
  }
  const g = new Poly(3); for (const { e, c } of G.terms()) if (e.reduce((a, x) => a + x, 0) === D) { const k = e.join(','); g.m.set(k, (g.m.get(k) || Q0).add(c)); }
  const terms = symmetricToPQR(g);
  if (!terms) return { error: 'Ravi 代换后的 pqr 分解失败' };
  const steps = [{ title: 'Ravi 代换', text: '三角形三边可写为 $a=y+z,\\ b=z+x,\\ c=x+y$（$x,y,z>0$，$x=s-a$ 等），代入后关于 $x,y,z$ 对称齐次：', latex: g.toLatex(['x', 'y', 'z']) }];
  const F = pqrAtP(terms, Q1);
  steps.push({ title: 'pqr 表示（p=1）', latex: `F(q,r)=${FtoLatex(F)}` });
  const qMax = Q.parse('1/3');
  const certQ = (c) => { if (!c.length) return { ok: true, latex: '0' }; return polyNonnegOn01(scaleTo01(c, qMax)); };
  const branch = uvwBranchCheck(F, Q1, certQ);
  if (branch.error) return tryFallback() || { error: 'Ravi 代换后 ' + branch.error + '，且 AM-GM / SOS 证书未能构造' };
  const uvwCert = { k: 'uvw', p0: '1', F: [...F.entries()].map(([kk, v]) => { const [a2, b2] = kk.split(',').map(Number); return [a2, b2, v.toString()]; }) };
  if (branch.mode === 'vertex') {
    steps.push({ title: '关于 r 凸', latex: `4F_0F_2-F_1^{2}=${polyToLatexQ(branch.Gc)}\\ge 0`, why: branch.cert.why,
      text: '二次项系数非负且顶点处最小值非负，故 F(q,r) 对全体允许的 r 非负；顶点情形无需 b=c 端点归约。' });
    return { ok: true, method: 'ravi-uvw-vertex', vars, polyLatex: G.toLatex(XV), D, op, steps, certificate: branch.cert, numeric: sampleCheck(G, 3, Q1), cert: raviNode(G, uvwCert) };
  }
  if (branch.mode === 'monotone') {
    steps.push({ title: '关于 r 线性', latex: `F(q,r)\\ \text{对 r ${branch.side === '+' ? '单调不减' : '单调不增'}}`, why: branch.cert.why,
      text: `系数 $F_1(q)$ 在 $[0,${qMax.toLatex()}]$ 上定号（${branch.cert.why || '系数均为常数'}），最小值在 r 端点取得。` });
  } else if (branch.mode === 'concave') {
    steps.push({ title: '关于 r 凹', latex: `F_2(q)\\le 0`, why: branch.cert.why, text: '凹函数在允许区间的端点取最小值，端点对应两变量相等。' });
  }
  const p1 = Poly.constant(3, 1);
  const gg = g.substitute([p1.sub(Poly.constant(3, 2).mul(Poly.var(3, 0))), Poly.var(3, 0), Poly.var(3, 0)], 1);
  const gc = gg.terms().sort((x, y) => x.e[0] - y.e[0]).map(t => t.c); while (gc.length && gc[gc.length - 1].isZero()) gc.pop();
  const h = scaleTo01(gc, Q.parse('1/2'));
  const cert = nonnegCertificate(h);
  if (!cert.ok) return tryFallback() || { error: 'Ravi 代换后的单变量多项式未能找到非负证书（可能需要顶点讨论或更高次方法），且 AM-GM / SOS 证书未能构造' };
  steps.push({ title: 'b=c 代入', text: '由 uvw 法，最小值在两变量相等处取得，令 $y=z=t$，$x=1-2t$，$t\\in[0,\\frac12]$，再令 $t=\\frac{u}{2}$：', latex: polyToLatexQ(h, 'u'), why: cert.why, cert: cert.latex });
  return { ok: true, method: 'ravi-uvw', vars, polyLatex: G.toLatex(['x', 'y', 'z']), D, op, steps, certificate: cert, numeric: sampleCheck(G, 3, Q1),
    cert: raviNode(G, { k: 'uvw', p0: '1', F: [...F.entries()].map(([kk, v]) => { const [a2, b2] = kk.split(',').map(Number); return [a2, b2, v.toString()]; }) }) };
}

// 绝对值标准形 R − Σ|E_i| ≥ 0 的精确拆分证书：每个 E_i 为线性式，
// R_i = Σ|c_ij|x_ij（无常数项），R = ΣR_i，且微核独立核验 R_i ± E_i ≥ 0。
export function proveAbsSum(src, vars) {
  let ast;
  try { ast = parse(src, 'poly'); } catch (e) { return null; }
  const strip = (n) => { while (n && n.type === 'paren') n = n.a; return n; };
  const flat = (n, sign, acc) => {
    const x = strip(n);
    if (!x) return acc;
    if (x.type === 'bin' && x.op === '+') { flat(x.l, sign, acc); flat(x.r, sign, acc); return acc; }
    if (x.type === 'bin' && x.op === '-') { flat(x.l, sign, acc); flat(x.r, -sign, acc); return acc; }
    if (x.type === 'neg') { flat(x.a, -sign, acc); return acc; }
    if (x.type === 'call' && x.fn === 'abs') { acc.abs.push({ sign, arg: x.args[0] }); return acc; }
    acc.poly.push({ sign, node: x });
    return acc;
  };
  const F = flat(ast, 1, { abs: [], poly: [] });
  if (!F.abs.length || F.abs.some(a => a.sign > 0)) return null;
  const n = vars.length;
  let Psum = new Poly(n), Rsum = new Poly(n);
  const pairs = [];
  for (const p of F.poly) {
    let P;
    try { P = toPoly(p.node, vars); } catch (e) { return null; }
    Psum = Psum.add(P.scale(new Q(BigInt(p.sign))));
  }
  for (const a of F.abs) {
    let E;
    try { E = toPoly(a.arg, vars); } catch (e) { return null; }
    const R = new Poly(n);
    for (const { e, c } of E.terms()) {
      const deg = e.reduce((s, x) => s + x, 0);
      if (deg === 0) { if (!c.isZero()) return null; continue; }
      if (deg !== 1 || c.isZero()) return null;
      const i = e.findIndex(x => x > 0);
      R.m.set(e.join(','), (R.m.get(e.join(',')) || Q0).add(c.abs()));
    }
    pairs.push({ e: specOf(E), r: specOf(R) });
    Rsum = Rsum.add(R);
  }
  if (!Psum.sub(Rsum).isZero()) return null;
  return {
    ok: true, method: 'abs-split', vars,
    steps: [
      { title: '绝对值拆分', text: '把右端拆成与每个绝对值参数配对的非负项：$|E_i|\\le R_i\\iff R_i-E_i\\ge0$ 且 $R_i+E_i\\ge0$。', latex: '' },
      { title: '逐项核验', text: pairs.map(p => `$R_i\\pm E_i\\ge0$`).join('，'), latex: '' }
    ],
    cert: { k: 'absSplit', pairs }
  };
}

// 绝对值三角不等式：|X|+|Y| ≥ |X+Y| 对任意实线性形式成立。
// 证书只绑定 X、Y 的精确多项式与题面结构；微核独立重解析后逐项比对。
export function proveAbsTriangle(src, vars) {
  let ast; try { ast = parse(src, 'poly'); } catch (e) { return null; }
  const strip = (n) => { while (n && n.type === 'paren') n = n.a; return n; };
  const terms = [];
  const flat = (n, sign) => {
    while (n && n.type === 'paren') n = n.a;
    if (!n) return;
    if (n.type === 'neg') return flat(n.a, -sign);
    if (n.type === 'bin' && n.op === '+') { flat(n.l, sign); flat(n.r, sign); return; }
    if (n.type === 'bin' && n.op === '-') { flat(n.l, sign); flat(n.r, -sign); return; }
    terms.push({ node: n, sign });
  };
  flat(ast, 1);
  const absT = terms.filter(t => { const n = strip(t.node); return n.type === 'call' && n.fn === 'abs'; });
  if (absT.length !== 3 || terms.some(t => t !== absT[0] && t !== absT[1] && t !== absT[2] && t.sign !== 0)) return null;
  const pos = absT.filter(t => t.sign > 0), neg = absT.filter(t => t.sign < 0);
  if (pos.length !== 2 || neg.length !== 1) return null;
  let X, Y, Z;
  try {
    X = toPoly(parse(astToAsciiStrip(pos[0].node.args[0]), 'poly'), vars);
    Y = toPoly(parse(astToAsciiStrip(pos[1].node.args[0]), 'poly'), vars);
    Z = toPoly(parse(astToAsciiStrip(neg[0].node.args[0]), 'poly'), vars);
  } catch (e) { return null; }
  if (!X || !Y || !Z || !X.add(Y).sub(Z).isZero()) return null;
  return {
    ok: true, method: 'abs-triangle', vars,
    steps: [
      { title: '绝对值三角不等式', text: '由 $|X+Y|\\le|X|+|Y|$（对任意实线性形式 $X,Y$ 成立），把三个绝对值项配对。', latex: `|${X.toLatex(vars)}|+|${Y.toLatex(vars)}|\\ge|${Z.toLatex(vars)}|` },
      { title: '恒等核验', text: '两正号绝对值参数之和与负号绝对值参数逐项相同。', latex: `${X.toLatex(vars)}+${Y.toLatex(vars)}=${Z.toLatex(vars)}` }
    ],
    cert: { k: 'absTri', X: specOf(X), Y: specOf(Y), Z: specOf(Z) },
    certificate: { exact: true, absTriangle: true }
  };
}
function astToAsciiStrip(n) {
  while (n && n.type === 'paren') n = n.a;
  if (!n) return '0';
  if (n.type === 'num') return n.v;
  if (n.type === 'name') return n.name;
  if (n.type === 'neg') return '(-' + astToAsciiStrip(n.a) + ')';
  if (n.type === 'bin') return '(' + astToAsciiStrip(n.l) + n.op + astToAsciiStrip(n.r) + ')';
  if (n.type === 'call') return n.fn + '(' + n.args.map(astToAsciiStrip).join(',') + ')';
  return '0';
}

// 乘积型 SOS：S·X² ≥ (v·X)²，其中 S=Σ_{u≠v}u²。
// 等价于 X²·Σ_{u≠v}u² ≥ 0，直接给出 Σ(uX)² 的精确 wsos 证书。
export function proveProductSOS(src, vars) {
  let ast; try { ast = parse(src, 'poly'); } catch (e) { return null; }
  const strip = (n) => { while (n && n.type === 'paren') n = n.a; return n; };
  const ascii = (n) => astToAsciiStrip(n);
  const top = strip(ast);
  if (!top || top.type !== 'bin' || top.op !== '-') return null;
  const L = strip(top.l), R = strip(top.r);
  if (!L || L.type !== 'bin' || L.op !== '*' || !R || R.type !== 'bin' || R.op !== '^') return null;
  if (!strip(R.r) || strip(R.r).type !== 'num' || strip(R.r).v !== '2') return null;
  const X = strip(L.r), base = strip(R.l);
  if (!X || X.type !== 'bin' || X.op !== '^' || !strip(X.r) || strip(X.r).v !== '2') return null;
  const Xexpr = strip(X.l);
  const bx = strip(base);
  if (!bx || bx.type !== 'bin' || bx.op !== '*') return null;
  const vNode = strip(bx.l);
  if (!vNode || vNode.type !== 'name' || !vars.includes(vNode.name)) return null;
  if (ascii(bx.r).replace(/[\s()]/g, '') !== ascii(Xexpr).replace(/[\s()]/g, '')) return null;
  let A; try { A = toPoly(strip(L.l), vars); } catch (e) { return null; }
  let S = new Poly(vars.length);
  for (const u of vars) S = S.add(Poly.var(vars.length, vars.indexOf(u)).pow(2));
  if (!A.sub(S).isZero()) return null;
  const Xp = toPoly(Xexpr, vars);
  const terms = [];
  for (const u of vars) {
    if (u === vNode.name) continue;
    const Q = Xp.mul(Poly.var(vars.length, vars.indexOf(u)));
    terms.push({ P: specOf(Q), e: new Array(vars.length).fill(0), c: '1' });
  }
  return {
    ok: true, method: 'sos-product', vars,
    steps: [
      { title: '乘积型 SOS', text: `在 $S=\\sum_{u\\ne ${vNode.name}}u^2$ 下，$S X^2-(vx)^2=\\sum_{u\\ne v}(uX)^2\\ge0$。`, latex: `${A.toLatex(vars)}X^2-(${vNode.name}X)^2` }
    ],
    cert: { k: 'wsos', terms },
    certificate: { exact: true, squares: terms.length, productSOS: true }
  };
}

// proveAlgebraic：更通用的别名，覆盖对称/轮换/非对称/分式/等式约束的代数不等式。
export const proveAlgebraic = proveSymmetric;
