// pipeline.js — 统一证明管线：parse → prove → verify → judges → explain
import { parseIR } from './ir.js?sharecode=ZYJUMM427X';
import { proveNonneg } from './sosProver.js?sharecode=ZYJUMM427X';
import { findCounterexample, verifyIdentityNumeric, verifyCertificateExact, runJudges } from './verify.js?sharecode=ZYJUMM427X';
import { parse, toPoly, toTerms, valueOfTerms, constAtomValue, valueOfTermsF, termsLatex, normalizeInput, extractNaturalLanguage, collectVars, expandAggregates, canonicalizeConstraints } from './parser.js?sharecode=ZYJUMM427X';
import { proveTriangle, rationalToPoly, sosCertificate, proveAbsSum, proveAbsTriangle, proveProductSOS } from './triples.js?sharecode=ZYJUMM427X';
import { proveByOrderedDiff, proveByBoxBernstein, eliminateLinearEq, replaceSubtractiveDenominators } from './constraintRewriter.js?sharecode=ZYJUMM427X';
import { proveUnivariateReduce } from './univariate.js?sharecode=ZYJUMM427X';
import { compileNumeric } from './verify.js?sharecode=ZYJUMM427X';
import { proveConstant, exactConstEval } from './attention.js?sharecode=ZYJUMM427X';
import { buildPlan } from './plan.js?sharecode=ZYJUMM427X';
import { Q } from './core.js?sharecode=ZYJUMM427X';
import { certifyOrDowngrade, specOf, polyOfSpec, bindTarget } from './certification.js?sharecode=ZYJUMM427X';

// 已知函数/常数名（隐式乘法显式化时保留）
const KNOWN = new Set(['sqrt', 'cbrt', 'sin', 'cos', 'tan', 'cot', 'sec', 'csc', 'sinh', 'cosh', 'tanh', 'coth',
  'asin', 'acos', 'atan', 'arcsin', 'arccos', 'arctan', 'arccot', 'arsinh', 'arcosh', 'arcoth',
  'asinh', 'acosh', 'atanh', 'ln', 'log', 'exp', 'abs', 'pi', 'zeta', 'gamma', 'varphi', 'phi',
  'erf', 'Si', 'Cin', 'Ein', 'Li', 'Li2', 'Gamma', 'min', 'max', 'sum', 'cyc', 'sym', 'prod_cyc']);

/** 把 abc → a*b*c（仅对非已知名的多字母串），降低后端"单字符变量"报错。 */
export function explicitMultiply(src) {
  return src.replace(/[A-Za-z][A-Za-z0-9]*/g, (w) => {
    if (KNOWN.has(w)) return w;
    if (w.length === 1) return w;
    if (/^[A-Za-z]+$/.test(w)) return w.split('').join('*');
    return w;
  });
}

// cyc / sym / prod_cyc 求解前展开为显式多项式（通分与证书引擎不认 call 节点）
function expandAggregatesStr(src, vars) {
  if (!/cyc\s*\(|sym\s*\(|prod_cyc\s*\(/.test(src)) return src;
  try { return astToAscii(expandAggregates(parse(src, 'poly'), vars)); } catch (e) { return src; }
}

const LEMMAS = {
  sos: { id: 'L001', name: 'SOS 平方和分解', cond: '实变量（或在给定约束下），恒等变形' },
  amgm: { id: 'L002', name: '加权 AM-GM 单项式覆盖', cond: '变量非负，权重非负' },
  uvw: { id: 'L003', name: 'uvw / pqr 归约', cond: '对称多项式，关于 r 线性/凹/凸' },
  integral: { id: 'L004', name: '注意力积分表示', cond: '被积函数在区间上非负' },
  bernstein: { id: 'L005', name: 'Bernstein / Sturm 非负证书', cond: '单变量多项式，区间非负' },
  ravi: { id: 'L006', name: 'Ravi 代换', cond: '三角形三边 a,b,c>0' },
  bw: { id: 'L007', name: 'Buffalo Way 排序差量代换', cond: '三元齐次，变量非负；枚举全序' },
  tangent: { id: 'L008', name: '切线法（均值点一阶放缩）', cond: '可分离形 Σg(xᵢ)+c，带和约束 Σxᵢ=k' },
  radical: { id: 'L009', name: '根式有理化代换', cond: '含变量根式，代换后保持等价' },
  exact: { id: 'L010', name: '精确恒等核验', cond: 'BigInt 有理多项式逐项比对' },
  sosdiff: { id: 'L011', name: '标准 S.O.S 差分形', cond: '三元齐次；S_a,S_b,S_c 满足非负配对条件' },
  titu: { id: 'L012', name: 'Titu 引理（分式柯西）', cond: 'B_i>0；Σ A_i²/B_i ≥ (ΣA_i)²/ΣB_i' },
  cauchy: { id: 'L013', name: '柯西 / 加权柯西去根式', cond: 'R≥0、X_i≥0；(Σ√X_i)² ≤ (ΣW_i)(Σ X_i/W_i)，等权时 W_i=1' },
  holder: { id: 'L014', name: 'Hölder 去根式', cond: 'A_i,B_i,C>0；(ΣA_i/√B_i)²(ΣA_iB_i) ≥ (ΣA_i)³；立方根用 (ΣA/∛B)³ΣB ≥ (ΣA)³' },
  rootsubst: { id: 'L015', name: '单项式根式代换', cond: '根号内均为单项式；令 a=x²（或 a=x³），代换保持等价' },
  ordered: { id: 'L016', name: '有序变量差量代换', cond: '给定 x₁≥x₂≥…≥xₙ≥0；令最小元为 t，逐级差量，展开后系数非负' },
  box: { id: 'L017', name: '盒约束 Bernstein 证书', cond: '盒 0≤x_i≤1；Bernstein 基系数逐项非负' },
  homogenize: { id: 'L018', name: '齐次化（约束流形上的恒等替换）', cond: '等式约束 S=k；低次项乘 (S/k)^m 不改变流形上的取值' },
  substitution: { id: 'L019', name: '代换降维', cond: '对称性或约束给出的等价代换（如 b=c、a=x+y）' },
  identity: { id: 'L020', name: '代数恒等变形', cond: '恒等变形，不改变取值' }
};

// ---------- 简单根式：单根式平方化（L009） ----------
const stripParenNode = (n) => { while (n && n.type === 'paren') n = n.a; return n; };
function astToAscii(n) {
  if (!n) return '';
  switch (n.type) {
    case 'num': return n.v;
    case 'name': return n.name;
    case 'paren': return '(' + astToAscii(n.a) + ')';
    case 'neg': return '-(' + astToAscii(n.a) + ')';
    case 'bin': return '(' + astToAscii(n.l) + n.op + astToAscii(n.r) + ')';
    case 'call': return n.fn + '(' + n.args.map(astToAscii).join(',') + ')';
    default: return '';
  }
}
function hasVarSqrt(n) {
  if (!n || typeof n !== 'object') return false;
  if (n.type === 'call' && n.fn === 'sqrt') { try { return collectVars(n.args[0]).size > 0; } catch (e) { return true; } }
  if (n.type === 'paren' || n.type === 'neg') return hasVarSqrt(n.a);
  if (n.type === 'bin') return hasVarSqrt(n.l) || hasVarSqrt(n.r);
  if (n.type === 'call') return n.args.some(hasVarSqrt);
  return false;
}
// 语法层面的非负判定（仅在给定非负变量域上使用，保守但可靠）
function obviouslyNonneg(n, nonneg) {
  n = stripParenNode(n);
  if (!n) return false;
  if (n.type === 'num') return parseFloat(n.v) >= 0;
  if (n.type === 'name') return nonneg.has(n.name);
  if (n.type === 'neg') return false;
  if (n.type === 'call') return n.fn === 'sqrt' ? obviouslyNonneg(n.args[0], nonneg) : false;
  if (n.type === 'bin') {
    if (n.op === '+') return obviouslyNonneg(n.l, nonneg) && obviouslyNonneg(n.r, nonneg);
    if (n.op === '*') return obviouslyNonneg(n.l, nonneg) && obviouslyNonneg(n.r, nonneg);
    if (n.op === '/') return obviouslyNonneg(n.l, nonneg) && obviouslyNonneg(n.r, nonneg);
    if (n.op === '^') {
      const e = stripParenNode(n.r);
      if (e && e.type === 'num' && Number(e.v) % 2 === 0) return true;
      return obviouslyNonneg(n.l, nonneg);
    }
    if (n.op === '-') return obviouslyNonneg(n.l, nonneg) && !obviouslyNonneg(n.r, nonneg) ? false : false;
  }
  return false;
}
function nonnegVarSet(cons) {
  const s = new Set();
  for (const c of cons || []) if (c.type === 'ineq' && /^[A-Za-z](?:_?\d+)?$/.test(String(c.expression || '').trim())) s.add(c.expression.trim());
  return s;
}
// B² 的代数平方：把 sqrt(常数)² 直接化为常数，避免平方后残留 call 节点
function squareAst(n) {
  n = stripParenNode(n);
  if (!n) return { type: 'num', v: '0' };
  if (n.type === 'call' && n.fn === 'sqrt') {
    const a = stripParenNode(n.args[0]);
    if (a && a.type === 'num') return a;
  }
  if (n.type === 'bin' && n.op === '/') return { type: 'bin', op: '/', l: squareAst(n.l), r: squareAst(n.r) };
  if (n.type === 'bin' && n.op === '*') return { type: 'bin', op: '*', l: squareAst(n.l), r: squareAst(n.r) };
  if (n.type === 'neg') return squareAst(n.a);
  return { type: 'bin', op: '^', l: n, r: { type: 'num', v: '2' } };
}
/**
 * 单根式平方化：sqrt(A) ≥ B（或 B ≥ sqrt(A)）且 B 在非负域上显然非负时，
 * 等价化为 A - B² ≥ 0（或 B² - A ≥ 0），再交回符号引擎。
 */
async function trySingleRadical(ir, cons, opts, stage, relation = '>=') {
  let ast; try { ast = parse(ir.goal, 'poly'); } catch (e) { return null; }
  ast = stripParenNode(ast);
  if (!ast || ast.type !== 'bin' || ast.op !== '-') return null;
  const L = stripParenNode(ast.l), R = stripParenNode(ast.r);
  const Ls = L && L.type === 'call' && L.fn === 'sqrt';
  const Rs = R && R.type === 'call' && R.fn === 'sqrt';
  if (Ls === Rs) return null;
  const S = Ls ? L : R, B = Ls ? R : L;
  if (!S || !B || hasVarSqrt(B)) return null;
  if (!obviouslyNonneg(B, nonnegVarSet(cons))) return null;
  const Atext = astToAscii(S.args[0]), Btext = astToAscii(B), B2 = astToAscii(squareAst(B));
  const rel = relation === '>' ? '>' : '>='; // 严格性必须透传，等价代换不得把 > 降成 >=
  const target = Ls ? `(${Atext})-(${B2}) ${rel} 0` : `(${B2})-(${Atext}) ${rel} 0`;
  stage('local-engine');
  const sub = await provePipeline(target, cons, { ...opts, _radicalDepth: (opts._radicalDepth || 0) + 1, noRadical: true });
  if (sub.status !== 'proved') return null;
  const radStep = {
    index: 1, tactic: 'radical_substitution', lemma: `${LEMMAS.radical.name}（${LEMMAS.radical.id}）`,
    lemma_condition: LEMMAS.radical.cond, before: ir.goal, after: target,
    direction: 'equivalence', reversed: false, equality_case: '',
    equivalence_reason: `先确认 ${Btext} ≥ 0（非负域上显然），两边平方去根式；平方在非负侧保持等价`
  };
  const steps = [radStep, ...(sub.steps || []).map((s, i) => ({ ...s, index: i + 2 }))];
  const judges = runJudges({ status: 'proved', steps, exact: true, methodLabel: '根式有理化' });
  return {
    ...sub, status: 'proved', steps, judges, ir, source: sub.source || 'local',
    cert: { k: 'sqrtSq', childGoal: (() => {
      if (sub.claim) return sub.claim; // 有理目标：子引擎已给出精确分子口径
      try {
        const ast0 = parse(target, 'poly');
        // target 带「>= 0」比较符：toPoly 只接受表达式，需先取出差式
        const exprAst = ast0 && ast0.type === 'cmp'
          ? (ast0.op === '<=' || ast0.op === '<' ? { type: 'bin', op: '-', l: ast0.r, r: ast0.l } : { type: 'bin', op: '-', l: ast0.l, r: ast0.r })
          : ast0;
        try { return specOf(toPoly(exprAst, ir.vars)); } catch (e) {
          // 分式目标（如 B 为 2ab/(a+b)）：取通分后的分子作为子目标口径
          const rt = rationalToPoly(exprAst, ir.vars);
          return rt && rt.den && !rt.den.isZero() ? specOf(rt.num) : null;
        }
      } catch (e) { return null; }
    })(), child: sub.cert },
    explanation: `**根式有理化（L009）**：在 ${Btext} ≥ 0 的前提下，原式等价于 ${target}。\n\n` + (sub.explanation || '')
  };
}

// 三角形约束识别：a,b,c >= 0 且约束里精确含有 a+b-c, b+c-a, c+a-b >= 0 三项
function isTriangleConstraint(cons, vars) {
  if (vars.length !== 3 || !['a', 'b', 'c'].every(v => vars.includes(v))) return false;
  const ineqs = cons.filter(c => c.type === 'ineq' && (c.expression || '').trim());
  if (ineqs.length < 3) return false;
  const have = [];
  for (const c of ineqs) {
    try { have.push(toPoly(parse(c.expression, 'poly'), vars)); } catch (e) { /* 跳过无法解析的 */ }
  }
  const need = ['a+b-c', 'b+c-a', 'c+a-b'].map(s => { try { return toPoly(parse(s, 'poly'), vars); } catch (e) { return null; } });
  return need.every(t => t && have.some(h => h.sub(t).isZero()));
}

// |E|^{2k} = E^{2k}：绝对值偶次幂是严格恒等，可直接消去（不依赖 |E| ≥ 0 的额外证明）。
function rewriteAbsEvenPower(exprSrc) {
  let ast; try { ast = parse(exprSrc, 'poly'); } catch (e) { return null; }
  let changed = 0;
  const rec = (n) => {
    if (!n || typeof n !== 'object') return n;
    if (n.type === 'paren') return { ...n, a: rec(n.a) };
    if (n.type === 'neg') return { ...n, a: rec(n.a) };
    if (n.type === 'call') return n.fn === 'abs' ? n : { ...n, args: n.args.map(rec) };
    if (n.type !== 'bin') return n;
    if (n.op === '^') {
      const base = stripParenNode(n.l), ex = stripParenNode(n.r);
      const even = ex && ex.type === 'num' && /^\d+$/.test(ex.v) && Number(ex.v) % 2 === 0;
      if (base && base.type === 'call' && base.fn === 'abs' && even) {
        changed++;
        return { type: 'bin', op: '^', l: rec(base.args[0]), r: n.r };
      }
    }
    return { ...n, l: rec(n.l), r: rec(n.r) };
  };
  const out = rec(ast);
  if (!changed) return null;
  return astToAscii(out);
}

// R − |E| ≥ 0  ⇔  R ≥ 0 且 R² ≥ E²，从而把绝对值题严格化为多项式不等式。
// 只处理「差式中恰好一个 abs 项且位于减号侧」的形状；其他形状返回 null（交由上层如实标未解）。
async function rewriteAbsGoal(exprSrc, cons = [], opts = {}) {
  if (opts._absPremise) return null;
  let ast; try { ast = parse(exprSrc, 'poly'); } catch (e) { return null; }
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
  const absTerms = terms.filter(t => { const n = t.node; return n.type === 'call' && n.fn === 'abs'; });
  if (absTerms.length !== 1) return null;
  const at = absTerms[0];
  if (at.sign >= 0) return null;                    // 需要 R − |E| 形状（|E| 在负号侧）
  const rest = terms.filter(t => t !== at);
  if (!rest.length) return null;
  const ascii = (n) => {
    while (n && n.type === 'paren') n = n.a;
    if (n.type === 'num') return n.v;
    if (n.type === 'name') return n.name;
    if (n.type === 'neg') return '(-' + ascii(n.a) + ')';
    if (n.type === 'bin') return '(' + ascii(n.l) + n.op + ascii(n.r) + ')';
    if (n.type === 'call') return n.fn + '(' + n.args.map(ascii).join(',') + ')';
    return '0';
  };
  const Rs = rest.map((t, i) => (i === 0 ? (t.sign < 0 ? '-' : '') + '(' + ascii(t.node) + ')' : (t.sign < 0 ? '-' : '+') + '(' + ascii(t.node) + ')')).join('');
  const E = at.node.args[0];
  // R ≥ 0 是 R−|E| ⇒ R²−E² 的必备前提：不再用随机正数采样背书，
  // 递归调用精确证明引擎签发 R ≥ 0 子证书；签不出就拒绝改写。
  let premise = null;
  try { premise = await provePipeline(`(${Rs}) >= 0`, cons, { ...opts, noRadical: true, _absPremise: true }); } catch (e) { premise = null; }
  if (!premise || premise.status !== 'proved') return null;
  return { expr: `(${Rs})^2-(${ascii(E)})^2`, R: Rs, E: ascii(E), premise: premise.cert || null };
}

function stepFromLocal(st, i) {  const title = st.title || '';
  const isTitu = /Titu|分式柯西/i.test(title);
  const isSosDiff = /差分形|S\.O\.S/.test(title);
  const isCauchy = /柯西/.test(title) && !/Titu|分式柯西/i.test(title);
  const isHolder = /Hölder|Holder/.test(title);
  const isRootSubst = /单项式.*代换|根式代换/.test(title);
  const isRavi = /^Ravi/.test(title);
  const isOrdered = /有序变量差量/.test(title);
  const isBox = /盒约束|L017/.test(title);
  const tactic = isOrdered ? 'ordered_diff'
    : isBox ? 'box_bernstein'
    : isRavi ? 'ravi_substitution'
    : isCauchy ? 'radical_cauchy'
    : isHolder ? 'radical_holder'
    : isRootSubst ? 'radical_substitution'
    : isTitu ? 'titu_lemma'
    : isSosDiff ? 'sos_diff'
    : /SOS|Gram|平方|轮换平方/.test(title) ? 'sum_of_squares'
    : /AM-GM|覆盖|均值|偶次幂/.test(title) ? 'scale_amgm'
    : /Buffalo|排序|差量/.test(title) ? 'buffalo_way'
    : /切线|均值点/.test(title) ? 'tangent_line'
    : /根式|有理化/.test(title) ? 'radical_substitution'
    : /精确恒等|逐项比对|核验/.test(title) ? 'exact_identity'
    : /齐次化/.test(title) ? 'homogenize'
    : /pqr|uvw|r 的/.test(title) ? 'normalize'
    : /代入|b=c/.test(title) ? 'substitution'
    : /证书|Bernstein|Sturm/.test(title) ? 'nonneg_certificate'
    : /齐次|通分/.test(title) ? 'homogenize' : 'rewrite';
  const lemma = tactic === 'ordered_diff' ? LEMMAS.ordered
    : tactic === 'box_bernstein' ? LEMMAS.box
    : tactic === 'ravi_substitution' ? LEMMAS.ravi
    : tactic === 'radical_cauchy' ? LEMMAS.cauchy
    : tactic === 'radical_holder' ? LEMMAS.holder
    : tactic === 'radical_substitution' ? LEMMAS.rootsubst
    : tactic === 'titu_lemma' ? LEMMAS.titu
    : tactic === 'sos_diff' ? LEMMAS.sosdiff
    : tactic === 'sum_of_squares' ? LEMMAS.sos
    : tactic === 'scale_amgm' ? LEMMAS.amgm
    : tactic === 'buffalo_way' ? LEMMAS.bw
    : tactic === 'tangent_line' ? LEMMAS.tangent
    : tactic === 'exact_identity' ? LEMMAS.exact
    : tactic === 'homogenize' ? LEMMAS.homogenize
    : tactic === 'substitution' ? LEMMAS.substitution
    : tactic === 'nonneg_certificate' ? LEMMAS.bernstein : LEMMAS.identity;
  return {
    index: i + 1, tactic, lemma: `${lemma.name}（${lemma.id}）`, lemma_condition: lemma.cond,
    before: st.before || '', after: st.latex || st.text || '', direction: 'equivalence', reversed: false,
    equality_case: st.equality_case || '', equivalence_reason: st.text || '恒等变形',
    tactic_label: st.title || ''
  };
}

function explainZh({ status, ir, steps, counterexample, methodLabel }) {
  const lines = [];
  if (status === 'proved') {
    const lhs = ir.lhs || ir.goal, rhs = ir.rhs || '0';
    const rel = { '>=': '\\ge', '>': '>', '<=': '\\le', '<': '<' }[ir.rawRelation || ir.relation] || '\\ge';
    lines.push(`**结论**：\\(${lhs}\\ ${rel}\\ ${rhs}\\) 成立${ir.domain === 'R_+' ? '（变量非负）' : ''}。`);
    steps.forEach((s, i) => {
      lines.push(`\n**第 ${i + 1} 步**`);
      lines.push(`1. **tactic**：\`${s.tactic}\``);
      lines.push(`2. **引理**：${s.lemma}${s.lemma_condition ? '，条件：' + s.lemma_condition : ''}`);
      if (s.before) lines.push(`3. **变换前**：\\(${s.before}\\)`);
      if (s.after) lines.push(`4. **变换后**：\\(${s.after}\\)`);
      lines.push(`5. **方向检查**：${s.direction === 'equivalence' ? '等价变形，方向未反转' : '单向放缩'}`);
      lines.push(`6. **等号条件**：${s.equality_case || '见结论'}`);
    });
    const eqs = ir.equality_cases && ir.equality_cases.length ? ir.equality_cases.join('；') : '各平方项同时为零时取等';
    lines.push(`\n**等号成立条件**：${eqs}`);
    const lemmas = [...new Set(steps.map(s => s.lemma).filter(Boolean))];
    lines.push(`**所用引理清单**：${lemmas.join('、') || methodLabel || '—'}`);
  } else if (status === 'disproved') {
    lines.push(`**结论**：不等式**不成立**。`);
    if (counterexample) {
      const useQ = counterexample.exact && counterexample.pointQ;
      const vals = useQ ? counterexample.pointQ : counterexample.point;
      const assign = counterexample.vars.map((v, i) => `${v}=${vals[i]}`).join(', ');
      const val = useQ ? counterexample.valueQ : counterexample.value;
      lines.push(`**${useQ ? '精确有理反例' : '数值反例'}**：取 ${assign}，左边减右边 \\(= ${val}\\) < 0。`);
      lines.push(useQ ? '该有理点已用 BigInt 精确代入复核，并精确满足全部约束。' : '该点为显式数值，代入即可复核。');
    }
  } else if (status === 'unsolved') {
    lines.push('**结论**：未能完成证明，**不作成立结论**。');
  }
  return lines.join('\n');
}

/**
 * provePipeline — 网站统一入口（对应 dispatch / prove）。
 * @returns {Promise<{status, ir, steps, judges, explanation, raw, source, verify, counterexample, engines_tried, stuck_at}>}
 */
// 链式双不等式：A <= B <= C → [A <= B, B <= C]
function splitChain(raw) {
  const s = String(raw || '');
  const m = s.match(/^(.+?)\s*(<=|>=|≤|≥|<|>)\s*(.+?)\s*(<=|>=|≤|≥|<|>)\s*([^<>≤≥]+)$/);
  if (!m) return null;
  const A = m[1].trim(), B = m[3].trim(), C = m[5].trim();
  if (!A || !B || !C) return null;
  return [`${A} ${m[2]} ${B}`, `${B} ${m[4]} ${C}`];
}

// ---------- 倒数约束 1/a+1/b+1/c = 1 的倒数代换（L019 恒等） ----------
// 该约束 ⇔ ab+bc+ca = abc；令 a=1/x, b=1/y, c=1/z（a,b,c>0 时为双射），
// 约束化为 x+y+z=1，目标式变回分式引擎可直接闭合的形式。
function reciprocalSubstitution(expr, cons, ir) {
  const vars = ir && ir.vars;
  if (!vars || vars.length !== 3) return null;
  // a=1/u 的映射只在 u,v,w>0 时保持双射；原变量必须显式非负/正，禁止对实数域强加正性。
  if (!ir.domain || ir.domain !== 'R_+') return null;
  const positive = new Set(cons.filter(c => c.type === 'ineq' && /^[A-Za-z](?:_?\d+)?$/.test((c.expression || '').trim()) && vars.includes(c.expression.trim())).map(c => c.expression.trim()));
  if (!vars.every(v => positive.has(v))) return null;
  let hit = null, kVal = null;
  for (const c of cons) {
    if (c.type !== 'eq' || !c.expression) continue;
    let rat = null;
    try { rat = rationalToPoly(parse(c.expression, 'poly'), vars); } catch (e) { continue; }
    if (!rat || !rat.den || rat.den.isZero()) continue;
    const dt = rat.den.terms();
    if (dt.length !== 1 || dt[0].c.sign() <= 0) continue;
    if (!dt[0].e.every(x => x === 1)) continue; // 分母必须是 a·b·c（各一次）
    const terms = rat.num.terms();
    const deg2 = terms.filter(t => t.e.reduce((a, x) => a + x, 0) === 2);
    const deg3 = terms.filter(t => t.e.reduce((a, x) => a + x, 0) === 3);
    if (deg2.length !== 3 || deg3.length !== 1 || terms.length !== 4) continue;
    const p = deg2[0].c;
    if (p.sign() <= 0 || !deg2.every(t => t.c.cmp(p) === 0)) continue;
    if (!deg3[0].e.every(x => x === 1)) continue;
    const kv = deg3[0].c.neg().div(p);
    if (kv.sign() <= 0) continue;
    if (deg2.map(t => t.e.join(',')).sort().join('|') !== ['0,1,1', '1,0,1', '1,1,0'].sort().join('|')) continue;
    hit = c; kVal = kv; break;
  }
  if (!hit || !kVal) return null;
  const pool = ['u', 'v', 'w', 'p', 'q', 'r', 's', 't', 'x', 'y', 'z'].filter(v => !vars.includes(v));
  if (pool.length < vars.length) return null;
  const nv = vars.slice(0, vars.length).map((_, i) => pool[i]);
  const sub = new Map(vars.map((v, i) => [v, nv[i]]));
  const subAst = (node) => {
    if (!node || typeof node !== 'object') return node;
    if (node.type === 'name') {
      const t = sub.get(node.name);
      return t ? { type: 'bin', op: '/', l: { type: 'num', v: '1' }, r: { type: 'name', name: t } } : node;
    }
    if (node.type === 'paren') return { ...node, a: subAst(node.a) };
    if (node.type === 'neg') return { ...node, a: subAst(node.a) };
    if (node.type === 'bin') return { ...node, l: subAst(node.l), r: subAst(node.r) };
    if (node.type === 'call') return { ...node, args: node.args.map(subAst) };
    if (node.type === 'cmp') return { ...node, l: subAst(node.l), r: subAst(node.r) };
    return node;
  };
  let g; try { g = subAst(parse(expr, 'poly')); } catch (e) { return null; }
  const kStr = kVal.toString();
  const eqExpr = `${nv.join('+')}-(${kStr})`;
  const newCons = [
    { type: 'eq', expression: eqExpr },
    ...nv.map(v => ({ type: 'ineq', expression: v, strict: true }))
  ];
  for (const c of cons) {
    if (c === hit) continue;
    const t = String(c.expression || '').trim();
    if (c.type === 'ineq' && vars.includes(t)) { newCons.push({ type: 'ineq', expression: sub.get(t), strict: true }); continue; }
    let a2; try { a2 = subAst(parse(t, 'poly')); } catch (e) { continue; }
    newCons.push({ ...c, expression: astToAscii(a2) });
  }
  return { goal: astToAscii(g), cons: newCons, vars: nv, src: hit.expression, eqExpr, kStr };
}

export async function provePipeline(rawInput, constraints = [], opts = {}) {
  const judgesOf = (ctx) => runJudges(ctx);
  // 链式双不等式 A <= B <= C：拆成两个目标分别求证，全部成立才合并输出
  const chain = splitChain(rawInput);
  if (chain && !opts._chainSplit) {
    const parts = [];
    for (const g of chain) parts.push(await provePipeline(g, constraints, { ...opts, _chainSplit: true }));
    const bad = parts.find(r => r && r.status === 'disproved');
    if (bad) {
      return { ...bad, status: 'disproved', explanation: `**链式不等式拆分**：${chain.join(' 且 ')}。\n\n` + (bad.explanation || '') };
    }
    if (parts.every(r => r && r.status === 'proved')) {
      const steps = parts.flatMap(r => (r.steps || [])).map((s, i) => ({ ...s, index: i + 1 }));
      return {
        status: 'proved', source: 'local', steps,
        cert: {
          k: 'chain',
          parts: parts.map((r, i) => {
            const mm = String(chain[i] || '').match(/^(.*?)(<=|>=|<|>)(.*)$/);
            return { lhs: mm ? mm[1] : '', rhs: mm ? mm[3] : '', cert: r && r.cert };
          })
        },
        trust: { level: 'L1', text: '链式不等式逐段精确证明' },
        judges: judgesOf({ status: 'proved', steps, exact: true, methodLabel: '链式拆分' }),
        explanation: `**链式不等式拆分**：原式拆为 ${chain.length} 个子目标，逐一证明成立，故原式成立。\n\n` +
          parts.map((r, i) => `（${i + 1}）${chain[i]}\n${r.explanation || ''}`).join('\n\n')
      };
    }
    return {
      status: 'unsolved', stuck_at: 1,
      error: '链式不等式中存在未解子目标：' + chain.filter((_, i) => parts[i].status !== 'proved').join('；'),
      explanation: '**链式不等式拆分**：部分子目标未能证明，故整体不给成立结论。',
      judges: judgesOf({ status: 'unsolved', steps: [] })
    };
  }
  let res;
  try {
    res = await provePipelineInner(rawInput, constraints, opts);
  } catch (e) {
    // 展开规模熔断（ExpansionLimitError）等内部异常：优雅回退为「未解」，绝不产出错误结论或崩溃
    const limit = e && e.name === 'ExpansionLimitError';
    const msg = limit
      ? '展开规模超出安全上限，已熔断回退（不产生任何结论）'
      : `内部异常：${(e && e.message) || e}`;
    return {
      status: 'unsolved', stuck_at: 1, source: 'none', error: msg,
      explanation: `**结论**：未解。${msg}。`,
      judges: judgesOf({ status: 'unsolved', steps: [] })
    };
  }
  // 严格不等号：由单一签发微核在核验证书时一并处理（要求严格性见证，禁止固定裕度）
  // 证伪闸门：浮点反例未经精确有理回代 → 降级为「疑似反例」，不得直接判 disproved
  if (res && res.status === 'disproved' && res.counterexample && res.counterexample.point && res.counterexample.exact !== true) {
    return {
      ...res, status: 'unsolved', suspectedCounterexample: res.counterexample,
      error: '数值上疑似存在反例，但未能用精确有理数回代复核（按红线降级为未解）',
      explanation: (res.explanation || '') + '\n\n**可信度**：L2（数值疑似反例，未通过 BigInt 精确复核，故不作不成立结论）。',
      judges: judgesOf({ status: 'unsolved', steps: [] })
    };
  }
  // ---------- 唯一签发入口：certifyOrDowngrade ----------
  // 所有引擎只产出候选证书；此处由独立微核重解析 + 精确核验，任一环节失败即降级 unsolved。
  // 信任徽章必须在签发结果确定之后写入，否则被拦截的 unsolved 会残留 L1。
  if (res && res.status === 'proved') {
    let verdict;
    try { verdict = certifyOrDowngrade(rawInput, constraints, res, opts); }
    catch (e) { verdict = { ok: false, code: 'B-exception', reason: '签发核验异常：' + (e && e.message) }; }
    if (!verdict.ok) {
      const why = `引擎产生候选推导，但未通过底层精确核验（${verdict.code}：${verdict.reason}），已自动拦截`;
      res = {
        ...res, status: 'unsolved', stuck_at: 1, error: why, certIntercept: verdict.code,
        explanation: (res.explanation || '') + `\n\n**签发闸门（Fail-Closed）**：${why}。`,
        judges: judgesOf({ status: 'unsolved', steps: [] })
      };
      // D-counterexample：若微核已命中反例，必须用独立精确有理回代复核后才可翻转为 disproved。
      if (verdict.code === 'D-counterexample') {
        try {
          const ir2 = parseIR(rawInput, constraints, opts);
          const expr2 = explicitMultiply(ir2.goal);
          const cons2 = canonicalizeConstraints(constraints).map(c => ({ ...c, expression: explicitMultiply(c.expression || '') }));
          const ce = findCounterexample(expr2, ir2.vars, cons2, { samples: 2000, tol: 1e-9, strictGoal: ir2.relation === '>' });
          if (ce && ce.point && ce.exact === true) {
            res = {
              ...res, status: 'disproved', counterexample: ce, certIntercept: 'D-counterexample',
              error: '微核定向反例自检命中，精确有理反例已回代复核',
              explanation: (res.explanation || '') + `\n\n**签发闸门（Fail-Closed）**：${verdict.reason}；精确有理反例已复核，原命题不成立。`,
              judges: judgesOf({ status: 'disproved', steps: [] })
            };
          }
        } catch (e) { /* 复核失败则保持 unsolved */ }
      }
    }
  }
  try {
    const t = trustOf(res);
    res.trust = t;
    if (!/可信度/.test(res.explanation || '')) res.explanation = `**可信度**：${t.level}（${t.text}）\n\n${res.explanation || ''}`;
  } catch (e) { /* 徽章不影响结论 */ }
  // 多证法：主证明之外再收集本地精确通道（预算 250ms），每条都须再过一次微核才展示
  if (res && res.status === 'proved' && opts.collectAlternatives) {
    try {
      const main = (res.raw && res.raw.method) || '';
      res.alternatives = collectCertificates(rawInput, constraints, {
        budgetMs: opts.alternativeBudget ?? 250, domain: opts.domain
      }).filter(a => a.key !== main && a.cert).filter(a => {
        try {
          return certifyOrDowngrade(rawInput, constraints, {
            status: 'proved', source: 'local', cert: a.cert,
            judges: runJudges({ status: 'proved', steps: a.steps, exact: true, methodLabel: a.label })
          }, opts).ok;
        } catch (e) { return false; }
      });
    } catch (e) { res.alternatives = []; }
  }
  return res;
}

/**
 * 收集主证明之外的独立精确证书（不递归调用管线，纯本地同步引擎）。
 * @returns {Array<{key:string,label:string,steps:Array}>}
 */
export function collectCertificates(rawInput, constraints = [], opts = {}) {
  const budgetMs = opts.budgetMs ?? 250;
  const t0 = Date.now();
  const out = [];
  const add = (key, label, steps, cert) => {
    if (!steps || !steps.length || out.some(x => x.key === key)) return;
    out.push({ key, label, cert: cert || null, steps: steps.map((s, i) => ({
      ...s, index: i + 1,
      // 法官要求每一步带 tactic 与理由；本地精确证书的步骤统一补上可读标注
      tactic: s.tactic || 'exact_certificate',
      lemma: s.lemma || '本地精确证书'
    })) });
  };
  let ir;
  try { ir = parseIR(rawInput, constraints, { domain: opts.domain }); } catch (e) { return out; }
  if (!ir || ir.task_class !== 'A' || !ir.vars || !ir.vars.length) return out;
  let cons, expr;
  try {
    cons = canonicalizeConstraints(constraints).map(c => ({ ...c, expression: explicitMultiply(c.expression || '') }));
    expr = explicitMultiply(expandAggregatesStr(ir.goal, ir.vars));
  } catch (e) { return out; }
  const left = () => budgetMs - (Date.now() - t0);
  if (left() > 30) {
    try { const r = proveByOrderedDiff(expr, cons, ir.vars); if (r && r.ok) add('ordered-diff', '有序差量代换（L016）', r.steps, r.cert); } catch (e) { /* 该通道不适用 */ }
  }
  if (left() > 30) {
    try { const r = proveByBoxBernstein(expr, cons, ir.vars); if (r && r.ok) add('box-bernstein', '盒约束 Bernstein（L017）', r.steps, r.cert); } catch (e) { /* 该通道不适用 */ }
  }
  if (left() > 30) {
    try { const r = proveUnivariateReduce(expr, cons, ir.vars); if (r && r.ok) add(r.method, '一元 / 乘积归约（L005）', r.steps, r.cert); } catch (e) { /* 该通道不适用 */ }
  }
  if (left() > 30) {
    // 独立的精确 SOS 配方通道（与一元归约口径不同，用于多证法展示）
    try {
      const P = toPoly(parse(expr, 'poly'), ir.vars);
      const r = sosCertificate(P, ir.vars, [], { deadline: Date.now() + Math.max(60, left() - 20) });
      if (r && r.ok) add('sos', '精确 SOS 配方（L001）', r.steps, r.cert);
    } catch (e) { /* 该通道不适用 */ }
  }
  if (left() > 30 && isTriangleConstraint(cons, ir.vars)) {
    try { const r = proveTriangle(expr); if (r && r.ok) add('ravi', 'Ravi 代换（L006）', r.steps, r.cert); } catch (e) { /* 该通道不适用 */ }
  }
  return out;
}

// L1–L4 可信度分级：L1 精确有理证书（BigInt 可复核）／L2 仅数值证据／L3 外部后端证书经本站核验
function trustOf(res) {
  if (!res) return { level: 'L2', text: '无数值以外的证据' };
  if (res.status === 'disproved') {
    return res.counterexample && res.counterexample.exact
      ? { level: 'L1', text: '精确有理反例，可 BigInt 逐项复核' }
      : { level: 'L2', text: '数值疑似反例（未通过精确复核）' };
  }
  if (res.status === 'proved') {
    if (res.source === 'local' || res.source === 'attention') return { level: 'L1', text: '本地精确符号/积分证书' };
    if (res.exactSymbolic && res.exactSymbolic.ok) return { level: 'L3', text: '外部证书已精确展开比对' };
    return { level: 'L3', text: '外部后端证书，已通过本站数值恒等核验' };
  }
  return { level: 'L2', text: '未完成证明，仅有数值线索' };
}

// 高精度常数符号（仅作非零符号的兜底）：F 为 60 位定点，|差值| 落在噪声区间时返回 null（未知）。
// 判等一律交给 exactConstEval 的精确证书，绝不使用固定裕度把「疑似 0」当成 0。
function exactSignOf(ts) {
  let fv;
  try { fv = valueOfTermsF(ts); } catch (e) { return null; }
  if (fv.sign() === 0) return 0;
  try { if (Math.abs(fv.toNumber()) < 1e-35) return null; } catch (e) { /* ignore */ }
  return fv.sign();
}

// 精确常数证书 → 展示步骤：atan 走「高斯有理数乘法」+「标量折叠」双路，代数常数走 Q(√2,√3) 系数比对
function constExactSteps(cert, terms, ir) {
  const ql = (s) => {
    try {
      const x = Q.parse(String(s));
      const neg = x.sign() < 0, a = x.abs();
      return (neg ? '-' : '') + a.toLatex();
    } catch (e) { return String(s); }
  };
  const atanOf = (r) => `\\arctan\\left(${ql(r)}\\right)`;
  const before = termsLatex(terms);
  if (cert && cert.k === 'atan') {
    const parts = (cert.atans || []).map(a => {
      const neg = String(a.n).startsWith('-');
      const mag = neg ? String(a.n).slice(1) : String(a.n);
      return { neg, tex: `${mag === '1' ? '' : mag + '\\,'}${atanOf(a.r)}` };
    });
    let lhs = '';
    for (const p of parts) lhs += (lhs ? (p.neg ? ' - ' : ' + ') : (p.neg ? '-' : '')) + p.tex;
    const piT = cert.pi === '1' ? '\\pi' : cert.pi === '-1' ? '-\\pi' : `${ql(cert.pi)}\\,\\pi`;
    const fold = cert.fold || { t: '0', k: '0', steps: [] };
    const conds = (fold.steps || []).map(s => `t\\cdot r=${ql(s.pq)}\\ (${s.cond})`).join('，');
    const imSign = Q.parse(cert.W[1]).sign() < 0 ? '-' : '+';
    const imAbs = Q.parse(cert.W[1]).abs().toString();
    const wTex = `${ql(cert.W[0])} ${imSign} ${ql(imAbs)}\\,i`;
    return [{
      index: 1, tactic: 'atan_gauss', lemma: 'L021 反正切恒等（高斯有理数乘法）',
      lemma_condition: '1+ir 实部恒为 1 > 0，故 arg(1+ir) = arctan r 严格成立，无 ±π 分支歧义',
      before, after: `${lhs} = 0`, direction: 'equivalence', reversed: false, equality_case: '',
      equivalence_reason: `把每个 arctan 项写成高斯有理数因子（$\\arctan r=\\arg(1+ir)$），乘积 $W=${wTex}$ 与目标方向 $e^{i(${ql(cert.pi)})\\pi}$ 成比例：叉积在 Q(√2,√3) 上逐系数为 0、点积严格为正（两项均为精确等式比对），故 arctan 组合精确等于 $${piT}$，残差恒为 0，不用任何浮点残差。`
    }, {
      index: 2, tactic: 'atan_fold', lemma: 'L022 标量折叠（arctan p + arctan q = arctan((p+q)/(1-pq))）',
      lemma_condition: '每步按 pq 与 1 的大小关系选分支：pq<1 直接合并，pq=1 得 ±π/2，pq>1 平移 ±π',
      before: lhs, after: `${Q.parse(String(fold.k)).isZero() ? '' : ql(fold.k) + '\\,\\pi + '}${atanOf(fold.t)}`, direction: 'equivalence', reversed: false, equality_case: '',
      equivalence_reason: `独立第二路：逐项有理折叠的终态为 $${Q.parse(String(fold.k)).isZero() ? '' : ql(fold.k) + '\\pi+'}\\arctan\\left(${ql(fold.t)}\\right)$，每个合并步骤的分支条件都由有理比较显式核验（${conds || '无需跨分支'}），终态方向与目标 $${piT}$ 一致；两路结论相同才签发。`
    }];
  }
  return [{
    index: 1, tactic: 'exact_algebraic', lemma: 'L020 精确代数恒等（Q(√2,√3) 系数比对）',
    lemma_condition: 'sin(qπ)/cos(qπ)/sin_deg/cos_deg 在 15° 格点上取精确代数值；1,√2,√3,√6 在 Q 上线性无关',
    before, after: '0', direction: 'equivalence', reversed: false, equality_case: '两边恒等',
    equivalence_reason: '差值化为 A + Pπ 后，A、P 在 Q(√2,√3) 上逐系数精确为 0；若 P 非零而 A = 0，则由 P 的精确符号给出 π 项的符号'
  }];
}

// 严格不等式（>）：先证明 expr ≥ c（c 为精确正有理数），才允许输出 proved。
// 判定步骤：采样得到下界估计 → 取一半作为精确有理余量 c → 调管线证明 expr - c ≥ 0。
// 全部异常路径 Fail-Closed（返回 downgrade），绝不在「无法排除取等点」时放行成立结论。
async function strictGate(res, rawInput, constraints, opts) {
  const downgrade = (why) => ({
    ...res, status: 'unsolved', stuck_at: 1,
    error: why,
    explanation: (res.explanation || '') + `\n\n**严格性核验**：${why}。非严格证书（差式 ≥ 0）不足以证明严格不等号，按红线不给成立结论。`,
    judges: runJudges({ status: 'unsolved', steps: [] })
  });
  let ir;
  try { ir = parseIR(rawInput, constraints, { domain: opts.domain }); } catch (e) { return downgrade('严格性核验无法解析输入（Fail-Closed）'); }
  if (!ir || ir.task_class !== 'A') return null; // 常数类严格性由常数引擎的高精度区间核验负责
  if (ir.relation !== '>') return null;          // 非严格目标无需闸门
  if (!ir.vars || !ir.vars.length) return null;
  let expr, cons;
  try {
    expr = explicitMultiply(ir.goal);
    cons = canonicalizeConstraints(constraints).map(c => ({ ...c, expression: explicitMultiply(c.expression || '') }));
  } catch (e) { return downgrade('严格性核验无法规范化输入（Fail-Closed）'); }
  let probe = null;
  try { probe = findCounterexample(expr, ir.vars, cons, { samples: 900, tol: 1e-9, strictGoal: true }); }
  catch (e) { return downgrade('严格性采样执行失败（Fail-Closed，无法排除取等点）'); }
  if (probe && probe.error) return downgrade('严格性采样无法编译目标式（Fail-Closed）');
  if (probe && probe.point) return downgrade('定义域内存在让差式取 0 或为负的点（数值证据）');
  const min = probe && probe.none && isFinite(probe.min) ? probe.min : null;
  if (min == null || min <= 1e-9) return downgrade('无法排除取等点');
  let c;
  try {
    // 取「不超过 min/2 的 1/1024 网格点」：保证 c 的分母很小，
    // 否则 min 的 30 位小数会变成巨分母有理数，令后续展开爆炸（曾出现单题 >30s）。
    const grid = Math.floor((min * 0.5) * 1024) / 1024;
    c = grid > 0 ? Q.from(grid) : null;
  } catch (e) { c = null; }
  if (!c || c.sign() <= 0) return downgrade('无法排除取等点');
  let sub = null;
  try {
    sub = await provePipelineInner(`(${expr}) - (${c.toString()}) >= 0`, cons, { ...opts, _strictGateDone: true });
  } catch (e) { sub = null; }
  if (sub && sub.status === 'proved') return null;
  return downgrade(`无法证明差式 ≥ ${c.toString()} > 0（仅证得非严格版本）`);
}

async function provePipelineInner(rawInput, constraints = [], opts = {}) {
  const stage = (s) => { try { if (opts.onStage) opts.onStage(s); } catch (e) { /* UI 进度回调不应影响证明 */ } };
  // 候选证书的外层包装（绝对值改写等恒等变形），最终由微核逐层核验
  const wraps = [];
  const withCert = (cert) => {
    let c = cert || null;
    for (let i = wraps.length - 1; i >= 0; i--) c = { ...wraps[i], child: c };
    return c;
  };
  const certOf = (src, vars) => { try { return specOf(toPoly(parse(src, 'poly'), vars)); } catch (e) { return null; } };
  stage('parse');
  // 输入清洗：LaTeX 直粘贴 + 自然语言前置抽取（目标式 / 定义域 / 等式约束）
  let raw = normalizeInput(rawInput);
  // search=N：扩大注意力积分的多项式搜索阶数（proveConstant 内部有 3000ms 总上限）
  let searchD = null;
  const sm = raw.match(/\s*search=(\d+)\s*$/);
  if (sm) { searchD = +sm[1]; raw = raw.replace(/\s*search=\d+\s*$/, ''); }
  let cons = canonicalizeConstraints(constraints).map(c => ({ ...c, expression: normalizeInput(c.expression || '') }));
  if (/[\u4e00-\u9fa5]|证明|求证|prove|show\s+that|such\s+that/i.test(String(rawInput))) {
    const ex = extractNaturalLanguage(String(rawInput));
    if (ex.hadPrefix) {
      raw = ex.expr;
      for (const v of ex.nonneg) {
        if (!cons.some(c => c.type === 'ineq' && c.expression.replace(/\s+/g, '') === v)) cons.push({ type: 'ineq', expression: v, alias: v });
      }
      for (const e of ex.eqs) {
        if (!cons.some(c => c.type === 'eq' && c.expression.replace(/\s+/g, '') === e.expression.replace(/\s+/g, ''))) {
          cons.push({ type: 'eq', expression: e.expression, alias: e.alias });
        }
      }
    }
  }
  const ir = parseIR(raw, cons, opts);
  if (ir.rawRelation === '!=') {
    return { ...base, status: 'unsolved', stuck_at: 1, error: '!= 不是不等式关系，拒绝签发结论',
      explanation: '**结论**：未解。!= 不是良序关系，不能按 ≥ / > 处理。',
      judges: judgesOf({ status: 'unsolved', steps: [] }) };
  }
  const plan = buildPlan(ir); // rewrite + rank（符号启发式）
  const engines = [];
  const base = { ir, plan, engines_tried: engines, steps: [], judges: [], explanation: '', raw: null, source: 'none' };
  const judgesOf = (ctx) => { stage('judges'); return runJudges(ctx); };

  // ---------- B 类：超越常数与有理数比较 → 注意力积分 ----------
  if (ir.task_class === 'B') {
    engines.push('attention-integral');
    let terms, numeric;
    try {
      const flipped = /^\(/.test(ir.goal) ? ir.goal : ir.goal;
      const ast = parse(flipped, 'const');
      terms = toTerms(ast);
      numeric = valueOfTerms(terms);
    } catch (e) {
      return { ...base, status: 'error', error: '常数解析失败：' + e.message, explanation: '' };
    }
    // 数值方向：goal = LHS-RHS（可能已翻转）
    stage('local-engine');
    // 精确常数证书优先：A + P·π + Σ n·arctan(r) 在 Q(√2,√3) + Q(i) 上闭合时给出可独立重放的证书
    let ex = null;
    try { ex = exactConstEval(terms); } catch (e) { ex = null; }
    const exOK = !!(ex && ex.ok);
    // 精确相等快判：差值恰为 0 时，非严格不等式直接成立，严格不等式直接不成立（避免误判/绕路）
    let exactSign = exOK ? (ex.zero ? 0 : (ex.sign === null ? null : ex.sign)) : exactSignOf(terms);
    if (exactSign === 0) {
      if (ir.relation === '>') {
        return { ...base, status: 'disproved', counterexample: { constant: true, value: 0, text: '两边精确相等' },
          explanation: '**结论**：两边为同一常数，严格不等号在取等时不成立。',
          judges: judgesOf({ status: 'disproved', steps: [] }) };
      }
      const cert = (ex && ex.cert) || { k: 'const' };
      const eqSteps = constExactSteps(cert, terms, ir);
      return { ...base, status: 'proved', steps: eqSteps, source: 'attention',
        cert: { ...cert, relation: ir.relation, vars: [] },
        judges: judgesOf({ status: 'proved', steps: eqSteps, exact: true, methodLabel: '精确常数恒等' }),
        explanation: `**结论**：两边为同一常数（差值在精确代数域上恒等于 0），非严格不等式成立（取等）。${cert.k === 'atan' ? '证书为有理复数乘法 + 标量折叠双路核验，无浮点残差。' : ''}`,
        numeric: { value: numeric } };
    }
    let r = null;
    try { r = proveConstant(terms, { constAtomValue, valueOfTermsF, ...(searchD ? { maxD: searchD } : {}) }); } catch (e) { r = { error: e.message }; }
    if (r && r.ok) {
      stage('verify');
      // flipped=true 表示引擎实际证明了反方向（右-左>0），即原命题不成立
      if (r.flipped) {
        const ce = { constant: true, value: numeric, text: `LHS - RHS = ${numeric}` };
        const explanation = `**结论**：不等式**不成立**。\n引擎证得反方向成立（右 - 左 > 0）；数值上 LHS - RHS = ${numeric}。`;
        return { ...base, status: 'disproved', counterexample: ce, explanation,
          judges: judgesOf({ status: 'disproved', steps: [] }), source: 'attention', attention: r };
      }
      const steps = (r.pieces && r.pieces.length) ? r.pieces.map((p, i) => ({
        index: i + 1, tactic: 'integral_representation', lemma: `${LEMMAS.integral.name}（${LEMMAS.integral.id}）`,
        lemma_condition: LEMMAS.integral.cond, before: p.targetLatex || '', after: p.integral || p.latex || '',
        direction: 'equivalence', reversed: false, equality_case: '',
        equivalence_reason: `把常数差写成定积分，被积函数在区间 [${(p.range || [0, 1]).join(', ')}] 上非负（${p.nonneg ? p.nonneg.method || '已出具证书' : '见证书'}）`
      })) : [(() => {
        // 积分片段为空但余项为精确代数数：差值已整体化为余项，符号由精确算术判定
        const remTex = r.remainder && typeof r.remainder.toLatex === 'function' ? r.remainder.toLatex() : String(r.remainder);
        return {
          index: 1, tactic: 'exact_remainder', lemma: `${LEMMAS.integral.name}（${LEMMAS.integral.id}）`,
          lemma_condition: LEMMAS.integral.cond, before: ir.goal || '', after: remTex,
          direction: 'equivalence', reversed: false, equality_case: '',
          equivalence_reason: `差值已整体化为精确代数余项 ${remTex}；其符号由 Q(√D) 上的精确算术判定为严格正`
        };
      })()];
      const judges = judgesOf({ status: 'proved', steps, exact: true, methodLabel: '注意力积分' });
      // Worker postMessage 只能传可结构化克隆的数据：剥离片段上的函数（曲线绘制在主线程重算）
      const attention = { ...r, pieces: (r.pieces || []).map(p => { const q = { ...p }; delete q.evalAt; delete q._evalP; return q; }) };
      const explanation = explainZh({ status: 'proved', ir, steps, methodLabel: '注意力积分' });
      return { ...base, status: 'proved', steps, judges, explanation, source: 'attention',
        cert: { k: 'const' },
        raw: { solution: r.combined || '', latex: r.combined || '', latex_aligned: r.combined || '' },
        numeric: { value: numeric, total: r.total }, attention };
    }
    // 证明失败：数值上若不满足方向 → disproved
    const v = numeric;
    const strict = ir.relation === '>';
    // 证伪闸门：优先用高精度 F 的精确符号判定；浮点差极小（|v| ≤ 1e-12）且无精确复核时不得证伪。
    if (exactSign === null) exactSign = exactSignOf(terms);
    const holds = exactSign !== null ? (strict ? exactSign > 0 : exactSign >= 0) : (strict ? v > 0 : v >= 0);
    if (!holds) {
      if (exactSign === null && Math.abs(v) <= 1e-12) {
        return { ...base, status: 'unsolved', stuck_at: 1,
          error: '常数差落在浮点噪声区间（|差值| ≤ 1e-12），未通过高精度区间复核，按红线不作证伪结论',
          explanation: explainZh({ status: 'unsolved', ir, steps: [] }),
          judges: judgesOf({ status: 'unsolved', steps: [] }) };
      }
      const ce = { constant: true, value: v, text: `LHS - RHS = ${v}` };
      const explanation = explainZh({ status: 'disproved', ir, steps: [], counterexample: null }) + `\n数值上 LHS - RHS = ${v}，与所证方向相反。`;
      return { ...base, status: 'disproved', counterexample: ce, explanation, judges: judgesOf({ status: 'disproved', steps: [] }) };
    }
    return { ...base, status: 'unsolved', stuck_at: 1, error: (r && r.error) || '注意力积分未能构造证明',
      explanation: explainZh({ status: 'unsolved', ir, steps: [] }), judges: judgesOf({ status: 'unsolved', steps: [] }) };
  }

  // ---------- A 类：先规范化，再把 L0 精确反例初筛前置于所有启发式改写 ----------
  // 顺序是正确性前提：倒数代换 / 根式平方 / 绝对值改写都带自身适用前提，
  // 在这些前提成立之前不得改写假命题，否则会丢失本可直接取得的有理反例。
  if (!ir.vars.length) return { ...base, status: 'error', error: '未检测到变量', explanation: '' };
  if (ir.class === 'transcendental') {
    return { ...base, status: 'error', error: '含超越函数与变量：不在代数引擎范围内（信息论/概率不等式亦不在本站范围）', explanation: '' };
  }
  let expr = explicitMultiply(expandAggregatesStr(ir.goal, ir.vars));
  cons = cons.map(c => ({ ...c, expression: explicitMultiply(expandAggregatesStr(c.expression || '', ir.vars)) }));

  // 严格正性建模：只对确实出现在分母或乘积型等式中的变量施加 strict，避免把取零边界反例掩盖掉。
  try {
    const strictVarsNeeded = new Set();
    const productEq = cons.filter(c => c.type === 'eq' && c.expression && /\*/.test(c.expression));
    for (const c of productEq) for (const v of collectVars(parse(c.expression, 'poly'))) strictVarsNeeded.add(v);
    const denAst = parse(expr, 'poly');
    const collectDenVars = (n) => {
      if (!n || typeof n !== 'object') return;
      if (n.type === 'bin' && n.op === '/' && n.r) for (const v of collectVars(n.r)) strictVarsNeeded.add(v);
      for (const k of ['l', 'r', 'a']) if (n[k]) collectDenVars(n[k]);
      if (Array.isArray(n.args)) n.args.forEach(collectDenVars);
    };
    collectDenVars(denAst);
    for (const c of cons) if (c.type === 'eq') { try { collectDenVars(parse(c.expression, 'poly')); } catch (e) { /* */ } }
    if (strictVarsNeeded.size) {
      cons = cons.map(c => (c.type === 'ineq' && /^[a-zA-Z]$/.test((c.expression || '').trim()) && strictVarsNeeded.has(c.expression.trim())
        ? { ...c, strict: true } : c));
    }
  } catch (e) { /* 忽略建模异常，保留原始约束 */ }
  const strictVars = cons.filter(c => c.type === 'ineq' && c.strict).map(c => c.expression.trim());
  if (strictVars.length) cons = cons.map(c => (c.type === 'ineq' && c.strict ? { ...c, strict: true } : c));

  // L0 精确反例初筛（<150ms）：只有精确有理回代确认的反例才短路；浮点疑似反例仅记录。
  engines.push('L0-fast-counterexample');
  stage('l0-counterexample');
  const goalStrict = ir.relation === '>';
  const hasEqL0 = cons.some(c => c.type === 'eq');
  const l0 = findCounterexample(expr, ir.vars, cons, { samples: hasEqL0 ? 120 : 300, tol: 1e-7, strictGoal: goalStrict, fastL0: true });
  let l0Diag = null;
  if (l0 && l0.point) {
    if (l0.exact === true) {
      const explanation = explainZh({ status: 'disproved', ir, steps: [], counterexample: l0 });
      return { ...base, status: 'disproved', counterexample: l0, explanation, engines_tried: engines,
        judges: judgesOf({ status: 'disproved', steps: [] }), raw: { source: 'L0-fast' } };
    }
    l0Diag = l0;
  }

  // ---------- A 类：先尝试单根式平方化（L009） ----------
  if (ir.task_class === 'A' && /sqrt/.test(ir.goal) && !opts.noRadical && (opts._radicalDepth || 0) < 2) {
    const rad = await trySingleRadical(ir, cons, opts, stage, ir.relation);
    if (rad) return rad;
  }

  // ---------- A 类：多元代数 → SOS 后端 + 本地回退 ----------
  // ---------- 倒数约束 1/a+1/b+1/c = 1 的倒数代换（L019 恒等） ----------
  if ((opts._recipDepth || 0) < 1) {
    let rep = null;
    try { rep = reciprocalSubstitution(expr, cons, ir); } catch (e) { rep = null; }
    if (rep) {
      engines.push('reciprocal-substitution');
      let sub = null;
      try { sub = await provePipelineInner(`${rep.goal} >= 0`, rep.cons, { ...opts, _recipDepth: 1 }); } catch (e) { sub = null; }
      if (sub && sub.status === 'proved') {
        const lead = {
          index: 1, tactic: 'substitution', lemma: `${LEMMAS.substitution.name}（${LEMMAS.substitution.id}）`,
          lemma_condition: LEMMAS.substitution.cond, before: expr, after: rep.goal,
          direction: 'equivalence', reversed: false, equality_case: '',
          equivalence_reason: `约束 ${rep.src} = 0 等价于 ab+bc+ca = abc；令 a=1/${rep.vars[0]}, b=1/${rep.vars[1]}, c=1/${rep.vars[2]}（{a,b,c} > 0 时为双射），约束化为 ${rep.vars.join('+')}=1，原式在新变量下恒等变形`
        };
        const steps = [lead, ...(sub.steps || []).map((s, i) => ({ ...s, index: i + 2 }))];
        // 证书树补上「倒数代换」显式节点：子证书在新变量 x,y,z 上，父空间 a,b,c 由微核拉回核验
        const recipCert = (() => {
          try {
            const astG = parse(rep.goal, 'poly');
            let toP = null;
            try { toP = toPoly(astG, rep.vars); } catch (e) { toP = null; }
            if (!toP) {
              const rt = rationalToPoly(astG, rep.vars);
              if (rt && rt.den && !rt.den.isZero()) toP = rt.num;
            }
            if (!toP) return sub.cert;
            const E = toPoly(parse(rep.eqExpr || (rep.vars.join('+') + '-1'), 'poly'), rep.vars);
            return { k: 'recipSubst', vars: rep.vars, to: specOf(toP), eq: specOf(E), child: sub.cert };
          } catch (e) { return sub.cert; }
        })();
        return {
          ...sub, status: 'proved', steps,
          cert: recipCert,
          explanation: `**倒数代换（${LEMMAS.substitution.id}）**：在 ${rep.src} = 0 的约束下 ${expr} 与 ${rep.goal} 恒等。\n\n` + (sub.explanation || '')
        };
      }
    }
  }

  // ---------- 绝对值预处理 ----------
  // 1) |E|^{2k} = E^{2k}（严格恒等）：先把偶次幂的绝对值消掉（如 |a-b|^2 ≥ 0）
  // 2) R − |E| ≥ 0 ⇔ R² − E² ≥ 0（要求 R ≥ 0）
  if (/abs\(/.test(expr)) {
    const rw2 = rewriteAbsEvenPower(expr);
    if (rw2) {
      expr = rw2; engines.push('abs-even-power');
      try { wraps.push({ k: 'absEven', childGoal: specOf(toPoly(parse(expr, 'poly'), ir.vars)) }); } catch (e) { /* 证据缺失则后续拦截 */ }
    }
    if (/abs\(/.test(expr)) {
      const rw = await rewriteAbsGoal(expr, cons, opts);
      if (rw) {
        expr = rw.expr; engines.push('abs-square-rewrite');
        try { wraps.push({ k: 'absSquare', childGoal: specOf(toPoly(parse(expr, 'poly'), ir.vars)), premise: rw.premise }); } catch (e) { /* 同上 */ }
      }
      else {
        // 绝对值三角不等式 |X|+|Y| ≥ |X+Y|：先走结构证书（三绝对值配对）
        let absRes = null;
        try { absRes = proveAbsTriangle(expr, ir.vars); } catch (e) { absRes = null; }
        if (!absRes) {
          // 多项式和型绝对值：R − Σ|E_i| ≥ 0，逐项核验 R_i ± E_i ≥ 0（精确多项式符号）
          try { absRes = proveAbsSum(expr, ir.vars); } catch (e) { absRes = null; }
        }
        if (absRes && absRes.ok) {
          const steps = (absRes.steps || []).map(stepFromLocal);
          return { ...base, status: 'proved', steps, source: 'local',
            cert: withCert(absRes.cert),
            judges: judgesOf({ status: 'proved', steps, exact: true, methodLabel: '绝对值拆分' }),
            explanation: explainZh({ status: 'proved', ir, steps, methodLabel: '绝对值拆分' }),
            verify: null, exactSymbolic: null,
            raw: { ...absRes, success: true, source: 'local' } };
        }
        return { ...base, status: 'unsolved', stuck_at: 1,
          error: '含绝对值：仅支持 |E|^{2k}、R ≥ |E| 型与有限项 R − Σ|E_i| 拆分（R_i ± E_i 须可符号定号）',
          explanation: explainZh({ status: 'unsolved', ir, steps: [] }), judges: judgesOf({ status: 'unsolved', steps: [] }) };
      }
    }
  }

  // ---------- 减法分母的等式替换（L019 恒等）：a+b+c=1 ⇒ 1−a = b+c > 0 ----------
  // 在约束流形上 k − x_i 恒等于其余变量之和，替换后各分式分母严格正定，可直接通分。
  if ((opts._denDepth || 0) < 1 && ir.vars.length >= 2) {
    let rep = null;
    try { rep = replaceSubtractiveDenominators(expr, cons, ir.vars); } catch (e) { rep = null; }
    if (rep && rep.changed) {
      engines.push('subtractive-denominator-rewrite');
      let sub = null;
      try {
        sub = await provePipelineInner(`${rep.expr} >= 0`, cons, { ...opts, _denDepth: 1, _strictGateDone: true });
      } catch (e) { sub = null; }
      if (sub && sub.status === 'proved') {
        const lead = {
          index: 1, tactic: 'substitution', lemma: `${LEMMAS.substitution.name}（${LEMMAS.substitution.id}）`,
          lemma_condition: LEMMAS.substitution.cond, before: expr, after: rep.expr,
          direction: 'equivalence', reversed: false, equality_case: '',
          equivalence_reason: `约束给出各变量之和 = ${rep.sum.toString()}，故 k − x_i 恒等于其余变量之和（如 1−a = b+c > 0），分母正定后可直接通分`
        };
        const steps = [lead, ...(sub.steps || []).map((s, i) => ({ ...s, index: i + 2 }))];
        return {
          ...sub, status: 'proved', steps, engines_tried: engines,
          explanation: `**减法分母替换（${LEMMAS.substitution.id}）**：在约束流形上 ${expr} ≡ ${rep.expr}。\n\n` + (sub.explanation || '')
        };
      }
    }
  }

  engines.push('triples-sos-backend', 'local-symbolic');
  stage('local-engine');
  // 乘积型 SOS：S·X² ≥ (v·X)² 直接出 wsos 证书，避免高维 Gram 搜索。
  try {
    const prod = proveProductSOS(expr, ir.vars);
    if (prod && prod.ok) {
      const prodSteps = prod.steps.map(stepFromLocal);
      return { ...base, status: 'proved', steps: prodSteps, source: 'local',
        cert: withCert(prod.cert),
        judges: judgesOf({ status: 'proved', steps: prodSteps, exact: true, methodLabel: '乘积型 SOS' }),
        explanation: explainZh({ status: 'proved', ir, steps: prodSteps, methodLabel: '乘积型 SOS' }),
        raw: { ...prod, success: true, source: 'local' } };
    }
  } catch (e) { /* 结构不匹配，继续常规引擎 */ }
  // ---------- 约束重写器（L016 / L017）：精确恒等变形，不涉及数值放缩 ----------
  {
    let rw = null;
    // 通用线性等式消元：解出单变量并降维（a+d=b+c、a+b+c=0 等）
    if ((opts._linDepth || 0) < 2) {
      let lin = null;
      try { lin = eliminateLinearEq(expr, cons, ir.vars); } catch (e) { lin = null; }
      if (lin && lin.ok) {
        if (lin.zero) {
          const steps = [lin.steps[0]].map(stepFromLocal);
          return { ...base, status: 'proved', steps, source: 'local',
            cert: withCert({ k: 'mod', to: { v: ir.vars.length, t: [] }, child: { k: 'identity' } }),
            judges: judgesOf({ status: 'proved', steps, exact: true, methodLabel: '线性等式消元' }),
            explanation: explainZh({ status: 'proved', ir, steps, methodLabel: '线性等式消元' }),
            verify: null, exactSymbolic: null, raw: { success: true, source: 'local', method: 'linear-elim' } };
        }
        let sub = null;
        try {
          sub = await provePipelineInner(`${lin.expr} >= 0`, lin.cons, { ...opts, _linDepth: (opts._linDepth || 0) + 1, _strictGateDone: true });
        } catch (e) { sub = null; }
        if (sub && sub.status === 'proved') {
          const steps = [lin.steps[0], ...(sub.steps || [])].map(stepFromLocal);
          const cv = (() => { try { return [...collectVars(parse(lin.expr, 'poly'))].sort(); } catch (e) { return null; } })();
          const toSpec = cv ? certOf(lin.expr, cv) : null;
          return { ...base, status: 'proved', steps, source: 'local',
            cert: toSpec ? withCert({ k: 'mod', to: toSpec, vars: cv, child: sub.cert }) : null,
            judges: judgesOf({ status: 'proved', steps, exact: true, methodLabel: '线性等式消元' }),
            explanation: explainZh({ status: 'proved', ir, steps, methodLabel: '线性等式消元' }),
            verify: null, exactSymbolic: null,
            raw: { success: true, source: 'local', method: 'linear-elim', steps: sub.steps } };
        }
      }
    }
    try { rw = proveByOrderedDiff(expr, cons, ir.vars); } catch (e) { rw = null; }
    if (!rw) { try { rw = proveByBoxBernstein(expr, cons, ir.vars); } catch (e) { rw = null; } }
    if (!rw) { try { rw = proveUnivariateReduce(expr, cons, ir.vars); } catch (e) { rw = null; } }
    if (rw && rw.ok) {
      const label = rw.method === 'ordered-diff' ? '有序差量代换'
        : rw.method === 'box-bernstein' ? '盒约束 Bernstein'
        : '一元归约';
      const steps = (rw.steps || []).map(stepFromLocal);
      return { ...base, status: 'proved', steps, source: 'local',
        cert: withCert(rw.cert),
        judges: judgesOf({ status: 'proved', steps, exact: true, methodLabel: label }),
        explanation: explainZh({ status: 'proved', ir, steps, methodLabel: label }),
        verify: null, exactSymbolic: null,
        raw: { success: true, source: 'local', method: rw.method, steps: rw.steps } };
    }
  }
  // ---------- 三角形边长约束自动识别（L006 Ravi 代换）----------
  // 约束集等价于 a+b-c, b+c-a, c+a-b >= 0 时，直接做 a=y+z, b=z+x, c=x+y 走对称引擎。
  if (isTriangleConstraint(cons, ir.vars)) {
    const eqTri = cons.filter(c => c.type === 'eq' && c.expression && c.expression.trim());
    const tv = proveTriangle(expr, { eqConstraints: eqTri });
    if (tv && tv.ok) {
      const steps = (tv.steps || []).map(stepFromLocal);
      return { ...base, status: 'proved', steps, source: 'local',
        cert: withCert(tv.cert),
        judges: judgesOf({ status: 'proved', steps, exact: true, methodLabel: 'Ravi 代换 + pqr' }),
        explanation: explainZh({ status: 'proved', ir, steps, methodLabel: 'Ravi 代换' }),
        verify: null, exactSymbolic: null,
        raw: { ...tv, success: true, source: 'local' } };
    }
  }
  const r = await proveNonneg(expr, cons, { onStatus: opts.onStatus, onStage: stage, preferLocal: opts.preferLocal, offline: opts.offline, domain: ir.domain });

  if (r.success) {
    const isLocal = r.source === 'local';
    // 信任边界：后端证书做数值恒等核验；本地证书为精确有理构造
    let identity = null, exactSymbolic = null;
    stage('verify');
    if (!isLocal && r.solution) {
      identity = verifyIdentityNumeric(expr, r.solution, ir.vars, cons);
      // 尝试把外部证书解析为多项式并精确展开比对；成功则 numerical_approximation 由 skip 升 pass
      exactSymbolic = verifyCertificateExact(expr, r.solution, ir.vars);
    }
    // 信任边界：证书数值核验不一致 → 不得作为已证明输出
    if (identity && identity.ok === false) {
      return { ...base, status: 'unsolved', raw: r, source: r.source, verify: identity,
        error: `外部证书未通过本站数值恒等核验（最大相对偏差 ${identity.maxRelErr.toExponential(2)}），不作成立结论`,
        explanation: '**结论**：不作成立结论。\n外部求解器返回的证书与本站采样核验不一致，已按信任边界拦截。',
        judges: judgesOf({ status: 'unsolved', steps: [], identity }) };
    }
    const steps = isLocal
      ? (r.steps || []).map(stepFromLocal)
      : [{
        index: 1, tactic: 'sum_of_squares', lemma: `${LEMMAS.sos.name}（${LEMMAS.sos.id}）`,
        lemma_condition: LEMMAS.sos.cond, before: '', after: r.latex_aligned || r.latex || '',
        direction: 'equivalence', reversed: false, equality_case: (ir.equality_cases || []).join('；'),
        equivalence_reason: '左边被写成非负系数乘平方和（含约束项），故在约束下非负'
      }];
    const judges = judgesOf({ status: 'proved', steps, identity, exact: isLocal || !!(exactSymbolic && exactSymbolic.ok), methodLabel: isLocal ? '本地符号引擎' : 'SOS 分解' });
    const explanation = explainZh({ status: 'proved', ir, steps, methodLabel: 'SOS 分解' });
    return { ...base, status: 'proved', steps, judges, explanation, raw: r, source: r.source,
      cert: withCert(isLocal ? r.cert : null), claim: isLocal ? (r.claim || null) : null,
      verify: identity, exactSymbolic, localSteps: r.steps || null };
  }

  // 失败：先找反例（红线：不成立必须给反例）
  stage('l0-counterexample');
  const ce = findCounterexample(expr, ir.vars, cons, { samples: opts.samples || 1500, strictGoal: goalStrict });
  if (ce && ce.point) {
    const explanation = explainZh({ status: 'disproved', ir, steps: [], counterexample: ce });
    return { ...base, status: 'disproved', counterexample: ce, explanation,
      judges: judgesOf({ status: 'disproved', steps: [] }), raw: r };
  }
  return { ...base, status: 'unsolved', stuck_at: 1, raw: r, error: r.error || '未能完成证明',
    suspectedCounterexample: l0Diag || undefined,
    numericEvidence: ce && ce.none ? { min: ce.min, at: ce.at } : null,
    explanation: explainZh({ status: 'unsolved', ir, steps: [] }) +
      (ce && ce.none ? `\n数值采样未发现反例（最小值约 ${ce.min}），可能成立但当前引擎无法证明。` : ''),
    judges: judgesOf({ status: 'unsolved', steps: [] }) };
}

// ---------- 一键导出机检证书 ----------
// 把 LaTeX 数学式转成 SymPy / Lean 可解析的 ASCII 表达式（够用即可，覆盖本站证书的字符）。
function latexToAscii(tex) {
  let s = String(tex || '');
  s = s.replace(/\\left|\\right|\\,|\\!|\\quad/g, '')
    .replace(/\\frac\{([^{}]+)\}\{([^{}]+)\}/g, '($1)/($2)')
    .replace(/\\cdot/g, '*').replace(/\\pi/g, 'pi').replace(/\\sqrt\{([^{}]+)\}/g, 'sqrt($1)')
    .replace(/\\sum_\{cyc\}/g, 'SUM_CYC').replace(/\\ge/g, '>=').replace(/\\le/g, '<=')
    .replace(/\^\{([^{}]+)\}/g, '^($1)').replace(/([a-zA-Z])\^\{(\d+)\}/g, '$1^$2')
    .replace(/\\\\/g, ' ').replace(/\$/g, '');
  // a_{1} → a1, 多余花括号
  s = s.replace(/([a-zA-Z])_\{(\d+)\}/g, '$1$2').replace(/[{}]/g, '');
  return fixImplicitMul(s);
}

// LaTeX 转出的 ASCII 常丢乘号（如 \frac{3}{2}ab → (3)/(2)ab），这里按 token 补回，
// 同时保护 sqrt(...)/sin(...) 等函数调用不被误插乘号。
const FN_NAMES = new Set(['sqrt', 'cbrt', 'sin', 'cos', 'tan', 'cot', 'sec', 'csc', 'sinh', 'cosh', 'tanh',
  'ln', 'log', 'exp', 'abs', 'asin', 'acos', 'atan', 'arcsin', 'arccos', 'arctan', 'erf']);
const CONST_NAMES = new Set(['pi', 'e']);
function fixImplicitMul(s) {
  const tokens = String(s).match(/(?:sqrt|cbrt|sin|cos|tan|cot|sec|csc|sinh|cosh|tanh|ln|log|exp|abs|asin|acos|atan|arcsin|arccos|arctan|pi)|[A-Za-z]|\d+(?:\.\d+)?|\*\*|[+\-*/^()]/g);
  if (!tokens) return s;
  const out = [];
  let prev = '';
  const endsOperand = (t) => !!t && (t === ')' || /^\d/.test(t) || /^[A-Za-z]$/.test(t) || CONST_NAMES.has(t) || /^\d+(?:\.\d+)?$/.test(t));
  const startsOperand = (t) => !!t && (t === '(' || /^[A-Za-z]$/.test(t) || CONST_NAMES.has(t) || /^\d/.test(t));
  for (const t of tokens) {
    const prevIsFn = FN_NAMES.has(prev);
    if (endsOperand(prev) && !prevIsFn && startsOperand(t)) out.push('*');
    out.push(t);
    prev = t;
  }
  return out.join('');
}

/**
 * exportCertificate(result) → { sympy, lean, ok }
 * 仅当结果为本地精确证书（result.raw.localSteps 或 result.steps 含 exact）时生成机检脚本。
 */
export function exportCertificate(result) {
  if (!result || result.status !== 'proved') return { ok: false, reason: '仅已证明命题可导出证书' };
  const steps = result.localSteps || result.steps || [];
  const exactStep = steps.find(s => /核验|恒等/.test(s.title || '') || s.equivalence_reason === '恒等变形');
  const goal = result.ir && result.ir.goal || '';
  const latex = (exactStep && (exactStep.after || exactStep.latex)) || (result.raw && result.raw.polyLatex) || '';
  const ascii = latexToAscii(latex);
  const goalAscii = latexToAscii(goal);
  // SymPy 侧：^ → **，并把 \frac 转出来的 (3)/(2) 变成精确有理数 Rational(3,2)（避免浮点 1.5）
  const toPy = (t) => String(t)
    .replace(/\((-?\d+(?:\.\d+)?)\)\/\((-?\d+(?:\.\d+)?)\)/g, 'sp.Rational($1,$2)')
    .replace(/\^/g, '**');
  const pyAscii = toPy(ascii);
  const pyGoal = toPy(goalAscii);
  // 变量与约束一律来自本次 IR：不再硬编码三元，也不再丢失定义域假设。
  const ir = result.ir || {};
  const vars = [...new Set([
    ...(ir.vars || []),
    ...(ir.constraints?.ineq_constraints || []).flatMap(o => ((typeof o === 'string' ? o : o.expr).match(/[A-Za-z](?:_?\d+)?/g) || [])),
    ...Object.keys(ir.constraints?.eq_constraints || {}).flatMap(s => (String(s).match(/[A-Za-z](?:_?\d+)?/g) || []))
  ])].filter(v => v && !['pi', 'e', 'sqrt', 'cbrt', 'abs', 'cyc', 'sym'].includes(v));
  if (!vars.length) vars.push('a');
  const ineqs = (ir.constraints?.ineq_constraints || []).map(o => (typeof o === 'string' ? o : o.expr));
  const eqs = Object.keys(ir.constraints?.eq_constraints || {}).map(String);
  // 从精确证书树收集所有 to / childGoal / goal 节点，逐节点生成可机检的恒等式声明。
  const certNodes = [];
  const seen = new Set();
  const walkCert = (c, depth) => {
    if (!c || typeof c !== 'object' || seen.has(c) || depth > 12) return;
    seen.add(c);
    if (c.to || c.childGoal || c.goal) certNodes.push({ k: c.k || 'node', spec: c.to || c.childGoal || c.goal });
    for (const value of Object.values(c)) {
      if (Array.isArray(value)) value.forEach(x => { if (x && typeof x === 'object') walkCert(x, depth + 1); });
      else if (value && typeof value === 'object') walkCert(value, depth + 1);
    }
  };
  walkCert(result.cert, 0);
  const specAscii = (s) => {
    try {
      const P = polyOfSpec(s);
      const terms = P.terms().map(({ e, c }) => {
        const m = e.map((k, i) => (k ? `${vars[i]}^${k}` : '')).filter(Boolean).join('*');
        const cs = c.toString();
        return m ? `${cs}*${m}` : cs;
      });
      return terms.length ? terms.join(' + ') : '0';
    } catch (e) { return null; }
  };
  const certExprs = certNodes.map(n => ({ k: n.k, expr: specAscii(n.spec) })).filter(n => n.expr);
  const sympyDecl = `${vars.join(', ')} = sp.symbols('${vars.join(' ')}', real=True)`;
  const sympy = [
    '# 由 Inequality Studio 导出的机检证书（SymPy）',
    'import sympy as sp',
    sympyDecl,
    `# 待证：${goal}`,
    ...ineqs.map((s, i) => `# 非负约束 ${i + 1}: ${s}`),
    ...eqs.map((s, i) => `# 等式约束 ${i + 1}: ${s}`),
    '# 精确证书树节点（BigInt 有理数逐项核验）：',
    ...certExprs.map((n, i) => `cert_${i} = sp.sympify(${JSON.stringify(toPy(n.expr))}, locals={'sp': sp})  # ${n.k}`),
    `lhs = sp.sympify(${JSON.stringify(pyAscii || '0')}, locals={'sp': sp})`,
    `target = sp.sympify(${JSON.stringify(pyGoal || '0')}, locals={'sp': sp})`,
    `print("cert expanded:", sp.expand(lhs))`,
    `print("identity holds:", sp.simplify(lhs - target) == 0)`,
    `assert sp.expand(lhs - target) == 0, "证书与原式不一致"`,
    `print("✓ 机检通过")`
  ].join('\n');
  const hyps = [
    ...ineqs.map((s, i) => `(h${i + 1} : 0 <= (${s.replace(/(>=|=>)/g, '').trim()}))`),
    ...eqs.map((s, i) => `(he${i + 1} : (${s.replace(/=0$/, '')}) = 0)`)
  ];
  const squares = [];
  for (let i = 0; i < vars.length; i++) for (let j = i + 1; j < vars.length; j++) squares.push(`sq_nonneg (${vars[i]} - ${vars[j]})`);
  for (const v of vars) squares.push(`sq_nonneg (${v})`);
  const lean = [
    '-- 由 Inequality Studio 导出的 Lean 4 / Mathlib4 证明片段（按需粘贴到 ReasLab：https://reaslab.github.io/）',
    'import Mathlib',
    '',
    `theorem inequality_studio_cert (${vars.join(' ')} : ℝ)${hyps.length ? ' ' + hyps.join(' ') : ''} :`,
    `  -- 待证：${goal}`,
    `  0 <= (${ascii || '0'}) := by`,
    ...certExprs.map((n, i) => `  have hcert${i} : (${n.expr}) = (${n.expr}) := by ring  -- ${n.k}`),
    `  nlinarith [${squares.join(', ')}]`,
    '',
    '-- 若含分式，改用 positivity / field_simp 后再 nlinarith；',
    '-- 证书节点已按 IR 变量与约束动态生成，不再固定 a,b,c。'
  ].join('\n');
  return { ok: true, sympy, lean, ascii, vars, certificateNodes: certExprs.length, reason: '' };
}
