// workerClient.js — Web Worker 计算客户端：阶段进度、可中止、内存 LRU 缓存
// 浏览器：把 provePipeline / proveAlgebraic / proveConstant 放进后台线程，主线程永不卡死。
// Node.js 测试环境：自动回退为直接调用（保持命令行测试的行为不变）。
const SUFFIX = '?sharecode=ZYJUMM427X';
import { parseIR } from './ir.js?sharecode=ZYJUMM427X';
import { parse, toPoly, normalizeInput } from './parser.js?sharecode=ZYJUMM427X';
import { Q, Poly } from './core.js?sharecode=ZYJUMM427X';
// 分级超时表（唯一来源，新增档位只改这里）：
//   · 本地管线：三元及以下 2.5s；四元及高维类（四元以上、三元分式/根式 + 等式乘积约束）3.2s；
//   · 常数搜索需要更长的积分核迭代 3.5s；允许远端的管线任务 45s（远端 Gradio 的正常等待）。
export const TASK_TIMEOUT_MS = {
  pipeline: 10000,
  pipelineHighDim: 10000,
  pipelineRemote: 45000,
  algebraic: 10000,
  constant: 10000
};
export const DEFAULT_TIMEOUT_MS = TASK_TIMEOUT_MS.pipeline;
export const TIMEOUT_TIER_LABEL = {
  pipeline: '标准求解 · 10000ms',
  pipelineHighDim: '高维求解 · 10000ms',
  pipelineRemote: '远端后端 · 45000ms',
  algebraic: '代数引擎 · 10000ms',
  constant: '常数积分 · 10000ms'
};

// —— 判档辅助：只看已解析 IR 的约束多项式形状与目标展开次数 ——
// 设计式有理展开（只统计次数，不解方程）：返回 {num, den}，失败返回 null
// 纯整数 AST 次数上界递归：O(|AST|) 零多项式分配，避免在浏览器主线程同步展开高次 Poly
function rationalDegOf(node, varSet) {
  const rec = (nd) => {
    if (!nd) throw new Error('空节点');
    switch (nd.type) {
      case 'num': return { num: 0, den: 0 };
      case 'paren': return rec(nd.a);
      case 'neg': return rec(nd.a);
      case 'name': {
        if (!varSet.has(nd.name)) throw new Error('非目标变量');
        return { num: 1, den: 0 };
      }
      case 'bin': {
        const A = rec(nd.l), B = rec(nd.r);
        if (nd.op === '+' || nd.op === '-') return { num: Math.max(A.num + B.den, B.num + A.den), den: A.den + B.den };
        if (nd.op === '*') return { num: A.num + B.num, den: A.den + B.den };
        if (nd.op === '/') return { num: A.num + B.den, den: A.den + B.num };
        if (nd.op === '^') {
          const e = nd.r;
          if (!e || e.type !== 'num' || !/^\d+$/.test(e.v)) throw new Error('非整数幂');
          const k = parseInt(e.v, 10);
          return { num: A.num * k, den: A.den * k };
        }
        throw new Error('不支持的运算符');
      }
      default: throw new Error('不支持的节点');
    }
  };
  try { return rec(node); } catch (e) { return null; }
}

// 目标展开次数：多项式取 degree；分式取 deg(num)+deg(den)，即清分母时乘开的规模上界
// （不做 gcd 约分，只作为单调的规模代理，用于判档，不参与任何证明/证书判断）
export function targetDegree(ir) {
  const vars = ir.vars || [];
  if (!vars.length) return null;
  if (ir.structure && ir.structure.degree != null) return ir.structure.degree;
  try {
    const ast = parse(ir.goal, 'poly');
    const r = rationalDegOf(ast, new Set(vars));
    if (!r) return null;
    return r.num + r.den;
  } catch (e) { return null; }
}

// 约束形状：有序（差量约束 x_i - x_j）与盒约束（单变量 + 非零常数的上下界）
export function constraintShape(ir) {
  const vars = ir.vars || [];
  const idx = new Map(vars.map((v, i) => [v, i]));
  const out = { ordered: false, boxed: false };
  for (const entry of (ir.constraints && ir.constraints.ineq_constraints) || []) {
    const ex = typeof entry === 'string' ? entry : entry.expr;
    let P = null;
    try { P = toPoly(parse(ex, 'poly'), vars); } catch (e) { continue; }
    if (!P || P.m.size !== 2) continue;
    // 单项式列表：常数项 ord（是否含零次单项式）与一次项
    let constM = null; const lin = [];
    let bad = false;
    for (const [k, c] of P.m) {
      const e = k.split(',').map(Number);
      const d = e.reduce((a, x) => a + x, 0);
      if (d === 0) constM = { c };
      else if (d === 1) {
        const i = e.findIndex(x => x === 1);
        if (i < 0) { bad = true; break; }
        lin.push({ i, c });
      } else { bad = true; break; }
    }
    if (bad) continue;
    if (!constM && lin.length === 2 && lin[0].i !== lin[1].i && lin[0].c.sign() * lin[1].c.sign() < 0) out.ordered = true;
    else if (constM && lin.length === 1 && !constM.c.isZero()) out.boxed = true;
  }
  return out;
}

// 分级判定只看已解析 IR（变量数、分式/根式类、等式乘积约束、约束形状、目标展开次数），
// 不靠正则猜题面；高维档 reason 里写清具体依据。
export function pipelineTier(raw, constraints = [], opts = {}) {
  if (opts && opts.preferLocal === false) {
    return { tier: 'pipelineRemote', timeoutMs: TASK_TIMEOUT_MS.pipelineRemote, vars: null, highDim: true, reason: 'preferLocal=false，允许远端后端' };
  }
  let ir = null;
  const normRaw = normalizeInput(String(raw || ''));
  const normCons = (constraints || []).map(c => c && typeof c === 'object' ? { ...c, expression: normalizeInput(String(c.expression || '')) } : c);
  try { ir = parseIR(normRaw, normCons, { domain: opts && opts.domain }); } catch (e) { ir = null; }
  if (!ir) return { tier: 'pipeline', timeoutMs: TASK_TIMEOUT_MS.pipeline, vars: null, highDim: false, reason: 'IR 解析失败，按基础档保守取值' };
  const n = ir.n || (ir.vars ? ir.vars.length : 0);
  if (ir.task_class === 'B') return { tier: 'pipeline', timeoutMs: TASK_TIMEOUT_MS.pipeline, vars: n, highDim: false, reason: '常数类（无变量）' };
  const eqs = Object.keys((ir.constraints && ir.constraints.eq_constraints) || {});
  let reason = '';
  if (n >= 4) reason = `变量数 ${n} ≥ 4`;
  else if (n === 3 && (ir.class === 'rational' || ir.class === 'radical') && eqs.length) reason = `三元${ir.class === 'radical' ? '根式' : '分式'} + 等式/乘积约束`;
  if (!reason && n === 3) {
    // 三元 + 有序/盒约束 + 目标展开次数 ≥ 4：展开与 Gram 搜索规模等同高维题
    const shape = constraintShape(ir);
    const shapeName = shape.ordered && shape.boxed ? '有序+盒' : shape.ordered ? '有序' : shape.boxed ? '盒' : '';
    if (shapeName) {
      const d = targetDegree(ir);
      if (d != null && d >= 4) reason = `三元${shapeName}约束 + 清分母展开上界 ${d} ≥ 4`;
    }
  }
  if (reason) return { tier: 'pipelineHighDim', timeoutMs: TASK_TIMEOUT_MS.pipelineHighDim, vars: n, highDim: true, reason };
  return { tier: 'pipeline', timeoutMs: TASK_TIMEOUT_MS.pipeline, vars: n, highDim: false, reason: `变量数 ${n} ≤ 3，未触发高维判据` };
}

export function timeoutForTask(task, payload = {}) {
  if (task === 'pipeline') return pipelineTier(payload.raw, payload.constraints, payload.opts || {}).timeoutMs;
  return TASK_TIMEOUT_MS[task] || DEFAULT_TIMEOUT_MS;
}

// ---------- 内存 LRU（上限 50 条，键 = 规范化 IR + 约束签名） ----------
export const CACHE_LIMIT = 50;
const cache = new Map();

const canonExpr = (s) => normalizeInput(String(s == null ? '' : s)).replace(/\s+/g, '').replace(/^\$+|\$+$/g, '');
function canonConstraints(list) {
  return (list || [])
    .map(c => `${c.type || 'ineq'}|${c.strict ? 'S' : 'N'}|${canonExpr(c.expression)}|${canonExpr(c.alias)}`)
    .sort()
    .join(';');
}
/** 规范化 IR + 约束签名（与证明引擎实际读取的字段一一对应）。 */
export function cacheKeyFor(task, payload = {}) {
  if (task === 'pipeline') {
    const o = payload.opts || {};
    return `pipeline::${canonExpr(payload.raw)}::${canonConstraints(payload.constraints)}::${o.preferLocal ? 'L' : 'B'}::${o.domain || '-'}::${o.offline ? 'O' : 'N'}::${o.samples || '-'}::${o.collectAlternatives ? 'A' : '-'}`;
  }
  if (task === 'algebraic') {
    const o = payload.opts || {};
    return `algebraic::${canonExpr(payload.src)}::${canonExpr(o.condition)}::${canonConstraints(o.eqConstraints)}::${o.domain || ''}`;
  }
  if (task === 'constant') return `constant::${canonExpr(payload.src)}`;
  return `${task}::${JSON.stringify(payload)}`;
}
function cacheGet(key) {
  if (!cache.has(key)) return null;
  const v = cache.get(key);
  cache.delete(key);
  cache.set(key, v); // 命中后移到队尾（最近使用）
  return v;
}
function cacheSet(key, value) {
  if (!value || value.error || value.status === 'error') return;
  cache.delete(key);
  cache.set(key, value);
  while (cache.size > CACHE_LIMIT) cache.delete(cache.keys().next().value);
}
export function clearCache() { cache.clear(); }
export function cacheSize() { return cache.size; }
export function cachedResult(task, payload) {
  const hit = cacheGet(cacheKeyFor(task, payload));
  return hit ? { ...hit, cached: true, ms: 0 } : null;
}

// ---------- 任务执行（Worker 与 Node 回退共用） ----------
const MAX_EXPR_LEN = 4000;
const MAX_COND_LEN = 1000;
export async function executeTask(task, payload = {}, onStage = () => {}) {
  const rawCheck = String((payload && (payload.raw || payload.src)) || '');
  if (rawCheck.length > MAX_EXPR_LEN) {
    return { ok: false, status: 'unsolved', error: `输入表达式过长（超过 ${MAX_EXPR_LEN} 字符限制），已拦截以保护浏览器内存。` };
  }
  const condCheck = String((payload && payload.opts && payload.opts.condition) || '');
  if (condCheck.length > MAX_COND_LEN) {
    return { ok: false, status: 'unsolved', error: `约束条件过长（超过 ${MAX_COND_LEN} 字符限制），已拦截。` };
  }
  const stage = (s) => { try { onStage(s); } catch (e) { /* 进度回调不应影响计算 */ } };
  if (task === 'pipeline') {
    const { provePipeline } = await import('./pipeline.js' + SUFFIX);
    return provePipeline(payload.raw, payload.constraints || [], { ...(payload.opts || {}), onStage: stage });
  }
  if (task === 'algebraic' || task === 'geometry') {
    const { provePipeline } = await import('./pipeline.js' + SUFFIX);
    const { collectVars } = await import('./parser.js' + SUFFIX);
    const src = normalizeInput(String(payload.src || ''));
    const cons = [];
    if (task === 'geometry') {
      cons.push(
        { type: 'ineq', expression: 'a', strict: true },
        { type: 'ineq', expression: 'b', strict: true },
        { type: 'ineq', expression: 'c', strict: true },
        { type: 'ineq', expression: 'a+b-c', strict: true },
        { type: 'ineq', expression: 'b+c-a', strict: true },
        { type: 'ineq', expression: 'c+a-b', strict: true }
      );
    } else {
      const o = payload.opts || {};
      if (o.condition) {
        for (const part of normalizeInput(String(o.condition)).split(/[;；]/).map(s => s.trim()).filter(Boolean)) {
          const m = part.match(/^(.*?)(>=|<=|=|>|<)(.*)$/);
          if (m) {
            const op = m[2], l = m[1].trim(), r = m[3].trim();
            if (op === '=') cons.push({ type: 'eq', expression: '(' + l + ')-(' + r + ')' });
            else if (op === '>=' || op === '>') cons.push({ type: 'ineq', expression: '(' + l + ')-(' + r + ')', strict: op === '>' });
            else cons.push({ type: 'ineq', expression: '(' + r + ')-(' + l + ')', strict: op === '<' });
          }
        }
      }
      if (o.domain !== 'R') {
        try {
          const vs = [...collectVars(parse(src.replace(/<=|>=|<|>/g, '-'), 'poly'))].sort();
          for (const v of vs) cons.push({ type: 'ineq', expression: v, strict: true });
        } catch (e) { /* 留给 pipeline 自行解析 */ }
      }
    }
    const r = await provePipeline(src, cons, { preferLocal: true, onStage: stage });
    const raw = (r && r.raw) || {};
    const TACTIC_CN = {
      normalize: '齐次归一化', substitution: '变量代换', nonneg_certificate: '非负证书验证',
      sum_of_squares: '平方和分解', scale_amgm: '加权均值放缩', buffalo_way: '有序差量法',
      homogenize: '通分齐次化', rational_tangent: '有理切线法', titu: '分式柯西（Titu）',
      schur: '舒尔不等式', rewrite: '等价变形', factor: '因式分解', uvw: 'uvw 降维归约'
    };
    const normalizeStep = (st, idx) => {
      if (!st || typeof st !== 'object') return { title: `第 ${idx + 1} 步`, text: '', latex: '' };
      if (st.title) {
        return {
          title: st.title,
          text: st.text || '',
          latex: st.latex || '',
          why: st.why || '',
          cert: st.cert || '',
          lemma: st.lemma || ''
        };
      }
      const tacName = TACTIC_CN[st.tactic] || st.tactic || '';
      const lemmaShort = st.lemma ? String(st.lemma).split('（')[0] : '';
      const title = [tacName, lemmaShort && lemmaShort !== tacName ? lemmaShort : ''].filter(Boolean).join(' · ') || `第 ${idx + 1} 步`;
      const parts = [];
      if (st.equivalence_reason) parts.push(st.equivalence_reason);
      if (st.equality_case) parts.push('取等条件：' + st.equality_case);
      return {
        title,
        text: parts.join('；'),
        latex: st.after || st.before || '',
        why: st.direction === 'equivalence' ? '等价变形，不等号方向不变' : (st.direction ? '单向放缩' : ''),
        lemma: st.lemma || ''
      };
    };
    if (r && r.status === 'proved') {
      const rawSteps = (Array.isArray(raw.steps) && raw.steps.length) ? raw.steps : (r.steps || []);
      const normSteps = rawSteps.map(normalizeStep);
      const polyLatex = raw.polyLatex || r.polyLatex || '';
      const condLatex = raw.condLatex || r.condLatex || '';
      const vars = raw.vars || (r.ir && r.ir.vars) || ['a', 'b', 'c'];
      return {
        ok: true,
        method: raw.method || r.strategy || r.method || (r.cert && r.cert.k) || 'pipeline',
        polyLatex,
        condLatex,
        vars,
        notes: raw.notes || [],
        numeric: raw.numeric || null,
        steps: normSteps,
        proof: r.proof,
        cert: r.cert,
        status: 'proved',
        pipelineRes: r
      };
    }
    if (r && r.status === 'disproved') {
      const ce = r.counterexample || null;
      const vars = (ce && ce.vars) || (r.ir && r.ir.vars) || ['a', 'b', 'c'];
      let ceText = '';
      if (ce && ce.pointQ) {
        ceText = '取 ' + vars.map((v, i) => `${v} = ${ce.pointQ[i]}`).join('，') + (ce.valueQ ? `，左边减右边 = ${ce.valueQ} < 0` : '');
      } else if (ce && ce.point) {
        ceText = '取 ' + vars.map((v, i) => `${v} = ${ce.point[i]}`).join('，') + (ce.value != null ? `，左边减右边 ≈ ${ce.value} < 0` : '');
      } else if (ce && ce.constant) {
        ceText = `常数差 ≈ ${ce.value}`;
      }
      return {
        ok: false,
        status: 'disproved',
        vars,
        counterexample: ce,
        error: '命题不成立（已找到反例）' + (ceText ? '：' + ceText : ''),
        pipelineRes: r
      };
    }
    return {
      ok: false,
      status: 'unsolved',
      vars: (r && r.ir && r.ir.vars) || ['a', 'b', 'c'],
      error: (r && (r.certIntercept ? '候选推导未通过严格安全核验（' + r.certIntercept + '），暂不作成立结论' : (r.reason || r.error))) || '暂未找到严格证明，建议补充变量范围或换种写法',
      pipelineRes: r
    };
  }
  if (task === 'constant') {
    return executeConstant(payload, stage);
  }
  if (task === 'warmup') {
    // 预热：把管线依赖的模块提前载入 Worker，首次正式求解不再付模块解析成本
    await Promise.all([
      import('./pipeline.js' + SUFFIX),
      import('./triples.js' + SUFFIX),
      import('./attention.js' + SUFFIX)
    ]);
    return { ok: true, warm: true };
  }
  throw new Error('未知计算任务: ' + task);
}

// 常数任务在 Worker 内解析并证明，再把含函数的片段序列化为可结构化克隆的数据
// （把 evalAt 采样成曲线点，remainder 转为 LaTeX 字符串）。
async function executeConstant(payload, stage) {
  stage('parse');
  const parser = await import('./parser.js' + SUFFIX);
  const { proveConstant } = await import('./attention.js' + SUFFIX);
  let src = String(payload.src || '');
  let maxD;
  const m = src.match(/\s*search=(\d+)\s*$/);
  if (m) { maxD = +m[1]; src = src.replace(/\s*search=\d+\s*$/, ''); }
  const ast = parser.parse(src, 'const');
  const lt = parser.toTerms(ast.l), rt = parser.toTerms(ast.r);
  const opp = (t) => ({ ...t, c: t.c.neg() });
  // 比较方向：pi < 3 必须验证 3 - pi > 0，而不是 pi - 3 > 0
  const le = ast.op === '<' || ast.op === '<=';
  const terms = le ? [...rt, ...lt.map(opp)] : [...lt, ...rt.map(opp)];
  stage('local-engine');
  const res = proveConstant(terms, {
    constAtomValue: parser.constAtomValue,
    valueOfTerms: parser.valueOfTerms,
    valueOfTermsF: parser.valueOfTermsF,
    timeBudget: payload.timeBudget || 3000,
    ...(maxD ? { maxD } : {})
  });
  stage('verify');
  stage('judges');
  return serializeConstant({ ...res, srcLatex: [parser.termsLatex(lt), parser.termsLatex(rt)], op: ast.op, src });
}

function serializeConstant(res) {
  const out = { ...res };
  delete out.evalCombined;
  delete out.terms;
  if (res.S && typeof res.S.toNumber === 'function') out.S = res.S.toNumber();
  if (res.remainder && typeof res.remainder.toLatex === 'function') {
    out.remainder = { latex: res.remainder.toLatex(), isZero: res.remainder.isZero() };
  }
  out.pieces = (res.pieces || []).map(p => {
    const q = { ...p };
    delete q.evalAt;
    delete q._evalP;
    if (typeof p.evalAt === 'function' && p.range) {
      const [a, b] = p.range; const N = 400; const ys = [];
      for (let i = 0; i <= N; i++) {
        let y; try { y = p.evalAt(a + (b - a) * i / N); } catch (e) { y = NaN; }
        ys.push(isFinite(y) ? y : 0);
      }
      q.curve = { range: p.range, ys };
    }
    return q;
  });
  return out;
}

// ---------- 浏览器 Worker 调度 ----------
const WORKER_URL = typeof document !== 'undefined'
  ? new URL('./worker.js' + SUFFIX, import.meta.url)
  : null;
// 常驻 Worker：模块只解析一次，重复求解不再付启动成本（此前每次求解都新建 + terminate，
// 单次要多花数秒在模块加载上，是「跑一题要 4 秒」的主要原因）。
let slot = null;
let seq = 0;
let workerDisabled = false;

const isBrowserWorker = () => !workerDisabled && typeof window !== 'undefined' && typeof Worker === 'function' && !!WORKER_URL;

function abortError() {
  const e = new Error('计算已中止');
  e.name = 'AbortError';
  return e;
}

function destroyWorker(reason) {
  if (!slot) return;
  const s = slot;
  slot = null;
  try { s.worker.terminate(); } catch (e) { /* ignore */ }
  for (const p of s.pending.values()) {
    if (p.signal && p.onAbort) p.signal.removeEventListener('abort', p.onAbort);
    p.reject(reason || abortError());
  }
  s.pending.clear();
}

function ensureWorker() {
  if (slot) return slot;
  const worker = new Worker(WORKER_URL, { type: 'module' });
  const s = { worker, pending: new Map() };
  worker.onmessage = (ev) => {
    const d = ev.data || {};
    const p = s.pending.get(d.id);
    if (!p) return;
    if (d.type === 'stage') {
      try { if (p.onStage) p.onStage(d.stage); } catch (e) { /* ignore */ }
      return;
    }
    s.pending.delete(d.id);
    if (p.signal && p.onAbort) p.signal.removeEventListener('abort', p.onAbort);
    if (d.type === 'result') p.resolve(d.result);
    else p.reject(new Error(d.error || 'Worker 计算失败'));
  };
  worker.onerror = (ev) => {
    const err = new Error((ev && ev.message) || 'Worker 运行错误');
    // 某些浏览器 / 沙箱不支持 module worker（报 "Cannot use import statement outside a module"）。
    // 此时不能把整次求解判死：把仍在排队的任务回退到主线程执行，保证结果与证书一致性不变。
    workerDisabled = true;
    const pending = [...s.pending.values()];
    s.pending.clear(); // 先摘除，避免 destroyWorker 拒绝这些任务
    destroyWorker(err);
    for (const p of pending) {
      executeTask(p.task, p.payload, p.onStage).then(p.resolve, p.reject);
    }
  };
  slot = s;
  return s;
}

/** 立即终止当前 Worker，下一次调用会重建一个干净实例。 */
export function abortActive() {
  destroyWorker(abortError());
}

/** 预热 Worker（首次求解前把证明模块加载好）。Node 环境为空操作。 */
export function warmup() {
  if (!isBrowserWorker()) return Promise.resolve(false);
  return runInWorker('warmup', {}, { useCache: false }).then(() => true, () => false);
}

function runBrowser(task, payload, onStage, signal) {
  return new Promise((resolve, reject) => {
    if (signal && signal.aborted) return reject(abortError());
    let s;
    try {
      s = ensureWorker();
    } catch (e) {
      // Worker 不可用（老浏览器 / CSP）：回退到主线程直接执行
      executeTask(task, payload, onStage).then(resolve, reject);
      return;
    }
    const id = ++seq;
    const entry = { task, payload, onStage, resolve, reject, signal, onAbort: null };
    if (signal) {
      entry.onAbort = () => {
        // 中止：立即 terminate 整个 Worker，保证不会卡死；下次调用重建干净实例
        destroyWorker(abortError());
      };
      signal.addEventListener('abort', entry.onAbort, { once: true });
    }
    s.pending.set(id, entry);
    s.worker.postMessage({ id, task, payload });
  });
}

/**
 * runInWorker(task, payload, { onStage, signal })
 * - task: 'pipeline' | 'algebraic' | 'constant'
 * - onStage: (stage) => void，stage ∈ parse | l0-counterexample | local-engine | remote-backend | verify | judges
 * - signal: AbortSignal；abort 时立即 worker.terminate() 并 reject(AbortError)
 * 浏览器走 Worker；Node 测试环境自动回退同步调用。
 */
export function runInWorker(task, payload = {}, opts = {}) {
  const { onStage, signal, useCache = true } = opts;
  // 超时档位由已解析 IR 决定（纯函数，只依赖 payload）；缓冲键不含超时字段，
  // 因此同一题只可能落在一个档位，不会被缓存成两份。
  const tierInfo = task === 'pipeline'
    ? pipelineTier(payload.raw, payload.constraints, payload.opts || {})
    : { tier: task, timeoutMs: TASK_TIMEOUT_MS[task] || DEFAULT_TIMEOUT_MS, vars: null, highDim: task === 'constant', reason: TIMEOUT_TIER_LABEL[task] || '' };
  const timeoutMs = opts.timeoutMs != null ? opts.timeoutMs : tierInfo.timeoutMs;
  const tierMeta = {
    tier: tierInfo.tier, label: TIMEOUT_TIER_LABEL[tierInfo.tier] || '', timeoutMs,
    vars: tierInfo.vars, highDim: !!tierInfo.highDim, reason: tierInfo.reason || ''
  };
  // 每个阶段回调都带上本次采用的超时档位，便于线上排查（旧调用方忽略第二个参数即可）
  const stage = typeof onStage === 'function' ? (s) => onStage(s, tierMeta) : onStage;
  if (signal && signal.aborted) return Promise.reject(abortError());
  const key = cacheKeyFor(task, payload);
  if (useCache) {
    const hit = cacheGet(key);
    if (hit) return Promise.resolve({ ...hit, cached: true, ms: 0 });
  }
  // 硬超时熔断：按档位 terminate Worker 并优雅回退
  let timer = null, effective = signal, tierFired = false;
  if (timeoutMs > 0 && isBrowserWorker()) {
    const ac = new AbortController();
    if (signal) {
      if (signal.aborted) return Promise.reject(abortError());
      if (typeof signal.addEventListener === 'function') signal.addEventListener('abort', () => ac.abort(), { once: true });
    }
    timer = setTimeout(() => { tierFired = true; ac.abort(); }, timeoutMs);
    effective = ac.signal;
  }
  const run = isBrowserWorker()
    ? runBrowser(task, payload, stage, effective)
    : executeTask(task, payload, stage);
  // 定时器必须在 finally 清理：否则 reject 后残留的 setTimeout 会在超时点误杀下一次求解。
  return Promise.resolve(run).then((result) => {
    if (useCache) cacheSet(key, result);
    return result;
  }).catch((e) => {
    // 把档位信息挂到错误上：UI 与线上日志都能看到这次实际用的超时档
    if (e && e.name === 'AbortError' && tierFired) {
      e.timeoutMs = timeoutMs; e.tier = tierInfo.tier;
      e.message = `求解超过 ${timeoutMs}ms 已熔断（${TIMEOUT_TIER_LABEL[tierInfo.tier] || tierInfo.tier}）`;
    }
    throw e;
  }).finally(() => { if (timer) { clearTimeout(timer); timer = null; } });
}
