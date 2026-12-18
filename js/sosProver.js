// sosProver.js — 复刻 foreverhaibara Triples 的底层调用协议
// 主路径：直连官方 Gradio 后端 /sum_of_squares（SOS/分式/约束/非 rational 全支持）
// 回退路径：官方后端不可用时，用本地 triples.js 引擎尝试
//   （覆盖对称/轮换/非对称齐次、分式通分、abc=1 与 a+b+c=k 约束）
import { proveAlgebraic, proveTriangle } from './triples.js?sharecode=ZYJUMM427X';
import { parse, collectVars } from './parser.js?sharecode=ZYJUMM427X';

const ENDPOINT = 'https://foreverhaibara-ternary-inequality-prover.hf.space/gradio_api/call/sum_of_squares';
const FIRST_BYTE_TIMEOUT = 15000; // 首包连接超时（后端休眠时快速放弃）
const FETCH_TIMEOUT = 45000;      // 总超时（原 120s 过长，页面长时间卡死）

// 把前端约束数组打包成后端协议字符串："表达式:别名;表达式:别名"
function packConstraints(list, type) {
  return list
    .filter(c => c.type === type && c.expression && c.expression.trim())
    .map(c => {
      const ex = c.expression.trim();
      const alias = (c.alias && c.alias.trim()) || ex;
      return `${ex}:${alias}`;
    })
    .join(';');
}

// 直连官方 Gradio API：POST 取 event_id → GET SSE 流取 complete 事件
async function callBackend(expr, constraints, signal) {
  const ineq = packConstraints(constraints, 'ineq');
  const eq = packConstraints(constraints, 'eq');
  const body = JSON.stringify({ data: [expr, ineq, eq] });

  // 首包连接超时：后端休眠时 15s 内放弃，不长时间挂起。
  // AbortController 与 timer 成对创建、finally 中统一清理，杜绝 timer 泄漏与请求悬挂。
  const controller = new AbortController();
  const onAbort = () => controller.abort();
  if (signal) {
    if (signal.aborted) controller.abort(); else signal.addEventListener('abort', onAbort, { once: true });
  }
  let timer = null;
  const firstByte = new Promise((_, rej) => {
    timer = setTimeout(() => { controller.abort(); rej(new Error('后端首包连接超时')); }, FIRST_BYTE_TIMEOUT);
  });
  let post;
  try {
    post = await Promise.race([
      fetch(ENDPOINT, { method: 'POST', headers: { 'Content-Type': 'application/json' }, body, signal: controller.signal }),
      firstByte
    ]);
  } finally {
    if (timer) clearTimeout(timer);
    if (signal) signal.removeEventListener('abort', onAbort);
  }
  if (!post.ok) throw new Error(`后端连接失败（HTTP ${post.status}）`);
  const j = await post.json();
  const eventId = j.event_id;
  if (!eventId) throw new Error('后端未返回任务编号');

  const stream = await fetch(`${ENDPOINT}/${eventId}`, { signal });
  if (!stream.ok) throw new Error(`结果流读取失败（HTTP ${stream.status}）`);
  const text = await stream.text();

  // SSE: 逐行找 "data: [...]"，取最后一个 complete 事件的 data
  let payload = null;
  for (const line of text.split(/\r?\n/)) {
    if (!line.startsWith('data:')) continue;
    const raw = line.slice(5).trim();
    if (!raw || raw === '[DONE]') continue;
    try {
      const arr = JSON.parse(raw);
      if (Array.isArray(arr) && arr.length) {
        const obj = arr[0];
        if (obj && typeof obj === 'object' && 'success' in obj) payload = obj;
      }
    } catch (e) { /* 忽略非 JSON 心跳 */ }
  }
  if (!payload) throw new Error('后端返回格式无法解析');
  return payload;
}

// 本地回退：把"表达式 ≥ 0 + 约束"转成本地引擎输入。
// 不再因存在等式约束或分式就直接返回 null —— 这些都交给 proveAlgebraic 处理。
// 等式约束可能来自自然语言抽取（如 (a*b*c)-(1)），先去掉纯数字括号再转 condition。
function normEqExpr(ex) {
  let s = String(ex || '').replace(/\s+/g, '');
  s = s.replace(/\((-?\d+(?:\/\d+)?)\)/g, '$1');
  s = s.replace(/^\(([^()]*)\)-(\d+(?:\/\d+)?)$/, '$1-$2');
  return s;
}
function callLocal(expr, constraints, opts = {}) {
  if (!/[a-zA-Z]/.test(expr)) return null; // 纯常数走注意力积分，不在此处理
  const ineq = constraints.filter(c => c.type === 'ineq' && c.expression && c.expression.trim()).map(c => c.expression.trim());
  const eqList = constraints.filter(c => c.type === 'eq' && c.expression && c.expression.trim()).map(c => ({ ...c, expression: normEqExpr(c.expression) }));
  const eqExprs = eqList.map(c => c.expression);

  // 把等式约束多项式转成 condition 字符串：a+b+c-3 → a+b+c=3；a*b*c-1 → abc=1
  const conditions = [];
  for (const ex of eqExprs) {
    const m = ex.match(/^(.+)-(\d+(?:\/\d+)?)$/);
    if (m) {
      // 只在「单字母*单字母」的安全边界去乘号；x_1*x_2 这类下标变量必须保留显式 *，
      // 否则会拼成 x_1x_2 被解析成新变量名。
      const lhs = m[1].replace(/([A-Za-z])\*([A-Za-z])(?![A-Za-z0-9_])/g, '$1$2').replace(/\s+/g, '');
      conditions.push(`${lhs}=${m[2]}`);
    } else if (/^a\*?b\*?c-?1$/.test(ex)) conditions.push('abc=1');
    else conditions.push(ex); // 保留原样，本地引擎可能不识别（如实记录）
  }
  // 若有 a,b,c≥0 的非负约束但无等式，无需 condition（AM-GM 通道由非负性自动判定）
  const condition = conditions.join(';');

  const src = `${expr} >= 0`;
  // 非负域推断：只有当每个变量都存在显式单变量非负约束（v ≥ 0 / v > 0）时才可当作 R_+；
  // 否则（a,b,c ≥ -1、圆盘 2-x²-y² ≥ 0、无序约束等）一律按实数域 R 处理，
  // 否则 uvw/AM-GM 会把负值区域当成非负而误证假命题。
  let domain = opts.domain;
  if (!domain) {
    let vars = [];
    try { vars = [...collectVars(parse(expr, 'poly'))]; } catch (e) { vars = []; }
    const bare = new Set();
    for (const c of constraints) {
      if (c.type !== 'ineq') continue;
      const s = String(c.expression || '').replace(/\s+/g, '').replace(/^\(?([A-Za-z](?:_?\d+)?)\)?(?:-0|-\(0\))?$/, '$1');
      if (/^[A-Za-z](?:_?\d+)?$/.test(s)) bare.add(s);
    }
    domain = (vars.length > 0 && vars.every(v => bare.has(v))) ? 'R_+' : 'R';
  }
  let r;
  try {
    const ineqList = constraints.filter(c => c.type === 'ineq' && c.expression && c.expression.trim());
    r = proveAlgebraic(src, { condition, eqConstraints: eqList, ineqConstraints: ineqList, domain });
  } catch (e) { return null; }
  if (!r || !r.ok) return null;

  // 把本地结果映射成参考站的返回结构
  const latex = r.steps && r.steps.length
    ? r.steps.map(st => st.latex).filter(Boolean).join('\n')
    : `\\text{LHS} = ${r.polyLatex || expr}`;
  return {
    success: true,
    solution: (r.steps || []).map(st => `${st.title}: ${st.text || ''}`).join('\n') || '本地引擎已证明非负',
    latex: `\\text{LHS} \\ge 0`,
    latex_aligned: latex,
    error: null,
    source: 'local',
    cert: r.cert || null,
    steps: r.steps || [], method: r.method || 'local', polyLatex: r.polyLatex || '',
    numeric: r.numeric || null, notes: r.notes || []
  };
}

/**
 * 统一证明入口。
 * @param {string} expr 待证表达式（≥0），不带比较符号
 * @param {Array<{type:'ineq'|'eq', expression:string, alias:string}>} constraints
 * @param {{preferLocal?:boolean, onStatus?:(s:string)=>void}} opts
 * @returns {Promise<{success, solution, latex, latex_aligned, error, source}>}
 */
export async function proveNonneg(expr, constraints = [], opts = {}) {
  expr = (expr || '').trim();
  if (!expr) return { success: false, error: '请输入数学表达式', source: 'none' };
  const stage = (s) => { try { if (opts.onStage) opts.onStage(s); } catch (e) { /* ignore */ } };

  // 离线模式（评测 / 回归）：只跑本地符号引擎，不触网
  if (opts.offline) {
    stage('local-engine');
    const local = callLocal(expr, constraints, opts);
    if (local) return local;
    return { success: false, error: '本地引擎未能处理（离线模式，未尝试远端后端）', source: 'none' };
  }

  const ac = new AbortController();
  const timer = setTimeout(() => ac.abort(), FETCH_TIMEOUT);

  if (!opts.preferLocal) {
    try {
      stage('remote-backend');
      if (opts.onStatus) opts.onStatus('正在连接 SOS 证明服务…');
      const r = await callBackend(expr, constraints, ac.signal);
      clearTimeout(timer);
      if (r && r.success) return { ...r, source: 'backend' };
      stage('local-engine');
      const local = callLocal(expr, constraints, opts);
      if (local) return local;
      return { ...r, source: 'backend' };
    } catch (e) {
      clearTimeout(timer);
      stage('local-engine');
      if (opts.onStatus) opts.onStatus('后端不可用，尝试本地引擎…');
      const local = callLocal(expr, constraints, opts);
      if (local) return local;
      const reason = e.name === 'AbortError' ? '证明服务超时' : (e.message || '未知错误');
      return { success: false, error: `无法完成证明：${reason}。本地引擎亦未能处理此类型。`, source: 'none' };
    }
  } else {
    clearTimeout(timer);
    // 本地极速模式：先同步跑本地符号引擎；失败再兜底后端（带 45s 总超时）
    stage('local-engine');
    const local = callLocal(expr, constraints, opts);
    if (local) return local;
    stage('remote-backend');
    const ac2 = new AbortController();
    const timer2 = setTimeout(() => ac2.abort(), FETCH_TIMEOUT);
    try {
      const r = await callBackend(expr, constraints, ac2.signal);
      clearTimeout(timer2);
      return { ...r, source: 'backend' };
    } catch (e) {
      clearTimeout(timer2);
      return { success: false, error: `本地引擎未能处理，后端亦失败：${e.message || e.name || '未知错误'}`, source: 'none' };
    }
  }
}

export const EXAMPLES = [
  {
    id: 'motzkin', name: "Motzkin's Form",
    description: 'A classic example of a non-negative polynomial that is not a sum of squares of polynomials (without constraints).',
    expression: '(x^2+y^2-3*z^2)*x^2*y^2 + z^6',
    latex: '(x^2+y^2-3z^2)x^2y^2 + z^6 \\ge 0',
    constraints: [], badge: 'Over the reals'
  },
  {
    id: 'schur3', name: "Schur's Inequality (r=1, degree 3)",
    description: "Schur's inequality for r=1. Non-negative for non-negative variables.",
    expression: 'a*(a-b)*(a-c)+b*(b-c)*(b-a)+c*(c-a)*(c-b)',
    latex: 'a(a-b)(a-c)+b(b-c)(b-a)+c(c-a)(c-b) \\ge 0',
    constraints: [{ expression: 'a', alias: 'a', type: 'ineq' }, { expression: 'b', alias: 'b', type: 'ineq' }, { expression: 'c', alias: 'c', type: 'ineq' }],
    badge: 'Constrained', chips: ['a', 'b', 'c']
  },
  {
    id: 'nesbitt', name: "Nesbitt's Inequality",
    description: 'A well-known inequality in three variables.',
    expression: 'a/(b+c) + b/(c+a) + c/(a+b) - 3/2',
    latex: '\\frac{a}{b+c} + \\frac{b}{c+a} + \\frac{c}{a+b} - \\frac{3}{2} \\ge 0',
    constraints: [{ expression: 'a', alias: 'a', type: 'ineq' }, { expression: 'b', alias: 'b', type: 'ineq' }, { expression: 'c', alias: 'c', type: 'ineq' }],
    badge: 'Constrained', chips: ['a', 'b', 'c']
  },
  {
    id: 'lax-lax', name: "Lax-Lax's Form",
    description: 'A quaternary quartic form that is not sum-of-squares, but nonnegative over reals.',
    expression: 'a*(a-b)*(a-c)*(a-d)+b*(b-c)*(b-d)*(b-a)+c*(c-d)*(c-a)*(c-b)+d*(d-a)*(d-b)*(d-c)+a*b*c*d',
    latex: '\\sum_{\\text{cyc}}a(a-b)(a-c)(a-d) + abcd \\ge 0',
    constraints: [], badge: 'Over the reals', chips: ['a', 'b', 'c', 'd']
  },
  {
    id: 'imo2000', name: 'IMO-2000',
    description: 'Prove (a-1+1/b)(b-1+1/c)(c-1+1/a) <= 1 given a,b,c>0 and abc=1.',
    expression: '1 - (a-1+1/b)*(b-1+1/c)*(c-1+1/a)',
    latex: '1\\geq \\prod_{\\text{cyc}}\\left(a-1+\\frac{1}{b}\\right)',
    constraints: [{ expression: 'a', alias: 'a', type: 'ineq' }, { expression: 'b', alias: 'b', type: 'ineq' }, { expression: 'c', alias: 'c', type: 'ineq' }, { expression: 'a*b*c-1', alias: '', type: 'eq' }],
    badge: 'Constrained', chips: ['a', 'b', 'c', 'abc=1']
  },
  {
    id: 'butterfly', name: 'Butterfly',
    description: 'The real locus of x^6+y^6=x^2 is contained in a disk of radius 5/4.',
    expression: '25/16-x^2-y^2',
    latex: '\\frac{25}{16}-x^2-y^2 \\ge 0',
    constraints: [{ expression: 'x^6+y^6-x^2', alias: 'F(x,y)', type: 'eq' }],
    badge: 'Constrained', chips: ['F(x,y)=0']
  }
];
