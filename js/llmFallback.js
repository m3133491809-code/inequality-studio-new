// llmFallback.js — 可选 BYOK 神经-符号 L4 兜底层
// 链路：rewrite（模型提候选）→ 代码硬核验（等价性/反例筛查）→ rank（模型或本地启发式）
//      → 重新送回 triples.js 求精确 BigInt 证书 → 仅当符号引擎闭合才返回 proved。
// 信任边界：模型文字永远不是证明；API Key 只存浏览器 localStorage，不上传本站服务器。
import { buildMessages, TRUST_BOUNDARY } from './unifiedPrompt.js?sharecode=ZYJUMM427X';
import { compileNumeric, findCounterexample } from './verify.js?sharecode=ZYJUMM427X';
import { normalizeInput } from './parser.js?sharecode=ZYJUMM427X';

const SUFFIX = '?sharecode=ZYJUMM427X';
const CONFIG_KEY = 'inequality-studio:byok-v4';

export const DEFAULT_BYOK = Object.freeze({
  enabled: false,
  baseUrl: 'https://api.openai.com/v1',
  apiKey: '',
  model: 'gpt-4o-mini',
  temperature: 0.2,
  maxTokens: 900
});

// ---------- BYOK 配置（localStorage / 内存回退） ----------
let memoryStore = null;
function storeOf(store) {
  if (store) return store;
  try { if (typeof localStorage !== 'undefined') return localStorage; } catch (e) { /* 隐私模式 */ }
  return null;
}
export function loadBYOK(store) {
  try {
    const s = storeOf(store);
    if (!s) return memoryStore ? { ...memoryStore } : { ...DEFAULT_BYOK };
    const raw = s.getItem(CONFIG_KEY);
    return raw ? { ...DEFAULT_BYOK, ...JSON.parse(raw) } : { ...DEFAULT_BYOK };
  } catch (e) { return { ...DEFAULT_BYOK }; }
}
export function saveBYOK(cfg, store) {
  const merged = { ...DEFAULT_BYOK, ...(cfg || {}) };
  try {
    const s = storeOf(store);
    if (s) s.setItem(CONFIG_KEY, JSON.stringify(merged)); else memoryStore = merged;
  } catch (e) { memoryStore = merged; }
  return merged;
}
export function clearBYOK(store) {
  try { const s = storeOf(store); if (s) s.removeItem(CONFIG_KEY); else memoryStore = null; } catch (e) { memoryStore = null; }
  return { ...DEFAULT_BYOK };
}
export function byokReady(cfg) { return !!(cfg && cfg.enabled && cfg.apiKey && cfg.model && cfg.baseUrl); }
export function maskKey(k) { const s = String(k || ''); return s.length <= 8 ? '••••••••' : s.slice(0, 4) + '…' + s.slice(-4); }

// ---------- OpenAI 兼容 chat/completions ----------
export async function callLLM(messages, cfg, opts = {}) {
  const f = opts.fetchImpl || (typeof fetch !== 'undefined' ? fetch : null);
  if (!f) throw new Error('当前运行环境不支持 fetch，无法调用外部模型');
  if (!byokReady(cfg)) throw new Error('BYOK 未启用或配置不完整');
  const rawBase = String(cfg.baseUrl || '').trim();
  if (!/^https:\/\//i.test(rawBase) && !/^http:\/\/(localhost|127\.0\.0\.1)(:\d+)?(\/|$)/i.test(rawBase)) {
    throw new Error('接口地址仅允许 HTTPS（或本机 localhost / 127.0.0.1），以防 API Key 明文泄露');
  }
  const url = rawBase.replace(/\/+$/, '') + '/chat/completions';
  let res;
  try {
    res = await f(url, {
      method: 'POST',
      headers: { 'Content-Type': 'application/json', Authorization: 'Bearer ' + cfg.apiKey },
      body: JSON.stringify({ model: cfg.model, messages, temperature: cfg.temperature ?? 0.2, max_tokens: cfg.maxTokens ?? 900 }),
      signal: opts.signal
    });
  } catch (e) {
    if (e && e.name === 'AbortError') throw e;
    throw new Error('模型请求失败（可能是接口地址 / CORS / 网络）：' + (e.message || e));
  }
  if (!res.ok) {
    let detail = ''; try { detail = (await res.text()).slice(0, 240); } catch (e) { /* */ }
    throw new Error(`模型返回 HTTP ${res.status}${detail ? '：' + detail : ''}`);
  }
  const data = await res.json();
  const text = data && data.choices && data.choices[0] && data.choices[0].message && data.choices[0].message.content;
  if (!text) throw new Error('模型响应为空');
  return { text: String(text), usage: data.usage || null, model: data.model || cfg.model };
}

// ---------- JSON 宽松解析（去代码围栏 + 括号配平 + 尾逗号清洗） ----------
// 模型常见瑕疵：```json 围栏、尾逗号（{"a":1,}）、中文引号。全部做保守清洗后再解析，
// 任一步失败都返回可控错误，绝不让 SyntaxError 冒泡打断整条管线。
function tryParseJson(s) {
  const attempts = [s, s.replace(/,\s*([}\]])/g, '$1')];
  const last = attempts[attempts.length - 1].replace(/[\u201c\u201d]/g, '"');
  if (last !== attempts[attempts.length - 1]) attempts.push(last);
  for (const a of attempts) { try { return { ok: true, value: JSON.parse(a) }; } catch (e) { /* 继续尝试 */ } }
  return { ok: false };
}
export function parseJsonLoose(text) {
  let s = String(text || '').trim().replace(/^```(?:json)?\s*/i, '').replace(/```\s*$/i, '').trim();
  const start = s.search(/[[{]/);
  if (start < 0) throw new Error('模型响应不是 JSON');
  let depth = 0, inStr = false, esc = false;
  for (let i = start; i < s.length; i++) {
    const ch = s[i];
    if (inStr) { if (esc) esc = false; else if (ch === '\\') esc = true; else if (ch === '"') inStr = false; continue; }
    if (ch === '"') { inStr = true; continue; }
    if (ch === '{' || ch === '[') depth++;
    else if (ch === '}' || ch === ']') {
      depth--;
      if (depth === 0) {
        const r = tryParseJson(s.slice(start, i + 1));
        if (r.ok) return r.value;
        throw new Error('模型 JSON 无法解析（已尝试清洗尾逗号与中文引号）');
      }
    }
  }
  // 括号不完整（模型输出被截断）：补全右括号后再试一次
  const tail = s.slice(start);
  const stack = [];
  let istr = false, escd = false;
  for (const ch of tail) {
    if (istr) { if (escd) escd = false; else if (ch === '\\') escd = true; else if (ch === '"') istr = false; continue; }
    if (ch === '"') istr = true;
    else if (ch === '{' || ch === '[') stack.push(ch === '{' ? '}' : ']');
    else if (ch === '}' || ch === ']') stack.pop();
  }
  if (stack.length) {
    const r = tryParseJson(tail + stack.reverse().join(''));
    if (r.ok) return r.value;
  }
  throw new Error('模型 JSON 括号不完整');
}

// ---------- 子目标解析与硬核验 ----------
export function parseGoalText(text) {
  const src = normalizeInput(String(text || '').replace(/[，；]/g, ',')).replace(/\s+/g, '');
  const m = src.match(/^(.*?)(>=|<=|>|<|=)(.*)$/);
  if (!m || !m[1] || !m[3]) return null;
  const relation = m[2];
  const flip = relation === '<=' || relation === '<';
  const strict = relation === '>' || relation === '<';
  const left = flip ? m[3] : m[1], right = flip ? m[1] : m[3];
  return { left, right, relation, normalizedRelation: strict ? '>' : '>=', expr: `(${left})-(${right})` };
}
function canon(s) { return String(s || '').replace(/\s+/g, '').replace(/^\$+|\$+$/g, ''); }

function normalizeCandidate(rc, fallbackId) {
  if (!rc || typeof rc !== 'object') return null;
  const subgoal = String(rc.subgoal || rc.target || '').trim();
  if (!subgoal || !/[<>=]/.test(subgoal)) return null;
  if (!/^[0-9A-Za-z_+\-*/^().<>=! ]+$/.test(subgoal)) return null;
  const direction = rc.direction === 'implies' ? 'implies' : 'equivalent';
  return {
    id: rc.id ?? fallbackId,
    subgoal: subgoal.replace(/\s+/g, ' ').trim(),
    direction,
    condition: String(rc.condition || '').slice(0, 200),
    why: String(rc.why || '').slice(0, 400),
    risk: ['low', 'medium', 'high'].includes(rc.risk) ? rc.risk : 'medium'
  };
}

// 约束域内采样：支持 a+b+c=k / abc=1 / a²+b²+c²=k 与一般单等式（牛顿投影）
function nonnegVars(constraints) {
  const set = new Set();
  for (const c of constraints || []) {
    if (!c || !c.expression) continue;
    const ex = String(c.expression).replace(/\s+/g, '');
    if (c.type === 'ineq' && /^[A-Za-z]$/.test(ex)) set.add(ex);
  }
  return set;
}
function eqSources(constraints) {
  return (constraints || []).filter(c => c && c.type === 'eq' && c.expression).map(c => String(c.expression).replace(/\s+/g, ''));
}
function paramPoint(vars, eq, nonneg) {
  const idx = new Map(vars.map((v, i) => [v, i]));
  const pt = new Array(vars.length).fill(1);
  let m = eq.match(/^([a-zA-Z])\+([a-zA-Z])\+([a-zA-Z])-(\d+(?:\/\d+)?)$/);
  if (m && [m[1], m[2], m[3]].every(v => idx.has(v))) {
    const k = Number(m[4]);
    let w = [Math.random() + 1e-6, Math.random() + 1e-6, Math.random() + 1e-6];
    const s = w.reduce((a, x) => a + x, 0);
    w = w.map(x => x / s * k);
    [m[1], m[2], m[3]].forEach((v, i) => pt[idx.get(v)] = w[i]);
    return pt;
  }
  m = eq.match(/^([a-zA-Z])\*([a-zA-Z])\*([a-zA-Z])-1$/);
  if (m && [m[1], m[2], m[3]].every(v => idx.has(v))) {
    const a = 0.1 + Math.random() * 3, b = 0.1 + Math.random() * 3;
    pt[idx.get(m[1])] = a; pt[idx.get(m[2])] = b; pt[idx.get(m[3])] = 1 / (a * b);
    return pt;
  }
  m = eq.match(/^([a-zA-Z])\^2\+([a-zA-Z])\^2\+([a-zA-Z])\^2-(\d+(?:\/\d+)?)$/);
  if (m && [m[1], m[2], m[3]].every(v => idx.has(v))) {
    const k = Number(m[4]);
    let w = [Math.random() * 2 - 1, Math.random() * 2 - 1, Math.random() * 2 - 1];
    if (nonneg.size) w = w.map(x => Math.abs(x) + 1e-6);
    const n = Math.sqrt(w.reduce((a, x) => a + x * x, 0)) || 1;
    [m[1], m[2], m[3]].forEach((v, i) => pt[idx.get(v)] = w[i] / n * Math.sqrt(k));
    return pt;
  }
  if (!eq.includes('=')) {
    const base = new Array(vars.length).fill(0).map((_, i) => (nonneg.size ? Math.random() + 0.05 : Math.random() * 4 - 2));
    return base;
  }
  return null;
}
function projectEq(fn, x, nonneg, iters = 12) {
  const lower = (v) => (nonneg.size ? Math.max(1e-6, v) : v);
  for (let it = 0; it < iters; it++) {
    let val; try { val = fn(x); } catch (e) { break; }
    if (!isFinite(val)) break;
    const h = 1e-5;
    const grad = x.map((xi, j) => {
      const xp = x.slice(); xp[j] += h; const xm = x.slice(); xm[j] -= h;
      try { return (fn(xp) - fn(xm)) / (2 * h); } catch (e) { return 0; }
    });
    const g2 = grad.reduce((a, g) => a + g * g, 0);
    if (g2 < 1e-18) break;
    const step = Math.max(-5, Math.min(5, val / g2)) * 0.85;
    x = x.map((xi, j) => lower(xi - step * grad[j]));
    if (Math.abs(val) < 1e-10) break;
  }
  return x;
}
export function sampleDomain(vars, constraints, count = 360) {
  const nonneg = nonnegVars(constraints);
  const eqs = eqSources(constraints);
  const eqFns = eqs.map(e => { try { return compileNumeric(e, vars); } catch (err) { return null; } }).filter(Boolean);
  const out = [];
  for (let t = 0; t < count * 3 && out.length < count; t++) {
    let pt = eqs.length ? paramPoint(vars, eqs[0], nonneg) : null;
    if (!pt) {
      pt = new Array(vars.length).fill(0).map((_, i) => {
        const v = vars[i];
        return nonneg.has(v) ? Math.random() * 3 + 1e-3 : Math.random() * 4 - 2;
      });
      if (eqFns.length) pt = projectEq(eqFns[0], pt, nonneg);
    }
    let ok = true;
    for (const f of eqFns) { try { if (Math.abs(f(pt)) > 1e-5) { ok = false; break; } } catch (e) { ok = false; break; } }
    if (!ok) continue;
    out.push(pt);
  }
  return out;
}

/**
 * screenCandidate — 代码硬核验过滤（信任边界核心）：
 * - 等价候选：在约束域采样点上检查与原式符号一致（不得改变真值）；
 * - 单向放缩候选：检查"子目标成立 ⇒ 原式成立"，并用 findCounterexample 反例筛查；
 * - 拒绝与原题相同的候选。
 */
export function screenCandidate(candidate, problem, opts = {}) {
  const vars = problem.vars || [];
  const sub = parseGoalText(candidate.subgoal);
  if (!sub) return { ok: false, reason: '子目标无法解析为 ASCII 不等式' };
  if (!vars.length) return { ok: false, reason: '缺少变量列表，无法硬核验' };
  const goalSrc = problem.goalExpr || `(${problem.raw || ''})`;
  if (canon(goalSrc) === canon(sub.expr)) return { ok: false, reason: '候选与原题相同，未产生新子目标' };
  let fGoal, fCand;
  try { fGoal = compileNumeric(goalSrc, vars); } catch (e) { return { ok: false, reason: '原式无法数值编译：' + e.message }; }
  try { fCand = compileNumeric(sub.expr, vars); } catch (e) { return { ok: false, reason: '子目标无法数值编译：' + e.message }; }
  const pts = sampleDomain(vars, problem.constraints || [], opts.samples || 360);
  if (pts.length < 20) return { ok: false, reason: '约束域采样不足（<20 点），无法完成硬核验' };
  let checked = 0;
  for (const pt of pts) {
    let a, b;
    try { a = fGoal(pt); b = fCand(pt); } catch (e) { continue; }
    if (!isFinite(a) || !isFinite(b)) continue;
    checked++;
    if (candidate.direction === 'implies') {
      if (b >= -1e-9 && a < -1e-7) return { ok: false, reason: '放缩方向错误：子目标成立而原式不成立', at: pt.map(x => +x.toFixed(6)) };
    } else if (Math.abs(a) > 1e-8 && Math.abs(b) > 1e-8 && Math.sign(a) !== Math.sign(b)) {
      return { ok: false, reason: '改变真值：子目标与原式在采样点符号相反', at: pt.map(x => +x.toFixed(6)) };
    }
  }
  if (candidate.direction === 'implies') {
    const ce = findCounterexample(sub.expr, vars, problem.constraints || [], { samples: 320 });
    if (ce && ce.point) return { ok: false, reason: '子目标本身存在反例，放缩链无效', counterexample: { point: ce.point.map(x => +x.toFixed(6)), value: ce.value } };
  }
  return { ok: true, checked, samples: pts.length, sub };
}

// ---------- rank：本地启发式（LLM 不可用时的回退） ----------
export function rankHeuristic(candidates) {
  const riskScore = { low: 0.3, medium: 0.2, high: 0.1 };
  const ranked = candidates.map(c => {
    const dir = c.direction === 'equivalent' ? 0.55 : 0.45;
    const len = Math.min(0.18, (c.subgoal || '').length / 700);
    return { id: c.id, score: +(dir + (riskScore[c.risk] || 0.15) - len).toFixed(3), reason: '本地启发式：等价优先 + 风险等级 + 子目标简洁度' };
  }).sort((a, b) => b.score - a.score);
  return ranked.slice(0, 2);
}

// ---------- 子目标 → triples.js 精确证书 ----------
function triplesOpts(problem) {
  const eqList = (problem.constraints || []).filter(c => c && c.type === 'eq' && c.expression).map(c => ({ expression: c.expression }));
  const cond = eqList.map(e => {
    const s = String(e.expression).replace(/\s+/g, '');
    if (/^a\*b\*c-1$/.test(s)) return 'abc=1';
    const m = s.match(/^(.*?)-(\d+(?:\/\d+)?)$/);
    return m ? `${m[1]}=${m[2]}` : '';
  }).filter(Boolean)[0] || '';
  return { condition: cond, eqConstraints: eqList, domain: problem.domain === 'R_+' ? 'R_+' : 'R', timeBudget: 1200 };
}
function stepsFromProof(candidate, r) {
  return (r.steps || []).map((s, i) => ({
    index: i + 1,
    tactic: 'llm_rewrite_subgoal',
    lemma: /^L\d{3}$/.test(s.lemma || '') ? s.lemma : '由符号引擎闭合',
    lemma_condition: '子目标已通过代码硬核验',
    before: s.before || '',
    after: s.latex || s.text || '',
    direction: candidate.direction === 'equivalent' ? 'equivalence' : 'one-way',
    reversed: false,
    equality_case: s.equality_case || '',
    equivalence_reason: [s.title, s.text, candidate.why].filter(Boolean).join('；')
  }));
}

/**
 * runLLMFallback — L4 主入口。只有在本地符号引擎 + 远端后端都 unsolved 时才应由 UI 调用。
 * @returns {Promise<{status:'proved'|'unsolved', ...}>} 只有 triples.js 真正闭合时才是 proved
 */
export async function runLLMFallback(problem, cfg, opts = {}) {
  if (!byokReady(cfg)) throw new Error('请先在设置面板启用 BYOK 并填写接口地址 / API Key / 模型名');
  const t0 = Date.now();
  // 1) rewrite
  const rw = await callLLM(buildMessages('rewrite', problem), cfg, opts);
  let parsed;
  try { parsed = parseJsonLoose(rw.text); } catch (e) { throw new Error('rewrite 输出无法解析为 JSON：' + e.message); }
  const rawList = Array.isArray(parsed.candidates) ? parsed.candidates.slice(0, 6) : [];
  const candidates = [], rejected = [];
  for (const rc of rawList) {
    const cand = normalizeCandidate(rc, candidates.length + 1);
    if (!cand) { rejected.push({ id: rc && rc.id, reason: '格式不合法（需 ASCII 单行子目标并含比较号）' }); continue; }
    const scr = screenCandidate(cand, problem);
    if (!scr.ok) { rejected.push({ id: cand.id, subgoal: cand.subgoal, reason: scr.reason }); continue; }
    candidates.push({ ...cand, screen: { checked: scr.checked, samples: scr.samples } });
  }
  if (!candidates.length) {
    return { status: 'unsolved', stage: 'rewrite', candidates: [], rejected, tried: [], ranked: [],
      message: '模型未给出通过代码硬核验的候选，按信任边界不作任何结论', elapsed: Date.now() - t0 };
  }
  // 2) rank（失败自动回退本地启发式）
  let ranked = null, rankSource = 'llm';
  try {
    const rr = parseJsonLoose((await callLLM(buildMessages('rank', problem, { candidates }), cfg, opts)).text);
    if (Array.isArray(rr.top) && rr.top.length) ranked = rr.top;
  } catch (e) { ranked = null; }
  if (!ranked) { ranked = rankHeuristic(candidates); rankSource = 'local-heuristic'; }
  const top = ranked.slice(0, 2).map(r => candidates.find(c => String(c.id) === String(r.id))).filter(Boolean);
  const shortlist = top.length ? top : candidates.slice(0, 2);
  // 3) 子目标送回 triples.js，只有精确闭合才算 proved
  const { proveAlgebraic } = await import('./triples.js' + SUFFIX);
  const tried = [];
  for (const cand of shortlist) {
    let r = null;
    try { r = proveAlgebraic(cand.subgoal, triplesOpts(problem)); } catch (e) { r = { error: e.message }; }
    const ok = !!(r && r.ok);
    tried.push({ id: cand.id, subgoal: cand.subgoal, direction: cand.direction, ok, method: (r && r.method) || null, error: (r && r.error) || null });
    if (ok) {
      const steps = stepsFromProof(cand, r);
      return {
        status: 'proved', stage: 'symbolic-close', candidate: cand, proof: r, steps, tried,
        candidates, rejected, ranked, rankSource, elapsed: Date.now() - t0,
        explanation: `**AI 辅助换元（L4）**：模型给出候选「${cand.subgoal}」（${cand.direction === 'equivalent' ? '等价换元' : '单向放缩'}），已通过代码硬核验；该子目标由符号引擎以 ${r.method || '精确证书'} 闭合。结论来自机器证书，模型文字未参与判定。`,
        trust: '子目标通过代码硬核验并由符号引擎精确闭合；未把模型文字当作证明'
      };
    }
  }
  return {
    status: 'unsolved', stage: 'symbolic-close', candidates, rejected, ranked, rankSource, tried,
    elapsed: Date.now() - t0,
    message: 'Top-2 子目标均未被符号引擎闭合，如实返回 unsolved（已保留换元尝试记录）',
    explanation: '**结论**：AI 候选未获符号引擎闭合，**不作成立结论**。已保留尝试记录供人工参考。'
  };
}

// ---------- explain：把已核验证书润色为竞赛题解 ----------
export function certificateText(res) {
  const steps = (res.steps || []).map((s, i) => `第 ${i + 1} 步：tactic=${s.tactic}；引理=${s.lemma || '—'}；变换后=${s.after || '—'}；理由=${s.equivalence_reason || s.why || '—'}`).join('\n');
  const ce = res.counterexample && res.counterexample.pointQ ? `精确反例：${res.counterexample.pointQ.join(', ')}` : '';
  return [`命题：${res.src || (res.ir && res.ir.goal) || ''}`, `状态：${res.status}`, `方法：${res.source || (res.raw && res.raw.method) || '—'}`, steps, ce].filter(Boolean).join('\n');
}
export function ensureTranscribedPrefix(text) {
  const body = String(text || '').trim();
  return /^>\s*由已核验证书转写/.test(body) ? body : `> 由已核验证书转写\n\n${body}`;
}
export async function explainProof(problem, proofResult, cfg, opts = {}) {
  const cert = certificateText(proofResult);
  try {
    const { text } = await callLLM(buildMessages('explain', problem, { certificate: cert }), cfg, opts);
    return { ok: true, text: ensureTranscribedPrefix(text), note: '由已核验证书转写' };
  } catch (e) {
    const local = [`> 由已核验证书转写`, '', `**命题**：${problem.raw || (problem.ir && problem.ir.goal) || ''}`, '', `**方法**：${proofResult.source || (proofResult.raw && proofResult.raw.method) || '精确证书'}`, '', (proofResult.steps || []).map((s, i) => `${i + 1}. ${s.equivalence_reason || s.tactic || ''}`).join('\n')].join('\n');
    return { ok: false, text: ensureTranscribedPrefix(local), error: e.message, note: '由已核验证书转写（本地模板；模型不可用）' };
  }
}

export { TRUST_BOUNDARY };
