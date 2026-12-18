// app.js — 路由、各模块页面与结果渲染
import * as A from './attention.js?sharecode=ZYJUMM427X';
import { parse, toTerms, termsLatex, constAtomValue, valueOfTerms, valueOfTermsF, normalizeInput, extractNaturalLanguage, syntaxCheck, canonicalizeConstraints } from './parser.js?sharecode=ZYJUMM427X';
import { proveTriangle } from './triples.js?sharecode=ZYJUMM427X';
import { irSummary } from './ir.js?sharecode=ZYJUMM427X';
import { runInWorker, warmup } from './workerClient.js?sharecode=ZYJUMM427X';
import { mountSimplexPanel, nonnegExpr } from './simplexPlot.js?sharecode=ZYJUMM427X';
import { exportCertificate } from './pipeline.js?sharecode=ZYJUMM427X';
import { certifyOrDowngrade, KERNEL_META } from './certification.js?sharecode=ZYJUMM427X';
import { loadBYOK, saveBYOK, clearBYOK, byokReady, maskKey, runLLMFallback, explainProof } from './llmFallback.js?sharecode=ZYJUMM427X';
import { ATTENTION_EXAMPLES, TRIPLES_EXAMPLES, GEOMETRY_EXAMPLES, VERIFY_EXAMPLES, RESOURCES, POSTS, ARTICLES } from './content.js?sharecode=ZYJUMM427X';

const $ = (sel, root = document) => root.querySelector(sel);
const el = (tag, attrs = {}, html = '') => { const e = document.createElement(tag); for (const [k, v] of Object.entries(attrs)) { if (k === 'class') e.className = v; else if (k.startsWith('on')) e.addEventListener(k.slice(2), v); else e.setAttribute(k, v); } if (html) e.innerHTML = html; return e; };
const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
// 结果对象可能含 BigInt / Q 等精确数对象与循环引用，直接 JSON.stringify 会抛错；做安全序列化。
const safeJson = (obj) => {
  const seen = new WeakSet();
  return JSON.stringify(obj, (k, v) => {
    if (typeof v === 'bigint') return v.toString();
    if (typeof v === 'function') return undefined;
    if (v && typeof v === 'object') {
      if (seen.has(v)) return '[Circular]';
      seen.add(v);
      if (typeof v.toLatexCompact === 'function' && !Array.isArray(v)) {
        try { return v.toLatexCompact(); } catch (e) { return String(v); }
      }
    }
    return v;
  }, 2);
};

// ---------- KaTeX ----------
let katexReady = typeof window.katex !== 'undefined';
window.addEventListener('load', () => { katexReady = true; document.body.classList.add('katex-ok'); });
function renderMath(root) {
  const run = () => {
    if (typeof window.renderMathInElement !== 'function') return false;
    try {
      window.renderMathInElement(root, {
        delimiters: [{ left: '$$', right: '$$', display: true }, { left: '$', right: '$', display: false }, { left: '\\(', right: '\\)', display: false }],
        throwOnError: false,
        trust: false,
        maxExpand: 500,
        maxSize: 20,
        ignoredTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code']
      });
    } catch (e) { /* ignore */ }
    return true;
  };
  if (run()) return;
  let tries = 0;
  const t = setInterval(() => { if (run() || ++tries >= 25) clearInterval(t); }, 200);
}
const display = (tex) => `<div class="formula">$$${esc(tex == null ? '' : tex)}$$</div>`;
const inline = (tex) => `$${esc(tex == null ? '' : tex)}$`;
const makeAbortController = () => (typeof AbortController === 'function' ? new AbortController() : { signal: { aborted: false, addEventListener() {}, removeEventListener() {} }, abort() { this.signal.aborted = true; } });
const safeUrl = (u) => /^https?:\/\//i.test(String(u || '').trim()) ? String(u).trim() : '#';
// 证书里的裸中文（方法名、注释）必须包进 \text{...}，否则 KaTeX 会报错。
// 仅处理不在 \text{...} 内的中文片段，避免重复包裹。
const texSafeCJK = (s) => {
  const src = String(s == null ? '' : s);
  let out = '', i = 0;
  const wrap = (frag) => `\\text{${frag}}`;
  while (i < src.length) {
    if (src.startsWith('\\text{', i)) {
      let depth = 1, j = i + 6;
      while (j < src.length && depth > 0) { if (src[j] === '{') depth++; else if (src[j] === '}') depth--; j++; }
      out += src.slice(i, j); i = j; continue;
    }
    const m = /^[\u3400-\u9fff\u3000-\u303f\uff00-\uffef]+/.exec(src.slice(i));
    if (m) { out += wrap(m[0]); i += m[0].length; continue; }
    out += src[i]; i++;
  }
  return out;
};
// 证书正文 → LaTeX：按 $ 切分，数学段原样保留反斜杠，纯文本段包进 \text{...}。
// 旧实现直接剥离 [\$%]，会把 $F_2(q)\ge 0$ 变成 F_2(q)ge 0，产出 88% 语法损坏的证书。
const textWithMathToLatex = (txt) => {
  const parts = String(txt == null ? '' : txt).split('$');
  return parts.map((seg, i) => (i % 2 === 1 ? seg : `\\text{${seg.replace(/[\\%]/g, '')}}`)).join('');
};
// 判断一段 LaTeX 片段是否已经是完整关系式（含比较符），是则不再追加 "\ge 0"
const hasRelation = (tex) => /\\le|\\leq|\\ge|\\geq|\\equiv|\\Rightarrow|\\to|\\approx|\\sim|[=<>]/.test(String(tex || ''));

// 简单 ASCII → KaTeX：用于实时预览（不做完整排版，只保证可读）
function asciiToLatex(src) {
  let s = String(src || '');
  // sqrt(...) → \sqrt{...}（支持一层嵌套）
  for (let g = 0; g < 8 && /sqrt\(/.test(s); g++) {
    const i = s.indexOf('sqrt(');
    let d = 0, j = i + 4;
    for (; j < s.length; j++) { if (s[j] === '(') d++; else if (s[j] === ')') { d--; if (d === 0) break; } }
    if (j >= s.length) break;
    s = s.slice(0, i) + '\\sqrt{' + s.slice(i + 5, j) + '}' + s.slice(j + 1);
  }
  s = s.replace(/>=/g, '\\ge ').replace(/<=/g, '\\le ').replace(/\bpi\b/g, '\\pi ')
    .replace(/\*/g, '\\,')
    .replace(/\^\(([^()]*)\)/g, '^{$1}');
  return s;
}

// ---------- 侧边栏历史（localStorage 最近 20 条） ----------
const HISTORY_KEY = 'inequality-studio:history-v3';
const HISTORY_MAX = 20;
function loadHistory() {
  try { return JSON.parse(localStorage.getItem(HISTORY_KEY) || '[]'); } catch (e) { return []; }
}
function saveHistory(entry) {
  try {
    const hist = loadHistory().filter(h => !(h.src === entry.src && (h.nonneg || '') === (entry.nonneg || '') && (h.eqs || '') === (entry.eqs || '')));
    hist.unshift({ ...entry, t: Date.now() });
    localStorage.setItem(HISTORY_KEY, JSON.stringify(hist.slice(0, HISTORY_MAX)));
  } catch (e) { /* 隐私模式等 */ }
  renderSidebarHistory();
}
function buildVerifyHash(e) {
  const p = new URLSearchParams();
  p.set('src', e.src || '');
  if (e.nonneg) p.set('nonneg', e.nonneg);
  if (e.eqs) p.set('eqs', e.eqs);
  if (e.local === false) p.set('local', '0');
  return '#/verify?' + p.toString();
}
function renderSidebarHistory() {
  const box = $('#sidebar-history'), list = $('#sidebar-history-list');
  if (!box || !list) return;
  const hist = loadHistory();
  box.style.display = hist.length ? '' : 'none';
  list.innerHTML = hist.map((h, i) => {
    const color = h.status === 'proved' ? 'var(--ok)' : h.status === 'disproved' ? 'var(--bad)' : 'var(--fg3)';
    const mark = h.status === 'proved' ? '✓' : h.status === 'disproved' ? '✗' : '?';
    return `<div class="hitem" data-hi="${i}" title="${esc(h.src)}"><span class="hstatus" style="color:${color}">${mark}</span><code>${esc(h.src)}</code></div>`;
  }).join('');
  list.querySelectorAll('[data-hi]').forEach(it => it.addEventListener('click', () => {
    const h = hist[+it.dataset.hi]; if (!h) return;
    const target = buildVerifyHash(h);
    if (location.hash === target) navigate(); else location.hash = target;
  }));
  const clear = $('#sidebar-history-clear');
  if (clear && !clear._bound) {
    clear._bound = true;
    clear.addEventListener('click', () => { try { localStorage.removeItem(HISTORY_KEY); } catch (e) { /* */ } renderSidebarHistory(); });
  }
}

// ---------- 计算阶段进度条（Worker 实时回传） ----------
const STAGE_ORDER = ['parse', 'l0-counterexample', 'local-engine', 'remote-backend', 'verify', 'judges'];
const STAGE_LABEL = { parse: '解析输入', 'l0-counterexample': 'L0 反例初筛', 'local-engine': '本地符号引擎', 'remote-backend': '远端 SOS 后端', verify: '证书核验', judges: '五法官自检' };
function mountProgress(container, onAbort) {
  container.innerHTML = '';
  const box = el('div', { class: 'progress-box' });
  box.innerHTML = `<div class="progress-head"><span class="progress-label">准备计算…</span><button class="btn sm ghost pg-abort" type="button">中止计算</button></div>
    <div class="progress-track"><div class="progress-fill" style="width:0%"></div></div>
    <div class="progress-steps">${STAGE_ORDER.map(s => `<span data-stage="${s}">${STAGE_LABEL[s]}</span>`).join('')}</div>`;
  container.appendChild(box);
  const fill = box.querySelector('.progress-fill');
  const label = box.querySelector('.progress-label');
  const abortBtn = box.querySelector('.pg-abort');
  abortBtn.addEventListener('click', () => { abortBtn.disabled = true; abortBtn.textContent = '正在中止…'; if (onAbort) onAbort(); });
  const setStage = (stage, meta) => {
    const idx = STAGE_ORDER.indexOf(stage);
    // 第二参数为 workerClient 回传的超时档位（三元 2500ms / 四元高维 3200ms），线上排查时直接可见
    const tier = meta && meta.label ? ` · ${meta.label}` : '';
    label.textContent = (STAGE_LABEL[stage] ? `正在${STAGE_LABEL[stage]}…` : '计算中…') + tier;
    if (idx >= 0) fill.style.width = Math.round((idx + 1) / STAGE_ORDER.length * 100) + '%';
    box.querySelectorAll('[data-stage]').forEach((n) => {
      const j = STAGE_ORDER.indexOf(n.dataset.stage);
      n.classList.toggle('done', idx >= 0 && j < idx);
      n.classList.toggle('active', j === idx);
    });
  };
  return { setStage, box };
}

// ---------- 路由 ----------
const main = $('#main');
function parseHash() {
  const raw = location.hash.replace(/^#\/?/, '');
  const qi = raw.indexOf('?');
  const path = qi >= 0 ? raw.slice(0, qi) : raw;
  const params = new URLSearchParams(qi >= 0 ? raw.slice(qi + 1) : '');
  const [route, arg] = path.split('/');
  return { route: route || 'home', arg, params };
}
function navigate() {
  const { route: r, arg, params } = parseHash();
  document.querySelectorAll('.nav a').forEach(a => a.classList.toggle('active', a.dataset.route === r));
  window.scrollTo(0, 0);
  main.innerHTML = '';
  try {
    switch (r) {
      case 'attention': pageAttention(); break;
      case 'triples': pageTriples(params); break;
      case 'verify': pageVerify(params); break;
      case 'geometry': pageGeometry(); break;
      case 'geogebra': pageGeoGebra(); break;
      case 'blog': arg ? pageArticle(arg) : pageBlog(); break;
      case 'resources': pageResources(); break;
      case 'about': pageAbout(); break;
      default: pageHome();
    }
  } catch (e) { main.appendChild(el('div', { class: 'status bad' }, '页面渲染失败：' + esc(e.message))); }
  renderSidebarHistory();
  renderMath(main);
}
window.addEventListener('hashchange', navigate);
document.addEventListener('click', (e) => { const t = e.target.closest('[data-route]'); if (t) { location.hash = '/' + t.dataset.route; const sb = $('#sidebar'), sc = $('#sidebar-scrim'); if (sb) sb.classList.remove('open'); if (sc) sc.classList.remove('show'); } });
// 移动端抽屉菜单
(function () {
  const tog = $('#menu-toggle'), sb = $('#sidebar'), scrim = $('#sidebar-scrim');
  if (tog && sb && scrim) {
    tog.addEventListener('click', () => { sb.classList.toggle('open'); scrim.classList.toggle('show'); });
    scrim.addEventListener('click', () => { sb.classList.remove('open'); scrim.classList.remove('show'); });
  }
})();

// ---------- toast ----------
let toastTimer;
function downloadCertJson(payload, filenamePrefix = 'inequality_cert') {
  try {
    const doc = {
      cert_version: '1.0.0',
      created_at: new Date().toISOString(),
      engine: { name: 'Inequality Studio', version: '2.1.0', mode: 'local-browser' },
      checker: KERNEL_META,
      ...payload
    };
    const json = safeJson(doc);
    const blob = new Blob([json], { type: 'application/json;charset=utf-8' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = `${filenamePrefix}_${Date.now()}.json`;
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    toast('已下载结构化证书 JSON');
  } catch (e) { toast('下载证书失败：' + (e && e.message)); }
}
const METHOD_BOUNDARIES = {
  integral: { name: '非负积分（Dalzell / Backhouse / Lucas 谱系）', ok: '常数有理界、部分对数与反三角常数', limit: '需构造精确恒等式且被积函数在区间内不变号；大角度三角自动切至周期归约有理区间', fail: '构造不出仅表示「未处理」，不代表命题为假' },
  bernstein: { name: 'Bernstein 基 / Sturm 序列', ok: '[0,1] 或有界区间一元多项式精确非负判定', limit: 'Bernstein 系数全非负是充分非必要条件，出现负系数不代表多项式取负', fail: '系数有负时自动细分或改用 Sturm / 降级为未处理' },
  sos: { name: '平方和分解（SOS）', ok: '全体实数或非负域多项式非负的充分条件', limit: '并非所有非负多项式都是 SOS（如 Motzkin 型）；必须经 BigInt 有理化与精确 LDLᵀ 核验', fail: '配不出平方和仅表示「未找到证明」，不代表命题为假' },
  uvw: { name: 'uvw / pqr 对称三元归约', ok: '完全对称三元齐次多项式，固定 p,q 后关于 r 单调或凹', limit: '仅轮换但不对称、含分母/根号/绝对值或对 r 不单调时不可直接使用（多元 4–7 元走专用引擎）', fail: '不满足对称或单调条件时自动切换其他方法' },
  ravi: { name: 'Ravi 三角形代换', ok: '三角形三边 a,b,c（满足严格三角不等式 a+b>c 等）', limit: '一般正实数误套 Ravi 会偷偷附加三角形条件，微核对此直接拒绝', fail: '非三角形域自动拒绝并建议改用 Triples 或统一证明台' },
  counterexample: { name: '反例搜索与精确复核', ok: '用 BigInt 精确有理坐标直接证伪全称命题', limit: '找不到反例没有任何证明效力；仅数值采样不作为「已证明」依据', fail: '仅在精确有理代入且满足全部约束时才标为「已反证」' }
};
function renderMethodBoundary(keys) {
  const list = keys.map(k => METHOD_BOUNDARIES[k]).filter(Boolean);
  if (!list.length) return '';
  return `<details class="boundary-drawer"><summary>方法适用边界与失败语义（展开查看）</summary>
    <div class="mobile-card-list">${list.map(b => `
      <div class="mc-item">
        <div class="mc-head"><b>${esc(b.name)}</b></div>
        <div class="mc-body"><b>适用：</b>${esc(b.ok)}<br><b>边界：</b>${esc(b.limit)}<br><b>未闭合含义：</b>${esc(b.fail)}</div>
      </div>`).join('')}</div></details>`;
}
function toast(msg) { const t = $('#toast'); t.textContent = msg; t.classList.add('show'); clearTimeout(toastTimer); toastTimer = setTimeout(() => t.classList.remove('show'), 1600); }
async function copyText(text, label) {
  const str = String(text == null ? '' : text);
  try {
    if (navigator.clipboard && typeof navigator.clipboard.writeText === 'function' && window.isSecureContext) {
      await navigator.clipboard.writeText(str);
      toast((label || '已复制') + '（' + str.length + ' 字符）');
      return;
    }
  } catch (e) { /* 回退到 execCommand */ }
  try {
    const ta = document.createElement('textarea');
    ta.value = str;
    ta.setAttribute('readonly', '');
    ta.style.cssText = 'position:fixed;left:-9999px;top:0;opacity:0';
    document.body.appendChild(ta);
    ta.focus();
    ta.select();
    const ok = document.execCommand && document.execCommand('copy');
    document.body.removeChild(ta);
    if (ok) { toast((label || '已复制') + '（' + str.length + ' 字符）'); return; }
  } catch (e) { /* ignore */ }
  toast('复制失败，请手动长按选择文本');
}

// ---------- 绘图 ----------
function plotPiece(container, piece, color) {
  const cv = el('canvas', { class: 'plot', width: 720, height: 160 });
  container.appendChild(cv);
  const ctx = cv.getContext('2d');
  const [a, b] = piece.range || [0, 1];
  const N = 400; const ys = []; let max = 0, min = 0;
  for (let i = 0; i <= N; i++) { const x = a + (b - a) * i / N; let y; try { y = piece.evalAt(x); } catch (e) { y = NaN; } if (!isFinite(y)) y = 0; ys.push(y); max = Math.max(max, y); min = Math.min(min, y); }
  const W = cv.width, H = cv.height, pad = 14;
  const y0 = min < 0 ? H - pad : H - pad; const scale = (H - 2 * pad) / Math.max(1e-300, max - min || 1);
  const X = (i) => pad + (W - 2 * pad) * i / N; const Y = (y) => H - pad - (y - min) * scale;
  ctx.strokeStyle = '#272d38'; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(pad, Y(0)); ctx.lineTo(W - pad, Y(0)); ctx.stroke();
  // 填充
  ctx.beginPath(); ctx.moveTo(X(0), Y(0)); for (let i = 0; i <= N; i++) ctx.lineTo(X(i), Y(ys[i])); ctx.lineTo(X(N), Y(0)); ctx.closePath();
  ctx.fillStyle = color + '33'; ctx.fill();
  ctx.beginPath(); for (let i = 0; i <= N; i++) i ? ctx.lineTo(X(i), Y(ys[i])) : ctx.moveTo(X(i), Y(ys[i])); ctx.strokeStyle = color; ctx.lineWidth = 2; ctx.stroke();
  ctx.fillStyle = '#a9b1bf'; ctx.font = '11px monospace'; ctx.fillText(a.toString(), pad, H - 2); const bt = b.toString(); ctx.fillText(bt, W - pad - ctx.measureText(bt).width, H - 2);
  ctx.fillStyle = color; ctx.fillText('max ≈ ' + max.toPrecision(3), pad + 4, 12);
}

// ---------- 三元单纯形热力图 ----------
// 绘制逻辑在 simplexPlot.js：DPR 清晰度 + 折叠面板展开后再绘制（避免 details 收起时量到 0 宽度画出空白画布）。

// ---------- 首页图标（16×16 内联 SVG，避免 Unicode 字形缺字显示成方框） ----------
const SVG_ATTRS = 'viewBox="0 0 16 16" width="16" height="16" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"';
const ICO = {
  integral: `<svg ${SVG_ATTRS}><path d="M10.2 2.6c-1.5-.8-2.6-.1-2.6 1.7v7.1c0 1.8-1.1 2.5-2.6 1.7"/><path d="M5.4 6.3h3.4"/></svg>`,
  sigma: `<svg ${SVG_ATTRS}><path d="M3.4 3h9.2l-4.9 5 4.9 5H3.4"/></svg>`,
  star: `<svg ${SVG_ATTRS}><path d="M8 2.2 9.7 5.8l3.9.5-2.9 2.7.8 3.9L8 11l-3.5 1.9.8-3.9L2.4 6.3l3.9-.5z"/></svg>`,
  triangle: `<svg ${SVG_ATTRS}><path d="M8 3.2 13.4 12.6H2.6z"/></svg>`,
  compass: `<svg ${SVG_ATTRS}><circle cx="8" cy="8" r="5.4"/><path d="M10.4 5.6 9.2 8.8 6 10l1.2-3.2z"/></svg>`,
  pen: `<svg ${SVG_ATTRS}><path d="M11.4 2.6l2 2L6 12l-2.7.7L4 10z"/><path d="M2.8 13.6h10.4"/></svg>`,
  info: `<svg ${SVG_ATTRS}><circle cx="8" cy="8" r="5.4"/><path d="M8 7.3v4.1"/><path d="M8 4.9h.01"/></svg>`
};

// ---------- Home ----------
function pageHome() {
  main.innerHTML = `
  <div class="hero">
    <h1>把不等式证明写成"显然非负"的积分</h1>
    <p class="lead">输入一个常数不等式或对称多元不等式，引擎用精确有理数求出被积函数或代入多项式，并给出可逐步检查的非负性证书。所有计算都在浏览器本地完成。</p>
  </div>
  <div class="kpis">
    <div class="kpi"><b>18</b><span>已验证的积分族</span></div>
    <div class="kpi"><b>38+</b><span>内置常数例题</span></div>
    <div class="kpi"><b>4–7 元</b><span>真对称 uvw + 多元引擎</span></div>
    <div class="kpi"><b>BigInt</b><span>精确有理核心 · 无后端</span></div>
  </div>
  <div class="grid grid-3">
    <div class="tile" data-route="attention"><div class="t-ico">${ICO.integral}</div><b>注意力积分</b><span>π³ &gt; 31、e^π &gt; 22、ln 2 的幂、反三角与双曲常数……</span></div>
    <div class="tile" data-route="triples"><div class="t-ico">${ICO.sigma}</div><b>Triples · 多元不等式</b><span>多元多项式、分式与根式不等式，本地自动配凑证明或找反例</span></div>
    <div class="tile" data-route="verify"><div class="t-ico">${ICO.star}</div><b>统一证明台</b><span>支持常数、分式、根式与带约束命题的一站式自动证明与反例检验</span></div>
    <div class="tile" data-route="geometry"><div class="t-ico">${ICO.triangle}</div><b>Geometry</b><span>三角形三边不等式：Ravi 代换 a = y + z</span></div>
    <div class="tile" data-route="geogebra"><div class="t-ico">${ICO.compass}</div><b>GeoGebra 示意</b><span>内嵌画板，辅助观察函数图像（仅示意，不构成证明）</span></div>
    <div class="tile" data-route="blog"><div class="t-ico">${ICO.pen}</div><b>Blog</b><span>方法与技巧的完整说明：积分族速查、组合题拆解、uvw 原理</span></div>
    <div class="tile" data-route="about"><div class="t-ico">${ICO.info}</div><b>About</b><span>算法来源、实现细节与已知限制</span></div>
  </div>
  <h2>试一试</h2>
  <div class="card">
    <textarea id="quick" rows="2" spellcheck="false">pi^3 > 31</textarea>
    <div class="row" style="margin-top:10px">
      <button class="btn" id="quick-go">证明</button>
      <span class="hint">支持 &lt; ≤ &gt; ≥ · × π φ γ C ζ · ln / sin / cos / arctan / arcsin / sinh / cosh 等函数</span>
    </div>
    <div class="examples">${ATTENTION_EXAMPLES.slice(0, 6).map((e, i) => `<span class="chip" data-ex="${i}">${esc(e.src)}</span>`).join('')}</div>
  </div>
  <footer class="site-foot">
    <div><b>精确性与边界声明：</b>有理核心采用 BigInt 精确有理算术；$\pi, e, \ln 2$ 等超越常数采用符号恒等式与严格有理误差界处理。图像与数值采样仅作直观示意，不构成数学证明。</div>
    <div><b>隐私与本地存储：</b>所有求解均在浏览器本地完成；「最近求解」最多保存 20 条记录于本机 localStorage，可随时清空（清空后不可恢复）。</div>
  </footer>`;
  $('#quick-go').addEventListener('click', () => { const v = $('#quick').value.trim(); if (!v) return; sessionStorage.setItem('attention-input', v); location.hash = '/attention'; });
  document.querySelectorAll('[data-ex]').forEach(c => c.addEventListener('click', () => { $('#quick').value = ATTENTION_EXAMPLES[+c.dataset.ex].src; }));
}

// ---------- 注意力积分 ----------
function pageAttention() {
  const starterAtt = ATTENTION_EXAMPLES.slice(0, 6);
  const moreAtt = ATTENTION_EXAMPLES.slice(6);
  main.innerHTML = `
  <div class="eyebrow">常数不等式积分工作台</div>
  <h1>注意力积分</h1>
  <p class="hero-lead">输入一道常数不等式（如 $\\pi^3 > 31$），自动构造「被积函数在 $[0,1]$ 上显然非负」的定积分证明。</p>
  <div class="card">
    <div class="section-head"><b>定义问题</b><span class="section-tag">01 / 输入命题</span></div>
    <div class="field-label">常数不等式<span>支持 pi、e、ln、sin、cos、arctan 等</span></div>
    <textarea id="inp" rows="2" spellcheck="false" placeholder="例如：pi^3 > 31 或 e^pi > 22">${esc(sessionStorage.getItem('attention-input') || 'pi^3 > 31')}</textarea>
    <button class="btn btn-block" id="run" style="margin-top:14px">开始证明 →</button>
    <div class="row" style="margin-top:10px;justify-content:space-between">
      <button class="btn sm ghost" id="fill">随机一题</button>
      <span class="hint" style="margin:0">进阶：末尾加 <code>search=40</code> 可搜索更高次</span>
    </div>
    <div class="examples" style="margin-top:12px">${starterAtt.map((e, i) => `<span class="chip" title="${esc(e.tag)}" data-ex="${i}">${esc(e.src)}</span>`).join('')}</div>
    ${moreAtt.length ? `<details class="ex-group"><summary>展开更多常数例题（${moreAtt.length} 道）</summary><div class="examples">${moreAtt.map((e, i) => `<span class="chip" title="${esc(e.tag)}" data-ex="${i + 6}">${esc(e.src)}</span>`).join('')}</div></details>` : ''}
    ${renderMethodBoundary(['integral'])}
  </div>
  <div class="card">
    <div class="section-head"><b>证明过程</b><span class="section-tag">02 / 证明结果</span></div>
    <div id="out" class="result" style="margin-top:0"></div>
  </div>`;
  const inp = $('#inp'); const out = $('#out');
  const go = async () => {
    let src = inp.value.trim(); let maxD;
    const m = src.match(/\s*search=(\d+)\s*$/); if (m) { maxD = +m[1]; src = src.replace(/\s*search=\d+\s*$/, ''); }
    if (!src) return;
    out.innerHTML = '<div class="status mono">计算中…</div>';
    await new Promise(r => setTimeout(r, 20));
    const t0 = performance.now();
    let res;
    try {
      const ast = parse(src, 'const');
      const lt = toTerms(ast.l), rt = toTerms(ast.r);
      const terms = [...lt, ...rt.map(t => ({ ...t, c: t.c.neg() }))];
      res = A.proveConstant(terms, { constAtomValue, valueOfTerms, valueOfTermsF, timeBudget: 10000, ...(maxD ? { maxD } : {}) });
      res.srcLatex = [termsLatex(lt), termsLatex(rt)]; res.op = ast.op; res.src = src;
    } catch (e) { res = { error: e.message }; }
    res.ms = Math.round(performance.now() - t0);
    renderAttention(out, res);
  };
  $('#run').addEventListener('click', go);
  inp.addEventListener('keydown', (e) => { if (e.key === 'Enter' && !e.shiftKey) { e.preventDefault(); go(); } });
  document.querySelectorAll('[data-ex]').forEach(c => c.addEventListener('click', () => { inp.value = ATTENTION_EXAMPLES[+c.dataset.ex].src; go(); }));
  $('#fill').addEventListener('click', () => { inp.value = ATTENTION_EXAMPLES[Math.floor(Math.random() * ATTENTION_EXAMPLES.length)].src; go(); });
  if (sessionStorage.getItem('attention-input')) { sessionStorage.removeItem('attention-input'); }
  go();
}

function pieceTex(p) {
  if (p.type === 'gamma-int') return `${p.latex} = ${p.equals}`;
  return `${p.integral} = ${p.targetLatex}`;
}
function renderAttention(out, res) {
  out.innerHTML = '';
  if (res.error) { out.appendChild(el('div', { class: 'status bad' }, `<span>未能证明</span><span class="mono">${esc(res.error)}</span>`)); return; }
  const kinds = [...new Set(res.pieces.map(p => p.type === 'gamma-int' ? 'γ 复合' : p.famName))];
  const head = el('div', { class: 'status ok' }, `<span>✓ 已证明</span><span class="mono">${esc(res.src)} · ${res.pieces.length} 个积分 · ${res.ms} ms${res.flipped ? ' · 已自动改证“右边减左边”为正' : ''}</span><span style="margin-left:auto">${kinds.map(k => `<span class="tag acc">${esc(k)}</span>`).join('')}</span>`);
  out.appendChild(head);
  // 原式
  const orig = el('div', { class: 'card' });
  orig.innerHTML = `<div class="hint" style="margin:0 0 6px">待证</div>${display(`${res.srcLatex[0]} ${res.op} ${res.srcLatex[1]}`)}`;
  out.appendChild(orig);
  if (res.combined) { const cb = el('div', { class: 'card' }); cb.innerHTML = `<div class="hint" style="margin:0 0 6px">合并为一个积分</div>${display(`${res.combined} = ${res.srcLatex[0]} ${res.flipped ? '<' : '>'} ${res.srcLatex[1]}`.replace(/ = .* > | = .* < /, ' = '))}`; out.appendChild(cb); }
  // 各片段
  res.pieces.forEach((p, i) => {
    const box = el('div', { class: 'piece' });
    const title = p.type === 'gamma-int' ? 'γ 的积分恒等式' : `${p.famName} · x^${p.m}(1-x)^${p.n}${p.s > 1 ? '/(…)^' + p.s : ''}`;
    box.innerHTML = `<div class="piece-head"><span class="name">#${i + 1} ${esc(title)}</span><span class="num">${p.numeric && p.numeric.integral !== undefined ? '∫ ≈ ' + p.numeric.integral.toPrecision(8) : '∫ ≈ ' + p.numeric.toPrecision(8)}</span></div>`;
    const f = el('div'); f.innerHTML = display(pieceTex(p)); box.appendChild(f);
    if (p.nonneg) {
      const c = el('div', { class: 'cert' });
      c.innerHTML = `<b>非负性：</b>${esc(p.nonneg.why || '')}${p.nonneg.latex && p.nonneg.kind !== 'zero' ? `，即 <span class="mono" style="font-size:12px">P(${(p.famId === 'log' || p.famId === 'atan') ? 'y' : 'x'}) = </span>${inline(p.nonneg.latex.replace(/x\^2/g, 'x^{2}'))}${(p.famId === 'log' || p.famId === 'atan') ? '，其中 $y=x^2\\in[0,1]$' : ''}` : ''}`;
      box.appendChild(c);
    }
    if (p.note) box.appendChild(el('div', { class: 'note' }, p.note));
    if (p.evalAt && p.range) plotPiece(box, p, ['#5eb3f6', '#b58cf6', '#f6b35e', '#5ed39a'][i % 4]);
    if (p.ggb && p.evalAt && p.range) {
      const bar = el('div', { class: 'row', style: 'margin-top:8px' });
      const b = el('button', { class: 'btn sm ghost' }, '在 GeoGebra 中绘制');
      b.addEventListener('click', () => {
        const [a0, b0] = p.range; let ymax = 0;
        for (let k = 0; k <= 400; k++) { const v = p.evalAt(a0 + (b0 - a0) * k / 400); if (isFinite(v) && v > ymax) ymax = v; }
        if (!(ymax > 0)) ymax = 1;
        sessionStorage.setItem('ggb-pending', JSON.stringify({ cmd: p.ggb, range: p.range, ymax }));
        if (location.hash === '#geogebra') navigate(); else location.hash = '#geogebra';
      });
      bar.appendChild(b); bar.appendChild(el('span', { class: 'hint' }, '把被积函数送入 GeoGebra 画板，可缩放、读取函数值'));
      box.appendChild(bar);
    }
    out.appendChild(box);
  });
  if (res.remainder && !res.remainder.isZero()) {
    const r = el('div', { class: 'card' }); r.innerHTML = `<div class="hint" style="margin:0 0 6px">余项（有理数或二次扩域中的正数）</div>${display((res.remainder instanceof Object && res.remainder.toLatexCompact ? res.remainder.toLatexCompact() : res.remainder.toLatex()) + ' > 0')}`; out.appendChild(r);
  }
  for (const n of (res.notes || [])) out.appendChild(el('div', { class: 'note ok' }, esc(n)));
  // 数值核对
  const num = el('div', { class: 'card' });
  num.innerHTML = `<details><summary>数值核对与导出</summary>
    <p style="font-size:13px;margin:10px 0 6px">各片段之和 ≈ <code>${res.total}</code>，目标值 $u-v$ ≈ <code>${res.S}</code>，相对误差 <code>${Math.abs(res.total - res.S) / Math.max(1e-300, Math.abs(res.S))}</code>。</p>
    <div class="row"><button class="btn sm ghost" id="copy-tex">复制 LaTeX</button><button class="btn sm ghost" id="copy-md">复制 Markdown</button></div>
    <pre id="texsrc" style="display:none;margin-top:10px"></pre></details>`;
  out.appendChild(num);
  const tex = buildProofTex(res);
  $('#copy-tex', num).addEventListener('click', () => copyText(tex, 'LaTeX'));
  $('#copy-md', num).addEventListener('click', () => copyText('$$' + tex + '$$', 'Markdown'));
  mountAIPolish(out, { raw: res.src || '', vars: [], constraints: [], domain: 'const' }, {
    status: 'proved', src: res.src, source: '注意力积分',
    steps: (res.pieces || []).map(p => ({ tactic: 'integral_representation', lemma: 'L004', after: p.integral || '', equivalence_reason: p.note || p.targetLatex || '' }))
  });
  renderMath(out);
}

function buildProofTex(res) {
  const lines = [];
  lines.push(`\\textbf{命题：} ${res.srcLatex[0]} ${res.op} ${res.srcLatex[1]}`);
  if (res.flipped) lines.push(`\\text{（等价于证明右边减左边为正）}`);
  lines.push('');
  lines.push('\\textbf{证明：}');
  res.pieces.forEach((p, i) => {
    lines.push(`\\underbrace{${pieceTex(p)}}_{\\text{第 ${i + 1} 步}}`);
    if (p.nonneg && p.nonneg.why) lines.push(`\\text{被积函数的非负性：}${textWithMathToLatex(p.nonneg.why)}`);
    if (p.note) lines.push(textWithMathToLatex(p.note));
  });
  if (res.remainder && !res.remainder.isZero()) lines.push(`\\text{余项 } ${res.remainder.toLatexCompact ? res.remainder.toLatexCompact() : res.remainder.toLatex()} > 0`);
  lines.push(`\\square`);
  return lines.join('\n\n');
}

// ---------- 统一证明台 ----------
function pageVerify(params = new URLSearchParams()) {
  main.innerHTML = `
  <h1>统一证明台</h1>
  <div class="eyebrow">本地离线 · 精确符号核验</div>
  <p class="hero-lead">输入一道不等式（支持常数、分式、根式与多元多项式），工作台会在本地自动尝试构造严格证明或寻找精确反例。</p>
  <div class="card">
    <textarea id="vf-src" rows="2" spellcheck="false" placeholder="例如 a^3+b^3+c^3 >= 3abc">pi^3 > 31</textarea>
    <div class="row" style="margin-top:10px">
      <input type="text" id="vf-nonneg" placeholder="非负变量：a,b,c（可选）" style="width:220px">
      <input type="text" id="vf-eq" placeholder="等式约束：a*b*c-1（可选）" style="width:230px">
      <button class="btn sm ghost" data-vf-cons="a,b,c > 0; a >= b; b >= c">有序约束</button>
      <button class="btn sm ghost" data-vf-cons="0 <= a,b,c <= 1">盒约束</button>
      <button class="btn sm ghost" data-vf-cons="a,b,c > 0; a+b-c > 0; b+c-a > 0; c+a-b > 0">三角形</button>
      <button class="btn" id="vf-run">证明</button>
      <label class="hint" style="margin:0"><input type="checkbox" id="vf-local" checked> 仅本地（不联网）</label>
    </div>
    <div class="examples">${VERIFY_EXAMPLES.map((e, i) => `<span class="chip" title="${esc(e.tag)}" data-vf="${i}">${esc(e.src)}</span>`).join('')}</div>
    <div class="row" style="margin-top:8px;flex-wrap:wrap">
      <button class="btn sm ghost" id="vf-latex">粘贴 LaTeX / 自然语言</button>
      <button class="btn sm ghost" id="vf-share">复制分享链接</button>
      <span class="hint" style="flex:1">可直接粘贴 \\frac{}{}、\\sqrt{}、\\sum_{cyc} 或「已知正实数 a,b,c 满足 abc=1，证明 …」</span>
    </div>
    <div id="vf-preview" class="formula" style="margin-top:8px;overflow-x:auto"></div>
    <div id="vf-syntax" class="hint" style="display:none"></div>
    <div class="hint">信任边界：任何文字都不等于证明。外部证书须过数值恒等核验；不确定时返回 unsolved 并说明卡点，绝不作成立结论。信息论 / 概率 / 无限维估计不在范围（见 Resources）。</div>
  </div>
  <details id="ai-settings" class="card ai-settings">
    <summary>AI 辅助（BYOK，可选）· 默认关闭 · API Key 仅保存在本机 localStorage</summary>
    <div class="row" style="margin-top:10px;flex-wrap:wrap">
      <label class="hint" style="margin:0"><input type="checkbox" id="ai-enable"> 启用 L4 神经-符号兜底</label>
      <input type="text" id="ai-base" placeholder="OpenAI 兼容接口地址，如 https://api.openai.com/v1" style="width:320px">
      <input type="password" id="ai-key" placeholder="API Key（仅本机保存，不上传）" style="width:240px" autocomplete="off">
      <input type="text" id="ai-model" placeholder="模型名，如 gpt-4o-mini" style="width:190px">
      <button class="btn sm" id="ai-save" type="button">保存设置</button>
      <button class="btn sm ghost" id="ai-clear" type="button">清除 Key</button>
    </div>
    <div class="hint" id="ai-status" style="margin-top:8px"></div>
    <div class="hint">L4 仅在本地符号引擎与远端 Triple-SOS 都返回 unsolved 时出现：rewrite 生成最多 6 个候选 → 代码等价性 / 反例筛查 → rank 选 Top-2 → 重新送回符号引擎求 BigInt 精确证书。只有符号引擎真正闭合才显示「已证明」，模型文字绝不作为证明。</div>
  </details>
  <div id="vf-history" class="card" style="display:none"><div class="hint" style="margin:0 0 6px">最近求解（localStorage · 点击重填）</div><div class="eq-history" id="vf-history-list"></div></div>
  <div id="vf-out" class="result"></div>`;
  const out = $('#vf-out');
  const runBtn = $('#vf-run');
  let controller = null;
  const fillFromExtract = (ex) => {
    if (!ex || !ex.hadPrefix) return;
    if (ex.nonneg.length && !$('#vf-nonneg').value.trim()) $('#vf-nonneg').value = ex.nonneg.join(',');
    if (ex.eqs.length && !$('#vf-eq').value.trim()) $('#vf-eq').value = ex.eqs.map(e => `${e.expression}:${e.alias}`).join(';');
  };
  const go = async () => {
    let src = $('#vf-src').value.trim(); if (!src) return;
    // 自然语言前置抽取 / LaTeX 清洗（按 Enter 直接提交时同样生效）
    if (/[\u4e00-\u9fa5]|证明|求证|满足|prove|show\s+that/i.test(src)) {
      const ex = extractNaturalLanguage(src);
      if (ex.hadPrefix) { src = ex.expr; fillFromExtract(ex); toast('已从自然语言抽取目标式与约束，请确认约束栏'); }
    }
    src = normalizeInput(src);
    const consRaw = [];
    const nn = $('#vf-nonneg').value.trim();
    // 支持 "a,b,c" 纯变量列表、"a,b,c > 0" 完整约束，以及用 ; 分隔的多条约束（如 "a,b,c>0; a>=b; b>=c"）
    if (nn) nn.split(/[;\n]+/).map(s => s.trim()).filter(Boolean).forEach(part => consRaw.push({ type: 'ineq', expression: part, alias: part }));
    const eqRaw = $('#vf-eq').value.trim();
    if (eqRaw) eqRaw.split(/[;\n]+/).map(s => s.trim()).filter(Boolean).forEach(line => {
      const m = line.match(/^(.+?):(.+)$/);
      consRaw.push({ type: 'eq', expression: m ? m[1].trim() : line, alias: m ? m[2].trim() : '' });
    });
    // 统一约束规范化：a,b,c ≥ 0 / a+b+c = 1 / x > 0 / a <= 2 都转成标准差式（保留 strict）
    const cons = canonicalizeConstraints(consRaw);
    if (controller) controller.abort();
    controller = makeAbortController();
    const signal = controller.signal;
    const panel = mountProgress(out, () => { if (controller) controller.abort(); });
    panel.setStage('parse');
    runBtn.disabled = true;
    const t0 = performance.now();
    let res, tierMeta = null;
    try {
      res = await runInWorker('pipeline', { raw: src, constraints: cons, opts: { preferLocal: $('#vf-local').checked, offline: $('#vf-local').checked, collectAlternatives: true } }, { onStage: (s, meta) => { if (meta) tierMeta = meta; panel.setStage(s, meta); }, signal });
    } catch (e) {
      runBtn.disabled = false;
      if (e.name === 'AbortError') {
        out.innerHTML = '<div class="status">计算已中止：Worker 已立即 terminate，下一次运行会重建干净实例。</div>';
        controller = null;
        return;
      }
      res = { status: 'error', error: e.message, ir: { goal: src, vars: [], ambiguities: [] }, steps: [], judges: [], plan: { rewrites: [], rank: {} } };
    }
    runBtn.disabled = false;
    controller = null;
    res.ms = res.cached ? 0 : Math.round(performance.now() - t0);
    res.src = src;
    res.timeoutTier = tierMeta;
    res._constraints = cons;
    res._problem = { raw: src, constraints: cons, vars: (res.ir && res.ir.vars) || [], domain: (res.ir && res.ir.domain) || null, goalExpr: (res.ir && res.ir.goal) || '', ir: res.ir };
    saveHistory({ src, nonneg: $('#vf-nonneg').value.trim(), eqs: $('#vf-eq').value.trim(), local: $('#vf-local').checked, status: res.status, method: res.method || (res.raw && res.raw.method) || res.source || '', ms: res.ms });
    renderHistory();
    renderVerify(out, res, go);
  };
  // 实时预览 + 语法预检（定位出错位置）
  const preview = () => {
    const raw = $('#vf-src').value.trim();
    const pv = $('#vf-preview'), sy = $('#vf-syntax');
    if (!pv || !sy) return;
    if (!raw) { pv.innerHTML = ''; sy.style.display = 'none'; return; }
    let src = raw, ex = null, extra = '';
    if (/[\u4e00-\u9fa5]|证明|求证|满足/.test(raw)) {
      ex = extractNaturalLanguage(raw);
      if (ex.hadPrefix) {
        src = ex.expr;
        fillFromExtract(ex);
        extra = `已抽取：${ex.domain ? '定义域 R₊；' : ''}${ex.nonneg.length ? '变量 ' + ex.nonneg.join(',') + ' ≥ 0；' : ''}${ex.eqs.length ? '约束 ' + ex.eqs.map(e => e.alias).join('、') + '。' : ''}请确认约束栏后点击「证明」。`;
      }
    }
    src = normalizeInput(src);
    let chk = syntaxCheck(src, 'poly');
    if (!chk.ok) { const c2 = syntaxCheck(src, 'const'); if (c2.ok) chk = c2; }
    if (!chk.ok) {
      sy.style.display = 'block';
      const pos = Math.max(0, Math.min(src.length, chk.pos || 0));
      sy.innerHTML = `<span style="color:var(--bad)">⚠ 语法：${esc(chk.error)}（位置 ${pos + 1}）</span>
        <pre class="err-src">${esc(src.slice(0, pos))}<mark>${esc(src.slice(pos, pos + 1) || ' ')}</mark>${esc(src.slice(pos + 1))}\n${' '.repeat(Math.min(pos, 200))}^</pre>`;
      pv.innerHTML = `<code>${esc(src)}</code>`;
    } else {
      sy.style.display = extra ? 'block' : 'none';
      if (extra) sy.innerHTML = `<span style="color:var(--ok)">✓ ${esc(extra)}</span>`;
      pv.innerHTML = display(asciiToLatex(src));
      renderMath(pv);
    }
  };
  $('#vf-src').addEventListener('input', preview);
  $('#vf-latex').addEventListener('click', () => {
    const raw = $('#vf-src').value.trim(); if (!raw) return;
    const ex = extractNaturalLanguage(raw);
    if (ex.hadPrefix) {
      $('#vf-src').value = ex.expr;
      fillFromExtract(ex);
    } else $('#vf-src').value = normalizeInput(raw);
    toast('已转换为站内表达式'); preview();
  });
  for (const b of main.querySelectorAll('[data-vf-cons]')) {
    b.addEventListener('click', () => { const f = $('#vf-nonneg'); if (f) { f.value = b.dataset.vfCons; toast('已填入多约束示例，可直接修改后证明'); } });
  }
  $('#vf-share').addEventListener('click', () => {
    const url = location.origin + location.pathname + buildVerifyHash({ src: normalizeInput($('#vf-src').value.trim()), nonneg: $('#vf-nonneg').value.trim(), eqs: $('#vf-eq').value.trim(), local: $('#vf-local').checked });
    copyText(url, '分享链接');
  });
  // ---------- BYOK 设置（仅 localStorage，不上传服务器） ----------
  const fillAi = () => {
    const cfg = loadBYOK();
    $('#ai-enable').checked = !!cfg.enabled;
    $('#ai-base').value = cfg.baseUrl || '';
    $('#ai-key').value = cfg.apiKey || '';
    $('#ai-model').value = cfg.model || '';
    $('#ai-status').innerHTML = cfg.apiKey
      ? `当前 Key：<code>${esc(maskKey(cfg.apiKey))}</code> · 状态：${cfg.enabled ? '<span style="color:var(--ok)">已启用</span>' : '未启用'} · 仅保存在本机 localStorage`
      : '尚未配置 Key（默认关闭）。启用后可对 unsolved 结果调用 L4，对已证明结果调用 AI 润色。';
  };
  fillAi();
  $('#ai-save').addEventListener('click', () => {
    const cfg = saveBYOK({ enabled: $('#ai-enable').checked, baseUrl: $('#ai-base').value.trim() || 'https://api.openai.com/v1', apiKey: $('#ai-key').value.trim(), model: $('#ai-model').value.trim() || 'gpt-4o-mini' });
    fillAi();
    toast(cfg.enabled && byokReady(cfg) ? 'BYOK 已启用（仅保存在本机）' : '设置已保存（未启用或缺少 Key）');
    go();
  });
  $('#ai-clear').addEventListener('click', () => { clearBYOK(); fillAi(); toast('已清除本机 API Key'); });
  $('#vf-run').addEventListener('click', go);
  $('#vf-src').addEventListener('keydown', e => { if (e.key === 'Enter' && !e.shiftKey) { e.preventDefault(); go(); } });
  document.querySelectorAll('[data-vf]').forEach(c => c.addEventListener('click', () => {
    const e = VERIFY_EXAMPLES[+c.dataset.vf]; $('#vf-src').value = e.src; $('#vf-nonneg').value = e.nonneg; $('#vf-eq').value = e.eqs; preview(); go();
  }));
  function renderHistory() {
    const hist = loadHistory();
    const box = $('#vf-history'), list = $('#vf-history-list');
    if (!box || !list) return;
    box.style.display = hist.length ? '' : 'none';
    list.innerHTML = hist.slice(0, 20).map((h, i) => {
      const color = h.status === 'proved' ? 'var(--ok)' : h.status === 'disproved' ? 'var(--bad)' : 'var(--fg3)';
      return `<div class="hitem" data-hi="${i}"><span class="hstatus" style="color:${color}">${h.status === 'proved' ? '✓' : h.status === 'disproved' ? '✗' : '?'}</span><code style="flex:1;overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${esc(h.src)}</code><span class="hint">${h.ms || 0}ms</span></div>`;
    }).join('');
    list.querySelectorAll('[data-hi]').forEach(it => it.addEventListener('click', () => {
      const h = hist[+it.dataset.hi]; if (!h) return;
      $('#vf-src').value = h.src;
      $('#vf-nonneg').value = h.nonneg || '';
      $('#vf-eq').value = h.eqs || '';
      $('#vf-local').checked = h.local !== false;
      preview(); go();
    }));
  }
  // 从 URL Hash 恢复题目（分享链接）
  if (params.get('src')) {
    $('#vf-src').value = params.get('src');
    if (params.get('nonneg') !== null) $('#vf-nonneg').value = params.get('nonneg');
    if (params.get('eqs') !== null) $('#vf-eq').value = params.get('eqs');
    if (params.get('local') === '0') $('#vf-local').checked = false;
  }
  renderHistory();
  warmup(); // 预热常驻 Worker：首次求解不再付模块加载成本（Vasc 这类题可稳定 < 500ms）
  preview(); go();
}

function renderVerify(out, res, onRerun) {
  out.innerHTML = '';
  const ir = res.ir || {};
  const STATUS = { proved: ['ok', '✓ 已证明'], disproved: ['bad', '✗ 已证伪 · 附数值反例'], unsolved: ['', '? 未能证明'], error: ['bad', '! 输入或引擎错误'] };
  const [cls, label] = STATUS[res.status] || ['', String(res.status)];
  let chips = ''; try { chips = irSummary(ir).map(c => `<span class="tag acc">${esc(c)}</span>`).join(''); } catch (e) { /* */ }
  const vTag = res.verify ? (res.verify.ok === true ? '恒等核验通过' : (res.verify.ok === false ? '恒等核验未通过' : '恒等核验跳过')) : '';
  // 超时档位随结果一并展示（线上排查用）：三元 2500ms / 四元高维 3200ms / 远端 45s
  const tierTag = res.timeoutTier && res.timeoutTier.label ? ` · 超时档 ${res.timeoutTier.label}` : '';
  out.appendChild(el('div', { class: 'status' + (cls ? ' ' + cls : '') },
    `<span>${label}</span><span class="mono">${res.ms} ms${res.cached ? ' · 缓存' : ''}${vTag ? ' · ' + esc(vTag) : ''}${esc(tierTag)}</span><span style="margin-left:auto">${chips}</span>`));
  if (res.error) out.appendChild(el('div', { class: 'status bad' }, esc(res.error)));
  if (res.certIntercept && res.status === 'unsolved') {
    const DEF = {
      A: '防线 A：方向 / 变量集 / 目标绑定不一致',
      B: '防线 B：底层精确微核未能重放证书',
      C: '防线 C：前提（非负、分母、严格性）未获符号认证',
      D: '防线 D：定向反例自检命中'
    };
    const line = res.certIntercept.split('-')[0];
    out.appendChild(el('div', { class: 'card' },
      `<div class="hint" style="margin:0"><b>安全微核拦截</b>：引擎已给出候选推导，但被${esc(DEF[line] || '安全微核')}拦截（${esc(res.certIntercept)}）。这与「引擎找不到证明」不同：候选推导不可签发，故本命题保持未解。</div>`));
  }

  const TACTIC_CN_UI = {
    normalize: '齐次归一化', substitution: '变量代换', nonneg_certificate: '非负证书验证',
    sum_of_squares: '平方和分解', scale_amgm: '加权均值放缩', buffalo_way: '有序差量法',
    homogenize: '通分齐次化', rational_tangent: '有理切线法', titu: '分式柯西（Titu）',
    schur: '舒尔不等式', rewrite: '等价变形', factor: '因式分解', uvw: 'uvw 降维归约'
  };
  for (const a of (ir.ambiguities || [])) out.appendChild(el('div', { class: 'note' }, '提示：' + esc(a)));
  const ambig = (ir.ambiguities || []).join(' ');
  if (onRerun && (/定义域|分母非零|非负/.test(ambig) || res.status === 'disproved') && ir.n >= 2) {
    const vars = (ir.vars || []).join(',');
    const bar = el('div', { class: 'row' });
    bar.style.cssText = 'margin:8px 0 12px;flex-wrap:wrap';
    bar.appendChild(el('span', { class: 'hint', style: 'margin:0' }, '一键补充条件并重试：'));
    const mkBtn = (label, nn, eqs) => {
      const b = el('button', { class: 'btn sm ghost' }, label);
      b.addEventListener('click', () => {
        const f = $('#vf-nonneg'), g = $('#vf-eq');
        if (f) f.value = nn; if (g) g.value = eqs;
        onRerun();
      });
      return b;
    };
    bar.appendChild(mkBtn(`设 ${vars} ≥ 0`, vars, ''));
    bar.appendChild(mkBtn('设为全体实数 ℝ', '', ''));
    if (ir.n === 3 && (ir.vars || []).join(',') === 'a,b,c') bar.appendChild(mkBtn('添加 abc = 1', vars, 'a*b*c-1'));
    out.appendChild(bar);
  }
  const cleanIR = { goal: ir.goal, relation: ir.relation, raw_relation: ir.rawRelation, vars: ir.vars, domain: ir.domain,
    constraints: ir.constraints, structure: ir.structure, class: ir.class, task_class: ir.task_class, n: ir.n,
    equality_cases: ir.equality_cases, ambiguities: ir.ambiguities };
  const techDrawer = el('details', { class: 'tech-drawer' });
  const plan = res.plan || {}, rewrites = plan.rewrites || [], rank = plan.rank || {};
  const planHtml = rewrites.length ? `
    <div class="hint" style="margin:6px 0 8px">尝试过的证明思路（共 ${rewrites.length} 种策略）</div>
    <div class="mobile-card-list">${rewrites.map((c, i) => `
      <div class="mc-item">
        <div class="mc-head"><b>${i + 1}. ${esc(TACTIC_CN_UI[c.tactic] || c.tactic)}${rank.best === 's' + (i + 1) ? ' · 首选' : ''}</b></div>
        <div class="mc-body">目标形式：${esc(c.after)}<br>适用条件：${esc(c.precondition)}</div>
      </div>`).join('')}</div>` : '';
  techDrawer.innerHTML = `<summary>查看技术细节（题目整理 · 证明思路 · 可靠性检查）</summary>
    ${planHtml}
    <details style="margin-top:10px"><summary>查看原始解析数据（IR JSON）</summary><pre style="margin-top:6px">${esc(safeJson(cleanIR))}</pre></details>
    <div id="vf-tech-judges"></div>`;
  const techDrawerAnchor = techDrawer;

  // 分步讲解渲染（主证明 / 多证法 Tab 共用）
  const renderStepList = (host, steps) => {
    steps.forEach((s, i) => {
      const after = s.after || '';
      const before = s.before || '';
      const d = el('details', { class: 'step-detail' });
      // 序号统一按数组下标 i+1 递增（不依赖后端 index 字段）；内部条目用 <ol> 自动编号，
      // 「变换前」为空时不渲染该项，后续条目自然顺延，不会出现 2. → 4. 的跳号。
      d.innerHTML = `<summary><span class="step-no">${i + 1}</span>${esc(s.tactic)} · ${esc((s.lemma || '').split('（')[0])}</summary>
        <div class="step-body" style="margin-top:8px">
          <ol class="step-list">
            <li><b>tactic</b> <code>${esc(s.tactic)}</code></li>
            <li><b>引理</b> ${esc(s.lemma || '')}${s.lemma_condition ? '，条件：' + esc(s.lemma_condition) : ''}</li>
            ${before ? `<li><b>变换前</b>${display(before)}</li>` : ''}
            ${after ? `<li><b>变换后</b>${display(after)}</li>` : ''}
            <li><b>方向检查</b> ${s.direction === 'equivalence' ? '等价变形，方向未反转' : '单向放缩'}${s.reversed ? '（方向已反转，注意复核）' : ''}</li>
            <li><b>等号条件</b> ${esc(s.equality_case || '见结论')}</li>
          </ol>
          ${s.equivalence_reason ? `<div class="cert"><b>理由：</b>${esc(s.equivalence_reason)}</div>` : ''}
          <div class="row" style="margin-top:8px"><button class="btn sm ghost copy-step">复制本步 LaTeX</button><button class="btn sm ghost why-step">为什么成立？</button></div>
          <div class="lemma-drawer" style="display:none"></div>
        </div>`;
      d.querySelector('.copy-step').addEventListener('click', () => copyText((before ? before + '\n' : '') + after, 'LaTeX'));
      const idM = (s.lemma || '').match(/L\d{3}/);
      const why = d.querySelector('.why-step'), drawer = d.querySelector('.lemma-drawer');
      if (idM && LEMMA_INFO[idM[0]]) {
        const info = LEMMA_INFO[idM[0]];
        drawer.innerHTML = `<div class="cert"><b>${esc(idM[0])} · ${esc(info.name)}</b><div style="margin-top:4px"><b>定理：</b>${esc(info.stmt)}</div><div><b>适用条件：</b>${esc(info.cond)}</div><div><b>失效边界：</b>${esc(info.fail)}</div></div>`;
        why.addEventListener('click', () => { drawer.style.display = drawer.style.display === 'none' ? 'block' : 'none'; });
      } else why.disabled = true;
      host.appendChild(d);
    });
  };
  if ((res.steps || []).length) {
    const alts = Array.isArray(res.alternatives) ? res.alternatives.filter(a => a && Array.isArray(a.steps) && a.steps.length) : [];
    const proofs = [{ label: '主证明', steps: res.steps }, ...alts];
    const box = el('div', { class: 'card' });
    box.innerHTML = `<div class="hint" style="margin:0 0 8px">分步讲解 · 每步六项，可折叠、可单独复制 LaTeX${proofs.length > 1 ? ' · 多证法可切换' : ''}</div>`;
    if (proofs.length > 1) {
      const tabs = el('div', { class: 'row', style: 'flex-wrap:wrap;gap:6px;margin-bottom:10px' });
      const body = el('div');
      const btns = proofs.map((p, pi) => {
        const b = el('button', { class: 'btn sm' + (pi === 0 ? '' : ' ghost') }, `${p.label} · ${p.steps.length} 步`);
        b.addEventListener('click', () => {
          btns.forEach((x, xi) => x.classList.toggle('ghost', xi !== pi));
          body.innerHTML = '';
          renderStepList(body, proofs[pi].steps);
          renderMath(body);
        });
        tabs.appendChild(b);
        return b;
      });
      box.appendChild(tabs);
      box.appendChild(body);
      renderStepList(body, proofs[0].steps);
    } else {
      const body = el('div');
      renderStepList(body, res.steps);
      box.appendChild(body);
    }
    out.appendChild(box);
  }

  // 三元齐次结果：单纯形热力图 + 机检导出（SymPy / Lean 4）
  const hv = (ir.vars || []).length === 3 ? ir.vars : null;
  if (hv && ir.goal) {
    mountSimplexPanel(out, { expr: ir.goal, vars: hv, title: '单纯形热力图（仅直观示意，不构成数学证明）' });
  }
  if (res.status === 'proved') {
    const cert = exportCertificate(res);
    if (cert.ok) {
      const cb = el('div', { class: 'card' });
      cb.innerHTML = `<div class="hint" style="margin:0 0 8px">机检导出 · 把本站证书交给外部工具复核（脚本由本地精确证书生成）</div>
        <div class="row"><button class="btn sm ghost" id="vf-dl-json">下载结构化证书 (.json)</button><button class="btn sm ghost" id="vf-copy-sympy">复制 SymPy 核验脚本</button><button class="btn sm ghost" id="vf-copy-lean">复制 Lean 4 片段</button></div>
        <pre style="margin-top:10px;max-height:220px;overflow:auto">${esc(cert.sympy)}</pre>`;
      cb.querySelector('#vf-dl-json').addEventListener('click', () => downloadCertJson({
        input: { raw: res.src || (ir && ir.goal) || '', constraints: res._constraints || [], domain: (ir && ir.domain) || 'R_+' },
        status: 'PROVED', method: res.source || 'local', cert: res.cert || null, steps: res.steps || []
      }, 'inequality_cert'));
      cb.querySelector('#vf-copy-sympy').addEventListener('click', () => copyText(cert.sympy, 'SymPy 脚本'));
      cb.querySelector('#vf-copy-lean').addEventListener('click', () => copyText(cert.lean, 'Lean 4 片段'));
      out.appendChild(cb);
    }
  }

  if (res.counterexample) {
    const ce = res.counterexample; let txt = '';
    if (ce.constant) txt = `常数差 LHS − RHS ≈ ${esc(String(ce.value))}，与所证方向相反。`;
    else if (ce.pointQ && ce.exact) {
      const vars = ce.vars || ir.vars || [];
      txt = '取 ' + vars.map((v, i) => `${esc(v)} = ${esc(ce.pointQ[i])}`).join('，') + `，LHS − RHS = ${esc(ce.valueQ)} < 0。已通过精确有理代入复核，且精确满足全部约束。`;
    } else if (ce.point) txt = '取 ' + (ce.vars || ir.vars || []).map((v, i) => `${esc(v)} = ${esc(String(ce.point[i]))}`).join('，') + `，LHS − RHS ≈ ${esc(String(ce.value))} < 0。该点代入即可复核。`;
    else txt = esc(String(ce.text || ''));
    out.appendChild(el('div', { class: 'ce-box' }, `<b>${ce.exact ? '找到精确反例' : '找到数值反例'}</b><div class="ce-detail">${txt}</div>`));
  }

  if ((res.judges || []).length) {
    const JUDGE_CN = {
      final_answer: '结论一致性', toy_case: '拒绝特值推断',
      logical_gap: '推理完整性', numerical_approximation: '精确数值核验',
      numerical_computation: '恒等式复核'
    };
    const vd = v => v === 'pass'
      ? '<span class="tag" style="color:var(--ok);margin:0">通过</span>'
      : v === 'fail'
        ? '<span class="tag" style="color:var(--bad);margin:0">未通过</span>'
        : '<span class="tag" style="margin:0">未触发</span>';
    const allPass = res.judges.every(j => j.verdict === 'pass');
    const jHost = techDrawerAnchor.querySelector('#vf-tech-judges');
    if (jHost) {
      jHost.innerHTML = `<div class="hint" style="margin:12px 0 6px">结论可靠性检查 · ${allPass ? '全部通过' : '部分未触发或待补全（不草率下结论）'}</div>
        <div class="mobile-card-list">${res.judges.map(j => `
          <div class="mc-item">
            <div class="mc-head"><b>${esc(JUDGE_CN[j.judge] || j.judge)}</b>${vd(j.verdict)}</div>
            <div class="mc-body">${esc(j.evidence || '')}${j.suggestion ? '（建议：' + esc(j.suggestion) + '）' : ''}</div>
          </div>`).join('')}</div>`;
    }
  }
  out.appendChild(techDrawerAnchor);

  // ---------- 可选 BYOK：L4 兜底 / AI 润色（仅在已配置时出现） ----------
  const aiCfg = loadBYOK();
  const problem = res._problem || { raw: res.src || (ir && ir.goal) || '', constraints: res._constraints || [], vars: (ir && ir.vars) || [], domain: ir && ir.domain, goalExpr: ir && ir.goal, ir };
  if (byokReady(aiCfg) && (res.status === 'proved' || res.status === 'unsolved')) {
    const aiBox = el('div', { class: 'card ai-l4' });
    const head = el('div', { class: 'hint' }, res.status === 'proved'
      ? 'AI 润色（可选）：把已核验证书转写为竞赛题解。文字仅作展示，不改变结论。'
      : '本地符号引擎与远端 Triple-SOS 均未闭合。可调用 BYOK 模型提出换元/放缩候选（L4），候选先经代码硬核验，再由符号引擎判定。');
    head.style.margin = '0 0 8px';
    aiBox.appendChild(head);
    const body = el('div');
    aiBox.appendChild(body);
    if (res.status === 'unsolved') {
      if ((ir && ir.task_class) === 'A' && problem.vars.length) {
        const btn = el('button', { class: 'btn sm' }, '尝试 AI 辅助换元/放缩');
        btn.addEventListener('click', async () => {
          btn.disabled = true;
          body.innerHTML = '<div class="status mono">L4 运行中：rewrite → 代码等价性/反例筛查 → rank → 符号引擎精确闭合…</div>';
          try { renderL4Result(body, await runLLMFallback(problem, aiCfg, {})); }
          catch (e) { body.innerHTML = `<div class="status bad">${esc(e.message)}</div>`; }
          btn.disabled = false;
        });
        aiBox.insertBefore(btn, body);
      } else {
        aiBox.appendChild(el('div', { class: 'hint' }, '当前题目不在 A 类多元代数范围内，L4 不适用。'));
      }
    } else {
      const btn = el('button', { class: 'btn sm' }, 'AI 润色为竞赛题解');
      btn.addEventListener('click', async () => {
        btn.disabled = true;
        body.innerHTML = '<div class="status mono">正在把已核验证书转写为竞赛题解…</div>';
        const ex = await explainProof(problem, res, aiCfg, {});
        body.innerHTML = `<div class="hint" style="margin:0 0 8px">${esc(ex.note)}${ex.error ? ' · ' + esc(ex.error) : ''}</div><div class="ai-answer" style="white-space:pre-wrap;line-height:1.7">${esc(ex.text)}</div>`;
        renderMath(body);
        btn.disabled = false;
      });
      aiBox.insertBefore(btn, body);
    }
    out.appendChild(aiBox);
  }

  const last = el('div', { class: 'card' });
  last.innerHTML = `<details><summary>讲解文本与原始结果（可复制）</summary>
    <pre id="vf-explain">${esc(res.explanation || '')}</pre>
    <div class="row" style="margin-top:8px"><button class="btn sm ghost" id="vf-copy-explain">复制讲解</button><button class="btn sm ghost" id="vf-copy-json">复制完整 JSON</button></div>
    <pre id="vf-json" style="display:none">${esc(safeJson(res))}</pre></details>`;
  out.appendChild(last);
  $('#vf-copy-explain', last).addEventListener('click', () => copyText(res.explanation || '', '讲解'));
  $('#vf-copy-json', last).addEventListener('click', () => copyText(safeJson(res), 'JSON'));
  renderMath(out);
}

// ---------- AI 润色卡片（任意已证明结果都可挂载；文字仅展示，不改结论） ----------
function mountAIPolish(out, problem, proofLike) {
  const cfg = loadBYOK();
  if (!byokReady(cfg)) return;
  const card = el('div', { class: 'card ai-l4' });
  const head = el('div', { class: 'hint' }, 'AI 润色（可选）：把已核验证书转写为竞赛题解，开头会标注“由已核验证书转写”。文字仅作展示，不改变结论。');
  head.style.margin = '0 0 8px';
  card.appendChild(head);
  const btn = el('button', { class: 'btn sm' }, 'AI 润色为竞赛题解');
  const body = el('div');
  btn.addEventListener('click', async () => {
    btn.disabled = true;
    body.innerHTML = '<div class="status mono">正在把已核验证书转写为竞赛题解…</div>';
    const ex = await explainProof(problem, proofLike, cfg, {});
    body.innerHTML = `<div class="hint" style="margin:0 0 8px">${esc(ex.note)}${ex.error ? ' · ' + esc(ex.error) : ''}</div><div class="ai-answer" style="white-space:pre-wrap;line-height:1.7">${esc(ex.text)}</div>`;
    renderMath(body);
    btn.disabled = false;
  });
  card.appendChild(btn); card.appendChild(body); out.appendChild(card);
}

// ---------- L4 结果渲染（信任边界：只有符号引擎闭合才显示已证明） ----------
function renderL4Result(container, r) {
  container.innerHTML = '';
  if (r.status === 'proved') {
    container.appendChild(el('div', { class: 'status ok' }, `<span>✓ L4 已证明</span><span class="mono">符号引擎闭合：${esc((r.proof && r.proof.method) || 'exact')} · ${r.elapsed || 0} ms</span>`));
    container.appendChild(el('div', { class: 'note' }, `候选：${esc((r.candidate && r.candidate.subgoal) || '')}（${r.candidate && r.candidate.direction === 'equivalent' ? '等价换元' : '单向放缩'}）· ${esc(r.trust || '')}`));
    if ((r.steps || []).length) {
      const box = el('div');
      box.innerHTML = r.steps.map(s => `<div class="step"><div class="txt"><b>#${s.index} ${esc(s.tactic)}</b> · ${esc(s.lemma || '')}</div>${s.after ? display(s.after) : ''}<div class="cert">${esc(s.equivalence_reason || '')}</div></div>`).join('');
      container.appendChild(box);
      renderMath(box);
    }
  } else {
    container.appendChild(el('div', { class: 'status' }, `<span>? L4 未闭合 · unsolved</span><span class="mono">${esc(r.message || '')}</span>`));
  }
  const det = el('details', { class: 'step-detail' });
  det.innerHTML = `<summary>L4 候选 / 硬核验 / rank / 符号尝试（通过 ${(r.candidates || []).length}，淘汰 ${(r.rejected || []).length}）</summary>
    ${(r.candidates || []).length ? `<table><tr><th>#</th><th>子目标</th><th>方向</th><th>硬核验采样</th></tr>${r.candidates.map(c => `<tr><td>${esc(String(c.id))}</td><td><code>${esc(c.subgoal)}</code></td><td>${esc(c.direction)}</td><td>${c.screen ? c.screen.checked : '—'}</td></tr>`).join('')}</table>` : ''}
    ${(r.rejected || []).length ? `<div class="hint" style="margin-top:8px">被代码硬核验淘汰：</div><table><tr><th>#</th><th>子目标</th><th>原因</th></tr>${r.rejected.map(x => `<tr><td>${esc(String(x.id || '—'))}</td><td><code>${esc(x.subgoal || '—')}</code></td><td>${esc(x.reason)}</td></tr>`).join('')}</table>` : ''}
    ${(r.tried || []).length ? `<div class="hint" style="margin-top:8px">Top-2 符号引擎尝试（rank 来源：${esc(r.rankSource || 'llm')}）：</div><table><tr><th>#</th><th>子目标</th><th>结果</th><th>方法 / 错误</th></tr>${r.tried.map(t => `<tr><td>${esc(String(t.id))}</td><td><code>${esc(t.subgoal)}</code></td><td>${t.ok ? '✓ 闭合' : '✗ 未闭合'}</td><td>${esc(t.method || t.error || '')}</td></tr>`).join('')}</table>` : ''}`;
  container.appendChild(det);
}

// ---------- Resources ----------
function pageResources() {
  main.innerHTML = `<h1>Resources · 工具与资料</h1>
  <p class="lead">汇总不等式证明核心文献出处（Dalzell / Backhouse / Lucas 非负积分谱系、uvw、SOS、Bernstein、Sturm、Ravi）与外部参考工具；本站所有核心证明均在本地运行，不向外部站点发送输入。</p>
  ${RESOURCES.map(g => `<h2>${esc(g.cat)}</h2><div class="card"><table><tr><th style="width:32%">工具</th><th>用途</th><th style="width:90px">链接</th></tr>
    ${g.items.map(it => `<tr><td>${esc(it.name)}</td><td>${esc(it.desc)}</td><td><a href="${esc(safeUrl(it.url))}" target="_blank" rel="noopener noreferrer">访问 ↗</a></td></tr>`).join('')}</table></div>`).join('')}`;
}

// ---------- Triples ----------
function pageTriples(params = new URLSearchParams()) {
  const starterEx = TRIPLES_EXAMPLES.slice(0, 4);
  const moreEx = TRIPLES_EXAMPLES.slice(4);
  main.innerHTML = `
  <div class="eyebrow">平方和与多元不等式工作台</div>
  <h1>Triples · 多元不等式</h1>
  <p class="hero-lead">输入一道多元不等式，可选填等式条件，本地自动完成配凑证明或寻找精确反例。</p>

  <div class="card">
    <div class="section-head"><b>定义问题</b><span class="section-tag">01 / 输入命题</span></div>
    <div class="field-label">数学表达式<span>支持不等号 &gt;= / &lt;= / =</span></div>
    <textarea id="inp" rows="2" spellcheck="false" placeholder="例如：a^2 + b^2 + c^2 >= a*b + b*c + c*a">a^3+b^3+c^3+3abc >= a*(b^2+c^2)+b*(c^2+a^2)+c*(a^2+b^2)</textarea>
    <div id="tr-preview" class="formula" style="margin-top:6px;overflow-x:auto"></div>
    <div id="tr-syntax" class="hint" style="display:none"></div>

    <div class="field-label">约束条件<span>可选，留空默认变量非负</span></div>
    <input type="text" id="cond" placeholder="例如：a+b+c=3 或 a*b*c=1">

    <button class="btn btn-block" id="run" style="margin-top:14px">开始证明 →</button>
    <div class="row" style="margin-top:10px;justify-content:space-between">
      <button class="btn sm ghost" id="tr-share">复制题目链接</button>
      <span class="hint" style="margin:0">支持直接粘贴 LaTeX（如 \\frac、\\sum_{cyc}）</span>
    </div>

    <div class="examples" style="margin-top:12px">
      ${starterEx.map((e, i) => `<span class="chip" title="${esc(e.tag)}" data-ex="${i}">${esc(e.src)}${e.cond ? ' （' + esc(e.cond) + '）' : ''}</span>`).join('')}
    </div>
    ${moreEx.length ? `<details class="ex-group"><summary>展开更多经典示例（${moreEx.length} 道）</summary><div class="examples">${moreEx.map((e, i) => `<span class="chip" title="${esc(e.tag)}" data-ex="${i + 4}">${esc(e.src)}${e.cond ? ' （' + esc(e.cond) + '）' : ''}</span>`).join('')}</div></details>` : ''}
  </div>

  <div class="card" id="tr-result-card">
    <div class="section-head"><b>证明过程</b><span class="section-tag">02 / 证明结果</span></div>
    <div id="out" class="result" style="margin-top:0">
      <div class="empty-result"><div class="empty-sigma">Σ</div><div><b>每个证明都从一个问题开始</b><span>输入不等式或点击上方示例，证明步骤会显示在这里。</span></div></div>
    </div>
  </div>

  <div class="quick-ref">
    <div class="eyebrow">快速语法参考</div>
    <h3 style="margin:2px 0 4px;font-size:17px">只需几条简单写法</h3>
    <p style="margin:0;font-size:13px;color:var(--fg3)">无需安装软件，所有计算都在你的浏览器本地完成。</p>
    <div class="syntax-list">
      <div class="syntax-row"><code>a*b</code><span>显式写出乘号（如 <code>3*a*b*c</code>）</span></div>
      <div class="syntax-row"><code>a^2</code><span>使用 <code>^</code> 表示幂次，分数幂写 <code>a^(1/2)</code></span></div>
      <div class="syntax-row"><code>(a+b)</code><span>用圆括号明确分组与分母范围</span></div>
      <div class="syntax-row"><code>sqrt(x)</code><span>根号支持 <code>sqrt(...)</code> 与 <code>cbrt(...)</code></span></div>
    </div>
    ${renderMethodBoundary(['uvw', 'bernstein', 'sos'])}
    <div class="starter-cta" id="tr-starter">
      <div><small>不知道从哪开始？</small><b>试试舒尔不等式（Schur）</b></div>
      <span style="color:var(--acc);font-size:16px">→</span>
    </div>
  </div>`;
  const inp = $('#inp'), cond = $('#cond'), out = $('#out');
  let controller = null;
  const preview = () => {
    const raw = inp.value.trim(), pv = $('#tr-preview'), sy = $('#tr-syntax');
    if (!pv || !sy) return;
    if (!raw) { pv.innerHTML = ''; sy.style.display = 'none'; return; }
    const src = normalizeInput(raw);
    const chk = syntaxCheck(src, 'poly');
    if (!chk.ok) {
      const pos = Math.max(0, Math.min(src.length, chk.pos || 0));
      sy.style.display = 'block';
      sy.innerHTML = `<span style="color:var(--bad)">⚠ 语法：${esc(chk.error)}（位置 ${pos + 1}）</span><pre class="err-src">${esc(src.slice(0, pos))}<mark>${esc(src.slice(pos, pos + 1) || ' ')}</mark>${esc(src.slice(pos + 1))}\n${' '.repeat(Math.min(pos, 200))}^</pre>`;
      pv.innerHTML = `<code>${esc(src)}</code>`;
    } else {
      sy.style.display = 'none';
      pv.innerHTML = display(asciiToLatex(src));
      renderMath(pv);
    }
  };
  const go = async () => {
    const src = normalizeInput(inp.value.trim()); if (!src) return;
    if (controller) controller.abort();
    controller = makeAbortController();
    const panel = mountProgress(out, () => { if (controller) controller.abort(); });
    panel.setStage('parse');
    const t0 = performance.now();
    let res;
    try {
      res = await runInWorker('algebraic', { src, opts: { condition: normalizeInput(cond.value.trim()) } }, { onStage: panel.setStage, signal: controller.signal });
    } catch (e) {
      if (e.name === 'AbortError') { out.innerHTML = '<div class="status">计算已中止：Worker 已终止，下一次运行会重建干净实例。</div>'; controller = null; return; }
      res = { error: e.message };
    }
    controller = null;
    res.ms = res.cached ? 0 : Math.round(performance.now() - t0); res.src = src;
    renderSymmetric(out, res, 'uvw 归约', { route: 'triples', payload: { src, cond: cond.value.trim() } });
  };
  $('#run').addEventListener('click', go);
  $('#tr-share').addEventListener('click', () => {
    const p = new URLSearchParams(); p.set('src', inp.value.trim()); p.set('cond', cond.value.trim());
    copyText(location.origin + location.pathname + '#/triples?' + p.toString(), '分享链接');
  });
  inp.addEventListener('input', preview);
  inp.addEventListener('keydown', (e) => { if (e.key === 'Enter' && !e.shiftKey) { e.preventDefault(); go(); } });
  document.querySelectorAll('[data-ex]').forEach(c => c.addEventListener('click', () => { const e = TRIPLES_EXAMPLES[+c.dataset.ex]; inp.value = e.src; cond.value = e.cond; preview(); go(); }));
  const starterBtn = $('#tr-starter');
  if (starterBtn) starterBtn.addEventListener('click', () => { inp.value = 'a^3+b^3+c^3+3*a*b*c >= a*(b^2+c^2)+b*(c^2+a^2)+c*(a^2+b^2)'; cond.value = ''; preview(); go(); });
  if (params.get('src')) { inp.value = String(params.get('src')).slice(0, 4000); if (params.get('cond') !== null) cond.value = String(params.get('cond')).slice(0, 1000); }
  warmup();
  preview(); go();
}
function pageGeometry() {
  const starterGeo = GEOMETRY_EXAMPLES.slice(0, 4);
  const moreGeo = GEOMETRY_EXAMPLES.slice(4);
  main.innerHTML = `
  <div class="eyebrow">三角形三边不等式工作台</div>
  <h1>Geometry · 三角形不等式</h1>
  <p class="hero-lead">默认 $a,b,c$ 为三角形的三条边（自动附加两边之和大于第三边），通过 Ravi 代换化为正实数后精确证明。<b>注意：</b>一般正实数命题请使用「Triples 多元」或「统一证明台」，切勿误套三角形条件。</p>
  <div class="card">
    <div class="section-head"><b>定义问题</b><span class="section-tag">01 / 输入命题</span></div>
    <div class="field-label">三角形不等式<span>变量请使用 a、b、c</span></div>
    <textarea id="inp" rows="2" spellcheck="false" placeholder="例如：(a+b-c)(b+c-a)(c+a-b) <= a*b*c">(a+b-c)(b+c-a)(c+a-b) <= abc</textarea>
    <button class="btn btn-block" id="run" style="margin-top:14px">开始证明 →</button>
    <div class="examples" style="margin-top:12px">${starterGeo.map((e, i) => `<span class="chip" title="${esc(e.tag)}" data-ex="${i}">${esc(e.src)}</span>`).join('')}</div>
    ${moreGeo.length ? `<details class="ex-group"><summary>展开更多三角形例题（${moreGeo.length} 道）</summary><div class="examples">${moreGeo.map((e, i) => `<span class="chip" title="${esc(e.tag)}" data-ex="${i + 4}">${esc(e.src)}</span>`).join('')}</div></details>` : ''}
    ${renderMethodBoundary(['ravi', 'uvw', 'sos'])}
  </div>
  <div class="card">
    <div class="section-head"><b>证明过程</b><span class="section-tag">02 / 证明结果</span></div>
    <div id="out" class="result" style="margin-top:0"></div>
  </div>`;
  const inp = $('#inp'), out = $('#out');
  let controller = null;
  const go = async () => {
    const src = normalizeInput(inp.value.trim()); if (!src) return;
    if (controller) controller.abort();
    controller = makeAbortController();
    const panel = mountProgress(out, () => { if (controller) controller.abort(); });
    panel.setStage('parse');
    const t0 = performance.now();
    let res;
    try {
      res = await runInWorker('geometry', { src }, { onStage: panel.setStage, signal: controller.signal });
    } catch (e) {
      if (e.name === 'AbortError') { out.innerHTML = '<div class="status">计算已中止。</div>'; controller = null; return; }
      res = { error: e.message };
    }
    controller = null;
    res.ms = res.cached ? 0 : Math.round(performance.now() - t0); res.src = src;
    renderSymmetric(out, res, 'Ravi 代换 + uvw', { route: 'verify', payload: { src } });
  };
  $('#run').addEventListener('click', go);
  inp.addEventListener('keydown', (e) => { if (e.key === 'Enter' && !e.shiftKey) { e.preventDefault(); go(); } });
  document.querySelectorAll('[data-ex]').forEach(c => c.addEventListener('click', () => { inp.value = GEOMETRY_EXAMPLES[+c.dataset.ex].src; go(); }));
  go();
}
function renderSymmetric(out, res, method, share = {}) {
  out.innerHTML = '';
  if (res.error) { out.appendChild(el('div', { class: 'status bad' }, `<span>未能证明</span><span class="mono">${esc(res.error)}</span>`)); return; }
  if (res.method === 'const') { out.appendChild(el('div', { class: 'status ok' }, `<span>✓ 已证明</span><span class="mono">化简后为非负常数</span>`)); return; }
  const METHOD_CN = {
    amgm: '均值不等式（AM-GM）', sos: '平方和分解（SOS）', uvw: 'uvw 降维归约',
    'uvw-vertex': 'uvw 端点检验', 'uvw-2var': 'uvw 二元化简',
    'ravi-uvw': '三角形 Ravi 代换 + uvw', 'ravi-amgm': '三角形 Ravi 代换 + AM-GM', 'ravi-coeff': '三角形 Ravi 代换',
    titu: '分式柯西（Titu 引理）', 'standard-sos-schur': '标准差分平方和（S.O.S）',
    'sos-cyclic-beautified': '轮换平方和配方', 'pqr-cone': 'pqr 锥不等式',
    'buffalo-way-cyclic': '轮换差量法', 'rational-tangent': '有理切线法',
    'rat-tangent': '有理切线法', 'multiplier-sos': '乘子平方和',
    'eq-homogenize': '等式齐次化', 'abc=1': '乘积归一有理代换'
  };
  const shown = METHOD_CN[res.method] || method || '符号精确证明';
  const safePolyTex = (res.polyLatex && res.polyLatex !== 'undefined')
    ? (hasRelation(res.polyLatex) ? res.polyLatex : res.polyLatex + ' \\ge 0')
    : asciiToLatex(res.src || '');
  out.appendChild(el('div', { class: 'status ok' }, `<span>✓ 已证明</span><span class="mono">${esc(shown)} · ${res.ms} ms</span>`));
  if (res.method === 'amgm') out.appendChild(el('div', { class: 'note' }, '成立条件：各变量非负（均值型不等式的常用前提）。'));
  if (res.method === 'sos') out.appendChild(el('div', { class: 'note' }, '成立条件：全体实数均成立（每个平方项都非负）。'));
  const c0 = el('div', { class: 'card', style: 'background:var(--bg)' });
  c0.innerHTML = `${res.condLatex ? `<div class="hint" style="margin:0 0 6px">已知条件：${inline(res.condLatex)}</div>` : ''}${display(safePolyTex || '\\text{目标命题}')}`;
  out.appendChild(c0);
  const steps = el('div', { class: 'steps' });
  (res.steps || []).forEach((st, si) => {
    const sNode = el('div', { class: 'step' });
    const sTitle = (st && st.title && st.title !== 'undefined') ? st.title : (st && st.lemma ? String(st.lemma).split('（')[0] : `第 ${si + 1} 步`);
    const sText = (st && st.text && st.text !== 'undefined') ? st.text : '';
    const sLatex = (st && st.latex && st.latex !== 'undefined') ? st.latex : '';
    const sWhy = (st && st.why && st.why !== 'undefined') ? st.why : '';
    sNode.innerHTML = `<div class="step-head-row"><b class="step-title" style="margin:0">${esc(sTitle)}</b>${sLatex ? `<button type="button" class="step-copy-btn">复制本步</button>` : ''}</div>${sText ? `<div class="txt">${esc(sText)}</div>` : ''}${sLatex ? display(texSafeCJK(sLatex)) : ''}${sWhy ? `<div class="cert"><b>说明：</b>${esc(sWhy)}</div>` : ''}${st && st.cert && st.cert !== sLatex ? `<div class="cert">即 ${inline(texSafeCJK(st.cert))}</div>` : ''}`;
    const cpBtn = sNode.querySelector('.step-copy-btn');
    if (cpBtn) cpBtn.addEventListener('click', () => copyText(sLatex, '本步 LaTeX'));
    steps.appendChild(sNode);
  });
  out.appendChild(steps);
  for (const n of (res.notes || [])) out.appendChild(el('div', { class: 'note ok' }, esc(n)));
  if (res.numeric) out.appendChild(el('div', { class: 'note ok' }, `数值验证一致：随机测试 300 组取值，未发现反例（最小值 ≈ ${res.numeric.min.toExponential(3)}）。`));
  const tex = texSafeCJK([`\\textbf{命题：} ${safePolyTex}`, ...((res.steps || []).map(st => `${st && st.text && st.text !== 'undefined' ? textWithMathToLatex(st.text) : ''} ${st && st.latex && st.latex !== 'undefined' ? (hasRelation(st.latex) ? st.latex : st.latex + ' \\ge 0') : ''}`))].filter(Boolean).join('\n\n')).replace(/\\\\/g, '\n');
  // 三元齐次式：单纯形热力图（含取等点星标 / 反例区）
  const hv = (res.vars || []).length === 3 ? res.vars : null;
  if (hv) mountSimplexPanel(out, { expr: res.src || res.polyLatex || '', vars: hv, title: '单纯形热力图（仅直观示意，不构成数学证明）' });
  // 引理追问抽屉：按 L00x 显示定理陈述 / 条件 / 失效反例
  const lemmaBox = el('div', { class: 'card' });
  const lemmaSet = [...new Set((res.steps || []).map(s => (s.lemma || '').match(/L\d{3}/)).filter(Boolean).map(m => m[0]))];
  if (lemmaSet.length) {
    lemmaBox.innerHTML = '<div class="hint" style="margin:0 0 6px">为什么成立 · 引理卡片（点击展开定理陈述 / 条件 / 失效反例）</div>';
    lemmaSet.forEach(id => {
      const d = el('details', { class: 'lemma-drawer' });
      const info = LEMMA_INFO[id] || { name: '引理', stmt: '见证明步骤。', cond: '见步骤条件。', fail: '条件不满足时可能失效。' };
      d.innerHTML = `<summary><b>${id}</b> ${esc(info.name)}</summary><div class="txt">${esc(info.stmt)}</div><div class="txt">条件：${esc(info.cond)}</div><div class="txt">失效反例：${esc(info.fail)}</div>`;
      lemmaBox.appendChild(d);
    });
    out.appendChild(lemmaBox);
  }
  const bar = el('div', { class: 'row', style: 'margin-top:12px' });
  bar.innerHTML = `<button class="btn sm ghost" id="rs-copy">复制 LaTeX</button><button class="btn sm ghost" id="rs-json">下载证书 (.json)</button><button class="btn sm ghost" id="rs-share">复制题目链接</button>`;
  bar.querySelector('#rs-copy').addEventListener('click', () => copyText(tex, 'LaTeX'));
  bar.querySelector('#rs-json').addEventListener('click', () => downloadCertJson({
    input: { raw: res.src || '', cond: (share.payload && share.payload.cond) || '', vars: res.vars || [] },
    status: 'PROVED', method: res.method || method, cert: res.cert || null, steps: res.steps || []
  }, 'inequality_cert'));
  bar.querySelector('#rs-share').addEventListener('click', () => {
    let hash;
    if (share.route === 'triples') {
      const p = new URLSearchParams(); p.set('src', (share.payload && share.payload.src) || res.src || ''); p.set('cond', (share.payload && share.payload.cond) || '');
      hash = '#/triples?' + p.toString();
    } else {
      hash = buildVerifyHash({ src: res.src || '' });
    }
    copyText(location.origin + location.pathname + hash, '题目链接');
  });
  out.appendChild(bar);
  mountAIPolish(out, { raw: res.src || '', vars: res.vars || ['a', 'b', 'c'], constraints: [], domain: 'R_+' }, {
    status: 'proved', src: res.src, source: res.method || method,
    steps: (res.steps || []).map(st => ({ tactic: 'rewrite', lemma: st.lemma || '', after: st.latex || st.text || '', equivalence_reason: st.title || '' }))
  });
  renderMath(out);
}
// 引理卡片库（供「为什么成立」抽屉）
const LEMMA_INFO = {
  L001: { name: 'SOS 平方和分解', stmt: '若 P=Σ dᵢ Qᵢ² 且 dᵢ≥0，则 P≥0 对所有实数成立。', cond: '多项式可写成非负系数平方和（可用精确有理 LDLᵀ 分解验证）。', fail: 'Motzkin 型非负多项式不是多项式 SOS，此时该分解不存在。' },
  L002: { name: '加权 AM-GM', stmt: '正数加权几何平均 ≤ 加权算术平均：Σwᵢxᵢ ≥ Πxᵢ^{wᵢ}（Σwᵢ=1）。', cond: '变量非负、权重非负且指数平衡。', fail: '变量可为负时几何平均无意义（如 a+b≥2√(ab) 需 a,b≥0）。' },
  L003: { name: 'uvw / pqr 归约', stmt: '对称齐次式固定 p 后关于 r 至多一次或凹时，最小值在两变量相等处取得。', cond: '多项式完全对称，F 关于 r 的次数 ≤2 且单调/凹凸可判定。', fail: 'F 关于 r 既不凹也不凸时，最值可能在内部三点不等处，归约失效。' },
  L004: { name: '注意力积分表示', stmt: '常数差写成定积分，被积函数在区间上逐因子非负则积分非负。', cond: '被积函数在积分区间非负。', fail: '被积函数在区间内变号时积分符号不确定。' },
  L005: { name: 'Bernstein / Sturm 证书', stmt: '单变量多项式在 [0,1] 的 Bernstein 基系数全非负则非负；Sturm 序列可判定根数。', cond: '区间紧、次数有限、系数精确。', fail: '仅凭若干采样点非负不能代替 Bernstein 系数全非负。' },
  L006: { name: 'Ravi 代换', stmt: '三角形三边可写 a=y+z, b=z+x, c=x+y（x,y,z>0）。', cond: 'a,b,c 满足严格三角不等式。', fail: '不能构成三角形时 y,z 等出现负值，代换不成立。' },
  L007: { name: 'Buffalo Way', stmt: '对称/轮换齐次式不妨设变量有序，作差量代换 b=a+u, c=a+u+v（u,v≥0）后逐分支证非负。', cond: '三元齐次、变量非负。', fail: '变量可为负时排序假设无意义。' },
  L008: { name: '切线法', stmt: '若 g 凸，则 g(x)≥g(x₀)+g′(x₀)(x−x₀)；对可分离和逐项作切线相加。', cond: 'g 在均值点附近凸（本站用一阶切线 + Bernstein 精确验证 g−L≥0）。', fail: 'g 非凸时切线在曲线上方，放缩方向反转。' },
  L009: { name: '根式有理化代换', stmt: '令 √a=x（a=x²，x≥0）把含根式不等式化为多项式不等式。', cond: '根号内非负、代换保持等价。', fail: '忽略 x≥0 的取值域会引入伪解。' },
  L010: { name: '精确恒等核验', stmt: '把证书用 BigInt 有理多项式逐项展开，与原式系数完全比对。', cond: '证书系数为精确有理数。', fail: '仅浮点采样一致不等于恒等（存在高次微小偏差的假证书）。' },
  L011: { name: '标准 S.O.S 差分形', stmt: '三元齐次 P 可写成 S_a(b−c)²+S_b(c−a)²+S_c(a−b)²；若 S_a,S_b,S_c 逐项非负，或对称情形下 S_b≥0、S_a+S_b≥0、S_b+S_c≥0，则 P≥0。', cond: '三元齐次对称/轮换式，系数由待定系数法精确解出并逐项核验。', fail: '差分系数不满足非负配对条件时不能直接下结论，需退回通用 LDLᵀ/SOS。' },
  L012: { name: 'Titu 引理（分式柯西）', stmt: '若 B_i>0，则 Σ A_i²/B_i ≥ (Σ A_i)²/(Σ B_i)。', cond: '分母 B_i 在定义域上严格正；分式项可写成 A_i²/B_i。', fail: '分母可变号或存在负分式项时不能直接应用（放缩方向可能反转）。' },
  L013: { name: '柯西不等式（根式上界）', stmt: '对非负项有 (Σ√X_i)² ≤ n·ΣX_i，用于去掉根号。', cond: '根号内表达式非负。', fail: '根号内出现负值或放缩方向相反时失效。' },
  L014: { name: 'Hölder 不等式（分式与根式）', stmt: '柯西不等式的高次推广，可同时配平多个分式或立方根。', cond: '各项非负且分母严格为正。', fail: '权重之和不等于 1 或变量取负时失效。' },
  L015: { name: '单项式根式换元', stmt: '令 a=x²（或 x³）把纯单项式根式等价转化为多项式。', cond: '新变量满足 x,y,z ≥ 0。', fail: '遗漏非负范围会引入无关负解。' },
  L016: { name: '可分离有理切线法', stmt: '在均值点处作一阶切线，把分式求和压成线性表达式并精确验证差式非负。', cond: '变量非负且有和约束 Σx_i = k。', fail: '函数在区间上非凸/非凹时切线会穿插曲线。' },
  L017: { name: '平方和约束切线分式', stmt: '在 Σx_i² = k 上利用三次恒等式给出 x_i/(k−x_i²) 的精确线性下界。', cond: '各变量为正且满足 Σx_i² = k。', fail: '缺少平方和约束或变量取零导致分母为零时失效。' },
  L018: { name: '非负域有序放缩', stmt: '对称多项式按大小排序 a ≥ b ≥ c 后利用差分非负性闭合。', cond: '式子完全对称且变量非负。', fail: '非对称式或实数域（允许负数）不能直接排序。' },
  L019: { name: '固定 p 边界极值归约', stmt: '对称三元式固定和 p 后，由关于 r 的单调性把最值压到两变量相等的边界线上。', cond: '三元对称齐次式且变量非负。', fail: '最值落在内部三点不等处时需改用 SOS 或切线法。' },
  L020: { name: 'pqr 对称多项式换元', stmt: '把对称三元式写成 p=a+b+c、q=ab+bc+ca、r=abc 的多项式，大幅降维。', cond: '多项式关于 a,b,c 完全对称。', fail: '仅轮换但不对称的式子不能直接写成 p,q,r 多项式。' }
};

// ---------- GeoGebra ----------
// ---------- GeoGebra（官方 Apps API：deployggb.js 页内画板，命令可真正执行） ----------
let ggbScriptLoading = null;
function loadGGBScript() {
  if (window.GGBApplet) return Promise.resolve(true);
  if (ggbScriptLoading) return ggbScriptLoading;
  ggbScriptLoading = new Promise((resolve) => {
    const s = document.createElement('script'); s.src = 'https://www.geogebra.org/apps/deployggb.js';
    const timer = setTimeout(() => resolve(false), 12000);
    s.onload = () => { clearTimeout(timer); resolve(!!window.GGBApplet); };
    s.onerror = () => { clearTimeout(timer); resolve(false); };
    document.head.appendChild(s);
  });
  return ggbScriptLoading;
}
const GGB_PRESETS = [
  { label: 'π³ > 31 的被积函数', cmd: 'f(x) = x^5 (1-x)^5 (33 - 27x) e^(3x)' },
  { label: 'e > π 的被积函数', cmd: 'f(x) = x(1-x) e^x' },
  { label: 'π < 22/7 的被积函数', cmd: 'f(x) = 16 x^4 (1-x)^4 / (1+x^2)^3' },
  { label: '对称不等式取等点', cmd: 'a = Slider(0, 1, 0.01)\nb = Slider(0, 1, 0.01)\nc = 1 - a - b\nF = a^2 + b^2 + c^2 - 3(a+b+c) + 9' },
];
function pageGeoGebra() {
  main.innerHTML = `<div class="eyebrow">可视化辅助工具</div><h1>GeoGebra · 图像示意（不构成证明）</h1><p class="hero-lead">内嵌 GeoGebra 经典版画板，用于直观观察被积函数或取等点位置。<b>注意：</b>函数图像与数值采样仅作辅助观察，不构成严格数学证明。</p>
  <div class="card"><div class="row"><input type="text" id="ggcmd" placeholder="输入 GeoGebra 命令，例如 f(x) = x^2 (1-x)^2 (33 - 27x) e^(3x)" style="flex:1"><button class="btn" id="ggrun">在画板中执行</button></div>
  <div class="examples">${GGB_PRESETS.map((p, i) => `<span class="chip" data-ggb="${i}">${esc(p.label)}</span>`).join('')}</div>
  <div class="hint">每行一条命令，多条命令按顺序依次执行；画板尚未就绪时命令会暂存，就绪后自动执行。</div></div>
  <div id="ggwrap" class="gg"><div id="gg" class="gg-inner"></div><div id="ggstatus" class="gg-status">正在加载 GeoGebra 画板…</div></div>`;
  let applet = null; let ready = false; const pending = [];
  const status = (msg, bad) => { const s = $('#ggstatus'); if (!s) return; s.textContent = msg; s.classList.toggle('bad', !!bad); if (!msg) s.classList.add('hidden'); };
  const runCmd = (cmd) => {
    if (!ready || !applet) { pending.push(cmd); status('画板尚未就绪，命令已暂存…'); return; }
    try { cmd.split('\n').map(s => s.trim()).filter(Boolean).forEach(c => applet.evalCommand(c)); toast('已执行：' + cmd.split('\n')[0] + (cmd.includes('\n') ? ' …' : '')); }
    catch (e) { status('执行失败：' + e.message, true); }
  };
  const applyPending = (api) => {
    const raw = sessionStorage.getItem('ggb-pending'); if (!raw) return;
    sessionStorage.removeItem('ggb-pending');
    let pend; try { pend = JSON.parse(raw); } catch (e) { return; }
    api.evalCommand(pend.cmd);
    const [a0, b0] = pend.range; const w = b0 - a0; const ymax = Math.max(pend.ymax, 1e-12) * 1.25;
    try { api.setCoordSystem(a0 - 0.06 * w, b0 + 0.06 * w, -0.12 * ymax, ymax); } catch (e) { /* 旧版本无此方法 */ }
    const cmdBox = $('#ggcmd'); if (cmdBox) cmdBox.value = pend.cmd;
    setTimeout(() => { if (!api.exists || api.exists('f')) toast('已绘出来自「注意力积分」的被积函数 f(x)'); else status('GeoGebra 未能解析该函数，请在画板中手动输入', true); }, 600);
  };
  $('#ggrun').addEventListener('click', () => { const c = $('#ggcmd').value.trim(); if (c) runCmd(c); });
  $('#ggcmd').addEventListener('keydown', (e) => { if (e.key === 'Enter') { const c = $('#ggcmd').value.trim(); if (c) runCmd(c); } });
  document.querySelectorAll('[data-ggb]').forEach(c => c.addEventListener('click', () => { const p = GGB_PRESETS[+c.dataset.ggb]; $('#ggcmd').value = p.cmd; runCmd(p.cmd); }));
  loadGGBScript().then((ok) => {
    const wrap = $('#ggwrap');
    if (!wrap) return; // 用户已切换页面
    if (!ok) {
      wrap.innerHTML = '<iframe class="gg-fallback" src="https://www.geogebra.org/classic" title="GeoGebra Classic"></iframe>';
      status('脚本未能加载，已改为嵌入 GeoGebra 在线版（命令需在画布内直接输入）。', true); return;
    }
    const w = Math.max(320, Math.min(1200, (wrap.clientWidth || 900) - 2));
    const params = { appName: 'classic', width: w, height: 640, showAlgebraInput: true, showMenuBar: true, showToolBar: true, showResetIcon: true, enableShiftDragZoom: true, persp: 'G', locale: 'zh-CN',
      appletOnLoad: (api) => {
        applet = api; ready = true; status(""); window.__ggbApi = api;
        while (pending.length) { const c = pending.shift(); c.split('\n').map(s => s.trim()).filter(Boolean).forEach(x => api.evalCommand(x)); }
        applyPending(api);
      } };
    const ggb = new window.GGBApplet(params);
    ggb.inject('gg');
  });
}

// ---------- Blog ----------
function pageBlog() {
  main.innerHTML = `<h1>Blog</h1><p class="lead">方法、技巧与实现说明。</p>` + POSTS.map(p => `<div class="post"><span class="tag acc">${esc(p.tag)}</span><span class="meta">${esc(p.date)}</span><h3><a data-post="${p.id}" style="cursor:pointer">${esc(p.title)}</a></h3><p>${esc(p.summary)}</p></div>`).join('');
  document.querySelectorAll('[data-post]').forEach(a => a.addEventListener('click', () => { location.hash = '/blog/' + a.dataset.post; }));
}
function pageArticle(id) {
  const art = ARTICLES[id]; if (!art) { pageBlog(); return; }
  main.innerHTML = `<span class="back" data-route="blog">← 返回 Blog</span><div class="article"><h1>${esc((POSTS.find(p => p.id === id) || {}).title || '')}</h1>${art}</div>`;
  renderMath(main);
}

// ---------- About ----------
function pageAbout() {
  main.innerHTML = `<h1>About</h1>
  <div class="article">
  <p>Inequality Studio 是一个纯静态、纯前端的网站：没有后端，没有浮点求解器参与证明，所有矩量、系数、余项都用 JavaScript BigInt 有理数精确计算；60 位定点数只用来判断不等式方向、挑选连分数中间值和做事后数值核对。</p>
  <h2>算法来源</h2>
  <ul>
    <li>注意力积分（量化调酒师的"注意力计算器"）及其公开文章中给出的待定系数法、积分族与九个技巧；</li>
    <li>知乎上关于算法原理（45 种类型）、计算器介绍（29 种类型与组合题拆解）与 skill 实现的三篇文章；</li>
    <li>Triples（foreverhaibara）中的 LinearSOS / 结构化 SOS 思路，本站实现的是 uvw + pqr 归约 + 单变量 Bernstein/Sturm 证书这一条路线。</li>
  </ul>
  <h2>实现要点</h2>
  <ul>
    <li><b>积分族</b>：18 个族，每个族给出基、矩量递推与被积函数；基包括 $e^q$、$\\pi^n$、$\\ln^n q$、$\\sin q,\\cos q$、$\\arctan q$、$\\arcsin q$ 与 $\\sqrt{1-q^2}$、$\\sqrt{1-q^2}\\,\\arccos q$、$\\varphi$、$C$、$\\zeta(2m+1)$、$e^{q\\pi}$、$q_1^{q_2}$。</li>
    <li><b>方程求解</b>：系数可属于二次扩域 $\\mathbb{Q}(\\sqrt D)$，用于 $\\pi^2>\\sqrt{97}$ 这类余项。</li>
    <li><b>证书</b>：一次式端点式、二次式 Bernstein / 配方、高次升次、Sturm 序列、有理根分离。</li>
    <li><b>组合</b>：连分数中间值（由粗到细）、乘积恒等式、平方回退、$\\gamma$ 的复合证明。</li>
    <li><b>多元</b>：pqr 表示、$r$ 单调性或凹凸性判定、$b=c$ 代入、Bernstein 证书；三角形经 Ravi 代换后同样处理。</li>
    <li><b>轮换 / 均值型</b>：当 uvw 归约不适用（非对称、$r$ 高次、非齐次无条件）时，自动回退到 <b>AM-GM 单项式证书</b>——用精确有理数线性规划把每个负项写成正项的加权几何平均，覆盖 $a^2b+b^2c+c^2a\\ge 3abc$ 等轮换式。</li>
    <li><b>SOS 平方和</b>：对实数域恒真的非对称多项式（如完全平方 $a^2+b^2+c^2+2ab-2bc-2ca=(a+b-c)^2$），生成次数 $\\le D/2$ 的单项式平方基，用待定系数解 $P=v^TAv$ 后作精确有理 $LDL^{T}$ 分解，得到 $P=\\sum d_i Q_i^2$（$d_i\\ge0$）；不要求变量非负。四元及以上的对称二次型也走此通道。</li>
    <li><b>GeoGebra 联动</b>：注意力积分的每个片段都可一键送入页内 GeoGebra 画板（官方 Apps API），自动把视窗定位到积分区间，直接查看被积函数曲线。</li>
    <li><b>统一证明链路</b>：单一入口按 <code>parse → rewrite → rank → prove → verify → judge → explain</code> 跑完全程。IR 统一把目标写成 LHS − RHS 并标注次数、齐次/对称/轮换、定义域与歧义；rewrite 生成本站实际实现的 tactic 候选；rank 为<b>符号启发式排序（非神经排序）</b>；证书生成后先过数值恒等核验与反例搜索，再由五法官（final_answer / toy_case / logical_gap / numerical_approximation / numerical_computation）自检，最后输出每步六项的可折叠中文讲解。</li>
  </ul>
  <h2>信任边界</h2>
  <p>任何文字都不等于证明。外部 SOS 后端返回的证书必须先在采样点上与原式做数值恒等核验，不一致一律拦截为 <code>unsolved</code>；证伪必须给出可代入复核的数值反例；引擎解不出时如实标注卡点，绝不包装成已证明。信息论不等式（熵、互信息、Markov）、概率不等式与无限维估计不在本站范围，见 Resources 中的专门工具。</p>
  <h2>已知限制</h2>
  <ul>
    <li>常数部分支持一个乘积项；三个及以上常数的乘积、多个不同根式混合暂不支持。</li>
    <li>多元部分：uvw 要求多项式对称、$r$ 次数不超过二、非齐次式给出 $a+b+c=k$ 型条件；不满足时依次尝试 AM-GM 证书（变量非负）与 SOS 平方和（全体实数），三者都不适用才报错。SOS 仅覆盖能用待定系数找到半正定 Gram 矩阵的多项式（典型如二次型、完全平方、部分四次型），一般高次 SOS 需真正的半定规划，本站未实现。</li>
    <li>GeoGebra 画板约需数 MB 的外站脚本，首次加载可能需要十几秒，网络不可用时自动回退为在线版嵌入，不影响其他模块。</li>
  </ul>
  </div>`;
  renderMath(main);
  const chkCard = el('div', { class: 'card', style: 'margin-top:16px' });
  chkCard.innerHTML = `
    <div class="section-head"><b>离线证书复核器（独立微核）</b><span class="section-tag">v${esc(KERNEL_META.version)}</span></div>
    <p style="margin:0 0 8px;font-size:13.5px"><b>可信基声明：</b>本站可信基仅包含底层 Fail-Closed 精确微核（<code>js/certification.js</code>，版本 <code>${esc(KERNEL_META.version)}</code>，SHA-256 <code>${esc(KERNEL_META.sha256.slice(0, 16))}…</code>）。前端解析、搜索策略、排序启发式与 UI 均不在可信基内；即便搜索策略有缺陷，只要证书通过微核重放，结论依然成立。</p>
    <p style="margin:0 0 10px;font-size:12.5px;color:var(--fg3)">学术归属说明：「注意力积分」是本站对非负被积函数积分证明的产品名，核心思想承接 Dalzell / Backhouse / Lucas 经典谱系，不宣称新理论。</p>
    <textarea id="cert-json-in" rows="4" spellcheck="false" placeholder="粘贴下载的 Certificate JSON 内容…"></textarea>
    <div class="row" style="margin-top:10px">
      <button class="btn sm" id="cert-json-run">离线复核证书</button>
      <button class="btn sm ghost" id="cert-vec-run">运行 6 组公开测试向量（T1–T6）</button>
      <span id="cert-json-out" class="hint" style="margin:0"></span>
    </div>
    <div id="cert-vec-out" style="margin-top:10px"></div>`;
  main.appendChild(chkCard);
  chkCard.querySelector('#cert-json-run').addEventListener('click', () => {
    const outEl = chkCard.querySelector('#cert-json-out');
    try {
      const obj = JSON.parse(chkCard.querySelector('#cert-json-in').value.trim());
      if (!obj || !obj.input || !obj.input.raw || !obj.cert) {
        outEl.innerHTML = '<span style="color:var(--bad)">✗ 证书缺少 input.raw 或 cert 字段</span>'; return;
      }
      const resObj = { status: 'proved', source: 'local', cert: obj.cert, judges: [{ judge: 'offline', verdict: 'pass' }] };
      const v = certifyOrDowngrade(obj.input.raw, obj.input.constraints || [], resObj, { domain: obj.input.domain });
      outEl.innerHTML = v && v.ok
        ? `<span style="color:var(--ok)">✓ 独立微核复核通过（accepted: true）${v.note ? ' · ' + esc(v.note) : ''}</span>`
        : `<span style="color:var(--bad)">✗ 微核拒绝（${esc((v && v.code) || 'REJECTED')}）：${esc((v && v.reason) || '证书无效')}</span>`;
    } catch (e) {
      outEl.innerHTML = `<span style="color:var(--bad)">✗ JSON 解析失败：${esc(e.message)}</span>`;
    }
  });
  chkCard.querySelector('#cert-vec-run').addEventListener('click', () => {
    const vectors = [
      { id: 'T1', desc: '合法实域平方和 a^2-2ab+b^2 >= 0', expectOk: true, raw: 'a^2-2*a*b+b^2 >= 0', cons: [], cert: { k: 'wsos', terms: [{ c: '1', e: [0,0], P: { v: 2, t: [[[1,0],'1'],[[0,1],'-1']] } }] } },
      { id: 'T2', desc: '合法非负域三元系数非负 a+b+c >= 0', expectOk: true, raw: 'a+b+c >= 0', cons: [{type:'ineq',expression:'a'},{type:'ineq',expression:'b'},{type:'ineq',expression:'c'}], cert: { k: 'coeff' } },
      { id: 'T3', desc: '篡改系数伪造证书 a^2-3ab+b^2 >= 0（应拒绝）', expectOk: false, raw: 'a^2-3*a*b+b^2 >= 0', cons: [], cert: { k: 'wsos', terms: [{ c: '1', e: [0,0], P: { v: 2, t: [[[1,0],'1'],[[0,1],'-1']] } }] } },
      { id: 'T4', desc: '实域 R 伪造非负域 symOrdered 证书（应拒绝）', expectOk: false, raw: 'a^3+b^3+c^3-3*a*b*c >= 0', cons: [], cert: { k: 'symOrdered' } },
      { id: 'T5', desc: '缺三角形约束伪造 triMedianUpper（应拒绝）', expectOk: false, raw: 'sqrt(2*b^2+2*c^2-a^2)+sqrt(2*c^2+2*a^2-b^2)+sqrt(2*a^2+2*b^2-c^2) < 2*(a+b+c)', cons: [{type:'ineq',expression:'a',strict:true},{type:'ineq',expression:'b',strict:true},{type:'ineq',expression:'c',strict:true}], cert: { k: 'radical', lemma: 'triMedianUpper' } },
      { id: 'T6', desc: '缺 Σx_i=1 约束伪造 ratTangent（应拒绝）', expectOk: false, raw: '1/(a^2+1)+1/(b^2+1)+1/(c^2+1) <= 27/10', cons: [{type:'ineq',expression:'a'},{type:'ineq',expression:'b'},{type:'ineq',expression:'c'}], cert: { k: 'ratTangent', dir: 'upper', kSum: '1', a0: '27/25', a1: '-27/50', p1: {v:1,t:[[[0],'1']]}, q1: {v:1,t:[[[0],'1'],[[2],'1']]}, child: {k:'coeff'} } }
    ];
    const rows = vectors.map(v => {
      const r = certifyOrDowngrade(v.raw, v.cons, { status: 'proved', source: 'local', cert: v.cert, judges: [{ judge: 'offline', verdict: 'pass' }] });
      const pass = (!!r.ok) === v.expectOk;
      return `<div class="vec-row"><span><b>${v.id}</b> · ${esc(v.desc)}</span><span style="color:${pass ? 'var(--ok)' : 'var(--bad)'};white-space:nowrap">${pass ? '✓ 符合预期' : '✗ 异常'} (${r.ok ? 'accepted' : esc(r.code || 'rejected')})</span></div>`;
    }).join('');
    chkCard.querySelector('#cert-vec-out').innerHTML = `<div class="mc-item">${rows}</div>`;
  });
  const citeCard = el('div', { class: 'card', style: 'margin-top:16px' });
  const citeText = `Inequality Studio v2.1.0 | Kernel certification.js v${KERNEL_META.version} (sha256:${KERNEL_META.sha256.slice(0, 16)}) | 100,000-problem regression: 99,978/100,000 (99.978%), FP=0, FD=0 | Official 9/9 gates GREEN, set2000: 1,993/2,000 (99.7%, 7 unsolved ≠ false), 112 P0 probes, 16 security/compat checks.`;
  citeCard.innerHTML = `
    <div class="section-head"><b>公开评测基线与引用摘要</b><span class="section-tag">REPRODUCIBLE BASELINE</span></div>
    <div class="mobile-card-list">
      <div class="mc-item"><div class="mc-head"><b>100,000 题 25 大类全量压测</b><span class="tag" style="color:var(--ok);margin:0">99.978%</span></div><div class="mc-body">通过 99,978 / 100,000；FP = 0，FD = 0，报错 = 0；P50 = 9.21 ms，P90 = 18.62 ms。</div></div>
      <div class="mc-item"><div class="mc-head"><b>官方 9 大门禁与 set2000 失败披露</b><span class="tag" style="color:var(--ok);margin:0">9 / 9 绿灯</span></div><div class="mc-body"><code>set2000</code> 通过 1,993 / 2,000（99.7%），剩余 7 道均为高难未闭合真命题（按 Fail-Closed 原则诚实标为「暂未找到证明」，未通过 ≠ 命题为假）；112 道 P0 安全探针与 16 项安全/兼容性自检全通过。</div></div>
      <div class="mc-item"><div class="mc-head"><b>工程约束与已知边界</b></div><div class="mc-body">全站保留 10,000 ms 超时上限、支持 4–7 元不等式、保留 KaTeX（含隐藏 MathML 节点）与双 CDN 容灾；「SOS 独立工作台」为同源本地页，无用户输入外发。</div></div>
    </div>
    <div class="row" style="margin-top:10px"><button class="btn sm ghost" id="copy-cite-btn">复制标准引用摘要</button></div>`;
  citeCard.querySelector('#copy-cite-btn').addEventListener('click', () => copyText(citeText, '引用摘要'));
  main.appendChild(citeCard);

}

navigate();
