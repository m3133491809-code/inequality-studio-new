// sosApp.js — Triples Inequality Prover 页面（复刻 foreverhaibara.github.io/#/triples）
// 统一入口：与 index.html 工作台共用 provePipeline（workerClient + verify + radicalProver +
// univariate + constraintRewriter），不再直连 proveNonneg 造成双入口能力/护栏割裂。
import { EXAMPLES } from './sosProver.js?sharecode=ZYJUMM427X';
import { runInWorker } from './workerClient.js?sharecode=ZYJUMM427X';

const PROVE_TIMEOUT_MS = 10000; // 前端硬超时熔断，杜绝页面长时间无响应

const STAGE_TEXT = {
  'parse': '正在解析表达式…',
  'l0-counterexample': '正在做反例初筛…',
  'local-engine': '本地精确引擎求解…',
  'remote-backend': '本地未解，尝试远端后端…',
  'verify': '核验证书…',
  'judges': '五法官自检…'
};

function toProofResult(res) {
  if (!res) return { success: false, error: '引擎未返回结果' };
  if (res.status === 'proved') {
    const steps = res.steps || [];
    const solution = steps.map((s, i) => `${i + 1}. ${s.lemma || s.tactic || ''}\n${s.after || ''}`).join('\n\n') || '本地引擎已证明非负';
    const aligned = steps.map(s => s.after).filter(Boolean).join(' \\\\[6pt] ');
    const judges = res.judges || {};
    return {
      success: true, source: res.source || 'local', steps, judges,
      solution,
      latex: 'LHS \\ge 0',
      latex_aligned: aligned || 'LHS \\ge 0'
    };
  }
  if (res.status === 'disproved') {
    const ce = res.counterexample || {};
    const where = ce.pointQ && ce.pointQ.length ? `在 (${ce.pointQ.join(', ')}) 处` : '';
    const val = ce.valueQ != null ? `差式 = ${ce.valueQ}` : (ce.text || '存在反例');
    return { success: false, disproved: true, counterexample: ce, error: `不等式不成立：${where}${val}` };
  }
  return {
    success: false,
    error: res.error || (res.status === 'unsolved' ? '本地引擎未能证明该表达式非负（已按要求不给结论）' : '未知结果')
  };
}

// 统一走 Worker + provePipeline；超时熔断交给 workerClient 的分级档位（三元 2.5s / 四元高维 3.2s）
async function proveUnified(expr, constraints, onStatus) {
  const cons = (constraints || [])
    .filter(c => (c.expression || '').trim())
    .map(c => ({ type: c.type, expression: c.expression.trim(), alias: c.alias || '' }));
  const controller = new AbortController();
  // 输入本身已带比较符时不得再拼 ">= 0"，否则会得到 "a+b >= 0 >= 0" 这类非法目标
  const src = String(expr || '').trim();
  const raw = /[<>=]/.test(src) ? src : `${src} >= 0`;
  try {
    const res = await runInWorker('pipeline',
      { raw, constraints: cons, opts: { preferLocal: true, offline: true } },
      { onStage: (s, meta) => onStatus((STAGE_TEXT[s] || '求解中…') + (meta ? `（${meta.label}）` : '')), signal: controller.signal });
    return toProofResult(res);
  } catch (e) {
    if (e && e.name === 'AbortError') {
      return { success: false, error: (e && e.message) || `求解超过 ${PROVE_TIMEOUT_MS} ms，已超时熔断（可简化表达式或减少变量后再试）` };
    }
    return { success: false, error: (e && e.message) || String(e) };
  }
}


const $ = (s, r = document) => r.querySelector(s);
const $$ = (s, r = document) => [...r.querySelectorAll(s)];
const esc = (s) => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
const view = $('#view');

// KaTeX
let katexRetry = 0;
function renderMath(root = view) {
  const run = () => {
    if (typeof window.renderMathInElement !== 'function') return false;
    try {
      window.renderMathInElement(root, {
        delimiters: [
          { left: '$$', right: '$$', display: true },
          { left: '\\(', right: '\\)', display: false },
          { left: '$', right: '$', display: false }
        ],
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
  if (katexRetry++ < 30) setTimeout(() => renderMath(root), 200);
}
window.addEventListener('load', () => renderMath());

// toast / copy
let toastTimer;
function toast(msg) {
  const t = $('#toast'); t.textContent = msg; t.classList.add('show');
  clearTimeout(toastTimer); toastTimer = setTimeout(() => t.classList.remove('show'), 1800);
}
async function copyText(text, btn) {
  const str = String(text == null ? '' : text);
  const done = () => {
    if (btn) { const old = btn.textContent; btn.textContent = '已复制'; setTimeout(() => btn.textContent = old, 1600); }
    else toast('已复制');
  };
  try {
    if (navigator.clipboard && typeof navigator.clipboard.writeText === 'function' && window.isSecureContext) {
      await navigator.clipboard.writeText(str); done(); return;
    }
  } catch (e) { /* fallback */ }
  try {
    const ta = document.createElement('textarea');
    ta.value = str; ta.setAttribute('readonly', '');
    ta.style.cssText = 'position:fixed;left:-9999px;top:0;opacity:0';
    document.body.appendChild(ta); ta.focus(); ta.select();
    const ok = document.execCommand && document.execCommand('copy');
    document.body.removeChild(ta);
    if (ok) { done(); return; }
  } catch (e) { /* ignore */ }
  toast('复制失败，请手动选择文本');
}

// ---------- 图标 ----------
const ICON = {
  arrow: '<svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><line x1="5" y1="12" x2="19" y2="12"/><polyline points="12 5 19 12 12 19"/></svg>',
  diagonal: '<svg width="12" height="12" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><line x1="7" y1="17" x2="17" y2="7"/><polyline points="7 7 17 7 17 17"/></svg>',
  book: '<svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M4 19.5A2.5 2.5 0 0 1 6.5 17H20"/><path d="M6.5 2H20v20H6.5A2.5 2.5 0 0 1 4 19.5v-15A2.5 2.5 0 0 1 6.5 2z"/></svg>'
};

// ---------- 状态（内存，切 tab 保留） ----------
const state = {
  expr: 'x^2 - 2*x*y + y^2',
  constraints: [],
  result: null,
  error: null,
  busy: false,
  tab: 'solution',
  copyState: { solution: 'Copy', latex: 'Copy', latex_aligned: 'Copy' }
};
let uid = 0;

// ---------- 路由 ----------
function route() {
  const tab = location.hash.replace(/^#\/?/, '') || 'solver';
  $$('.subtab').forEach(a => a.classList.toggle('active', a.dataset.tab === tab));
  view.innerHTML = '';
  if (tab === 'documentation') renderDoc();
  else renderSolver();
  renderMath();
}
window.addEventListener('hashchange', route);
$$('.subtab').forEach(a => a.addEventListener('click', (e) => { e.preventDefault(); location.hash = '/' + a.dataset.tab; }));

// ---------- Solver 页 ----------
function renderSolver() {
  const wrap = document.createElement('div');
  wrap.innerHTML = `
  <section class="solver-heading">
    <div>
      <p class="eyebrow"><span class="eyebrow-line"></span> A SUM-OF-SQUARES WORKSPACE</p>
      <h1>Triples Inequality Prover<span>.</span></h1>
      <p>A mathematical expression. A few assumptions. A new perspective on the proof. Backend at
        <a class="project-cta" href="https://foreverhaibara-ternary-inequality-prover.hf.space/" target="_blank" rel="noopener" title="https://foreverhaibara-ternary-inequality-prover.hf.space/">ternary-inequality-prover.hf.space ↗</a>.
      </p>
    </div>
    <a class="design-text-link" href="#documentation">Read the documentation ${ICON.diagonal}</a>
  </section>

  <div class="solver-workspace">
    <section class="solver-editor card">
      <form id="prove-form">
        <div class="solver-panel-heading">
          <h2 id="problem-heading">Define your problem</h2>
          <span class="section-index">01 / INPUT</span>
        </div>
        <label class="solver-label" for="expression">Mathematical expression <span>to prove ≥ 0</span></label>
        <textarea id="expression" class="solver-expression" rows="4" spellcheck="false" placeholder="e.g., x^2 - 2*x*y + y^2" aria-label="Mathematical Expression Input">${esc(state.expr)}</textarea>
        <p class="solver-field-help">Enter the expression only, without an inequality sign. Use explicit multiplication, e.g. <code>a*b</code>.</p>

        <div class="constraints">
          <div class="constraint-heading">
            <h3>Constraints <span>Optional</span></h3>
            ${state.constraints.length ? '<button type="button" class="constraint-clear" id="clear-cons">Clear all</button>' : ''}
          </div>
          <div id="cons-body"></div>
          <div class="constraint-actions">
            <button type="button" data-type="ineq" id="add-ineq">+ Inequality <span>≥ 0</span></button>
            <button type="button" data-type="eq" id="add-eq">+ Equality <span>= 0</span></button>
          </div>
        </div>

        <div class="solver-submit-row">
          <span>Find a proof of non-negativity.</span>
          <button type="submit" class="design-button design-button--primary" id="prove-btn">Prove Non-negativity ${ICON.arrow}</button>
        </div>
      </form>
    </section>

    <aside class="solver-reference">
      <p class="eyebrow">A QUICK REFERENCE</p>
      <h2>A little syntax goes<br>a long way.</h2>
      <p>Use Python-style expressions, parsed with SymPy.</p>
      <dl class="syntax-list">
        <div><dt><code>a*b</code></dt><dd>Write multiplication explicitly.</dd></div>
        <div><dt><code>a^2</code></dt><dd>Use ^ or ** for powers.</dd></div>
        <div><dt><code>(a+b)</code></dt><dd>Group terms with parentheses.</dd></div>
        <div><dt><code>rms</code></dt><dd>Leave out comparison signs. The solver checks non-negativity.</dd></div>
      </dl>
      <button class="design-button reference-more" id="try-example">Try another example ${ICON.arrow}</button>
    </aside>
  </div>

  <section class="solver-results card" id="proof-section">
    <div class="solver-panel-heading">
      <h2 id="proof-heading">The proof</h2>
      <span class="section-index">02 / RESULT</span>
    </div>
    <div id="proof-body" aria-live="polite"></div>
  </section>

  <section class="starting">
    <div class="starting-head">
      <div>
        <p class="eyebrow">A FEW STARTING POINTS</p>
        <h2>Small expressions. Interesting problems.</h2>
        <p>Choose an example to load it into the editor.</p>
      </div>
    </div>
    <div class="examples-grid" id="examples"></div>
  </section>

  <section class="library">
    <div class="library-left">
      <p class="eyebrow">THE LIBRARY</p>
      <h2>Make room for the next proof.</h2>
      <p>Use Triples in your own scripts and notebooks. Install the library, then explore the documentation.</p>
      <a class="library-doc" href="https://github.com/ForeverHaibara/Triple-SOS" target="_blank" rel="noopener">Python quickstart ${ICON.diagonal}</a>
    </div>
    <div class="library-right">
      <div class="library-code-head"><span>TERMINAL</span><button id="copy-install">Copy</button></div>
      <pre><span class="prompt">$</span> <span class="cmd">pip install triples</span><span class="comment"># the SOS prover behind this workspace</span></pre>
    </div>
  </section>

  <section class="version-card card">
    <div class="version-left">
      <span class="version-tag">v0.5.1</span>
      <div><b>Triples 0.5.1 is here.</b><p>Same workspace, new possibilities — now with constrained SOS.</p></div>
    </div>
    <a class="version-explore" href="https://github.com/ForeverHaibara/Triple-SOS" target="_blank" rel="noopener">Explore the release ${ICON.diagonal}</a>
  </section>
  `;
  view.appendChild(wrap);

  bindSolver();
  renderConstraints();
  renderExamples();
  renderProof();
}

function bindSolver() {
  const ta = $('#expression');
  ta.addEventListener('input', () => { state.expr = ta.value; });

  $('#add-ineq').addEventListener('click', () => addConstraint('ineq'));
  $('#add-eq').addEventListener('click', () => addConstraint('eq'));
  const clear = $('#clear-cons');
  if (clear) clear.addEventListener('click', () => { state.constraints = []; renderConstraints(); });

  $('#prove-form').addEventListener('submit', async (e) => {
    e.preventDefault();
    state.expr = ta.value.trim();
    if (!state.expr) { state.error = 'Please enter a mathematical expression.'; state.result = null; renderProof(); return; }
    state.busy = true; state.error = null; state.result = null;
    state.copyState = { solution: 'Copy', latex: 'Copy', latex_aligned: 'Copy' };
    renderProof(); renderConstraints();
    const btn = $('#prove-btn');
    if (btn) { btn.disabled = true; btn.innerHTML = 'Proving…'; }
    const r = await proveUnified(state.expr, state.constraints, (s) => {
      // 只更新文字节点，绝不写进 .spinner（否则状态文字会跟着旋转图标一起转）
      const l = $('.proof-loading-text'); if (l) l.textContent = s;
    });
    state.busy = false; state.result = r; state.error = r.success ? null : (r.error || 'An unknown error occurred.');
    const btn2 = $('#prove-btn');
    if (btn2) { btn2.disabled = false; btn2.innerHTML = 'Prove Non-negativity ' + ICON.arrow; }
    renderConstraints();
    renderProof();
  });

  $('#try-example').addEventListener('click', () => {
    const next = EXAMPLES[(Math.random() * EXAMPLES.length) | 0];
    loadExample(next);
  });

  const copyInstall = $('#copy-install');
  if (copyInstall) copyInstall.addEventListener('click', () => copyText('pip install triples', copyInstall));
}

function addConstraint(type) {
  state.constraints.push({ id: ++uid, type, expression: '', alias: '' });
  renderConstraints();
  setTimeout(() => { const el = $(`#cons-${state.constraints[state.constraints.length - 1].id}`); if (el) el.focus(); }, 0);
}

function renderConstraints() {
  const body = $('#cons-body'); if (!body) return;
  const heading = $('.constraint-heading');
  const clear = $('#clear-cons');
  if (state.constraints.length && !clear) {
    heading.insertAdjacentHTML('beforeend', '<button type="button" class="constraint-clear" id="clear-cons">Clear all</button>');
    $('#clear-cons').addEventListener('click', () => { state.constraints = []; renderConstraints(); });
  } else if (!state.constraints.length && clear) {
    clear.remove();
  }
  if (!state.constraints.length) {
    body.innerHTML = '<p class="constraints-empty">Working with assumptions? Add a non-negative expression or an equality below.</p>';
    return;
  }
  body.innerHTML = '<div class="constraint-list">' + state.constraints.map((c, i) => `
    <div class="constraint-row" data-type="${c.type}">
      <span class="constraint-kind"><span>${c.type === 'ineq' ? 'Inequality' : 'Equality'}</span><strong>${c.type === 'ineq' ? '≥ 0' : '= 0'}</strong></span>
      <input id="cons-${c.id}" type="text" data-i="${i}" data-k="expression" value="${esc(c.expression)}" placeholder="Expression, e.g. a*b*c-1" ${state.busy ? 'disabled' : ''}>
      <input type="text" data-i="${i}" data-k="alias" value="${esc(c.alias)}" placeholder="Alias (optional)" ${state.busy ? 'disabled' : ''}>
      <button type="button" class="constraint-remove" data-rm="${i}" title="Remove constraint" ${state.busy ? 'disabled' : ''}>×</button>
    </div>`).join('') + '</div>';
  $$('#cons-body input').forEach(inp => inp.addEventListener('input', () => {
    state.constraints[+inp.dataset.i][inp.dataset.k] = inp.value;
  }));
  $$('#cons-body [data-rm]').forEach(b => b.addEventListener('click', () => {
    state.constraints.splice(+b.dataset.rm, 1); renderConstraints();
  }));
}

function renderProof() {
  const body = $('#proof-body'); if (!body) return;
  const sec = $('#proof-section');
  if (state.busy) {
    body.innerHTML = `<div class="proof-loading"><span class="spinner" aria-hidden="true"></span><span class="proof-loading-text" role="status">正在连接 SOS 证明服务…</span></div>`;
    return;
  }
  if (state.error) {
    body.innerHTML = `<div class="proof-error"><b>未能找到证明</b>${esc(state.error)}</div>`;
    return;
  }
  if (!state.result) {
    body.innerHTML = `<div class="proof-placeholder">
      <span class="sigma">∑</span>
      <div><h3>每个证明都从一个问题开始</h3><p>输入表达式或点击下方示例，证明过程会显示在这里。</p></div>
      <span class="fbox">f = ∑ q²</span>
    </div>`;
    return;
  }
  const r = state.result;
  const tabs = ['solution', 'latex', 'latex_aligned'];
  body.innerHTML = `
    <div class="proof-output-grid">
      <div class="proof-render">
        <span class="proof-success-label">已证明${r.source === 'local' ? ' · 本地精确引擎' : ''}</span>
        <div class="proof-math">$$${esc(r.latex_aligned || r.latex || '')}$$</div>
      </div>
      <div class="proof-details">
        <div class="proof-output-tabs" role="tablist">
          ${tabs.map(t => `<button type="button" data-tab="${t}" class="${state.tab === t ? 'active' : ''}">${t === 'solution' ? 'Solution' : t === 'latex' ? 'LaTeX' : 'Aligned LaTeX'}</button>`).join('')}
        </div>
        <div class="proof-code-heading">
          <span>RESULT DETAILS</span>
          <button class="copy-btn" id="copy-result">${state.copyState[state.tab]}</button>
        </div>
        <pre id="result-pre">${esc(r[state.tab] || '')}</pre>
      </div>
    </div>`;
  $$('.proof-output-tabs button', body).forEach(b => b.addEventListener('click', () => {
    state.tab = b.dataset.tab; renderProof();
  }));
  $('#copy-result').addEventListener('click', (e) => {
    copyText(r[state.tab] || '', e.currentTarget);
    state.copyState[state.tab] = 'Copied!';
  });
  renderMath(body);
}

function renderExamples() {
  const grid = $('#examples'); if (!grid) return;
  grid.innerHTML = EXAMPLES.map((e, i) => `
    <article class="example-card card">
      <div class="example-top">
        <span class="example-num">${String(i + 1).padStart(2, '0')}</span>
        <span class="example-badge">${esc(e.badge)}</span>
      </div>
      <h3>${esc(e.name)}</h3>
      <div class="example-math">$$${esc(e.latex)}$$</div>
      <p class="example-desc">${esc(e.description)}</p>
      <div class="example-bottom">
        ${(e.chips || []).map(c => `<span class="chip">${esc(c)}</span>`).join('')}
        <button class="load-btn" data-ex="${i}">Load example ${ICON.arrow}</button>
      </div>
    </article>`).join('');
  $$('[data-ex]', grid).forEach(b => b.addEventListener('click', () => loadExample(EXAMPLES[+b.dataset.ex])));
  renderMath(grid);
}

function loadExample(ex) {
  state.expr = ex.expression;
  state.constraints = ex.constraints.map((c, i) => ({ id: ++uid, type: c.type, expression: c.expression, alias: c.alias || '' }));
  state.result = null; state.error = null; state.busy = false; state.tab = 'solution';
  location.hash = '/solver';
  renderSolver();
  setTimeout(() => {
    $('#proof-section').scrollIntoView({ behavior: 'smooth', block: 'start' });
    const ta = $('#expression'); if (ta) ta.focus({ preventScroll: true });
  }, 50);
}

// ---------- Documentation 页 ----------
function renderDoc() {
  const wrap = document.createElement('div');
  wrap.className = 'doc-wrap';
  wrap.innerHTML = `
  <p class="eyebrow"><span class="eyebrow-line"></span> DOCUMENTATION</p>
  <h1>Triples, in a nutshell.</h1>
  <p class="doc-lead">Everything you need to write an expression, add assumptions, and read an exact sum-of-squares certificate.</p>

  <section class="doc-card card">
    <h2>Getting Started</h2>
    <p>This workspace proves that a mathematical expression is non-negative, written as a sum of squares. Enter only the expression — no inequality sign. The solver checks <code>expr ≥ 0</code>.</p>
    <h3>Syntax</h3>
    <ul>
      <li>Write multiplication explicitly: <code>a*b</code>, not <code>ab</code>.</li>
      <li>Powers use <code>^</code> or <code>**</code>: <code>a^2</code>.</li>
      <li>Group with parentheses: <code>(a+b)</code>.</li>
      <li>Rational constants are exact: <code>3/2</code>.</li>
      <li>Variable names are single characters.</li>
    </ul>
    <h3>Constraints</h3>
    <p>Add assumptions as expressions. An <b>inequality</b> constraint <code>g ≥ 0</code> asserts non-negativity (e.g. <code>a</code> means <code>a ≥ 0</code>). An <b>equality</b> constraint <code>h = 0</code> enforces an equation (e.g. <code>a*b*c-1</code> means <code>abc = 1</code>). Give constraints an alias to make the certificate readable.</p>
    <div class="doc-note">Under the hood the expression and constraints are sent to the Triples SOS prover, which searches for a rational sum-of-squares decomposition and returns both a human-readable solution and aligned LaTeX.</div>
  </section>

  <section class="doc-card card">
    <h2>Reading the Proof</h2>
    <p>When a proof is found, the result panel shows a rendered certificate plus three export formats:</p>
    <ul>
      <li><b>Solution</b> — the decomposition in SymPy-style notation.</li>
      <li><b>LaTeX</b> — a one-line LaTeX rendering.</li>
      <li><b>Aligned LaTeX</b> — a display-form equation, ideal for papers.</li>
    </ul>
    <p>Every coefficient is an exact rational number, so the certificate can be checked symbolically — no floating-point gaps.</p>
  </section>

  <section class="doc-card card">
    <h2>Limitations</h2>
    <h3>Rational coefficients by default</h3>
    <p>The solver tries to obtain rational-coefficient certificates first. Some problems (e.g. degree-lifting cases, or Motzkin-type forms) need higher-degree or irrational sums of squares; the solver lifts the degree when needed, but may fail on irrational certificates.</p>
    <h3>Limited to rational functions</h3>
    <p>The prover works over rational function fields. Expressions with trigonometric functions, integrals, or other transcendental operators are out of scope — use the注意力积分 module for those.</p>
    <h3>Slowness &amp; inexactness</h3>
    <p>Symbolic computation can be expensive for large problems. The library uses numerical optimization rounded to exact rationals; rounding can occasionally fail, in which case no exact proof is returned rather than an incorrect one.</p>
    <div class="doc-note">This workspace connects to a public proof service. If it is temporarily unavailable, a local symbolic engine is tried as a fallback for symmetric polynomial inputs.</div>
  </section>

  <section class="doc-card card">
    <h2>Go further</h2>
    <p>Install the library to use Triples in your own scripts and notebooks:</p>
    <p><code>pip install triples</code></p>
    <p>Source &amp; documentation: <a class="library-doc" href="https://github.com/ForeverHaibara/Triple-SOS" target="_blank" rel="noopener">github.com/ForeverHaibara/Triple-SOS ${ICON.diagonal}</a></p>
  </section>
  `;
  view.appendChild(wrap);
  renderMath(wrap);
}

route();
