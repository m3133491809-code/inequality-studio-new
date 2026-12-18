// simplexPlot.js — 三元单纯形热力图（devicePixelRatio 清晰度 · 折叠面板懒绘制）
// 关键点：<details> 收起时容器宽度为 0，此时绘制会得到空白画布；
// 因此统一改为监听 toggle，展开后下一帧读取容器尺寸再绘制，并在窗口尺寸变化时重绘。
import { compileNumeric } from './verify.js?sharecode=ZYJUMM427X';
import { normalizeInput } from './parser.js?sharecode=ZYJUMM427X';

const PALETTE = {
  pos: [94, 211, 154],   // 正值：青绿
  neg: [246, 124, 124],  // 负值：红
  zero: [120, 132, 152], // 近零：中性蓝灰
  border: '#8a93a3',
  label: '#cfd6e2',
  star: '#ffd54a'
};

/** 从 `L >= R` / `L <= R` 等比较式中取出「所证非负量」的 ASCII 表达式。 */
export function nonnegExpr(src) {
  let s = String(src || '').replace(/^\$+|\$+$/g, '').trim();
  if (!s) return '';
  // LaTeX 题面（\frac、\sqrt、\ge…）先走统一归一化，否则热力图会静默取不到表达式
  try { s = normalizeInput(s); } catch (e) { /* 归一化失败时按原串处理 */ }
  const cmp = s.match(/^([\s\S]*?)(>=|<=|>|<|=)([\s\S]*)$/);
  if (!cmp) return s;
  const [, l, op, r] = cmp;
  const L = `(${l.trim()})`, R = `(${r.trim()})`;
  if (op === '<=' || op === '<') return `${R}-${L}`;
  if (op === '=') return `${L}-${R}`;
  return `${L}-${R}`;
}

function colorFor(t) {
  const a = Math.min(1, Math.abs(t));
  if (a < 0.015) return 'rgba(120,132,152,0.10)';
  const alpha = 0.16 + 0.74 * Math.pow(a, 0.55);
  const c = t > 0 ? PALETTE.pos : PALETTE.neg;
  return `rgba(${c[0]},${c[1]},${c[2]},${alpha.toFixed(3)})`;
}

function starPath(ctx, x, y, r) {
  ctx.beginPath();
  for (let k = 0; k < 10; k++) {
    const ang = -Math.PI / 2 + k * Math.PI / 5;
    const rr = k % 2 ? r * 0.45 : r;
    const px = x + Math.cos(ang) * rr, py = y + Math.sin(ang) * rr;
    if (k) ctx.lineTo(px, py); else ctx.moveTo(px, py);
  }
  ctx.closePath();
}

/**
 * 在 container 内绘制三角形热力图。
 * @returns {boolean} 是否成功绘制（false 时容器内会给出可读原因，不会留下空白画布）
 */
export function drawSimplexHeatmap(container, exprSrc, vars, opts = {}) {
  if (!container) return false;
  if (!vars || vars.length !== 3) {
    container.appendChild(hint('热力图仅支持三元（a,b,c）结果。'));
    return false;
  }
  const expr = nonnegExpr(exprSrc);
  let f;
  try { f = compileNumeric(expr, vars); } catch (e) {
    container.appendChild(hint('热力图跳过：表达式无法数值求值（' + e.message + '）。'));
    return false;
  }
  // 容器展开后才有宽度；仍为空时退回默认宽度，保证画布一定能画出来。
  const avail = Math.max(container.clientWidth || 0, (container.parentElement && container.parentElement.clientWidth) || 0);
  const W = Math.round(opts.width || Math.max(300, Math.min(520, avail ? avail - 8 : 420)));
  const H = Math.round(W * 0.866) + 18;
  const padX = 34, padTop = 30, padBottom = 34;

  const cv = document.createElement('canvas');
  cv.className = 'simplex-canvas';
  const dpr = Math.min(3, Math.max(1, (typeof window !== 'undefined' && window.devicePixelRatio) || 1));
  cv.width = Math.round(W * dpr);
  cv.height = Math.round(H * dpr);
  cv.style.width = W + 'px';
  cv.style.height = H + 'px';
  container.appendChild(cv);
  const ctx = cv.getContext('2d');
  if (!ctx) return false;
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);

  // 顶点：a 在上，b 左下，c 右下
  const V = [[W / 2, padTop], [padX, H - padBottom], [W - padX, H - padBottom]];
  const bary = (a, b, c) => [
    a * V[0][0] + b * V[1][0] + c * V[2][0],
    a * V[0][1] + b * V[1][1] + c * V[2][1]
  ];

  // 采样网格（重心坐标 a+b+c=1）
  const N = 56;
  const val = new Float64Array((N + 1) * (N + 2) / 2);
  const idx = (i, j) => i * (N + 1) - i * (i - 1) / 2 + j;
  let scale = 0;
  let finiteCount = 0;
  for (let i = 0; i <= N; i++) {
    for (let j = 0; j <= N - i; j++) {
      const a = i / N, b = j / N, c = 1 - a - b;
      let v = NaN;
      try { v = f([a, b, c]); } catch (e) { v = NaN; }
      if (!isFinite(v)) v = NaN; else { finiteCount++; scale = Math.max(scale, Math.abs(v)); }
      val[idx(i, j)] = v;
    }
  }
  if (!scale) scale = 1;

  // 底色 + 逐小三角填色（重心插值，形成连续热力渐变）
  ctx.fillStyle = 'rgba(22,26,34,0.9)';
  ctx.fillRect(0, 0, W, H);
  const fillTri = (tri) => {
    const pts = tri.map(([ii, jj]) => bary(ii / N, jj / N, 1 - (ii + jj) / N));
    // 奇点/无定义处保留 NaN：不要当成 0 填色（会把真实极小值染色成与奇点相同，误导读图）
    const bad = tri.some(([ii, jj]) => !Number.isFinite(val[idx(ii, jj)]));
    const v = bad ? NaN : tri.reduce((s, [ii, jj]) => s + val[idx(ii, jj)], 0) / tri.length;
    ctx.beginPath();
    ctx.moveTo(pts[0][0], pts[0][1]);
    ctx.lineTo(pts[1][0], pts[1][1]);
    ctx.lineTo(pts[2][0], pts[2][1]);
    ctx.closePath();
    ctx.fillStyle = bad ? 'rgba(70,74,86,0.45)' : colorFor(v / scale);
    ctx.fill();
  };
  for (let i = 0; i < N; i++) {
    for (let j = 0; j < N - i; j++) {
      fillTri([[i, j], [i + 1, j], [i, j + 1]]);
      if (i + j + 2 <= N) fillTri([[i + 1, j], [i + 1, j + 1], [i, j + 1]]);
    }
  }

  // 三角形边界
  ctx.beginPath();
  ctx.moveTo(V[0][0], V[0][1]); ctx.lineTo(V[1][0], V[1][1]);
  ctx.lineTo(V[2][0], V[2][1]); ctx.closePath();
  ctx.strokeStyle = PALETTE.border; ctx.lineWidth = 1.5; ctx.stroke();

  // 顶点标签
  ctx.fillStyle = PALETTE.label;
  ctx.font = '600 13px ui-monospace, "JetBrains Mono", Menlo, monospace';
  ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
  ctx.fillText(vars[0], V[0][0], V[0][1] - 12);
  ctx.fillText(vars[1], V[1][0] - 12, V[1][1] + 14);
  ctx.fillText(vars[2], V[2][0] + 12, V[2][1] + 14);

  // 取等点星标：网格 |v| 极小点 + 重心/边中点/顶点等特殊点（保证一定有 ★）
  let minAbs = Infinity;
  for (let i = 0; i <= N; i++) for (let j = 0; j <= N - i; j++) minAbs = Math.min(minAbs, Math.abs(val[idx(i, j)]));
  const tol = Math.max(scale * 1e-9, Math.min(minAbs * 1.05, scale * 1e-6));
  const cands = [];
  for (let i = 0; i <= N; i++) {
    for (let j = 0; j <= N - i; j++) {
      const v = val[idx(i, j)];
      if (Math.abs(v) <= tol) cands.push({ p: [i / N, j / N, 1 - (i + j) / N], v });
    }
  }
  // 特殊点：重心与三条边的中点（齐次不等式最常见的取等处）
  const special = [[1 / 3, 1 / 3, 1 / 3], [0.5, 0.5, 0], [0.5, 0, 0.5], [0, 0.5, 0.5]];
  for (const sp of special) {
    let v; try { v = f(sp); } catch (e) { v = NaN; }
    if (isFinite(v) && Math.abs(v) <= Math.max(scale * 1e-9, 1e-13)) cands.unshift({ p: sp, v: 0 });
  }
  cands.sort((p, q) => Math.abs(p.v) - Math.abs(q.v));
  const marks = [];
  for (const c of cands) {
    if (marks.length >= 6) break;
    const [x, y] = bary(c.p[0], c.p[1], c.p[2]);
    if (marks.some(m => (m[0] - x) ** 2 + (m[1] - y) ** 2 < 18 * 18)) continue;
    marks.push([x, y]);
  }
  for (const [x, y] of marks) {
    starPath(ctx, x, y, 8);
    ctx.fillStyle = PALETTE.star; ctx.fill();
    ctx.lineWidth = 1; ctx.strokeStyle = 'rgba(18,22,30,.85)'; ctx.stroke();
  }

  container.appendChild(hint(
    `单纯形切片 ${vars[0]}+${vars[1]}+${vars[2]}=1：青绿=非负、红=负值区、★=取等点（${marks.length} 个）。` +
    `最大绝对值 ≈ ${scale.toExponential(2)}；有效采样 ${finiteCount} 点。`
  ));
  return true;
}

function hint(text) {
  const d = document.createElement('div');
  d.className = 'hint simplex-legend';
  d.textContent = text;
  return d;
}

/**
 * 挂载折叠面板：只在展开后绘制；尺寸变化时重绘。
 * @param {HTMLElement} parent
 * @param {{expr:string, vars:string[], title?:string, open?:boolean}} opts
 */
export function mountSimplexPanel(parent, opts = {}) {
  const { expr, vars, title = '单纯形热力图（等号点 / 反例区）', open = false } = opts;
  if (!parent || !expr || !vars || vars.length !== 3) return null;
  const wrap = document.createElement('div');
  wrap.className = 'simplex-wrap';
  const details = document.createElement('details');
  details.className = 'simplex-panel';
  if (open) details.open = true;
  const summary = document.createElement('summary');
  summary.textContent = title;
  const holder = document.createElement('div');
  holder.className = 'simplex-holder';
  details.appendChild(summary);
  details.appendChild(holder);
  wrap.appendChild(details);
  parent.appendChild(wrap);

  let lastW = 0;
  const paint = () => {
    if (!details.open || !holder.isConnected) return;
    const w = holder.clientWidth || details.clientWidth || 0;
    if (w && Math.abs(w - lastW) < 4 && holder.querySelector('canvas')) return;
    lastW = w;
    holder.innerHTML = '';
    // 展开动画/布局尚未完成时宽度可能为 0，等下一帧再量
    requestAnimationFrame(() => {
      if (!details.open) return;
      holder.innerHTML = '';
      drawSimplexHeatmap(holder, expr, vars, { width: lastW ? Math.min(520, Math.max(300, lastW)) : undefined });
    });
  };
  details.addEventListener('toggle', paint);
  if (details.open) requestAnimationFrame(paint);
  if (typeof ResizeObserver === 'function') {
    const ro = new ResizeObserver(() => { if (!holder.isConnected) { ro.disconnect(); return; } paint(); });
    ro.observe(holder);
  }
  return { details, holder, paint, summary };
}
