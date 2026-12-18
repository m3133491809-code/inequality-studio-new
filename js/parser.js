// parser.js — 表达式解析器：支持常数不等式与多项式两种求值模式
import { Q, Q0, Q1, Qm1, F } from './core.js?sharecode=ZYJUMM427X';

const FUNCS = ['arcsin', 'arccos', 'arctan', 'arccot', 'arsinh', 'arcosh', 'arcoth', 'asin', 'acos', 'atan', 'acot', 'asinh', 'acosh', 'acoth', 'atanh', 'sinh', 'cosh', 'tanh', 'coth', 'sin_deg', 'cos_deg', 'sin', 'cos', 'tan', 'cot', 'sec', 'csc', 'ln', 'log', 'exp', 'sqrt', 'cbrt', 'abs', 'min', 'max', 'zeta', 'gamma', 'erf', 'Si', 'Cin', 'Ein', 'Li2', 'Li', 'Gamma'];
const CONSTS = ['varpi', 'gauss', 'pi', 'e', 'phi', 'gamma', 'varphi', 'C', 'zeta', 'A'];
// 标识符最长匹配表：按 mode 预排序一次，避免 splitIdent 每次调用都重建并排序（高频热路径）
const NAMES_BY_MODE = {
  poly: [...new Set(['prod_cyc', 'cyc', 'sym', 'varpi', 'gauss', 'pi', 'varphi', 'phi', 'gamma', 'C', 'e', ...FUNCS])].sort((a, b) => b.length - a.length),
  const: [...new Set([...FUNCS, ...CONSTS, 'prod_cyc', 'cyc', 'sym'])].sort((a, b) => b.length - a.length)
};
const ALIASES = { π: 'pi', e: 'e', φ: 'phi', ϕ: 'phi', γ: 'gamma', ϖ: 'varphi' };

// 科学计数法 → 精确十进制串（1e-2 → 0.01，2.5e3 → 2500）
function sciToDecimal(mant, exp) {
  const neg = mant.startsWith('-');
  let m = neg ? mant.slice(1) : mant;
  const dot = m.indexOf('.');
  const fracLen = dot >= 0 ? m.length - dot - 1 : 0;
  let digits = m.replace('.', '');
  let shift = exp - fracLen;
  if (shift >= 0) digits += '0'.repeat(shift);
  else {
    const cut = digits.length + shift;
    if (cut > 0) digits = digits.slice(0, cut) + '.' + digits.slice(cut);
    else digits = '0.' + '0'.repeat(-cut) + digits;
  }
  digits = digits.replace(/^0+(?=\d)/, '').replace(/(\.\d*?)0+$/, '$1').replace(/\.$/, '');
  return (neg ? '-' : '') + (digits || '0');
}

function tokenize(src) {
  const s = src.replace(/≤/g, '<=').replace(/≥/g, '>=').replace(/·/g, '*').replace(/×/g, '*').replace(/−/g, '-').replace(/\*\*/g, '^').replace(/π/g, 'pi').replace(/φ|ϕ/g, 'phi').replace(/γ/g, 'gamma').replace(/ϖ/g, 'varpi')
    .replace(/\bcatalan\b/gi, 'C'); // catalan / Catalan 是卡塔兰常数 G 的别名，不能拆成 7 个变量
  const toks = []; let i = 0;
  while (i < s.length) {
    const ch = s[i];
    if (/\s/.test(ch)) { i++; continue; }
    if (/[0-9.]/.test(ch)) {
      let j = i; while (j < s.length && /[0-9.]/.test(s[j])) j++;
      let num = s.slice(i, j);
      // 科学计数法 1e-2 / 2.5E3：转成精确十进制串（否则 e 会被当成欧拉常数做隐式乘法）
      if (s[j] === 'e' || s[j] === 'E') {
        const m = s.slice(j).match(/^[eE]([+-]?\d+)/);
        if (m) { num = sciToDecimal(num, Number(m[1])); j += m[0].length; }
      }
      if ((num.match(/\./g) || []).length > 1) throw new Error('数字格式错误: ' + num);
      toks.push({ t: 'num', v: num }); i = j; continue;
    }
    // 标识符允许下划线（用于 prod_cyc 等求和/求积记号）
    if (/[A-Za-z_]/.test(ch)) {
      let j = i; while (j < s.length && /[A-Za-z_]/.test(s[j])) j++;
      const letters = s.slice(i, j);
      // 下标变量 x1 / a_1：单字母（或以 _ 结尾）后紧跟数字时并入同一个标识符，
      // 避免 x1 被拆成 x*1 从而篡改原题。
      if ((letters.length === 1 || letters.endsWith('_') || letters === 'Li') && /[0-9]/.test(s[j] || '')) {
        let k = j; while (k < s.length && /[0-9]/.test(s[k])) k++;
        toks.push({ t: 'id', v: s.slice(i, k) }); i = k; continue;
      }
      toks.push({ t: 'id', v: letters }); i = j; continue;
    }
    if (ch === '>' || ch === '<' || ch === '=' || ch === '!') {
      if (s[i + 1] === '=') { toks.push({ t: 'cmp', v: ch + '=' }); i += 2; continue; }
      toks.push({ t: 'cmp', v: ch }); i++; continue;
    }
    if ('+-*/^(),'.includes(ch)) { toks.push({ t: ch }); i++; continue; }
    throw new Error(`无法识别的字符 "${ch}"`);
  }
  return toks;
}

// 将标识符串拆分为已知名称（最长匹配）
function splitIdent(word, mode) {
  // 下标变量（x1 / x_1 / a2）：整体作为单个变量名，绝不拆成 x*1
  if (mode === 'poly' && /^[A-Za-z](?:_?[0-9]+)+$/.test(word)) return [{ t: 'id', v: word }];
  // 多项式模式：单字母都是变量，保留 pi 与求和记号 cyc/sym
  // 多项式模式也保留已知常数名（pi/e/phi/gamma/C/varpi/gauss），避免 e^3 被拆成变量 e
  const names = NAMES_BY_MODE[mode === 'poly' ? 'poly' : 'const'];
  const out = []; let i = 0;
  while (i < word.length) {
    let found = null;
    for (const nm of names) if (word.startsWith(nm, i)) { found = nm; break; }
    if (!found) {
      if (mode === 'poly') { out.push({ t: 'id', v: word[i] }); i++; continue; }
      if (word.length === 1) { out.push({ t: 'id', v: word }); break; }
      // 常数模式：单字母变量不允许，但允许 'x' 等在积分中——报错
      throw new Error(`无法识别的符号 "${word.slice(i)}"`);
    }
    // 避免把 'exp' 识别成 'e' + 'xp'：优先长匹配已满足
    out.push({ t: 'id', v: found }); i += found.length;
  }
  return out;
}

class Parser {
  constructor(toks, mode) { this.toks = toks; this.p = 0; this.mode = mode; }
  peek() { return this.toks[this.p]; }
  next() { return this.toks[this.p++]; }
  expect(t, v) { const tk = this.next(); if (!tk || tk.t !== t || (v !== undefined && tk.v !== v)) throw new Error(`期望 ${v || t}`); return tk; }
  parseExpr() {
    let left = this.parseAdd();
    while (this.peek() && this.peek().t === 'cmp') {
      const op = this.next().v; const right = this.parseAdd();
      if (left.type === 'cmp') throw new Error('只支持一个不等号');
      left = { type: 'cmp', op, l: left, r: right };
    }
    return left;
  }
  parseAdd() {
    let node = this.parseMul();
    while (this.peek() && (this.peek().t === '+' || this.peek().t === '-')) {
      const op = this.next().t; const r = this.parseMul(); node = { type: 'bin', op, l: node, r };
    }
    return node;
  }
  startsAtom(tk) { return tk && (tk.t === 'num' || tk.t === 'id' || tk.t === '('); }
  parseMul() {
    let node = this.parseUnary();
    for (;;) {
      const tk = this.peek();
      if (tk && (tk.t === '*' || tk.t === '/')) { const op = this.next().t; const r = this.parseUnary(); node = { type: 'bin', op, l: node, r }; continue; }
      if (this.startsAtom(tk)) { const r = this.parseUnary(); node = { type: 'bin', op: '*', l: node, r, implicit: true }; continue; }
      break;
    }
    return node;
  }
  parseUnary() {
    const tk = this.peek();
    if (tk && tk.t === '-') { this.next(); return { type: 'neg', a: this.parseUnary() }; }
    if (tk && tk.t === '+') { this.next(); return this.parseUnary(); }
    return this.parsePow();
  }
  parsePow() {
    const base = this.parseAtom();
    if (this.peek() && this.peek().t === '^') {
      this.next();
      let e = this.parseUnary();
      return { type: 'bin', op: '^', l: base, r: e };
    }
    return base;
  }
  parseAtom() {
    const tk = this.next();
    if (!tk) throw new Error('表达式意外结束');
    if (tk.t === 'num') return { type: 'num', v: tk.v };
    if (tk.t === '(') { const e = this.parseExpr(); this.expect(')'); return { type: 'paren', a: e }; }
    if (tk.t === 'id') {
      const name = tk.v;
      const isSum = name === 'cyc' || name === 'sym' || name === 'prod_cyc';
      // 内置函数名 + 左括号：任何模式都必须解析为函数调用节点。
      // （此前 poly 模式只认 cyc/sym/prod_cyc，导致 sqrt(a^2+8bc) 被当成 sqrt × (…) 的隐式乘法，
      //   collectVars 还会把 sqrt 收成变量，是根式题全军覆没的根因。）
      const isFnCall = FUNCS.includes(name) && this.peek() && this.peek().t === '(';
      const parenCall = this.peek() && this.peek().t === '(';
      if (parenCall && (this.mode !== 'poly' || isSum || isFnCall)) {
        this.next();
        const args = [];
        if (!(this.peek() && this.peek().t === ')')) {
          args.push(this.parseExpr());
          while (this.peek() && this.peek().t === ',') { this.next(); args.push(this.parseExpr()); }
        }
        this.expect(')');
        return { type: 'call', fn: name, args };
      }
      if (FUNCS.includes(name) && this.startsAtom(this.peek()) && this.peek().t !== 'cmp') return { type: 'call', fn: name, args: [this.parsePow()] };
      return { type: 'name', name };
    }
    throw new Error('意外的记号 ' + tk.t);
  }
}

export function parse(src, mode = 'const') {
  const raw = tokenize(src);
  const toks = [];
  for (const tk of raw) if (tk.t === 'id') toks.push(...splitIdent(tk.v, mode)); else toks.push(tk);
  const p = new Parser(toks, mode);
  const ast = p.parseExpr();
  if (p.p !== toks.length) throw new Error('表达式末尾有多余内容');
  // 仅在多项式模式做 sqrt 归一化：常数模式的 ^(1/2) 由注意力积分按 e^{q} 原子处理
  return mode === 'poly' ? normalizeSqrtAst(ast) : ast;
}

// ---------- AST 归一化：X^(1/2)、X^(1/3)、X^(2/3)、X^0.5 → sqrt / cbrt ----------
// 分数幂必须显式变成根式节点，否则 poly 模式会把它当普通幂、进而被通分/多项式引擎拒绝。
const stripParenAst = (n) => { while (n && n.type === 'paren') n = n.a; return n; };
function fracExponent(n) {
  const s = stripParenAst(n);
  if (!s) return null;
  const num = (v) => { const t = stripParenAst(v); return t && t.type === 'num' ? parseFloat(t.v) : NaN; };
  if (s.type === 'num') {
    const v = parseFloat(s.v);
    if (v === 0.5) return [1, 2];
    if (v === 1 / 3) return [1, 3];
    if (Math.abs(v - 2 / 3) < 1e-12) return [2, 3];
    return null;
  }
  if (s.type === 'bin' && s.op === '/') {
    const a = num(s.l), b = num(s.r);
    if (!isFinite(a) || !isFinite(b) || !b) return null;
    if (b === 2 && a === 1) return [1, 2];
    if (b === 3 && (a === 1 || a === 2)) return [a, 3];
  }
  return null;
}
/** 递归把分数幂统一成根式节点（sqrt / cbrt / cbrt(X)^2），保证与 sqrt(...) 写法完全等价。 */
export function normalizeSqrtAst(ast) {
  if (!ast || typeof ast !== 'object') return ast;
  switch (ast.type) {
    case 'paren': return { ...ast, a: normalizeSqrtAst(ast.a) };
    case 'neg': return { ...ast, a: normalizeSqrtAst(ast.a) };
    case 'bin': {
      const l = normalizeSqrtAst(ast.l), r = normalizeSqrtAst(ast.r);
      // X^(-k) → 1/X^k（负指数统一改写为分母，交给通分/有理式引擎）
      if (ast.op === '^') {
        let s = r;
        let neg = false;
        while (s && s.type === 'paren') s = s.a;
        if (s && s.type === 'neg') { neg = true; s = stripParenAst(s.a); }
        const k = s && s.type === 'num' ? parseFloat(s.v) : NaN;
        if (neg && Number.isInteger(k) && k > 0) {
          return { type: 'bin', op: '/', l: { type: 'num', v: '1' }, r: { type: 'bin', op: '^', l, r: { type: 'num', v: String(k) } } };
        }
      }
      const fe = ast.op === '^' ? fracExponent(r) : null;
      if (fe) {
        const [p, q] = fe;
        const fn = q === 2 ? 'sqrt' : 'cbrt';
        const root = { type: 'call', fn, args: [l] };
        return p === 1 ? root : { type: 'bin', op: '^', l: root, r: { type: 'num', v: String(p) } };
      }
      return { ...ast, l, r };
    }
    case 'call': return { ...ast, args: ast.args.map(normalizeSqrtAst) };
    case 'cmp': return { ...ast, l: normalizeSqrtAst(ast.l), r: normalizeSqrtAst(ast.r) };
    default: return ast;
  }
}
// ---------- cyc / sym / prod_cyc 展开为显式多项式 ----------
// 求解前必须把求和/求积记号展开：通分与证书引擎只认显式多项式，遇到 call 节点会直接报错。
export function expandAggregates(ast, vars0) {
  const subst = (n, map) => {
    if (!n || typeof n !== 'object') return n;
    if (n.type === 'name') return map.has(n.name) ? { type: 'name', name: map.get(n.name) } : n;
    if (n.type === 'paren') return { ...n, a: subst(n.a, map) };
    if (n.type === 'neg') return { ...n, a: subst(n.a, map) };
    if (n.type === 'bin') return { ...n, l: subst(n.l, map), r: subst(n.r, map) };
    if (n.type === 'call') return { ...n, args: n.args.map(x => subst(x, map)) };
    if (n.type === 'cmp') return { ...n, l: subst(n.l, map), r: subst(n.r, map) };
    return n;
  };
  const rec = (n) => {
    if (!n || typeof n !== 'object') return n;
    if (n.type === 'call' && ['cyc', 'sym', 'prod_cyc'].includes(n.fn)) {
      const arg = rec(n.args[0]);
      let vars;
      try { vars = vars0 && vars0.length ? [...vars0].sort() : [...collectVars(arg)].sort(); } catch (e) { return n; }
      if (!vars.length || vars.length > 4) return n;
      const perms = [];
      if (n.fn === 'cyc' || n.fn === 'prod_cyc') {
        for (let s = 0; s < vars.length; s++) perms.push(vars.map((_, j) => vars[(j + s) % vars.length]));
      } else {
        const permute = (arr, rest) => { if (!rest.length) { perms.push(arr); return; } for (const x of rest) permute([...arr, x], rest.filter(y => y !== x)); };
        permute([], vars);
      }
      const terms = perms.map(pm => subst(arg, new Map(vars.map((v, i) => [v, pm[i]]))));
      const op = n.fn === 'prod_cyc' ? '*' : '+';
      return terms.reduce((a, b) => ({ type: 'bin', op, l: a, r: b }));
    }
    if (n.type === 'bin') return { ...n, l: rec(n.l), r: rec(n.r) };
    if (n.type === 'paren') return { ...n, a: rec(n.a) };
    if (n.type === 'neg') return { ...n, a: rec(n.a) };
    if (n.type === 'call') return { ...n, args: n.args.map(rec) };
    if (n.type === 'cmp') return { ...n, l: rec(n.l), r: rec(n.r) };
    return n;
  };
  return rec(ast);
}

// ---------- 多项式模式求值 ----------
import { Poly } from './core.js?sharecode=ZYJUMM427X';
export function toPoly(ast, vars) {
  const idx = new Map(vars.map((v, i) => [v, i]));
  const rec = (node) => {
    switch (node.type) {
      case 'num': return Poly.constant(vars.length, Q.parse(node.v));
      case 'name': {
        if (idx.has(node.name)) return Poly.var(vars.length, idx.get(node.name));
        if (node.name === 'pi') throw new Error('多项式模式不支持 π，请改用有理数');
        throw new Error(`未知变量 "${node.name}"（当前变量：${vars.join(', ')}）`);
      }
      case 'paren': return rec(node.a);
      case 'neg': return rec(node.a).neg();
      case 'bin': {
        const l = rec(node.l), r = rec(node.r);
        if (node.op === '+') return l.add(r);
        if (node.op === '-') return l.sub(r);
        if (node.op === '*') return l.mul(r);
        if (node.op === '/') {
          if (r.m.size === 1 && [...r.m.keys()][0] === new Array(vars.length).fill(0).join(',')) return l.scale(Q1.div([...r.m.values()][0]));
          throw new Error('除数必须是有理常数');
        }
        if (node.op === '^') {
          const c = constOf(r); if (c === null || !c.isInt() || c.n < 0n) throw new Error('指数必须是非负整数');
          return l.pow(Number(c.n));
        }
      }
      case 'call': {
        if (node.fn === 'cyc' || node.fn === 'sym' || node.fn === 'prod_cyc') {
          // 求和/求积简写：cyc(expr) 按变量循环移位求和，sym(expr) 按全排列求和，
          // prod_cyc(expr) 按变量循环移位求积。变量顺序用当前 vars（调用方按字母排序）。
          const arg = node.args[0];
          const n = vars.length;
          const perms = [];
          if (node.fn === 'cyc' || node.fn === 'prod_cyc') {
            for (let s = 0; s < n; s++) perms.push(vars.map((_, j) => vars[(j + s) % n]));
          } else {
            const rec2 = (arr, rest) => { if (!rest.length) { perms.push(arr); return; } for (const x of rest) rec2([...arr, x], rest.filter(y => y !== x)); };
            rec2([], vars.slice());
          }
          const substAst = (nd, map) => {
            if (!nd || typeof nd !== 'object') return nd;
            if (nd.type === 'name') return map[nd.name] !== undefined ? { type: 'name', name: map[nd.name] } : nd;
            if (nd.type === 'paren') return { ...nd, a: substAst(nd.a, map) };
            if (nd.type === 'neg') return { ...nd, a: substAst(nd.a, map) };
            if (nd.type === 'bin') return { ...nd, l: substAst(nd.l, map), r: substAst(nd.r, map) };
            if (nd.type === 'call') return { ...nd, args: nd.args.map(a => substAst(a, map)) };
            return nd;
          };
          const isProd = node.fn === 'prod_cyc';
          let total = isProd ? Poly.constant(n, 1) : Poly.zero(n);
          for (const pm of perms) {
            const map = {}; vars.forEach((v, j) => map[v] = pm[j]);
            const t = rec(substAst(arg, map));
            total = isProd ? total.mul(t) : total.add(t);
          }
          return total;
        }
        throw new Error(`多项式模式不支持函数 ${node.fn}`);
      }
      case 'cmp': throw new Error('内部错误：比较出现在子表达式中');
    }
    throw new Error('无法求值');
  };
  return rec(ast);
}
export function constOf(p) { if (p.m.size === 0) return Q0; if (p.m.size === 1 && [...p.m.keys()][0] === new Array(p.n).fill(0).join(',')) return [...p.m.values()][0]; return null; }
export function collectVars(ast, set = new Set()) {
  if (!ast) return set;
  if (ast.type === 'name') set.add(ast.name);
  if (ast.type === 'paren') collectVars(ast.a, set);
  if (ast.type === 'neg') collectVars(ast.a, set);
  if (ast.type === 'bin') { collectVars(ast.l, set); collectVars(ast.r, set); }
  if (ast.type === 'call') {
    ast.args.forEach(a => collectVars(a, set));
    // cyc/sym 需要完整变量集参与轮换：默认补 a,b,c（若参数是它们的子集）
    if (ast.fn === 'cyc' || ast.fn === 'sym') {
      const extra = new Set(); ast.args.forEach(a => collectVars(a, extra));
      if ([...extra].every(v => 'abc'.includes(v))) ['a', 'b', 'c'].forEach(v => set.add(v));
    }
  }
  if (ast.type === 'cmp') { collectVars(ast.l, set); collectVars(ast.r, set); }
  return set;
}

// ---------- 常数模式：展开为 有理系数 × 原子乘积 的项 ----------
// 原子：{t:'e',q} {t:'pi',n} {t:'ln',q,n} {t:'sin',q} {t:'cos',q} {t:'sinh',q} {t:'cosh',q} {t:'atan',q} {t:'asin',q} {t:'acos',q} {t:'asinh',q} {t:'acosh',q}
//       {t:'sqrt',D} {t:'gamma'} {t:'catalan'} {t:'zeta',s} {t:'phi'} {t:'powr',q1,q2} {t:'erf',q} {t:'Si',q} {t:'Cin',q} {t:'Ein',q} {t:'Li2',q} {t:'epi',q}
export const atomKey = (a) => JSON.stringify(a, (k, v) => typeof v === 'bigint' ? v.toString() + 'n' : v);
export function atomLatex(a) {
  const L = (x) => Q.from(x).toLatex();
  const wrap = (x) => { x = Q.from(x); return x.d === 1n ? (x.n < 0n ? `(${x.n})` : `${x.n}`) : `\\left(${x.toLatex()}\\right)`; };
  switch (a.t) {
    case 'e': return a.q.cmp(1) === 0 ? 'e' : `e^{${L(a.q)}}`;
    case 'pi': return a.n === 1 ? '\\pi' : `\\pi^{${a.n}}`;
    case 'ln': { const base = `\\ln ${wrap(a.q)}`; return a.n === 1 ? base : `\\left(${base}\\right)^{${a.n}}`; }
    case 'sin': return `\\sin ${wrap(a.q)}`;
    case 'cos': return `\\cos ${wrap(a.q)}`;
    case 'tan': return `\\tan ${wrap(a.q)}`;
    case 'cot': return `\\cot ${wrap(a.q)}`;
    case 'sinh': return `\\sinh ${wrap(a.q)}`;
    case 'cosh': return `\\cosh ${wrap(a.q)}`;
    case 'tanh': return `\\tanh ${wrap(a.q)}`;
    case 'coth': return `\\coth ${wrap(a.q)}`;
    case 'atan': return `\\arctan ${wrap(a.q)}`;
    case 'asin': return `\\arcsin ${wrap(a.q)}`;
    case 'acos': return `\\arccos ${wrap(a.q)}`;
    case 'asinh': return `\\operatorname{arsinh} ${wrap(a.q)}`;
    case 'acosh': return `\\operatorname{arcosh} ${wrap(a.q)}`;
    case 'sqrt': return `\\sqrt{${a.D}}`;
    case 'gamma': return '\\gamma';
    case 'catalan': return 'C';
    case 'zeta': return `\\zeta(${a.s})`;
    case 'phi': return '\\varphi';
    case 'powr': return `${wrap(a.q1)}^{${L(a.q2)}}`;
    case 'erf': return `\\operatorname{erf} ${wrap(a.q)}`;
    case 'Si': return `\\operatorname{Si} ${wrap(a.q)}`;
    case 'Cin': return `\\operatorname{Cin} ${wrap(a.q)}`;
    case 'Ein': return `\\operatorname{Ein} ${wrap(a.q)}`;
    case 'Li2': return `\\operatorname{Li}_2 ${wrap(a.q)}`;
    case 'epi': return a.q.cmp(1) === 0 ? 'e^{\\pi}' : `e^{${L(a.q)}\\pi}`;
    case 'sinpi': return a.q.cmp(1) === 0 ? '\\sin \\pi' : `\\sin\\left(${L(a.q)}\\pi\\right)`;
    case 'cospi': return a.q.cmp(1) === 0 ? '\\cos \\pi' : `\\cos\\left(${L(a.q)}\\pi\\right)`;
    case 'sindeg': return `\\sin\\left(${L(a.q)}^{\\circ}\\right)`;
    case 'cosdeg': return `\\cos\\left(${L(a.q)}^{\\circ}\\right)`;
    case 'varpi': return '\\varpi';
    case 'gauss': return 'G';
    default: return '?';
  }
}
export function termLatex(term) {
  const atoms = term.atoms.map(atomLatex).join('\\,');
  const c = term.c;
  if (!atoms) return c.toLatex();
  if (c.cmp(1) === 0) return atoms;
  if (c.cmp(-1) === 0) return '-' + atoms;
  const neg = c.sign() < 0; const a = c.abs();
  return (neg ? '-' : '') + a.toLatex() + '\\,' + atoms;
}
export function termsLatex(terms) {
  let s = '';
  for (const t of terms) {
    if (t.c.isZero()) continue;
    const neg = t.c.sign() < 0; const tt = termLatex({ ...t, c: t.c.abs() });
    if (s === '') s = (neg ? '-' : '') + tt; else s += (neg ? ' - ' : ' + ') + tt;
  }
  return s || '0';
}

// 特殊角精确值表：避免 IEEE-754 的 1-ULP 误差把 sin30° >= 1/2、cos60° <= 1/2 这类真命题判成假。
// 返回值用 F（高精度定点）表达的代数数；非特殊角返回 null，由调用方回退到浮点近似。
const F_HALF = () => F.fromQ(new Q(1n, 2n));
const F_SQRT2_2 = () => F.from(2).sqrt().div(F.int(2));
const F_SQRT3_2 = () => F.from(3).sqrt().div(F.int(2));
const F_SIN15 = () => F.from(6).sqrt().sub(F.from(2).sqrt()).div(F.int(4));
const F_SIN75 = () => F.from(6).sqrt().add(F.from(2).sqrt()).div(F.int(4));
export function sinDegExact(qq) {
  let d;
  try { d = Q.from(qq).toNumber(); } catch (e) { return null; }
  if (!isFinite(d)) return null;
  d = ((d % 360) + 360) % 360;
  let sign = 1;
  if (d > 90 && d <= 180) d = 180 - d;
  else if (d > 180 && d <= 270) { d = d - 180; sign = -1; }
  else if (d > 270) { d = 360 - d; sign = -1; }
  let v = null;
  if (Math.abs(d) < 1e-9) v = F.int(0);
  else if (Math.abs(d - 15) < 1e-9) v = F_SIN15();
  else if (Math.abs(d - 30) < 1e-9) v = F_HALF();
  else if (Math.abs(d - 45) < 1e-9) v = F_SQRT2_2();
  else if (Math.abs(d - 60) < 1e-9) v = F_SQRT3_2();
  else if (Math.abs(d - 75) < 1e-9) v = F_SIN75();
  else if (Math.abs(d - 90) < 1e-9) v = F.int(1);
  if (!v) return null;
  return sign > 0 ? v : v.neg();
}
const cosDegExact = (qq) => sinDegExact(Q.from(90).sub(Q.from(qq)));

// F（60 位定点）→ 精确十进制串：用于把无理指数等数值核的结果落成高精度有理常数
const fToDecimal = (v) => {
  const neg = v.m < 0n;
  const s = (neg ? -v.m : v.m).toString().padStart(61, '0');
  const ip = s.slice(0, s.length - 60), fp = s.slice(s.length - 60).replace(/0+$/, '');
  return (neg ? '-' : '') + ip + (fp ? '.' + fp : '');
};

// 数值求值（高精度）
export function atomValue(a) {
  const fq = (x) => F.fromQ(Q.from(x));
  switch (a.t) {
    case 'e': return fq(a.q).exp();
    case 'pi': return F.PI().pow(a.n);
    case 'ln': { const v = fq(a.q).ln(); return a.n === 1 ? v : v.pow(a.n); }
    case 'sin': return fq(a.q).sin();
    case 'cos': return fq(a.q).cos();
    case 'sinh': return fq(a.q).sinh();
    case 'cosh': return fq(a.q).cosh();
    case 'atan': return fq(a.q).atan();
    case 'asin': {
      const q = Q.from(a.q);
      if (q.isZero()) return F.int(0);
      if (q.cmp(new Q(1n, 2n)) === 0) return F.PI().div(F.int(6));
      if (q.cmp(new Q(-1n, 2n)) === 0) return F.PI().div(F.int(6)).neg();
      if (q.cmp(1) === 0) return F.PI().div(F.int(2));
      if (q.cmp(-1) === 0) return F.PI().div(F.int(2)).neg();
      return fq(a.q).asin();
    }
    case 'acos': {
      const q = Q.from(a.q);
      if (q.isZero()) return F.PI().div(F.int(2));
      if (q.cmp(new Q(1n, 2n)) === 0) return F.PI().div(F.int(3));
      if (q.cmp(new Q(-1n, 2n)) === 0) return F.PI().mul(F.int(2)).div(F.int(3));
      if (q.cmp(1) === 0) return F.int(0);
      if (q.cmp(-1) === 0) return F.PI();
      return fq(a.q).acos();
    }
    case 'asinh': return fq(a.q).asinh();
    case 'acosh': return fq(a.q).acosh();
    case 'sqrt': return fq(a.D).sqrt();
    case 'gamma': return F.fromQ(new Q(B('577215664901532860606512090082402431042159335939923598805767'), 10n ** 60n));
    case 'catalan': return F.fromQ(new Q(B('915965594177219015054603514932384110774149374281672134266498'), 10n ** 60n));
    case 'zeta': return zetaValue(a.s);
    case 'phi': {
      // φ = (1+√5)/2；整数幂按 φ^n = A_n φ + B_n 精确展开（含负幂：φ^{-1}=φ−1）
      const base = F.from(5).sqrt().add(F.int(1)).div(F.int(2));
      const n0 = a.n == null ? 1 : Number(a.n);
      if (n0 === 1) return base;
      let A, Bv;
      if (n0 >= 0) {
        A = 1n; Bv = 0n;
        for (let i = 1; i < n0; i++) { const nA = A + Bv; Bv = A; A = nA; }
      } else {
        A = 0n; Bv = 1n;
        for (let i = 0; i < -n0; i++) { const nA = Bv; const nB = A - Bv; A = nA; Bv = nB; }
      }
      return F.fromQ(new Q(A)).mul(base).add(F.fromQ(new Q(Bv)));
    }
    case 'powr': return fq(a.q1).pow(a.q2);
    case 'erf': return F.from(erfValue(a.q));
    case 'Si': return F.from(siValue(a.q));
    case 'Cin': return F.from(cinValue(a.q));
    case 'Ein': return F.from(einValue(a.q));
    case 'Li2': return F.from(li2Value(a.q));
    case 'epi': return F.PI().mul(fq(a.q)).exp();
    case 'sinpi': {
      const v = sinDegExact(Q.from(a.q).mul(Q.from(180)));
      return v || F.from(Math.sin(Math.PI * a.q.toNumber()));
    }
    case 'cospi': {
      const v = cosDegExact(Q.from(a.q).mul(Q.from(180)));
      return v || F.from(Math.cos(Math.PI * a.q.toNumber()));
    }
    case 'sindeg': return sinDegExact(a.q) || F.from(Math.sin(Math.PI * a.q.toNumber() / 180));
    case 'cosdeg': return cosDegExact(a.q) || F.from(Math.cos(Math.PI * a.q.toNumber() / 180));
    case 'varpi': return F.fromQ(Q.parse('2.622057554292119810464839589891156604406701949694760063833680'));
    case 'gauss': return F.fromQ(Q.parse('0.834626841674073186281429732799046808993993013490347002449827'));
    default: throw new Error('未知原子 ' + a.t);
  }
}
const B = (x) => BigInt(x);
function zetaValue(s) {
  const known = { 3: '1.202056903159594285399738161511449990764986292340498881792', 5: '1.03692775514336992633136548645703416805708091950191281197', 7: '1.008349277381922826839797549849796759599863560565238709410', 9: '1.002008392826082214417852769232412060485605851394888757542', 11: '1.000494188604119464558702065526469936468894690817042510' };
  const str = known[s]; if (!str) throw new Error('暂只支持 ζ(3), ζ(5), ζ(7), ζ(9), ζ(11)');
  const [ip, fp] = str.split('.');
  return F.fromQ(new Q(B(ip + fp), 10n ** B(fp.length)));
}
// 数值积分辅助（Simpson，双精度足够做方向判断）
function simpson(fn, a, b, n = 2000) {
  const h = (b - a) / n; let s = fn(a) + fn(b);
  for (let i = 1; i < n; i++) s += fn(a + i * h) * (i % 2 ? 4 : 2);
  return s * h / 3;
}
function erfValue(qq) { const x = Q.from(qq).toNumber(); return 2 / Math.sqrt(Math.PI) * simpson(t => Math.exp(-t * t), 0, x, 4000); }
function siValue(qq) { const x = Q.from(qq).toNumber(); return simpson(t => Math.sin(t) / t, 1e-9, x, 4000); }
function cinValue(qq) { const x = Q.from(qq).toNumber(); return simpson(t => (1 - Math.cos(t)) / t, 1e-9, x, 4000); }
function einValue(qq) { const x = Q.from(qq).toNumber(); return simpson(t => (1 - Math.exp(-t)) / t, 1e-9, x, 4000); }
function li2Value(qq) { const x = Q.from(qq).toNumber(); return simpson(t => -Math.log(1 - x * t) / t, 1e-9, 1, 4000); }
export function valueOfTerms(terms) {
  let s = 0;
  for (const t of terms) { let v = Q.from(t.c).toNumber(); for (const a of t.atoms) v *= constAtomValue(a).toNumber(); s += v; }
  return s;
}
export function valueOfTermsF(terms) {
  let s = F.int(0);
  for (const t of terms) { let v = F.fromQ(t.c); for (const a of t.atoms) v = v.mul(constAtomValue(a)); s = s.add(v); }
  return s;
}

const isRational = (x) => x && x.type === 'rat';
export function toTerms(ast) {
  // 返回项数组 [{c: Q, atoms: []}]；原子带指数用 atoms 列表重复表示（或专用 n 字段）
  const rec = (node) => {
    switch (node.type) {
      case 'num': return [{ c: Q.parse(node.v), atoms: [] }];
      case 'paren': return rec(node.a);
      case 'neg': return rec(node.a).map(t => ({ c: t.c.neg(), atoms: t.atoms }));
      case 'name': return rec({ type: 'call', fn: node.name, args: [] });
      case 'cmp': throw new Error('内部错误');
      case 'bin': {
        const l = rec(node.l), r = rec(node.r);
        if (node.op === '+') return [...l, ...r];
        if (node.op === '-') return [...l, ...r.map(t => ({ c: t.c.neg(), atoms: t.atoms }))];
        if (node.op === '*') return mulTerms(l, r);
        if (node.op === '/') return mulTerms(l, inverseTerms(r));
        if (node.op === '^') {
          const e = rationalOf(r);
          if (e === null) {
            if (l.length === 1 && l[0].atoms.length === 1 && l[0].atoms[0].t === 'e') return l.map(t => powTerm(t, r));
            // 无理指数（2^sqrt(2)、2^pi 等）：用 60 位 exp/ln 核求值，落成高精度有理常数
            if (l.length === 1 && l[0].atoms.length <= 1) {
              try {
                const b = valueOfTermsF(l), x = valueOfTermsF(r);
                if (b.sign() > 0) return [{ c: Q.parse(fToDecimal(b.ln().mul(x).exp())), atoms: [] }];
              } catch (err) { /* 落到下面报错 */ }
            }
            throw new Error('指数必须是有理数');
          }
          return l.map(t => powTerm(t, e));
        }
      }
      case 'call': return callTerm(node.fn, node.args.map(a => rec(a)));
    }
    throw new Error('无法求值');
  };
  return mergeTerms(rec(ast));
}
function rationalOf(terms) {
  if (terms.length === 0) return Q0;
  if (terms.length === 1 && terms[0].atoms.length === 0) return terms[0].c;
  return null;
}
export function mergeTerms(terms) {
  const map = new Map();
  for (const t of terms) {
    const atoms = [...t.atoms].map(atomKey).sort();
    const k = atoms.join('|');
    const cur = map.get(k);
    const c = (cur ? cur.c : Q0).add(t.c);
    if (c.isZero()) map.delete(k); else map.set(k, { c, atoms: cur ? cur.atoms : [...t.atoms].sort((a, b) => atomKey(a) < atomKey(b) ? -1 : 1) });
  }
  return [...map.values()];
}
function mulTerms(a, b) { const out = []; for (const x of a) for (const y of b) out.push({ c: x.c.mul(y.c), atoms: [...x.atoms, ...y.atoms] }); return mergeTerms(out); }
function inverseTerms(ts) {
  if (ts.length === 0) throw new Error('除以 0');
  if (ts.length === 1) return [{ c: Q1.div(ts[0].c), atoms: ts[0].atoms.map(invAtom) }];
  throw new Error('只能除以单个常数或函数值');
}
function invAtom(a) {
  switch (a.t) {
    case 'e': return { t: 'e', q: a.q.neg() };
    case 'pi': return { t: 'pi', n: -a.n };
    case 'ln': return { t: 'ln', q: a.q, n: -a.n };
    default: return { ...a, inv: true };
  }
}
function powTerm(t, e) {
  if (t.atoms.length === 0) {
    if (e.isInt()) return { c: t.c.pow(e), atoms: [] };
    if (t.c.sign() > 0) return { c: Q1, atoms: [{ t: 'powr', q1: t.c, q2: e }] };
    throw new Error('负数的非整数次幂');
  }
  if (t.atoms.length > 1) throw new Error('暂不支持对乘积开方/取幂');
  const a = t.atoms[0];
  // e^q ^ e = e^{q e}
  if (a.t === 'e') {
    if (e instanceof Q) { const c2 = e.isInt() ? t.c.pow(e) : (t.c.cmp(1) === 0 ? Q1 : (function(){ const r = Q.from(Math.round(Math.pow(t.c.toNumber(), e.toNumber()) * 1e6) / 1e6); return r.pow(e.inv ? 1 : 1).pow(1); })()); if (!e.isInt() && t.c.cmp(1) !== 0) throw new Error('系数不为 1 的 e^q 的非整数次幂暂不支持'); return { c: c2, atoms: [{ t: 'e', q: a.q.mul(e) }] }; }
    // 指数为 c·π^k
    const ex = e; // terms
    if (ex.length === 1 && ex[0].atoms.length === 1 && ex[0].atoms[0].t === 'pi' && ex[0].atoms[0].n === 1) return { c: t.c, atoms: [{ t: "epi", q: a.q.mul(ex[0].c) }] };
    throw new Error('e 的指数必须是有理数或 π 的有理倍数');
  }
  if (a.t === 'pi') {
    if (e.isInt()) return { c: t.c.pow(e), atoms: [{ t: 'pi', n: Number(e.n) }] };
    // pi^{p/q} = (pi^p)^{1/q} 不支持
    throw new Error('π 的指数必须是整数');
  }
  if (a.t === 'ln') { if (!e.isInt()) throw new Error('ln 的指数必须是整数'); return { c: t.c.pow(e), atoms: [{ t: 'ln', q: a.q, n: Number(e.n) }] }; }
  if (a.t === 'sqrt') {
    // sqrt(D)^e : e = p/q → D^{p/(2q)}；仅当 D^{p} 是完全平方或 e 整数
    if (e.isInt()) { const n = Number(e.n); if (n >= 0) { const Dn = a.D ** B(n); return { c: t.c.pow(e), atoms: [{ t: 'sqrt', D: Dn * Dn }] }; } return { c: t.c.pow(e), atoms: [{ t: 'sqrt', D: 1n }] }; }
    throw new Error('根式指数必须为整数');
  }
  if (a.t === 'phi') { if (!e.isInt()) throw new Error('φ 的指数必须是整数'); return { c: t.c.pow(e), atoms: [{ t: 'phi', n: Number(e.n) }] }; }
  if (a.t === 'gamma' || a.t === 'catalan') throw new Error(`暂不支持对 ${a.t} 取幂`);
  if (a.t === 'powr') return { c: t.c.pow(e), atoms: [{ t: 'powr', q1: a.q1, q2: a.q2.mul(e) }] };
  throw new Error(`暂不支持对 ${a.t} 取幂`);
}
function atomPow(base, e) { // base: term list (single atom or rational) ^ e
  return base.map(t => powTerm(t, e));
}
// sin(qπ) / cos(qπ)：参数恰为 π 的有理倍数时返回 q，否则 null
function piCoeff(terms) {
  if (!terms || terms.length !== 1) return null;
  const t = terms[0];
  if (t.atoms.length !== 1) return null;
  const a = t.atoms[0];
  if (a.t !== 'pi' || a.n !== 1) return null;
  return t.c;
}
function callTerm(fn, args) {
  const r0 = rationalOf(args[0] || []);
  const r1 = rationalOf(args[1] || []);
  const need = (k) => { if (args.length !== k || rationalOf(args[0]) === null || (k === 2 && r1 === null)) throw new Error(`${fn} 的参数必须是有理数`); };
  const rat = (x) => Q.from(x);
  switch (fn) {
    case 'pi': return [{ c: Q1, atoms: [{ t: 'pi', n: 1 }] }];
    case 'e': return [{ c: Q1, atoms: [{ t: 'e', q: Q1 }] }];
    case 'phi': case 'varphi': return [{ c: Q1, atoms: [{ t: 'phi' }] }];
    case 'gamma': return [{ c: Q1, atoms: [{ t: 'gamma' }] }];
    case 'C': return [{ c: Q1, atoms: [{ t: 'catalan' }] }];
    case 'sqrt': {
      need(1); const x = r0;
      if (x.cmp(0) < 0) throw new Error('负数开方');
      if (x.isInt()) {
        let D = x.n; let s = 1n; // 提取平方因子
        for (let p = 2n; p * p <= D; p++) { while (D % (p * p) === 0n) { D /= p * p; s *= p; } }
        if (D === 1n) return [{ c: rat(s), atoms: [] }];
        return [{ c: rat(s), atoms: [{ t: 'sqrt', D }] }];
      }
      // 分数：sqrt(a/b) = sqrt(ab)/b
      const n = x.n, d = x.d; const prod = n * d;
      let D = prod; let s = 1n;
      for (let p = 2n; p * p <= D; p++) { while (D % (p * p) === 0n) { D /= p * p; s *= p; } }
      if (D === 1n) return [{ c: new Q(s, d), atoms: [] }];
      return [{ c: new Q(s, d), atoms: [{ t: 'sqrt', D }] }];
    }
    case 'exp': need(1); return [{ c: Q1, atoms: [{ t: 'e', q: r0 }] }];
    case 'ln': case 'log': {
      need(1); const x = r0; if (x.sign() <= 0) throw new Error('ln 的参数必须为正');
      if (args[1]) { if (r1.cmp(10) === 0) { /* log10 */ } else throw new Error('log 只支持自然对数或以 10 为底'); }
      if (x.cmp(1) === 0) return [];
      if (x.cmp(1) > 0) return [{ c: Q1, atoms: [{ t: 'ln', q: x, n: 1 }] }];
      return [{ c: Qm1, atoms: [{ t: 'ln', q: Q1.div(x), n: 1 }] }];
    }
    case 'sin': {
      if (args.length !== 1) throw new Error('sin 的参数必须是有理数');
      const pc = piCoeff(args[0]);
      if (pc !== null) return [{ c: Q1, atoms: [{ t: 'sinpi', q: pc }] }];
      need(1); return [{ c: Q1, atoms: [{ t: 'sin', q: r0 }] }];
    }
    case 'cos': {
      if (args.length !== 1) throw new Error('cos 的参数必须是有理数');
      const pc = piCoeff(args[0]);
      if (pc !== null) return [{ c: Q1, atoms: [{ t: 'cospi', q: pc }] }];
      need(1); return [{ c: Q1, atoms: [{ t: 'cos', q: r0 }] }];
    }
    case 'sin_deg': need(1); return [{ c: Q1, atoms: [{ t: 'sindeg', q: r0 }] }];
    case 'cos_deg': need(1); return [{ c: Q1, atoms: [{ t: 'cosdeg', q: r0 }] }];
    case 'varpi': return [{ c: Q1, atoms: [{ t: 'varpi' }] }];
    case 'gauss': return [{ c: Q1, atoms: [{ t: 'gauss' }] }];
    case 'tan': need(1); return [{ c: Q1, atoms: [{ t: 'tan', q: r0 }] }];
    case 'cot': need(1); return [{ c: Q1, atoms: [{ t: 'cot', q: r0 }] }];
    case 'sec': need(1); return [{ c: Q1, atoms: [{ t: 'sec', q: r0 }] }];
    case 'csc': need(1); return [{ c: Q1, atoms: [{ t: 'csc', q: r0 }] }];
    case 'sinh': need(1); return [{ c: Q1, atoms: [{ t: 'sinh', q: r0 }] }];
    case 'cosh': need(1); return [{ c: Q1, atoms: [{ t: 'cosh', q: r0 }] }];
    case 'tanh': need(1); return [{ c: Q1, atoms: [{ t: 'tanh', q: r0 }] }];
    case 'coth': need(1); return [{ c: Q1, atoms: [{ t: 'coth', q: r0 }] }];
    case 'atan': case 'arctan': need(1); return [{ c: Q1, atoms: [{ t: 'atan', q: r0 }] }];
    case 'acot': case 'arccot': need(1); return [{ c: Q1, atoms: [{ t: 'atan', q: Q1.div(r0) }] }];
    case 'asin': case 'arcsin': {
      need(1); if (r0.abs().cmp(1) >= 0) throw new Error('arcsin 参数需在 (-1,1) 内');
      // 特殊角精确化为 π 的有理倍数（严格恒等，避免固定精度下的舍入残差）
      const h = new Q(1n, 2n);
      if (r0.isZero()) return [];
      if (r0.cmp(h) === 0) return [{ c: new Q(1n, 6n), atoms: [{ t: 'pi', n: 1 }] }];
      if (r0.cmp(h.neg()) === 0) return [{ c: new Q(-1n, 6n), atoms: [{ t: 'pi', n: 1 }] }];
      return [{ c: Q1, atoms: [{ t: 'asin', q: r0 }] }];
    }
    case 'acos': case 'arccos': {
      need(1);
      const h = new Q(1n, 2n);
      if (r0.cmp(1) === 0) return [];
      if (r0.cmp(h) === 0) return [{ c: new Q(1n, 3n), atoms: [{ t: 'pi', n: 1 }] }];
      if (r0.cmp(h.neg()) === 0) return [{ c: new Q(2n, 3n), atoms: [{ t: 'pi', n: 1 }] }];
      if (r0.isZero()) return [{ c: h, atoms: [{ t: 'pi', n: 1 }] }];
      if (r0.cmp(-1) === 0) return [{ c: Q1, atoms: [{ t: 'pi', n: 1 }] }];
      return [{ c: Q1, atoms: [{ t: 'acos', q: r0 }] }];
    }
    case 'asinh': case 'arsinh': need(1); return [{ c: Q1, atoms: [{ t: 'asinh', q: r0 }] }];
    case 'acosh': case 'arcosh': need(1); if (r0.cmp(1) <= 0) throw new Error('arcosh 参数需 > 1'); return [{ c: Q1, atoms: [{ t: 'acosh', q: r0 }] }];
    case 'atanh': case 'arcoth': {
      need(1); const x = r0; let qq;
      if (fn === 'atanh') { if (x.abs().cmp(1) >= 0) throw new Error('artanh 参数需在 (-1,1) 内'); qq = Q1.add(x).div(Q1.sub(x)); }
      else { if (x.abs().cmp(1) <= 0) throw new Error('arcoth 参数绝对值需 > 1'); qq = x.add(1).div(x.sub(1)); if (qq.sign() < 0) { qq = qq.neg(); } }
      if (qq.cmp(1) < 0) qq = Q1.div(qq);
      return [{ c: new Q(1n, 2n), atoms: [{ t: 'ln', q: qq, n: 1 }] }];
    }
    case 'zeta': need(1); if (!r0.isInt() || r0.n < 3n || r0.n % 2n === 0n) throw new Error('zeta 暂支持奇数 s (3,5,7,9,11)'); return [{ c: Q1, atoms: [{ t: 'zeta', s: Number(r0.n) }] }];
    case 'Li': case 'Li2': need(1); return [{ c: Q1, atoms: [{ t: 'Li2', q: r0 }] }];
    case 'erf': need(1); return [{ c: Q1, atoms: [{ t: 'erf', q: r0 }] }];
    case 'Si': need(1); return [{ c: Q1, atoms: [{ t: 'Si', q: r0 }] }];
    case 'Cin': need(1); return [{ c: Q1, atoms: [{ t: 'Cin', q: r0 }] }];
    case 'Ein': need(1); return [{ c: Q1, atoms: [{ t: 'Ein', q: r0 }] }];
    default: throw new Error('不支持的函数 ' + fn);
  }
}
// 原子值补充（tan/cot/sec/csc 由 sin/cos 组合）
const _atomValue = atomValue;
export { _atomValue };
export function constAtomValue(a) {
  const fq = (x) => F.fromQ(Q.from(x));
  switch (a.t) {
    case 'tan': return fq(a.q).sin().div(fq(a.q).cos());
    case 'cot': return fq(a.q).cos().div(fq(a.q).sin());
    case 'sec': return F.int(1).div(fq(a.q).cos());
    case 'csc': return F.int(1).div(fq(a.q).sin());
    case 'tanh': return fq(a.q).sinh().div(fq(a.q).cosh());
    case 'coth': return fq(a.q).cosh().div(fq(a.q).sinh());
    default: return atomValue(a);
  }
}

// ---------- LaTeX / 自然书写 → 标准表达式源码 ----------
// 支持 \frac{a}{b}、\sqrt{ab}、\sum_{cyc}、\sum_{sym}、\prod_{cyc}、\left \right、
// a^2b / 3abc / 2(a+b)（隐式乘法）、\cdot、\ge \le、\pi 等，转成站内 parse() 可识别的源码。
// 该函数在词法分析之前调用，因此输入既可以是 LaTeX，也可以是普通数学书写。
export function normalizeInput(input) {
  let s = String(input || '');
  // 全角括号 / 全角关系符归一
  s = s.replace(/（/g, '(').replace(/）/g, ')').replace(/［/g, '[').replace(/］/g, ']')
    .replace(/＞/g, '>').replace(/＜/g, '<').replace(/＝/g, '=');
  // Unicode 上标与常见符号
  s = s.replace(/²/g, '^2').replace(/³/g, '^3').replace(/⁴/g, '^4').replace(/⁵/g, '^5')
    .replace(/⁶/g, '^6').replace(/⁻/g, '-');
  // 关系符与运算符（先长后短：\geqslant/\leqslant/\geqq/\leqq 必须先于 \geq/\leq，否则会残留 ">=slant"）
  s = s.replace(/\\geqslant/g, '>=').replace(/\\leqslant/g, '<=')
    .replace(/\\geqq/g, '>=').replace(/\\leqq/g, '<=')
    .replace(/\\geq/g, '>=').replace(/\\ge(?![a-zA-Z])/g, '>=')
    .replace(/\\leq/g, '<=').replace(/\\le(?![a-zA-Z])/g, '<=')
    .replace(/\\neq/g, '!=').replace(/\\cdot/g, '*').replace(/\\times/g, '*')
    .replace(/\\dfrac/g, '\\frac').replace(/\\tfrac/g, '\\frac')
    .replace(/\\left\s*/g, '').replace(/\\right\s*/g, '')
    .replace(/\\!|\\,|\\;|\\:|\\quad|\\displaystyle|\\limits/g, '')
    .replace(/\$/g, '');
  // |...| / \left|...\right| → abs(...)（成对替换；|u|^2 自然变成 abs(u)^2）
  s = normalizeAbsBars(s);
  // 希腊/常数
  s = s.replace(/\\pi/g, 'pi').replace(/\\varphi/g, 'phi').replace(/\\phi/g, 'phi').replace(/\\gamma/g, 'gamma');
  // Li2 的二重对数记号：词法器会读成 Li(2)*…，统一改写成 Li(1/2 之类) 的等价函数名
  s = s.replace(/\bLi2\s*\(/g, 'Li(');
  // \sqrt[n]{X}：n=3 走 cbrt，其余转为 (X)^(1/n) 交给分数幂归一
  s = expandNthRoot(s);
  s = s.replace(/\\sqrt\s*/g, 'sqrt');
  // \sum_{cyc} f / \sum_{\text{cyc}} f → cyc(f)，\prod_{cyc} f → prod_cyc(f)
  s = convertSumProd(s);
  // \frac{...}{...} → ((...)/(...))，递归处理嵌套，用配对扫描
  s = expandFractions(s);
  // \sqrt{...} → sqrt(...)
  s = expandBracedFunc(s, 'sqrt');
  // a^2b → a^2*b：把 ^ 后花括号提升，再在数字/右括号与字母/左括号间插 *
  s = normalizePowers(s);
  s = insertImplicitMul(s);
  s = wrapSumBody(s);
  return s.replace(/\s+/g, ' ').trim();
}

// |expr| → abs(expr)：按出现顺序成对配对；不成对时原样返回（交给上层报错）
function normalizeAbsBars(s) {
  if (s.indexOf('|') < 0) return s;
  let out = '', open = false;
  for (const ch of s) {
    if (ch === '|') {
      if (!open) { out += 'abs('; open = true; }
      else { out += ')'; open = false; }
      continue;
    }
    out += ch;
  }
  return open ? s : out;
}

// ---------- 约束规范化（前端与管线统一入口） ----------
// 把 "x > 0"、"a+b+c = 1"、"a <= 2"、"a,b,c ≥ 0" 等自然写法规范化为
// { type:'ineq'|'eq', expression:'标准差式', strict }，差式方向统一为「≥ 0」。
export function canonicalizeConstraint(c) {
  if (c == null) return null;
  const base = typeof c === 'object' ? c : {};
  const raw = (typeof c === 'string' ? c : String(c.expression != null ? c.expression : '')).trim();
  if (!raw) return null;
  const s = raw.replace(/≥/g, '>=').replace(/≤/g, '<=').replace(/＞/g, '>').replace(/＜/g, '<').replace(/＝/g, '=')
    .replace(/\\geqslant|\\geqq|\\geq|\\ge(?![a-zA-Z])/g, '>=').replace(/\\leqslant|\\leqq|\\leq|\\le(?![a-zA-Z])/g, '<=');
  const m = s.match(/^(.*?)(>=|<=|=|>|<)(.*)$/);
  if (!m) {
    return { ...base, type: base.type || 'ineq', expression: normalizeInput(raw), strict: !!base.strict };
  }
  const op = m[2];
  const lhs = normalizeInput(m[1]);
  const rhs = normalizeInput(m[3] || '0');
  return {
    ...base,
    type: op === '=' ? 'eq' : 'ineq',
    expression: (op === '<=' || op === '<') ? `(${rhs})-(${lhs})` : `(${lhs})-(${rhs})`,
    strict: op === '>' || op === '<',
    direction: op
  };
}
export function canonicalizeConstraints(list) {
  const out = [];
  for (const c of list || []) {
    const raw = typeof c === 'string' ? c : String((c && c.expression) || '');
    // 连写区间「0 <= x <= 1」：拆成两条同向不等式（此前会被误解析成 (x<=1)-0）
    const ch = raw.trim().match(/^([^<>=]+?)\s*(<=|>=|<|>)\s*([^<>=]+?)\s*(<=|>=|<|>)\s*([^<>=]+)$/);
    if (ch) {
      const d1 = ch[2][0] === '<' ? '<' : '>', d2 = ch[4][0] === '<' ? '<' : '>';
      if (d1 === d2) {
        for (const [lhs, op, rhs] of [[ch[1], ch[2], ch[3]], [ch[3], ch[4], ch[5]]]) {
          const strict = op === '<' || op === '>';
          const expr = op[0] === '<' ? `(${rhs.trim()})-(${lhs.trim()})` : `(${lhs.trim()})-(${rhs.trim()})`;
          out.push({ type: 'ineq', expression: expr, strict, alias: '' });
        }
        continue;
      }
    }
    // "(x1,x2,x3)-(0)" 这类已被包成差式的逗号变量列表，同样展开为逐变量约束（保留 strict）。
    const mmWrapped = raw.trim().match(/^\(\s*([A-Za-z](?:_?\d+)?(?:\s*[,，]\s*[A-Za-z](?:_?\d+)?)+)\s*\)\s*-\s*\(\s*([^)]+)\s*\)$/);
    if (mmWrapped && (!c || c.type !== 'eq')) {
      const strict = !!(c && c.strict);
      const rhs = normalizeInput((mmWrapped[2] || '0').trim() || '0');
      const rhsZero = /^\(?0\)?$/.test(rhs.replace(/\s+/g, ''));
      for (const v of mmWrapped[1].split(/[,，]\s*/)) {
        const name = v.trim();
        if (!name) continue;
        out.push({ type: 'ineq', expression: rhsZero ? name : `(${name})-(${rhs})`, strict, alias: '' });
      }
      continue;
    }
    // "a,b,c > 0" 这类变量列表展开为逐变量约束。
    // 必须保留运算符与右端：`a, b, c <= 0` 的语义是 -(a) ≥ 0，绝不能只留下变量名（否则方向被看反）。
    const mm = raw.trim().match(/^([A-Za-z](?:_?\d+)?\s*(?:[,，]\s*[A-Za-z](?:_?\d+)?\s*)+)(>=|>|<=|<)\s*(.*)$/);
    if (mm) {
      const op = mm[2];
      const strict = op === '>' || op === '<';
      const rhs = normalizeInput((mm[3] || '0').trim() || '0');
      const rhsZero = /^\(?0\)?$/.test(rhs.replace(/\s+/g, ''));
      for (const v of mm[1].split(/[,，]\s*/)) {
        const name = v.trim();
        if (!name) continue;
        // >= / > 且右端为 0 时保留裸变量名（供 R_+ 定义域识别）；其余情形显式编码右端与方向
        const expression = (op === '>=' || op === '>')
          ? (rhsZero ? name : `(${name})-(${rhs})`)
          : (rhsZero ? `(0)-(${name})` : `(${rhs})-(${name})`);
        out.push({ type: 'ineq', expression, strict, alias: name, direction: op });
      }
      continue;
    }
    // 纯变量列表（如 a,b,c）→ 逐变量非负约束（不能当成乘积 a*b*c ≥ 0，否则会放进负值样本）
    const bareList = raw.trim().match(/^([A-Za-z](?:_?\d+)?)(\s*[,，]\s*[A-Za-z](?:_?\d+)?)*$/);
    if (bareList) {
      const st = !!(c && c.strict);
      for (const v of raw.split(/[,，\s]+/).filter(Boolean)) out.push({ type: 'ineq', expression: v, strict: st, alias: v });
      continue;
    }
    const cc = canonicalizeConstraint(c);
    if (cc) out.push(cc);
  }
  return out;
}

// \sum_{cyc} / \sum_{\text{cyc}} / \prod_{cyc} 的解析：
// 若求和体用花括号包裹则直接展开为 cyc(...)；否则保留记号，由 wrapSumBody 补括号。
function convertSumProd(s) {
  const re = /\\(sum|prod)\s*_\s*\{?\s*(?:\\(?:text|mathrm|operatorname)\s*\{\s*(cyc|sym|circ)\s*\}|(cyc|sym|circ))\s*\}?/g;
  s = s.replace(re, (m, op, a, b) => {
    const kind = a || b;
    const fn = op === 'prod' ? 'prod_cyc' : (kind === 'sym' ? 'sym' : 'cyc');
    return fn;
  });
  // 求和体用花括号包裹：cyc{a^2b} → cyc(a^2b)
  for (const fn of ['prod_cyc', 'cyc', 'sym']) {
    let guard = 0;
    const re2 = new RegExp(fn + '\\s*\\{', 'g');
    let m;
    while ((m = re2.exec(s)) && guard++ < 30) {
      const at = m.index + m[0].length - 1;
      const r = readBrace(s, at);
      if (!r) break;
      s = s.slice(0, m.index) + fn + '(' + r.body + ')' + s.slice(r.end);
      re2.lastIndex = 0;
    }
  }
  return s;
}

// 把 \frac{A}{B} 展开为 ((A)/(B))，支持嵌套花括号
function expandFractions(s) {
  let guard = 0;
  while (/\\frac/.test(s) && guard++ < 50) {
    const i = s.indexOf('\\frac');
    let p = i + 5;
    while (s[p] === ' ' || s[p] === '{') p++;
    const a = readBrace(s, p - 1); // 从 '{' 读第一组
    if (!a) break;
    let q = a.end; while (s[q] === ' ') q++;
    const b = s[q] === '{' ? readBrace(s, q) : { body: s[q], end: q + 1 };
    if (!b) break;
    s = s.slice(0, i) + '((' + a.body + ')/(' + b.body + '))' + s.slice(b.end);
  }
  return s;
}
// \sqrt[3]{X} → cbrt(X)；\sqrt[n]{X} → (X)^(1/(n))（后续由分数幂归一/一元换元处理）
function expandNthRoot(s) {
  let guard = 0;
  while (/\\sqrt\s*\[/.test(s) && guard++ < 50) {
    const i = s.indexOf('\\sqrt');
    let p = i + 5; while (s[p] === ' ') p++;
    if (s[p] !== '[') break;
    const close = s.indexOf(']', p);
    if (close < 0) break;
    const n = s.slice(p + 1, close).trim();
    let q = close + 1; while (s[q] === ' ') q++;
    const r = s[q] === '{' ? readBrace(s, q) : { body: s[q] || '', end: q + 1 };
    if (!r) break;
    const rep = n === '2' ? `sqrt(${r.body})` : n === '3' ? `cbrt(${r.body})` : `(${r.body})^(1/(${n}))`;
    s = s.slice(0, i) + rep + s.slice(r.end);
  }
  return s;
}
function readBrace(s, at) {
  if (s[at] !== '{') return null;
  let d = 0;
  for (let i = at; i < s.length; i++) {
    if (s[i] === '{') d++;
    else if (s[i] === '}') { d--; if (d === 0) return { body: s.slice(at + 1, i), end: i + 1 }; }
  }
  return null;
}
function expandBracedFunc(s, name) {
  let guard = 0;
  const re = new RegExp('\\b' + name + '\\s*\\{', 'g');
  let m;
  while ((m = re.exec(s)) && guard++ < 50) {
    const at = m.index + m[0].length - 1;
    const r = readBrace(s, at);
    if (!r) break;
    s = s.slice(0, m.index) + name + '(' + r.body + ')' + s.slice(r.end);
    re.lastIndex = 0;
  }
  return s;
}
function normalizePowers(s) {
  // ^{...} → ^(...), ^d → ^d（保持），避免把 a^2b 拆错
  s = s.replace(/\^\{([^{}]+)\}/g, '^($1)');
  return s;
}
function insertImplicitMul(s) {
  // 在「数字 / 右括号」后紧跟字母或左括号时补 *：
  //   a^2b → a^2*b，3abc → 3*abc，2(a+b) → 2*(a+b)，(a+b)(c+d) → (a+b)*(c+d)
  // 保留 sqrt / sin 等函数名，不把函数调用拆开。
  const funcs = new Set('sqrt cbrt sin cos tan cot sec csc ln log exp zeta gamma phi pi cyc sym prod_cyc arcsin arccos arctan sinh cosh tanh'.split(' '));
  let out = '';
  for (let i = 0; i < s.length; i++) {
    const ch = s[i], prev = out.slice(-1);
    if (/[A-Za-z_]/.test(ch) && /[0-9)\]]/.test(prev)) {
      // 科学计数法：1e-2 / 2.5E3 里的 e 属于数值字面量，不能插成 1*e-2
      if ((ch === 'e' || ch === 'E') && /[0-9]/.test(prev) && /^[eE][+-]?\d/.test(s.slice(i))) { out += ch; continue; }
      const word = s.slice(i).match(/^[A-Za-z_]+/);
      if (word && funcs.has(word[0]) && /[A-Za-z_]/.test(prev)) { out += ch; continue; }
      out += '*' + ch;
    } else if (ch === '(' && /[0-9)\]]/.test(prev)) {
      out += '*(';
    } else if (/[0-9]/.test(ch) && prev === ')') {
      out += '*' + ch;
    } else out += ch;
  }
  return out;
}

// ---------- 自然语言前置抽取 ----------
// "已知正实数 a,b,c 满足 abc=1，证明 a^2+b^2+c^2 >= 3" → {expr, nonneg, eqs, domain}
export function extractNaturalLanguage(input) {
  const raw = String(input || '').trim();
  let expr = raw, domain = null;
  const nonneg = [], eqs = [];
  // 目标式：取最后一个「证明 / 求证 / prove / show」之后的内容
  const goalRe = /(?:证明|求证|试证|show\s+that|prove\s+that|prove|show)\s*[:：]?\s*([\s\S]+)$/i;
  const goalM = raw.match(goalRe);
  if (goalM) expr = goalM[1].trim();
  // 变量与定义域：正实数 / 非负实数 / positive reals / a,b,c>0
  const varM = raw.match(/(?:正实数|非负实数|正数|实数|positive\s+reals?|nonnegative\s+reals?)\s*[:,：]?\s*([a-z](?:\s*,\s*[a-z])+)/i)
    || raw.match(/\b([a-z]\s*,\s*[a-z](?:\s*,\s*[a-z])?)\b/);
  if (varM) {
    const vs = varM[1].split(/[,\s]+/).filter(Boolean);
    vs.forEach(v => { if (!nonneg.includes(v)) nonneg.push(v); });
  }
  if (/正实数|正数|positive|非负实数|nonnegative|>\s*0/.test(raw)) domain = 'R_+';
  // 等式约束：只在前置条件段落（目标式之前）中寻找 expr = value
  const condText = goalM ? raw.slice(0, raw.indexOf(goalM[0])) : raw;
  const segments = condText.split(/[,，;；]|并且|且|满足|such\s+that|where/gi);
  for (const seg of segments) {
    const eqAt = seg.lastIndexOf('=');
    if (eqAt < 0) continue;
    const value = seg.slice(eqAt + 1).trim();
    if (!/^-?\d+(?:\/\d+)?$/.test(value)) continue;
    let lhs = seg.slice(0, eqAt).trim();
    if (!lhs || /证明|求证|prove|show/i.test(lhs)) continue;
    if (/[<>]/.test(lhs)) continue; // ">= 1" 被 lastIndexOf('=') 切出的残片不是等式约束
    // 去掉前置中文词语，只保留从第一个字母/数字/括号开始的式子
    lhs = lhs.replace(/^[^A-Za-z0-9(]+/, '').trim();
    const norm = normalizeInput(lhs);
    if (!/[A-Za-z]/.test(norm)) continue;
    const expression = `(${norm})-(${value})`;
    if (eqs.some(e => e.expression === expression)) continue;
    eqs.push({ expression, alias: `${norm.replace(/\*/g, '')}=${value}` });
  }
  // 显式 "abc=1" 简写（防止被切分规则漏掉）
  if (/(?:a\s*\*?\s*b\s*\*?\s*c)\s*=\s*1/i.test(raw) && !eqs.some(e => /a\*b\*c|abc/.test(e.expression))) {
    eqs.push({ expression: 'a*b*c-1', alias: 'abc=1' });
  }
  return { expr: normalizeInput(expr), nonneg, eqs, domain, hadPrefix: !!goalM || nonneg.length > 0 || eqs.length > 0 };
}

// ---------- 语法预检：返回 {ok, error, pos} 供前端高亮 ----------
export function syntaxCheck(src, mode = 'poly') {
  try { parse(src, mode); return { ok: true }; }
  catch (e) {
    const msg = e.message || '';
    let pos = -1;
    // 括号不配对
    const open = (src.match(/\(/g) || []).length, close = (src.match(/\)/g) || []).length;
    if (open !== close) {
      pos = open > close ? src.indexOf('(') : src.indexOf(')');
      return { ok: false, pos, error: `括号不配对：${open > close ? '缺少右括号' : '缺少左括号'}` };
    }
    const m = msg.match(/"(.)"/) || msg.match(/符号\s*"([^"]+)"/);
    if (m) pos = src.indexOf(m[1]);
    let reason = msg;
    if (/未知变量|无法识别/.test(msg)) reason = '未知符号或函数名（检查拼写，如 sqrt/sin，变量请声明）';
    else if (/多余内容/.test(msg)) reason = '表达式末尾有多余内容，检查是否漏写运算符';
    else if (/期望/.test(msg)) reason = '语法不完整：' + msg;
    return { ok: false, pos: pos < 0 ? 0 : pos, error: reason };
  }
}

// 把 cyc/sym 后未加括号的求和体包起来：cyca^2*b → cyc(a^2*b)，边界为 + - >= <= > < = 或结尾
function wrapSumBody(s) {
  for (const fn of ['prod_cyc', 'cyc', 'sym']) {
    let guard = 0;
    while (guard++ < 20) {
      const re = new RegExp('\\b' + fn + '\\s*(?!\\()([+\\-*/^0-9a-zA-Z(])', 'g');
      const m = re.exec(s);
      if (!m) break;
      const start = m.index + m[0].length - 1;
      // 找到求和体结束：下一个顶层 + 或 - 或比较符
      let end = start, depth = 0;
      const stop = /[+\-<>=]/;
      for (let i = start; i < s.length; i++) {
        const ch = s[i];
        if (ch === '(') depth++;
        else if (ch === ')') { if (depth === 0) break; depth--; }
        if (depth === 0 && i > start && (stop.test(ch) || /\s[+\-]/.test(s.slice(i)))) { end = i; break; }
        end = i + 1;
      }
      const body = s.slice(start, end).trim();
      if (!body) break;
      s = s.slice(0, m.index) + fn + '(' + body + ')' + s.slice(end);
    }
  }
  return s;
}
