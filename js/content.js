// content.js — 示例题库与 Blog 文章
export const ATTENTION_EXAMPLES = [
  { src: 'pi^3 > 31', tag: '对数矩 · π 的幂' },
  { src: 'pi < 14885392687/4738167652', tag: '紧上界 · 高次多项式' },
  { src: 'e^3 > 20', tag: '指数' },
  { src: 'e < 3', tag: '指数 · 平方法回退' },
  { src: 'ln(3) < 10/9', tag: '对数' },
  { src: '(ln 2)^2 > 17/36', tag: '(ln q)^n' },
  { src: 'arctan(2) < 6/5', tag: '反正切' },
  { src: 'sin(3/5) > 1/3', tag: '三角' },
  { src: 'cos(1) < 67/124', tag: '三角' },
  { src: 'tan(6/5) > 2', tag: '正切 · 乘 cos' },
  { src: 'sinh(2/3) > 7/10', tag: '双曲' },
  { src: 'cosh(5/2) > 6', tag: '双曲' },
  { src: 'tanh(2/3) < 3/5', tag: '双曲正切' },
  { src: 'arcsin(1/3) < 3/5', tag: '反三角 · 根式扩域' },
  { src: 'arccos(2/3) < 6/7', tag: '反三角 · √(1-q²) 基' },
  { src: 'arsinh(1/3) > 3/10', tag: '反双曲' },
  { src: 'arcosh(3/2) > 4/5', tag: '反双曲' },
  { src: '(5/3)^(5/3) < 5/2', tag: '有理数幂' },
  { src: 'e^pi > 22', tag: 'e^{qπ}' },
  { src: 'e^(3*pi/4) > 21/2', tag: 'e^{qπ}' },
  { src: 'e^3*sin(3/5) > 20/3', tag: '乘积分解' },
  { src: 'varphi < 89/55', tag: '黄金比 · √(4+x)' },
  { src: 'gamma > 4/7', tag: '欧拉常数 · 复合证明' },
  { src: 'C < 109/119', tag: 'Catalan 常数' },
  { src: 'zeta(3) > 119/99', tag: 'ζ(3)' },
  { src: 'pi^2 > sqrt(97)', tag: '√ 扩域余项' },
  { src: '79*pi > 91*e', tag: '线性组合' },
  { src: 'e^2 - e^(1/2) - cos(1) > 5.2', tag: '线性组合' },
  { src: 'e*pi + varphi + sin(1) < 11', tag: '乘积 + 线性组合' },
  { src: '22/7 - pi > 0', tag: '经典 · 22/7 > π' },
];

export const TRIPLES_EXAMPLES = [
  { src: 'a^2+b^2+c^2 >= ab+bc+ca', cond: '', tag: '齐次 · 二元一次' },
  { src: 'a^3+b^3+c^3+3abc >= a*(b^2+c^2)+b*(c^2+a^2)+c*(a^2+b^2)', cond: '', tag: 'Schur 不等式' },
  { src: '(a+b+c)^3 + 9abc >= 4(a+b+c)(ab+bc+ca)', cond: '', tag: '四次 · r 线性' },
  { src: '(ab+bc+ca)^2 >= 3abc(a+b+c)', cond: '', tag: '系数为负的单调性' },
  { src: 'a^5+b^5+c^5+abc(a^2+b^2+c^2) >= a^4 b + a^4 c + b^4 a + b^4 c + c^4 a + c^4 b', cond: '', tag: '五次 Schur' },
  { src: 'a^4+b^4+c^4 >= abc(a+b+c)', cond: '', tag: '四次' },
  { src: '(a+b+c)(1/a+1/b+1/c) >= 9', cond: '', tag: '分式 · 通分' },
  { src: 'a^2+b^2+c^2 >= 1/3', cond: 'a+b+c=1', tag: '带条件 · 非齐次' },
  { src: '1/a+1/b+1/c >= 3', cond: 'a+b+c=3', tag: '分式 + 条件' },
  { src: 'a^2+b^2+c^2+2abc+1 >= 2(ab+bc+ca)', cond: 'a+b+c=3', tag: '经典 · 非齐次' },
  { src: 'x^2+y^2 >= 2xy', cond: '', tag: '二元' },
  { src: 'x^2+y^2 >= 1/2', cond: 'x+y=1', tag: '二元 · 条件' },
  { src: 'a^2*b+b^2*c+c^2*a >= 3abc', cond: '', tag: '轮换式 · AM-GM 证书' },
  { src: 'a*b^2+b*c^2+c*a^2 >= 3abc', cond: '', tag: '轮换式 · 反向' },
  { src: 'a^3+b^3+c^3 >= 3abc', cond: '', tag: '三元均值 · AM-GM 证书' },
  { src: 'a^2+b^2+c^2+2ab-2bc-2ca >= 0', cond: '', tag: '实数域 · SOS 平方和' },
  { src: 'a^4+b^4+3 >= 3*a*b^2', cond: '', tag: '实数域 · SOS 分解' },
  { src: 'a^2+b^2+c^2+d^2 >= ab+bc+cd+da', cond: '', tag: '四元 · 均值/SOS' },
  { src: 'a^2+b^2+c^2+d^2+e^2 >= ab+bc+cd+de+ea', cond: '', tag: '五元 · AM-GM' },
  { src: '(a^2+b^2+c^2)^2 >= 3(a^2*b^2+b^2*c^2+c^2*a^2)', cond: '', tag: '四次 · 平方结构' },
];

export const GEOMETRY_EXAMPLES = [
  { src: 'a^2+b^2+c^2 < 2(ab+bc+ca)', tag: '三角形三边的基本不等式' },
  { src: '(a+b-c)(b+c-a)(c+a-b) <= abc', tag: 'Ravi 代换 + AM-GM 型' },
  { src: 'a^3+b^3+c^3 < (a+b+c)(ab+bc+ca)', tag: '三次' },
  { src: 'a^2(b+c-a)+b^2(c+a-b)+c^2(a+b-c) <= 3abc', tag: '余弦定理推论' },
];

// 统一证明台示例：覆盖 A/B/C/D 各类与四种终态
export const VERIFY_EXAMPLES = [
  { src: 'pi^3 > 31', nonneg: '', eqs: '', tag: 'B 类 · 常数 · proved' },
  { src: 'e^pi > 22', nonneg: '', eqs: '', tag: 'B 类 · e^{qπ}' },
  { src: 'a^3+b^3+c^3 >= 3abc', nonneg: 'a,b,c', eqs: '', tag: 'A 类 · 对称齐次 · AM-GM' },
  { src: 'a^2+b^2+c^2 >= ab+bc+ca', nonneg: '', eqs: '', tag: 'A 类 · 实数域 · SOS' },
  { src: 'a^2*b+b^2*c+c^2*a >= 3abc', nonneg: 'a,b,c', eqs: '', tag: '轮换式 · AM-GM 证书' },
  { src: 'a^2+b^2+c^2+2ab-2bc-2ca >= 0', nonneg: '', eqs: '', tag: '实数域 · 完全平方 SOS' },
  { src: 'a/(b+c)+b/(c+a)+c/(a+b) >= 3/2', nonneg: 'a,b,c', eqs: '', tag: '分式 · Nesbitt' },
  { src: '(a-1+1/b)*(b-1+1/c)*(c-1+1/a) <= 1', nonneg: 'a,b,c', eqs: 'a*b*c-1', tag: '分式 + 等式约束 · IMO2000' },
  { src: '(a^2+b^2+c^2)^2 >= 3*(a^3*b+b^3*c+c^3*a)', nonneg: '', eqs: '', tag: 'Vasc · 轮换四次 · 精确有理 SOS' },
  { src: 'a^3*b+b^3*c+c^3*a >= a*b*c*(a+b+c)', nonneg: 'a,b,c', eqs: '', tag: '轮换非对称 · AM-GM / BW' },
  { src: 'a^2+b^2+c^2 >= a+b+c', nonneg: 'a,b,c', eqs: 'a*b*c-1', tag: 'abc=1 约束 · 齐次化代换' },
  { src: 'a^2 >= a', nonneg: '', eqs: '', tag: 'D 类 · 反例演示（实数域不成立）' },
];

// 工具资源清单（按用户提供整理）
export const RESOURCES = [
  { cat: '配方与自动生成', items: [
    { name: 'Triple-SOS · Hugging Face', desc: '三元齐次轮换不等式配方器（在线体验）', url: 'https://huggingface.co/spaces/ForeverHaibara/Ternary-Inequality-Prover' },
    { name: 'Triple-SOS · AIStudio', desc: '同一配方器的百度 AIStudio 镜像', url: 'https://aistudio.baidu.com/app/highcode/37245/app' },
    { name: 'Inequality-Solver-SOS', desc: 'Triple-SOS 开源代码（GitHub）', url: 'https://github.com/ancientswordgod/Inequality-Solver-SOS' },
    { name: 'TxGraffiti', desc: '自动化数学猜想（含不等式生成），文档与 PyPI 包', url: 'https://txgraffiti2.readthedocs.io/en/latest/' },
    { name: '随机不等式产生器', desc: '每次随机生成 5 个不等式，可设范围与类型', url: 'https://www.crazy-tutorial.com/random-inequality-generator/' },
  ]},
  { cat: 'AI 与形式化证明助手', items: [
    { name: '陶哲轩 Estimates', desc: '带正参数的不等式/估计证明项目（GitHub）', url: 'https://github.com/teorth/estimates' },
    { name: 'IneqMath', desc: 'LLM 不等式证明能力评测基准与排行榜', url: 'https://ineqmath.github.io/' },
    { name: 'ReasLab', desc: '浏览器端 Lean 4 形式化数学工作区', url: 'https://model.reaslab.io' },
    { name: 'AIPS', desc: '代数不等式证明系统（NeurIPS 论文配套）', url: 'https://sites.google.com/view/aips2' },
  ]},
  { cat: '信息论不等式专门工具（本站不覆盖，建议专门工具）', items: [
    { name: 'AITIP', desc: '信息论不等式在线证明/证伪服务', url: 'https://aitip.org' },
    { name: 'PSITIP', desc: 'Python 符号化信息论不等式证明器（GitHub）', url: 'https://github.com/cheuktingli/psitip' },
  ]},
  { cat: '学习、题库与可核验证明', items: [
    { name: '有解 · 高中奥数交互实验室', desc: '均值/柯西不等式交互式可视化学习（GitHub）', url: 'https://github.com/xianxie6/youjie-math-lab' },
    { name: 'AoPS 机器可读证明', desc: 'Crazy_LittleBoy 维护的机器可核验证书合集（社区帖）', url: 'https://artofproblemsolving.com/community/c6t243f6' },
    { name: '组卷网', desc: '中文不等式证明题库（搜索「不等式 证明」）', url: 'https://zujuan.xkw.com' },
    { name: 'AoPS 高中奥赛不等式版块', desc: 'High School Olympiads · Inequalities 讨论区', url: 'https://artofproblemsolving.com/community/c6t243f6' },
  ]},
];

export const POSTS = [
  { id: 'attention', title: '注意力积分：为什么 π > 3.14159 可以写成一个显然非负的积分', date: '2026-12-10', tag: '方法', summary: '把待证常数不等式 u > v 改写为 u − v = ∫₀¹ f(x)dx，再用待定系数法让 f 的每个因子都显然非负。' },
  { id: 'families', title: '积分族速查：从 e^{qx} 到 e^{qπ}，18 个矩向量已验证的族', date: '2026-12-12', tag: '速查', summary: '每个族给出基、矩量递推与被积函数形状，BigInt 有理数精确计算，无需浮点误差控制。' },
  { id: 'composite', title: '组合题拆解：连分数中间值、乘积恒等式与 γ 的上下界', date: '2026-12-13', tag: '技巧', summary: '线性组合、乘积项、欧拉常数的复合证明，以及为什么 1/|cos| 与 1/(r+π) 这样的正因子可以自由地乘。' },
  { id: 'triples', title: 'uvw / pqr：对称三元不等式为什么总能在 b=c 处取到最值', date: '2026-12-14', tag: '多元', summary: '把对称多项式写成 p、q、r 的多项式，固定 p 后关于 r 的单调性把问题压到一条线段上的单变量多项式。' },
  { id: 'geometry', title: '三角形不等式与 Ravi 代换：a = y + z 之后发生什么', date: '2026-12-14', tag: '几何', summary: '三边 a,b,c 变成 x+y, y+z, z+x，三角形条件自动变成 x,y,z > 0，然后交给 uvw。' },
];

export const ARTICLES = {
  attention: `
<p>设要证 $u>v$，其中 $u,v$ 是由 $\\pi,e,\\ln q,\\sin q$ 等常数构成的表达式。注意力积分的想法是：找一个 $[0,1]$ 上的函数 $f(x)\\ge 0$，使得</p>
$$u-v=\\int_0^1 f(x)\\,dx.$$
<p>一旦找到这样的 $f$，不等式立即可证。问题转化为：怎样保证 $f$ 的积分恰好等于 $u-v$，同时 $f$ 显然非负。</p>
<h2>待定系数法</h2>
<p>取 $f(x)=x^m(1-x)^nP(x)w(x)$，其中 $w(x)$ 是某个"积分族"的权函数（例如 $e^{qx}$、$\\dfrac{1}{1+x^2}$、$\\dfrac{\\ln^p(1/x)}{1+x^2}$），$P(x)$ 是待定多项式。由分部积分或递推，每个矩量</p>
$$\\int_0^1 x^k w(x)\\,dx$$
<p>都能写成若干个"基常数"的有理线性组合（例如 $e^q$ 与 $1$；$\\pi,\\ln 2,1$；$\\pi^n$ 与 $1$）。于是 $\\int_0^1 f$ 关于 $P$ 的系数是线性的。令它等于 $u-v$，就得到一个线性方程组，用精确有理数解出 $P$。</p>
<p>剩下的只有一件事：$P(x)\\ge 0$ 在 $[0,1]$ 上是否"显然"。工具箱里有：一次/二次的配方式与端点式、Bernstein 基展开（所有系数非负）、升次到更高次的 Bernstein、以及 Sturm 序列判根。机器在这些形式中找一个最"好看"的证书，比如</p>
$$\\pi^3-31=\\frac{1}{1480524544}\\int_0^1 \\frac{x^2(1-x^2)^4\\left(120214585+1600739129x^2\\right)\\ln^2\\frac{1}{x}}{1+x^2}\\,dx.$$
<p>被积函数的每个因子都非负：$x^2$、$(1-x^2)^4$、括号里的一次式（两系数非负）、$\\ln^2$、$\\dfrac{1}{1+x^2}$。</p>
<h2>九个技巧（本站的实现）</h2>
<table><tr><th>技巧</th><th>实现</th></tr>
<tr><td>翻转方向</td><td>先用 60 位定点数值判断 $u-v$ 的符号，再证明 $|u-v|>0$</td></tr>
<tr><td>有理中间值</td><td>线性组合时用连分数收敛子，由粗到细尝试</td></tr>
<tr><td>乘积项</td><td>$f_1f_2-p_1p_2=f_2(f_1-p_1)+p_1(f_2-p_2)$</td></tr>
<tr><td>乘正因子</td><td>$\\tan q$ 乘 $\\cos q$；$\\arccos q$ 乘 $\\sqrt{1-q^2}$</td></tr>
<tr><td>平方</td><td>$A<r\\iff A^2<r^2$（两边为正），用 $\\pi^2$ 族</td></tr>
<tr><td>根式余项</td><td>$\\pi^2>\\sqrt{97}$ 在 $\\mathbb{Q}(\\sqrt{97})$ 上解方程</td></tr>
<tr><td>复合</td><td>$\\gamma$：$\\int_0^1\\left(\\frac{1}{\\ln x}+\\frac{1}{1-x}\\right)x^kdx=\\gamma+\\ln(k+1)-H_k$</td></tr>
<tr><td>升次</td><td>Bernstein 系数不为正时升次</td></tr>
<tr><td>有理根分离</td><td>区间内重数为偶数的根先除掉再做 Sturm</td></tr></table>
`,
  families: `
<p>所有矩量用 BigInt 有理数精确计算，数值积分只用于事后核对。下面是本站实现的积分族。</p>
<table><tr><th>族</th><th>权函数</th><th>基</th><th>例题</th></tr>
<tr><td>指数</td><td>$e^{qx}$</td><td>$e^q,1$</td><td>$e^3>20$</td></tr>
<tr><td>π 型</td><td>$\\dfrac{1}{(1+x^2)^s}$</td><td>$\\pi,\\ln 2,1$</td><td>$8\\pi>25$</td></tr>
<tr><td>对数矩</td><td>$\\dfrac{x^j\\ln^p(1/x)}{1+x^2}$</td><td>$\\pi^n,C,\\zeta(2m+1),1$</td><td>$\\pi^3>31$，$\\zeta(3)>119/99$</td></tr>
<tr><td>对数</td><td>$\\dfrac{1}{(1+(q-1)x)^s}$</td><td>$\\ln q,1$</td><td>$\\ln 3<10/9$</td></tr>
<tr><td>对数幂</td><td>$\\dfrac{\\ln^p(1+cx)}{1+cx}$</td><td>$\\ln^n q,\\dots,\\ln q,1$</td><td>$(\\ln 2)^2>17/36$</td></tr>
<tr><td>反正切</td><td>$\\dfrac{1}{1+q^2x^2}$</td><td>$\\arctan q,1$</td><td>$\\arctan 2<6/5$</td></tr>
<tr><td>三角</td><td>$\\sin(qx),\\cos(qx)$</td><td>$\\sin q,\\cos q,1$</td><td>$\\sin\\frac35>\\frac13$</td></tr>
<tr><td>双曲</td><td>$\\sinh(qx),\\cosh(qx)$</td><td>$\\sinh q,\\cosh q,1$</td><td>$\\cosh\\frac52>6$</td></tr>
<tr><td>复指数</td><td>$e^{ax}\\sin(bx)$</td><td>$e^a\\sin b,e^a\\cos b,1$</td><td>$e^x\\sin x$</td></tr>
<tr><td>有理幂</td><td>$\\left(1+(q_1-1)x\\right)^{q_2}$</td><td>$q_1^{q_2},1$</td><td>$\\left(\\frac53\\right)^{5/3}<\\frac52$</td></tr>
<tr><td>反三角</td><td>$\\dfrac{1}{\\sqrt{1\\pm q^2x^2}}$</td><td>$\\arcsin q,\\sqrt{1-q^2},1$</td><td>$\\arcsin\\frac13<\\frac35$</td></tr>
<tr><td>反余弦</td><td>$\\dfrac{1}{\\sqrt{1+(q^2-1)x^2}}$</td><td>$\\sqrt{1-q^2}\\arccos q,1$</td><td>$\\arccos\\frac23<\\frac67$</td></tr>
<tr><td>黄金比</td><td>$\\sqrt{4+x}$</td><td>$\\varphi,1$</td><td>$\\varphi<89/55$</td></tr>
<tr><td>e^{qπ}</td><td>$e^{qx}\\sin^kx$</td><td>$e^{q\\pi},1$</td><td>$e^{\\pi}>22$</td></tr>
</table>
<h2>非负性证书</h2>
<p>一次式 $a+bx$：若 $a,b\\ge0$ 直接写出；若 $a\\ge0,a+b\\ge0,b<0$ 写成 $(a+b)+(-b)(1-x)$。二次式优先 Bernstein 基 $(1-x)^2,x(1-x),x^2$，其次端点式，再配方。高次先升次，再做 Sturm 判定；有理根先分离。</p>
`,
  composite: `
<h2>线性组合</h2>
<p>证明 $79\\pi>91e$：取 $\\pi>\\dfrac{333}{106}$ 之类太粗，取 $\\dfrac{355}{113}$ 又太细。引擎的做法是：把每个常数换成它的连分数收敛子，按"谁带来的误差最大就先细化谁"贪心推进，直到 $\\sum c_ip_i+R\\ge0$。最后每个 $c_i(A_i-p_i)$ 单独用一个积分证明。</p>
<h2>乘积项</h2>
<p>$e\\pi+\\varphi+\\sin 1<11$ 含有乘积 $e\\pi$。取上界 $p_1>e$，$p_2>\\pi$，则</p>
$$e\\pi-p_1p_2=\\pi(e-p_1)+p_1(\\pi-p_2).$$
<p>于是 $e\\pi+\\varphi+\\sin 1=\\pi(e-p_1)+p_1(\\pi-p_2)+(\\varphi-p_3)+(\\sin 1-p_4)+(p_1p_2+p_3+p_4)$，最后一项是正有理数。中间值由粗到细尝试：太粗则余项为负，太细则单个积分难证。</p>
<h2>欧拉常数</h2>
<p>由 $\\displaystyle\\int_0^1\\left(\\frac{1}{\\ln x}+\\frac{1}{1-x}\\right)x^kdx=\\gamma+\\ln(k+1)-H_k$（对 $k$ 归纳，用 $\\int_0^1\\frac{x^a-x^b}{\\ln x}dx=\\ln\\frac{a+1}{b+1}$），以及 $\\dfrac12\\le\\dfrac{1}{\\ln x}+\\dfrac{1}{1-x}\\le1-\\dfrac{x}{2}$，得</p>
$$H_n+\\frac{1}{2(n+1)}-\\ln(n+1)\\le\\gamma\\le H_n+\\frac{1}{n+1}-\\frac{1}{2(n+2)}-\\ln(n+1).$$
<p>再选一个离 $\\ln(n+1)$ 很近的有理数 $r$（区间内分母最小的分数，Stern–Brocot 搜索），把 $\\ln(n+1)$ 换成 $r$，差额用一个 $\\ln$ 型积分证明。</p>
<h2>方向与因子</h2>
<p>$\\tan q>c$ 两边乘 $\\cos q$（注意符号可能翻转）；$\\arccos q<c$ 两边乘 $\\sqrt{1-q^2}$，这样基里只出现 $\\sqrt{1-q^2}\\arccos q$，系数变成 $\\mathbb{Q}(\\sqrt{1-q^2})$ 中的数，方程组在二次扩域上精确求解。</p>
`,
  triples: `
<p>对称三元多项式 $F(a,b,c)$ 可以唯一地写成 $p=a+b+c$、$q=ab+bc+ca$、$r=abc$ 的多项式。齐次时不妨设 $p=1$，于是 $F=F(q,r)$。</p>
<p>关键事实（uvw）：固定 $p,q$ 时，$r$ 在一个闭区间上变化，而且区间的两个端点都对应"两个变量相等"的情形。所以只要 $F$ 关于 $r$ 单调（至多一次）或者是凹函数，最小值就一定在 $b=c$ 处取到。代入 $b=c=t$，$a=1-2t$，问题变成 $[0,\\frac12]$ 上的单变量多项式非负性，用注意力积分那一套证书工具即可。</p>
<p>若 $F$ 关于 $r$ 是凸的二次式 $F_0+F_1r+F_2r^2$，最小值在顶点 $r^*=-F_1/(2F_2)$，此时只需验证 $4F_0F_2-F_1^2\\ge0$，仍是 $q$ 的多项式证书。</p>
<h2>例：Schur</h2>
<p>证明 $\\sum a^3+3abc\\ge\\sum_{\\text{sym}}a^2b$。取 $p=1$，由 $\\sum a^3=1-3q+3r$ 与 $\\sum_{\\text{sym}}a^2b=q-3r$，差为 $F=1-4q+9r$。系数 $9>0$，故 $F$ 关于 $r$ 递增，最小值在 $r$ 最小处取到，而那对应 $b=c$。代入 $b=c=t$，$a=1-2t$ 得</p>
$$F(1-2t,t,t)=(1-2t)(1-3t)^2\\ge0,\\qquad t\\in\\left[0,\\tfrac12\\right],$$
<p>这就是 Schur 不等式 $r=1$ 的完整证明。引擎会把 $(1-3t)^2$ 这种有理重根先分离，再对剩余部分做 Sturm 判定。</p>
<h2>分式与条件</h2>
<p>$\\dfrac1a+\\dfrac1b+\\dfrac1c\\ge3$（$a+b+c=3$）：两边乘 $abc>0$ 通分，再齐次化到三次，$F=q-3r$，同样归结到 $b=c$。</p>
<h2>uvw 之外：轮换式的 AM-GM 证书</h2>
<p>uvw 只适用于完全对称式。像 $a^2b+b^2c+c^2a\\ge3abc$ 这样的轮换式对交换两个变量并不不变，却在 $a,b,c\\ge0$ 时成立。它有一个更直接的证书：AM-GM。</p>
<p>把左减右展开成单项式和，正项 $a^2b,\\,b^2c,\\,c^2a$ 与负项 $-3abc$。对每个负项，我们分配若干正项并赋权 $w_i\\ge0$，要求权重之和等于负项系数、且指数加权平均恰好等于负项指数——于是加权几何平均正好是该负单项式：</p>
$$\\tfrac13 a^2b+\\tfrac13 b^2c+\\tfrac13 c^2a\\;\\ge\\;\\left(a^2b\\cdot b^2c\\cdot c^2a\\right)^{1/3}=abc.$$
<p>这些条件全是线性的：未知量是每条"正项→负项"的分配权重 $w_{ij}\\ge0$，约束是各负项的系数与指数平衡、各正项的预算不超支。引擎用一个精确有理数的单纯形（Phase-I）求非负可行解，找到即给出可逐项核对的 AM-GM 证书。同一套机制也覆盖 $a^2+b^2+c^2\\ge ab+bc+ca$ 这类均值型不等式，并在 uvw 失败（非对称、$r$ 高次、非齐次无条件）时自动回退。</p>
<h2>实数域的 SOS 平方和</h2>
<p>AM-GM 要求变量非负。若一个多项式对<b>全体实数</b>恒非负，比如完全平方 $a^2+b^2+c^2+2ab-2bc-2ca=(a+b-c)^2\\ge0$，就不适合 AM-GM。这类用平方和（SOS）证书：取所有次数 $\\le D/2$ 的单项式作平方基 $v$，设 $P=v^{T}Av$，比较系数得到关于对称矩阵 $A$ 的线性方程组，再对 $A$ 作精确有理的 $LDL^{T}$ 分解。若所有主元 $d_i\\ge0$，则</p>
$$P=\\sum_i d_i\\left(\\sum_j L_{ji}m_j\\right)^{2}\\ge0$$
<p>就是一份对所有实数成立、系数全为有理数的证明。二次型（如四元 $a^2+b^2+c^2+d^2\\ge ab+bc+cd+da$）的 Gram 矩阵适定，几乎总能分解成功；引擎据此把支持范围扩到任意元数。一般高次多项式的 SOS 需要真正的半定规划来选择使 $A\\succeq0$ 的自由变量，本站未实现，遇到时会如实报错而非给出错误证明。</p>
`,
  geometry: `
<p>三角形的三边 $a,b,c$ 满足三角形不等式，这等价于存在 $x,y,z>0$ 使 $a=y+z$，$b=z+x$，$c=x+y$（$x=s-a$ 等）。这叫 Ravi 代换。</p>
<p>代换后三角形条件消失，只剩 $x,y,z>0$。若所得多项式关于 $x,y,z$ 对称且齐次，就可以直接用 uvw：取 $p=1$，检查关于 $r$ 的单调性，再代入 $y=z=t$。</p>
<h2>例</h2>
<p>$a^2+b^2+c^2<2(ab+bc+ca)$：代换后为 $4(xy+yz+zx)>0$，显然。</p>
<p>$(a+b-c)(b+c-a)(c+a-b)\\le abc$：左边 $=8xyz$，右边 $=(x+y)(y+z)(z+x)$，由 AM-GM 型的展开 $(x+y)(y+z)(z+x)-8xyz=\\sum_{\\text{sym}}x^2y-6xyz\\ge0$，这正好是三元 Schur/AM-GM 的标准结论，引擎用 $b=c$ 代入加 Bernstein 证书给出机器证明。</p>
`,
};
