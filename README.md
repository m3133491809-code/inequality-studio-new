# Inequality Studio · 不等式证明工作台

纯静态、纯前端的不等式证明网站：输入不等式，引擎用 **BigInt 有理数精确计算**给出可逐行检查的证明（积分表示 + 非负性证书 + 数值核对），所有计算都在浏览器本地完成。

## 运行

无需构建。直接用任意静态服务器打开即可（ES 模块需要 http 协议）：

```bash
cd inequality-studio
python3 -m http.server 8765
# 浏览器打开 http://localhost:8765/          （主工作台：注意力积分 / Triples / 几何）
# 浏览器打开 http://localhost:8765/sos.html  （SOS Prover：复刻 foreverhaibara Triples 界面）
```

回归测试（Node ≥ 18）：

```bash
node tests/run.mjs      # 注意力积分：18 个积分族矩量核验 + 38 道例题
node tests/triples.mjs  # Triples / 几何 25 道 + 8 个强制用例（Vasc/轮换/分式/abc=1/切线/cyc）
node tests/pipeline.mjs # 统一证明链路：IR / rewrite / rank / 五法官 / 四种终态 + 端到端证伪用例
node tests/gate.mjs     # 九套回归 + 2,000 题红线（FP=0 / FD=0 / crash=0）
node tests/set2000.mjs  # 固定 2,000 题全量测试集（1,060 道竞赛真题 + 940 道精确参数化题）
```

### 测试集与来源

`tests/data/set2000.json` 固定 2,000 题：1,060 道本地竞赛真题（`training1060.json`）+ 940 道由经典不等式族精确参数化生成的机器可判定题（平方、Schur、Nesbitt、Cauchy、绝对值三角、Ravi 三角形、一元区间、abc=1 与可判假变形）。联网参考来源为 IneqMath（AI4Math/IneqMath，1,252 训练 + 200 测试 + 100 开发题，存于 `tests/data/web/`）与 AoPS / Evan Chen 竞赛题库；因自然语言「求最大常数」题无法直接机器判定，测试集采用其定理族生成可精确复核的实例。生成脚本：`node tests/data/build_set2000.mjs`（固定随机种子，可复现）。

### v2 深度升级（本地引擎）

- **SOS 仿射解空间搜索**：`linSolveAffine` 求 Gram 矩阵仿射解空间，对对称/轮换式用置换不变约束降维（并查集合并轨道），Jacobi 特征值 + 坐标搜索最大化最小特征值，连分数有理化后精确 `LDLᵀ`，并把 $\sum d_iQ_i^2$ 用 `Poly` 逐项展开与原式比对。可本地证明 **Vasc** `(a²+b²+c²)² ≥ 3(a³b+b³c+c³a)` 等轮换四次式。
- **Buffalo Way**：三元轮换/非对称齐次式的排序 + 差量代换，逐分支用 AM-GM/SOS 关闭。
- **切线法**：可分离 $\sum g(x_i)+c$ 在和约束下于均值点作一阶切线，Bernstein/Sturm 精确证明 $g-L\ge0$。
- **多项式分母通分**：`rationalToPoly` 支持 Nesbitt 等一般多项式分母。
- **等式约束**：`abc=1` 用 $a=x/y,b=y/z,c=z/x$ 齐次化；支持 $a+b+c=k$。
- **信任边界强化**：L0 快速反例初筛前置；等式约束参数化采样（和/积/球面/牛顿投影）+ 局部寻优；后端证书 `CyclicSum/SymmetricSum/Σ` 预处理核验收缩 skip。
- **P0 防伪证闭环**：`proveTriangle` 齐次 ravi-uvw 复用完整 r 单调/凹凸证书门槛；切线法校验各变量斜率一致并修正 `ΣL=Σb₀+b₁k`；签发拦截后才写信任徽章，unsolved 不再残留 L1；精确反例前置到所有启发式改写之前；倒数代换强制正性前提；严格号在等价改写中透传；机检导出按 IR 变量与约束动态生成。
- **新增精确通道**：绝对值三角 `|X|+|Y|≥|X+Y|`（`absTri` 节点）、`√(X²+Y²)≥(X+Y)/√k`（`radical/sqrtLower`）、四元 Lagrange 与乘积型 SOS 的 `wsos` 低秩分解、盒约束 De Casteljau 二分 Bernstein（`boxRefine`）、二次等式约束齐次化后接通 pqr/uvw、分母 Sturm 无零点复核、同步时间预算的线性消元。

## 模块

| 模块 | 功能 |
| --- | --- |
| Home | 概览与快速试算 |
| 注意力积分 | 常数不等式 $u>v$：自动寻找 $u-v=\int_0^1 f(x)\,dx$（$f$ 的每个因子显然非负），给出待定系数、非负证书、被积函数图、数值核对，可复制 LaTeX / Markdown |
| Triples | 多元多项式不等式，调度顺序：通分规范化 → 对称齐次走 pqr/uvw（关于 $r$ 单调/凹凸 → $b=c$ 代入 → Bernstein/Sturm）→ 实数域 SOS → AM-GM（非负）→ Buffalo Way（轮换/非对称）→ 切线法（和约束）。SOS 用仿射解空间 + 对称/轮换降维 + 半正定搜索 + 连分数有理化 + 精确 LDLᵀ + Poly 恒等核验，可证 Vasc；支持多项式分母（Nesbitt）、$abc=1$ 与 $a+b+c=k$ 约束、`cyc()/sym()` 求和简写。别名 `proveAlgebraic`。支持任意元数 |
| **统一证明**（`verify`） | 单一入口跑完整链路 `parse → rewrite → rank → prove → verify → judge → explain`。展示 IR（次数/齐次/对称/定义域/歧义）、rewrite 候选（tactic + 适用条件 + cost）、符号启发式 rank（明确标注非神经排序）、六项分步讲解（可折叠、可复制）、五法官自检（final_answer / toy_case / logical_gap / numerical_approximation / numerical_computation）、数值反例与数值恒等核验。常数走注意力积分，多元走 SOS/AM-GM/uvw；信任边界：外部证书须过数值核验，证伪必给可复核反例，解不出如实标注卡点 |
| Geometry | 三角形边不等式：Ravi 代换 $a=y+z$ 后走同一套 uvw 流程 |
| GeoGebra | 页内嵌入 GeoGebra 经典版（官方 Apps API）；注意力积分的每个片段可一键「在 GeoGebra 中绘制」 |
| Blog / About | 方法说明、技巧、实现细节与已知限制（含「信任边界」说明） |
| **Resources** | 按用户提供清单整理的工具入口：配方生成（Triple-SOS / TxGraffiti）、AI 与形式化（Estimates / IneqMath / ReasLab / AIPS）、信息论不等式（AITIP / PSITIP，本站不覆盖，建议专门工具）、题库与可核验证明（有解实验室 / AoPS / 组卷网） |
| **SOS Prover**（`sos.html`） | 复刻 [foreverhaibara Triples](https://foreverhaibara.github.io/#/triples) 的界面与协议：输入「表达式 ≥ 0」+ 不等式/等式约束，直连官方 Gradio SOS 后端（`/sum_of_squares`），返回 Solution / LaTeX / Aligned LaTeX 三种证书；后端不可用时回退本地引擎。含 6 个经典示例（ Motzkin / Schur / Nesbitt / Lax-Lax / IMO-2000 / Butterfly ）与 Documentation 页 |

## 输入语法

- 运算：`+ - * / ^`，括号；幂优先于乘除。隐式乘法不保证，请显式写 `*`。
- 常数：`pi`、`e`、`C`（Catalan）、`varphi`、`gamma`、`ln(q)`、`ln(q)^n`、`sqrt(q)`、
  `e^q`、`q^q`（如 `(5/3)^(5/3)`）、`sin(q)`、`cos(q)`、`tan(q)`、`cot(q)`、`sinh(q)`、`cosh(q)`、`tanh(q)`、`coth(q)`、
  `arctan(q)`、`arcsin(q)`、`arccos(q)`、`arsinh(q)`、`arcosh(q)`、`e^(q*pi)`、`zeta(2m+1)`；`q` 为有理数。
- 关系符：`>`、`>=`、`<`、`<=`。方向写反会自动改证"右边减左边"。
- 可在式子末尾追加 `search=40` 扩大多项式搜索范围（更紧的界需要更高次数）。
- Triples / Geometry：变量 `a b c d …`（任意元数）；条件框可填 `a+b+c=3`、`ab+bc+ca=1` 等。Geometry 固定用三角形三边 `a b c`。

## 已验证例题

注意力积分 30 题（内置例题）：$\pi^3>31$、$\pi<22/7$、$e^3>20$、$\pi^2>\sqrt{97}$、$e^\pi>\!22$、$e^{3\pi/4}>\!21/2$、$79\pi>91e$、$e^2-e^{1/2}-\cos 1>5.2$、$e\pi+\varphi+\sin 1<11$、$\tan(6/5)>2$、$\arccos(2/3)<6/7$、$(\ln 2)^2>17/36$、$\zeta(3)>119/99$、$\gamma>4/7$ 等；Triples 20 题含 Schur、五次 Schur、分式、条件非齐次、轮换式（AM-GM）、实数域完全平方与四次型（SOS）、四元/五元；三角形 4 题。浏览器全站 54 题逐题验证全部「已证明」，无页面错误。

## 已知限制

- 常数部分支持一个乘积项；三个及以上常数的乘积、多个不同根式混合暂不支持。
- 多元部分：uvw 要求多项式对称、$r$ 次数不超过二、非齐次式给出 $a+b+c=k$ 型条件；不满足时依次尝试 AM-GM（变量非负）与 SOS（全体实数）。SOS 仅覆盖能找到半正定 Gram 矩阵的多项式（典型如二次型、完全平方、部分四次型），一般高次 SOS 需真正的半定规划，未实现时会如实报错。
- GeoGebra 画板依赖外站脚本（数 MB），首次加载可能需要十几秒；不可用时回退为在线版嵌入。
