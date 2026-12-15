# Lean-DDM

**域分解方法的 Lean 4 证明库 · Domain decomposition methods in Lean 4**

从 Schwarz 的交替边值问题出发，研究重叠和非重叠子域交换什么、误差怎样传播、什么时候能收敛到正确解。这里把原始论文的位置、推导、可运行的 Lean 证明和真实依赖分别记录。

[经典原文导读](References/Classical.md) · [数学推导](Blueprint/Classic.md) · [49 组命题索引](References/ClassicIndex.md) · [交互图谱](Website/index.html) · [文献溯源](LiteratureSurvey.md) · [复现与审计](Verification/README.md) · [实验](Experiments/README.md) · [研究进度](PROGRESS.md)

> 私有研究仓库。下载 [Website/index.html](Website/index.html) 后直接用浏览器打开。所有图、公式、声明、索引和实验轨迹都已内嵌。GitHub 文件预览不会执行页面脚本。没有部署 Pages。

## 迭代快不动了，算准了吗？

在 $[0,2]\times[0,\pi]$ 上解 $\Delta u=0$，外边值全为零。左右矩形在 $x=1\pm d$ 处传值，重叠宽度 $2d$。初值取 $\sin y$，以第 0 轮标记初始输入。取 $d=10^{-5}$，第 5 轮到第 6 轮的整条传值线最大变化约为 **0.0000525**，但第 5 轮的真实最大误差约为 **0.999737**。仅检查变化小于 $10^{-4}$ 会误停。

打开[离线图谱](Website/index.html)的 **停机判据**，可以改变重叠宽度和轮数，或从下表进入证明。

| 问题 | Lean 证明 | 结论 |
|---|---|---|
| 从连续边值出发，迭代真能启动吗？ | [Rectangle.end_to_end](DDM/Rectangle.lean#L96) | 先证明矩形问题可解，构造交替序列，并证明两块上一致趋于唯一真解 |
| 不知道真解，如何保证当前误差小？ | [Stopping.accept](DDM/Stopping.lean#L49) | 若整条传值线的相邻输入差不超过 $(1-q)\tau$，两域场误差都不超过 $\tau$ |
| 省去 $1-q$ 会怎样？ | [Thin.false_stop](DDM/Thin.lean#L89) | 对每个固定轮数和任意正阈值，存在会误导增量判断的精确调和解列 |
| 重叠趋零时，要增加多少轮？ | [Budget.uniform_iff](DDM/Budget.lean#L88) | 对初始界面误差至多 1 的所有数据统一收敛，当且仅当 $m_jd_j\to+\infty$ |
| 两段不同材料只在端点相接时，怎样松弛？ | [Layers.solution](DDM/Layers.lean#L65) 与 [Layers.uniform_iff](DDM/Layers.lean#L123) | 从一维两段方程和通量守恒推出两场收敛的精确权重区间 |

前两条对任意 $0<b<a<L$、$H>0$ 的等高重叠矩形成立，取 $q=b(L-a)/(a(L-b))$。第三、四条针对上面的对称矩形族。第五条另用一维 D–N 法。均假定子问题精确求解。演示中的小数由公式浮点计算。

[逐步推导与量词](Blueprint/Rectangle.md) · [两种材料的无重叠法](Blueprint/Layers.md) · [如何判断一个形式化证明回答了研究问题](Blueprint/ResearchAudit.md)

## 从三个问题读经典 Schwarz 方法

**一轮能消掉多少误差？** 先取单位区间，左域到 $a=3/4$，右域从 $b=1/4$ 开始。左、右依次传递 Dirichlet 值，每次传值都把界面误差缩为原来的三分之一，一整轮剩九分之一。对一般 $0<b<a<L$，共同连续源项的两个解相减给出线性函数，因此

$$
e_{n+1}=\frac{b(L-a)}{a(L-b)}e_n.
$$

**没有重叠时怎么改？** 如果 $a=b$，上式因子为 1。在 $c$ 处切开，改成左边接收值、右边接收导数，对右边解出的新值加权 $\omega$。误差变为 $(1-\omega L/c)e_n$，所有初值收敛的精确区间是 $0<\omega<2c/L$。

**不知道几何收缩常数，还能证明收敛吗？** 设 $U,W$ 是实 Hilbert 空间 $H$ 的两个闭子空间。每次在一个子空间中找校正量，使剩余误差的能量范数最小。轮流校正后，误差趋于初值在 $U^\perp\cap W^\perp$ 上的正交投影。因此

$$
\left[\forall e_0,\ \big((I-P_W)(I-P_U)\big)^n e_0\to0\right]
\quad\Longleftrightarrow\quad \overline{U+W}=H .
$$

| 证明路径 | Lean 文件 | 需要留意的条件 |
|---|---|---|
| P → S → A | [局部解的存在与唯一](DDM/Poisson.lean) → [顺序传值](DDM/Schwarz.lean) → [并行传值](DDM/Parallel.lean) | 一维常系数。相同因子对应顺序一轮、并行两轮 |
| D → N → F → W | [D–N 与 N–N](DDM/Transmission.lean) · [对偶算法](DDM/Dual.lean) · [权重约定](DDM/Conventions.lean) | 一维，两个外端均有 Dirichlet 约束。区分半跳量和全跳量 |
| R | [Robin 子问题与收敛](DDM/Robin.lean) | 一维相同正阻抗。两侧外向法线相反 |
| M → B → H | [矩形最大值原理](DDM/Maximum.lean) → [屏障](DDM/Strips.lean) → [一致收敛与重叠区拼合](DDM/Alternating.lean) | H2 以相容局部解列为输入。下面两条路线补全解的构造与极限性质 |
| I → E → B2 → D5、D6 | [复解析极限](DDM/Interior.lean) → [边值逼近](DDM/Edge.lean) → [四边合成](DDM/Boundary.lean) → [矩形 Dirichlet 解](DDM/Dirichlet.lean) | 四角相容，四条边上分别连续 |
| C → T | [闭矩形上的交替法](DDM/Rectangle.lean) → [停机](DDM/Stopping.lean) → [反例](DDM/Thin.lean) → [充要条件](DDM/Budget.lean) | 整条传值线的最大值，不可直接改成有限采样 |
| D → L | [分片常系数的两段传输问题](DDM/Layers.lean) | 新值权重，按相同坐标方向计算导数 |
| V → 定量估计 | [交替投影与最小化](DDM/VonNeumann.lean) → [稳定分解](DDM/Stable.lean) | 前者给出逐初值极限。后者在更强的假设下给出速率 |

在图谱里点 **经典原典**，再搜 C2、T4、L2、H2、D4 或 V4。每组都可以跳到完整假设、源码、公理和直接依赖。原文页码和本库证明范围并列，模型特例单独说明。当前经典专题有 20 个模块，190 条定理和 67 项定义。[核验映射](Verification/formalization.json)覆盖全部 257 项。

## 前期应用研究

[早期推导](Blueprint/Derivation.zh-CN.md)还包括静态凝聚、子域代理误差与验收条件。以下保留既有结果，经典专题可以独立阅读。

### 一个可以直接检查的反例

把两段杆的界面刚度取为 $D=3,N=1$，界面载荷取 1。真解为 $1/4$，选择 $\omega=1/4$ 本可一步解出。如果神经算子返回的反力多了 $1/5$，相同的更新却会从任意初值一步到达 $1/5$。从此位移增量为零，真实反力残差保持 $-1/5$。[有理数证明](DDM/Bar.lean)

第二个反例更能说明导数的重要性。设 $b_\varepsilon(x)=\varepsilon\sin(8(x-1/4)/\varepsilon)$，则幅值可以任意小，在真解处还完全准确。更新映射在真解处的导数却等于 $-2$，任何邻域内都不能严格收缩。[局部导数与反例](DDM/Sensitivity.lean)

### 先前的证明路线

| 问题 | 本库结论 | 证明 |
|---|---|---|
| 子域内部消元 | 正定分块系统的舒尔补正定，内部调和延拓唯一达到最小能量，凝聚方程等价于原方程 | [Schur](DDM/Schur.lean) · [Interface](DDM/Interface.lean) |
| 重叠与非重叠交换 | 一维重叠传值的斜率阈值与不等刚度 D–N 的准确松弛区间 | [Bar](DDM/Bar.lean) · [Coupling](DDM/Coupling.lean) |
| 有限子空间校正 | 稳定分解给出加法平均和乘法顺序扫收敛。顺序扫允许重复编号 | [Projection](DDM/Projection.lean) · [Stable](DDM/Stable.lean) · [Many](DDM/Many.lean) |
| 最坏扰动 | 实标量、独立模态区间和允许跨模态耦合的向量判据。单个 Robin 反射符号的极小极大参数 | [Error](DDM/Error.lean) · [Robust](DDM/Robust.lean) · [Modes](DDM/Modes.lean) · [Vector](DDM/Vector.lean) |
| 验收与回退 | 真实残差的位移误差证书、相对修正误差的步长阈值及反例、公共界面组装与缓存增量收敛 | [Guard](DDM/Guard.lean) · [Pair](DDM/Pair.lean) · [MatrixEnergy](DDM/MatrixEnergy.lean) · [Assembly](DDM/Assembly.lean) · [Refresh](DDM/Refresh.lean) |
| 加速器 | 标量 Aitken 与单列 IQN–ILS 的等价条件，多列仿射残差的偏差分解 | [Acceleration](DDM/Acceleration.lean) · [Multisecant](DDM/Multisecant.lean) |

### 代理的统一收缩条件

在标量 D–N 中，$D,N>0$，松弛系数 $\omega>0$，$L$ 是反力误差的全局 Lipschitz 上界。对所有允许的偏差函数存在共同的严格收缩因子，当且仅当

$$L<D+N,\qquad \omega(D+N+L)<2N.$$

还需确保真解处偏差为零，才能直接推出收敛到准确平衡点。重叠模型的误差对象是位移。若单位区间以宽度 $0<d<1$ 对称交叠，仅第一次传值受扰动，则统一收缩要求 $L_{\mathrm{disp}}<4d/(1-d^2)$。

### 可拒绝代理的矩阵迭代

令 $A=N+D$，$N\succ0$，$D\succeq0$，$A\preceq\Lambda N$。记真反力 $F(x)=Ax-f$，提议修正 $v=N^{-1}(F(x)+\delta)$，偏差修正 $t=N^{-1}\delta$，$Q_N(y)=y^\top Ny$。当 $Q_N(t)\le\eta^2 Q_N(v)$ 时使用候选，否则退回准确步。若 $0\le\eta<1$ 且

$$0<\omega<\frac{2(1-\eta)}{\Lambda},$$

则所有通过此规则生成的闭环能量误差趋零。成比例的刚度矩阵可使上端点处每步通过验收且误差振荡。[完整矩阵证明](Blueprint/MatrixEnergy.md)给出反例和换算。[增量缓存方案](Blueprint/Refresh.md)用一个已知的线性近似误差界代替每次判定中的真实反力调用。

## 训练一个小型界面算子

固定网格的二维标量扩散问题，每侧 128 个 P1 三角形，共 7 个界面自由度。以分支与主干网络预测一侧的界面节点反力。留出集相对误差为 1.66%。采用相同的载荷、初值、松弛和真实残差停止准则。

| 闭环 | 步数 | 最终真实相对残差 | 更新记录 |
|---|---:|---:|---|
| FE–FE | 15 | $4.74\times10^{-11}$ | 全部准确 |
| FE–NO | 32 | $1.44\times10^{-2}$ | 达到步数上限 |
| 逐步验收 | 15 | $5.57\times10^{-11}$ | 13 次回退 |
| 缓存增量 | 16 | $2.74\times10^{-11}$ | 8 次刷新 |

![四种算法的真实相对残差](Experiments/traces.svg)

蓝色为 FE–FE，橙色为直接代理，绿色为逐步验收，紫色为缓存增量。后两条曲线与参考解法部分重合。每步都计算真实残差用于诊断和停止。刷新计数不能当作加速比。对离散矩阵采用有理数消元复查两个上界。Lean 证明了分块半正定或 Gram 分解足以推出所需的线性误差界，具体数字由 Python 复算。浮点运算与网络参数尚未被形式化认证。[实验条件、复现与局限](Experiments/README.md)

### 怎样接到现有的 FEM–NO 求解器

先固定一张网格和一个载荷步。从同一个界面位移 $x$ 出发，记录代理反力、两个参考子域的外向反力以及实际采用的位移修正。将两侧反力放到同一自由度顺序和对偶空间后相加。若网络输出边界应力，先按有限元边界形函数积分成节点力。直接把应力采样值和节点力相加会混淆量纲。

- **判断能否停机**　设参考反力和为 $r$，解 $Nw=r$。在上文的线性模型下，$Q_A(x-x_*)\le r^\top w$，其中 $x_*$ 是准确离散平衡点。给定能量范数容差 $\tau$，检验 $r^\top w\le\tau^2$ 即可。[不等式推导](Blueprint/MatrixEnergy.md)中的第二步给出依据。上表用的是便于画对照曲线的相对残差。
- **判断是否采用代理步**　用前述相对检验或具有离线界的缓存方案。即便相邻位移几乎不变，也要另行检查停机条件。
- **判断是否值得加速**　分别统计训练、预计算、验收、参考子域调用和总墙钟时间。带 Aitken 或 IQN 的新步须重新满足相应假设。先前固定松弛的证明没有覆盖任意外推步。

这里没有对局部峰值应力、材料非线性和非匹配网格给出误差证书。

## 证据与复现

- Lean 4.36.0，Mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。[工具链](lean-toolchain)和[完整依赖锁](lake-manifest.json)随仓库提交。
- 39 个数学模块，**345 条具名定理、148 个具名定义**。另外 266 条为技术辅助或无单独定位的内核声明。完整图共 759 项。870 条类型引用和 1,954 条正文引用共 2,824 条，按端点合并为 2,070 对直接依赖，6 个递归自引用另存。
- [定理清单](TheoremInventory.json)有 493 项。304 项含逐条公式、条件和证明思路。272 项有[逐条文献或库声明对照](Blueprint/sources.json)。其余保留 Lean 原始类型、源码和模块背景。没有确认原文逐条对应的编号保持空值。
- [审计](Scripts/Audit.lean)遍历内核环境并检查公理闭包，[逐模块重放](Verification/replay.txt)单独运行 leanchecker。[编译日志](Verification/build.txt)及[源码指纹](Verification/snapshot.json)可复核。本项目只接受 propext、Classical.choice、Quot.sound 的子集。
- [Linux CI](https://github.com/cyhcyh070126-bot/Lean-DDM/actions)同时检查证明、图谱与训练结果。[仓库级复验命令](Verification/README.md)包括首次获取缓存、完整构建和离线浏览器检查。

在安装 elan 和 Python 后，从项目根目录执行

```sh
python Scripts/verify.py --cache
```

使用已有的固定版本工具链时可提供 `--lean-bin`。安装 [NumPy 依赖](Experiments/requirements.txt) 后加 `--train` 将同时重训网络。

## 如何读图

![由实际导入及声明成员生成的模块图](Website/atlas.svg)

长枝来自模块导入，短枝表示具名成员。布局改编自 [MIT LAMM](ThirdParty/LAMM/NOTICE)。声明之间的真实依赖另由 Lean 抽取，可下载 [JSON](dependency_graph.json) 或 [GraphML](Website/dependencies.graphml)。[概念路线](Blueprint/concepts.json)由人工整理，[历史引文](References/history.json)来自 Crossref。后两种关系不参与形式证明计数。

## 未完成的研究

尚未完成 Schwarz 原图中圆和正方形上的存在性论证、一般二维子域的调和解构造、具体 Sobolev 迹空间、网格无关常数、完整 Xu–Zikatanov 恒等式、浮动子域、FETI、BDDC、非线性时序耦合或一般 IQN 收敛理论。没有将任何结果标为首次发现。详见 [阶段规划](ROADMAP.md)、[候选定理](THEOREMS.md)与[发现记录](DISCOVERY.md)。
