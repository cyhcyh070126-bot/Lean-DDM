# Lean-DDM

**域分解方法的 Lean 4 证明库 · Domain decomposition methods in Lean 4**

当神经算子替代一个有限元子域时，迭代量不再变化能说明界面已经平衡吗？从一根杆开始，沿着静态凝聚、Schwarz 校正和界面残差，追到可验证的代理验收与回退策略。

[中文推导](Blueprint/Derivation.zh-CN.md) · [交互图谱](Website/index.html) · [文献溯源](LiteratureSurvey.md) · [复现与审计](Verification/README.md) · [实验](Experiments/README.md) · [研究进度](PROGRESS.md)

> 私有研究仓库。下载 [Website/index.html](Website/index.html) 后直接用浏览器打开。所有图、公式、声明、索引和实验轨迹都已内嵌。GitHub 文件预览不会执行页面脚本。没有部署 Pages。

## 一个可以直接检查的反例

把两段杆的界面刚度取为 $D=3,N=1$，界面载荷取 1。真解为 $1/4$，选择 $\omega=1/4$ 本可一步解出。如果神经算子返回的反力多了 $1/5$，相同的更新却会从任意初值一步到达 $1/5$。从此位移增量为零，真实反力残差保持 $-1/5$。[有理数证明](DDM/Bar.lean)

第二个反例更能说明导数的重要性。设 $b_\varepsilon(x)=\varepsilon\sin(8(x-1/4)/\varepsilon)$，则幅值可以任意小，在真解处还完全准确。更新映射在真解处的导数却等于 $-2$，任何邻域内都不能严格收缩。[局部导数与反例](DDM/Sensitivity.lean)

## 主要结果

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
- 19 个数学模块，**155 条具名定理、81 个具名定义**。另外 194 条为技术辅助或无单独定位的内核声明。完整图共 430 项。按类型和证明体分开计数为 1,377 条有类别的引用，按端点合并为 968 对直接依赖，6 个递归自引用另存。
- [定理清单](TheoremInventory.json)有 236 项。47 项含逐条公式、条件和证明思路。15 项有[逐条文献或库声明对照](Blueprint/sources.json)。其余保留 Lean 原始类型、源码和模块背景。没有确认原文逐条对应的编号保持空值。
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

尚未完成具体 Sobolev 迹空间、网格无关常数、完整 Xu–Zikatanov 恒等式、浮动子域、FETI、BDDC、非线性时序耦合或一般 IQN 收敛理论。没有将任何结果标为首次发现。详见 [阶段规划](ROADMAP.md)、[候选定理](THEOREMS.md)与[发现记录](DISCOVERY.md)。
