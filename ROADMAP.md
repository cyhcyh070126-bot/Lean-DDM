# 完整研究路线
以下是长期任务池而非逐日等待指令的计划。各模块可按依赖并行推进。

## A. 调查与基础设施
调查 Mathlib、Meta ATLAS、Lean Blueprint、ProofGraph、Tau Ceti、形式化线性代数/PDE/FEM/DDM；逐项核实仓库、版本、许可证、定理覆盖和完成度。建立 Lean 4 + Mathlib 工程、CI、文献数据库、定理索引、依赖提取器及网站。区分未找到与不存在。
## B. 数学基础
线性空间、线性映射、矩阵代数、分块矩阵、逆、秩、核、正定与半正定、主子矩阵、谱定理、谱半径、诱导范数、条件数、扰动；Banach/Hilbert 空间、投影、双线性型、有界性、强制性、Riesz、Banach 不动点、Lax–Milgram；Sobolev 空间、弱导数、迹、Poincaré、Korn、椭圆 PDE、Dirichlet/Neumann/Robin 条件、线弹性及界面平衡。已有成果直接引用，缺失部分逐级补齐。
## C. FEM 与 Schur 补
Galerkin 正交性、Céa 引理、离散适定性、刚度矩阵组装、内部/界面自由度、分块 LU、Schur 补对称性与正定性、能量最小化、静态凝聚、内部解恢复、离散调和延拓、DtN 与 Schur 补等价、多子域界面组装。连续与离散理论分别建模。
## D. 重叠域分解
追溯经典 Schwarz alternating method、最大值原理、调和延拓、重叠宽度与收敛；抽象子空间分解、稳定分解、能量投影、加强 Cauchy–Schwarz、精确与非精确子空间校正；Xu 统一理论、乘法 Schwarz 误差传播与收缩、Xu–Zikatanov 恒等式；加法 Schwarz 谱界、条件数、松弛与 PCG；RAS、两层/多层 Schwarz、粗空间与可扩展性。区分迭代算法与预条件器，明确 H/h/δ 估计的适用条件。
## E. 非重叠域分解
界面迹空间、连续性与平衡、Steklov–Poincaré、DtN/NtD、原始/对偶 Schur 系统、D–N、N–N、Robin–Robin、FETI/FETI-DP、BDD/BDDC、约束与乘子、鞍点、粗空间、谱界与条件数。处理浮动子域、刚体模态、纯 Neumann 相容性及零空间，不默认局部算子正定。
## F. Optimized Schwarz
重叠与非重叠 Robin 传输、Fourier 模态分析、收敛因子、参数优化、离散与连续差异、多子域推广。根据 PDE、边界与几何明确假设。
## G. Inexact DDM
近似逆、近似局部求解、扰动界面算子、非精确子空间校正、残差估计、固定/变化误差、误差邻域、近似不动点存在唯一性、精确与近似解距离、Lipschitz 与 Jacobian 扰动、自适应求解精度。
## H. Scientific ML
抽象 Neural Operator（DeepONet/FNO/Transolver），算子逼近、稳定性、可微性、边界一致性、能量与 traction 一致性；FEM–NO 非重叠及重叠耦合、多子域、松弛、跨网格、敏感性、Jacobian 正则化、可微耦合；由收敛条件反向设计训练损失。区分数学假设、可计算证书与实验观察。
## I. 知识图谱与发现
自动提取真实 Lean 依赖、构建历史/概念/证明三层网络；交互网站支持节点详情、源码、数学公式、文献、路径、筛选、搜索、导出。利用已验证知识提出新猜想、搜索证明及反例、文献查重、验证后加入图谱。
## 验收
首个 MVP：可构建工程、Schur 到界面方程完整证明链、至少一个 DDM 结果、真实依赖图、交互网站、CI。长期验收：所有分支均有来源与状态，关键证明链闭合，新增结果具备数学审计和可复现证据。无固定完成期限。
