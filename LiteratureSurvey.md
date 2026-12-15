# 域分解的文献线索与形式化边界

[首页](README.md) · [阅读索引](References/reading.json) · [引文数据](References/history.json) · [机器验证清单](TheoremInventory.json)

**先读 [经典域分解原文导读](References/Classical.md)**，再按 [49 组命题及来源](References/ClassicIndex.md) 进入 Lean 声明。本次集中核对[矩形解的构造、后验停机和两种材料的传输](References/Classical.md)，区分原文结果、模型特化和本项目的独立推导。另有[对照 Lean-PF 的源码审查](Blueprint/ResearchAudit.md)，比较一个联合极限命题的物理含义及其量词。下表保留前期跨方向的调研。

前期以历史原典、算法论文、教材和可核对的形式化仓库为入口，沿参考文献扩展一跳。追踪的核心问题是界面传递量如何定义，何时收敛，哪些误差可以由求解器自行检验。以下是一份有明确覆盖边界的研究记录。原文编号仅用于定位。除非另有逐条对应说明，仓库证明的是表中列出的具体数学模型。

## 从 Schwarz 的构造到界面求解器

| 时间 | 文献与证据深度 | 在此项目中的作用和边界 |
|---|---|---|
| 1869 / 1870 | [Gander 的历史回顾](https://etna.ricam.oeaw.ac.at/vol.31.2008/pp228-255.dir/pp228-255.pdf) 将方法起点追至 1869。[Schwarz 原作印本](https://www.e-rara.ch/zut/content/zoom/29398855?query=Schwarz) 的书目年为 1870，另有[书目记录](https://books.google.com/books/about/Ueber_einen_Grenz%C3%BCbergang_durch_alterni.html?id=tMcxYAAACAAJ)。 | 从交替边值问题提取传值机制。Bar 证明一维仿射延拓组合。原作的二维区域、存在论和边界正则性均未形式化。 |
| 1964 | [Céa，Annales de l’Institut Fourier 14(2)](https://archive.numdam.org/articles/10.5802/aif.181/)，书目与论文入口。 | Projection 复用 Mathlib 的 Lax–Milgram，再从强制性、有界性及离散方程证明现代形式的准最优估计。离散解存在性与单元逼近误差另列。 |
| 1986 | [Bjørstad 与 Widlund，SIAM J. Numer. Anal. 23，1097–1120](https://doi.org/10.1137/0723075)，书目和摘要线索。 | 子结构方法的入口。项目中矩阵消元与界面反力采用共用自由度坐标，未移植原文的全部离散谱分析。 |
| 1991 | [Farhat 与 Roux，有限元撕裂与互联](https://doi.org/10.1002/nme.1620320604)，书目。 | FETI 的对偶约束、局部零空间和粗问题待加入。当前矩阵锚点要求正定。 |
| 1992 | [Xu，SIAM Review 34，581–613](https://doi.org/10.1137/1034116)。核对[原文 §4.1](https://numerik.mi.fu-berlin.de/wiki/SS_2020/NumericsIII_Dokumente/Xu92.pdf#page=12) 的 Theorems 4.1、4.4。 | 原文处理预条件谱估计和逐次子空间校正。Many 只用精确正交投影，以稳定分解和空间数给出充分界。没有搬用 OCR 中的常数或声称还原原定理。 |
| 2002 | [Xu 与 Zikatanov，JAMS 15，573–597](https://doi.org/10.1090/S0894-0347-02-00398-3)，书目与摘要。 | 目标是把乘积投影的精确范数与最优分解联系起来。现有单次能量恒等式与保守收缩估计尚不足以证明 XZ 恒等式。 |
| 2003 | [Dohrmann，约束能量最小化预条件器](https://doi.org/10.1137/S1064827502412887)，书目。 | 舒尔补上的调和延拓为后续 BDDC 提供局部工具。界面约束选取与尺度权重尚待处理。 |
| 2005 | [Toselli 与 Widlund 专著](https://doi.org/10.1007/b137868)。核对[第 2 章第 40 页节选](https://ndl.ethernet.edu.et/bitstream/123456789/22450/1/Andrea%20Toselli.pdf#page=54) 的 Assumption 2.2。 | 在同一能量空间直接假设平方和型稳定分解。本文的 C 作用于平方和。局部非精确求解、加强 Cauchy–Schwarz 与独立于网格的常数不能从这里自动推出。 |
| 2006 | [Gander，Optimized Schwarz Methods](https://doi.org/10.1137/S0036142903425409)，论文入口。 | Modes 针对给定正标量区间的单次反射系数。未将一般 PDE 约化为该符号，重叠引入的指数项也未包含。 |
| 2008 | [Gander，ETNA 31，228–255](https://etna.ricam.oeaw.ac.at/volumes/2001-2010/vol31/abstract.php?pages=228-255)。读到 [§3 与图 3.1](https://etna.ricam.oeaw.ac.at/vol.31.2008/pp228-255.dir/pp228-255.pdf#page=8)。 | 区分代数指标是否交叠和连续子域的几何交叠。两种说法需要显式给出限制、延拓和选取算子。 |

## 从界面加速到学习型子域

| 时间 | 文献与定位 | 本轮核对的问题 |
|---|---|---|
| 2008 | [Küttler 与 Wall，动态松弛](https://doi.org/10.1007/s00466-008-0255-5)，书目。 | 标量 Δ² 只作为可解原型。多向量动态松弛还涉及残差内积、退化分母和截断。 |
| 2009–2010 | [Haelterman 等的 QN–LS 分析](https://doi.org/10.1137/070710469)与 [IQN–ILS 和 GMRES 的比较](https://doi.org/10.1137/090750354)，书目。[Degroote 等，§4，式 (11a,b)](https://backoffice.biblio.ugent.be/download/940207/940246#page=10)，原文章节。 | 以 $r=G-I$ 计残差，残差差与输出差作不同的列。此库证明一维精确等价及多列仿射残差分解。尚未形式化 GMRES 等价、QR 筛选与历史重启。 |
| 2016 / 2021 | [RASPEN](https://arxiv.org/abs/1605.04419) 与 [SRASPEN](https://arxiv.org/abs/2103.16999)，预印本摘要。 | 区分子域内部非线性求解、界面外部求根以及非线性预条件。没有把普通 D–N 解释为 Newton 法。 |
| 2017 / 2022 | Mota、Tezaur 与合作者将 Schwarz 用于固体力学和瞬态动力学。由[重叠论文参考文献 24、25](https://arxiv.org/html/2504.11383v1) 追溯，尚待逐式核对原作。 | 固体力学边界、时间推进、应力恢复与非线性本构都超出本轮标量扩散试验。 |
| 2019 / 2020 | [Lu 等的 DeepONet 预印本](https://arxiv.org/abs/1910.03193) 与 [Spenke 等的多向量方法](https://doi.org/10.1016/j.cma.2019.112810)，摘要和书目。 | 训练算例使用分支与主干的内积架构。多向量加速中的跨步历史与逆 Jacobian 维护仍为待办。 |
| 2024 | [Machine learning and domain decomposition methods，§5.2](https://link.springer.com/article/10.1007/s44207-024-00003-y)，综述节选。 | 用网络替代子域算子、学习界面条件、学习预条件器是不同的数学任务。此处只实验第一类。 |
| 2025 | [Wang 等，重叠 FEM–NO，Algorithm 1](https://arxiv.org/html/2504.11383v1)，核对两侧位移交换及松弛步骤。 | Coupling 的一维原型只扰动第一道传值，第二道精确。不含完整时序、附加松弛或网格插值。 |
| 2025 | [相对非精确梯度下降的最坏情形分析](https://arxiv.org/html/2506.17145v1)，引言中相对真实梯度的定义。 | 本项目相对收到的修正计算误差。MatrixEnergy.rescaling 给出具体换算。两套变量未对齐前不可直接移植常数。 |
| 2026 | [非重叠 FEM–NO，§2.3，Algorithm 1，式 (26)–(27)](https://arxiv.org/html/2606.08796#S2.SS3)。[出版 DOI](https://doi.org/10.1016/j.cma.2026.119365) 在本次 Crossref 快照的 issued 字段为 2027。 | 文中 FE 先用上轮牵引求位移，NO 接收位移，界面应力混合后再投影成牵引。停止量是相邻位移变化。本文取凝聚节点反力偏差做模型，明确区分应力、牵引和节点力。两者年份分别按预印本与数据库记录显示。 |

**直接影响实现的符号约定**　若两边反力都以外法向为正，离散平衡为 $r_N(x)+r_D(x)=0$。应力到牵引需要法向，牵引到节点力还需要边界基函数和积分。此库从已经凝聚和装配的节点量开始。Bar.force_mix 只在一维、准确仿射受力侧和相同历史约定下等价。无法从这里推出一般应力松弛与位移松弛等价。

## 参考项目究竟做了什么

| 入口 | 实际采用的做法 | 证据与限制 |
|---|---|---|
| [MIT LAMM 的多尺度断裂](https://github.com/lamm-mit/multiscale-fracture-lean) | 从势函数、离散链、连续模型一路组织到带条件的传播结论。借用其[固定提交的绘图代码](https://github.com/lamm-mit/multiscale-fracture-lean/tree/6f32aaf17294dfb8ec21b880b705d37b4b0c9917/viz)，将导入画为长枝，将声明归属画为短枝。 | 阅读自述及绘图源码，按 Apache 2.0 保留 [LICENSE](ThirdParty/LAMM/LICENSE) 与 [NOTICE](ThirdParty/LAMM/NOTICE)。未移植断裂模型或代为重放其证明。 |
| [Lean-PF](https://github.com/dazhizhao/Lean-PF) | 关注长度尺度不敏感性及约束改变时的兼容条件。借鉴[展示层](https://github.com/dazhizhao/Lean-PF/tree/main/visualization)与[声明依赖](https://github.com/dazhizhao/Lean-PF/blob/main/verification/proof_graph.json)分离的做法。 | 对照源码、来源清单与验证产物。把“真解处反力准确”和“邻域迭代收缩”拆成两个可独立证伪的问题。未重跑外部仓库。 |
| [Meta ATLAS](https://github.com/facebookresearch/atlas-lean/blob/main/v1/README.md)、[Lean Blueprint](https://github.com/PatrickMassot/leanblueprint)、[ProofGraph](https://proofgraph.org/) | 可复用声明、自然语言证明线索、声明级图分析。 | 当前使用 Markdown 蓝图、Lean 环境提取器和离线 SVG。没有依赖或部署这三个系统。 |
| [PDEAtlas](https://lean-dojo.github.io/PDEAtlas/index.html)、[OpenMath](https://github.com/uw-math-ai/OpenMath)、[Tau Ceti](https://github.com/TauCetiProject/TauCeti) | 调查 PDE 基础、数值分析课程与按审查规则组织的数学库。 | 只核对目录和公开说明，待复查版本、声明与许可证。 |
| [SciLean](https://github.com/lecopivo/SciLean)、[Lean Computational Mathematics](https://github.com/the-numerical-proving-ground/lean-computational-mathematics) | 可微计算与计算数学的复用候选。 | 未加入构建依赖。当前核心外部数学库只直接依赖 Mathlib。 |

## 证据管理和下一轮检索

[Crossref 快照](References/crossref.json) 从 40 个种子 DOI 得到 1,041 条参考文献记录。646 条含 DOI，共 644 对不同的被引与施引关系。其余 395 条缺 DOI。512 条有题名元数据，另有 5 个未匹配 DOI。原文定位与版本指纹见[原文索引](References/ClassicIndex.md)。短阅读索引与元数据存在交集，不能相加当作独立论文数。引用方向按被引文献指向施引文献。年份使用登记字段，不据此推断优先权。

- 复核命题时先读原作数学条件，再写本地陈述并注明删去或增加的条件。数据库书目只能作为线索。
- 当前优先从 Babuška 1958 定理 2 的推论走向 Ciaramella–Gander 2018 第三篇定理 2.6，分别检查稠密、闭和和稳定分解。保留 [原件证据](References/reading.json) 和本地定理间的差异。
- 早期扩展计划保留相对非精确 Richardson、inexact gradient、defect correction、surrogate management、adaptive model switching、preconditioned trace error 和 non-intrusive global–local coupling。优先对照增量缓存的偏差证书及步长端点。
- 本轮没有建立数学首创性。对证明技术的组合、已有推论的首次 Lean 实现以及新的数学定理分别记录。任何一个都不能单凭仓库没有搜到相同标识符来认定。
