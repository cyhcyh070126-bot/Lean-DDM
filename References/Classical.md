# 从 Schwarz 的交替构造到子空间校正

[首页](../README.md) · [49 组命题与原文](ClassicIndex.md) · [数学推导 A–N](../Blueprint/Classic.md) · [离线图谱](../Website/index.html) · [文献数据](reading.json)

**把一个区域拆成两块，轮流解局部问题，为什么能得到同一个答案？** 历史上有两条思路。第一条追踪边界误差在空间中如何衰减。第二条追踪每次局部校正消除了哪些误差。它们都能证明收敛，能给出的信息却不同。

| 想查的问题 | 先读哪一页 | 本库可以检查的结论 |
|---|---|---|
| 没有预先给出全域解，能否说明两列局部解会合到一起？ | [Schwarz，1870，印本 p.280](https://www.e-rara.ch/download/pdf/29398852.pdf#page=11) | [H2](../DDM/Alternating.lean) 已给定相容的矩形调和解列时，两列一致收敛且重叠区极限相同 |
| 看不到收缩常数，轮流消除误差还有保证吗？ | [Babuška，1958，pp.330–332](https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf#page=4) | [V3–V5](../DDM/VonNeumann.lean) 在实 Hilbert 空间给出极限、全初值消失的充要条件与最小化解释 |
| 把几何重叠缩小到零会怎样？ | [Gander，作者稿 §§2.1–2.2](https://www.unige.ch/~gander/Preprints/7Things.pdf#page=8) | [S3](../DDM/Schwarz.lean) 同一点重复交换 Dirichlet 值会停滞。[D4](../DDM/Transmission.lean) 改传导数后可计算精确步长区间 |
| 同样的公式，为什么收敛轮数或步长差一倍？ | [Bourgat 等，p.5](https://www.ddm.org/DD02/Variational_Formulation_and_Algrithm_for_Trace_Operator_in_Domain_Decomposition_Calcula.pdf#page=3) 与 [Lions III，p.206](https://www.ddm.org/DD03/On_the_Schwarz_Alternating_Method_III_A_Variant_for_Nonoverlapping_Subdomains_%28Lions%29.pdf#page=5) | [W1–W2](../DDM/Conventions.lean) 对齐载荷、权重约定。[R2–R3](../DDM/Robin.lean) 分清新值和旧值 |

## 一　从 19 世纪的存在性问题出发

[历史研究](https://www.unige.ch/~gander/Preprints/gander_mini_11.pdf#page=5)把问题放回 Dirichlet 原理与保角映射的背景。要从一个有下界的能量求解边值问题，还需证明最小值可达。Schwarz 选择用已知可解的简单区域构造新解。[Gander 的 2008 年回顾](https://www.unige.ch/~gander/Preprints/SchwarzHistorical.pdf#page=3)提到 1869 年。[馆藏印本](https://doi.org/10.3931/e-rara-119443)和 Gander–Wanner 的文献 18 给出 1870 年。下面使用印本页码，保留这两个不同的时间信息。

逐页核对 [Schwarz 原文](https://www.e-rara.ch/download/pdf/29398852.pdf#page=6) 可见证明结构。

| 印本页 | 读到的数学动作 | 本库对应步骤和改变 |
|---|---|---|
| 275–276 | 先得到内部的严格界。随后用双缸气泵描述交替操作 | [Maximum](../DDM/Maximum.lean) 在矩形上证明比较原理。这里选用扰动函数与坐标方向的二阶条件 |
| 277 | 以圆和正方形给出两个交叠区域 | [Strips](../DDM/Strips.lean) 改为两个等高矩形，直边允许用显式线性函数比较 |
| 278–279 | 区分两个方向的估计，控制同一子域上相邻求解的差 | [Alternating](../DDM/Alternating.lean) 先把固定外边界数据相减，再估计增量 |
| 280 | 对增量求和，比较两个极限在公共部分的值 | [glue](../DDM/Alternating.lean) 证明两个连续极限在整块重叠区相等 |

把两侧传值线放在 $b<a$，长度为 $L$。左侧用屏障 $Mx/a$，右侧用 $Mb(L-x)/(a(L-b))$。一轮后得到

$$
q=\frac{b(L-a)}{a(L-b)},\qquad 1-q=\frac{L(a-b)}{a(L-b)}.
$$

在一维，局部问题由两次积分和端点插值构造，解差一定是直线，因此 $q$ 是精确的界面误差倍率。在二维矩形，它是这一对屏障给出的上界。已有初始增量界 $M$ 时，第 $n$ 项到极限的余项不超过 $Mq^n/(1-q)$。证明从局部解列出发，无需假设已有全域解。

**现在可以只给边值启动。** [C2](../DDM/Rectangle.lean#L96) 对两块等高矩形完成了从四条相容连续边值和初迹到解列、唯一全域解和两场收敛的证明。[D6](../DDM/Dirichlet.lean#L102) 另证闭矩形上一致极限的调和性，进而补出 H2 的内部方程。原图的圆与正方形几何仍在此结论之外。

### 怎么从原文走到可以检验的命题

| 阅读位置 | 借用的数学想法 | 本库另行证明 |
|---|---|---|
| [Chasnov §8.7.1](https://www.math.lamar.edu/faculty/maesumi/Syllabi/differential-equationsJeffreyRChasnov.pdf#page=124) | 矩形边界上的正弦模式和法向双曲正弦 | [E1–E2](../DDM/Edge.lean) 用分点代数与正权重逼近端点为零的连续函数。[B2](../DDM/Boundary.lean) 再补四角 |
| [Mathlib 的 Borel–Carathéodory 不等式](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Complex/BorelCaratheodory.lean) | 小圆盘上的全纯函数估计 | [I2](../DDM/Interior.lean) 将实部的一致 Cauchy 性提升到局部归一化后的复函数，再取极限 |
| [Gander 等 §4](https://www.unige.ch/~gander/Preprints/fvca2020_recouvrement.pdf#page=5) | 矩形子域的逐模态分析 | [T2–T4](../Blueprint/Rectangle.md) 只用一个正弦模式做必要性，结合任意相容数据的上界，得到参数序列的充要条件 |
| [Ali Hassan 等，2018，摘要](https://doi.org/10.1515/cmam-2018-0010) | 后验控制和停止准则是已有的研究问题 | [T1](../DDM/Stopping.lean) 对精确连续 Dirichlet 传值给出整条界面判据，无混合元离散或 Robin 假设 |
| [Gander §2.2](https://www.unige.ch/~gander/Preprints/7Things.pdf#page=12) 及[异质扩散问题摘要](https://arxiv.org/abs/2111.11085) | 非重叠松弛与系数反差的影响 | [L1–L2](../Blueprint/Layers.md) 直接从两段独立源项和加权通量连续推出解的存在性、唯一性和场收敛的精确参数区间。后一个文献采用不同的全局与局部方法 |

这里的编号均为本库编号。对照的文献用于辨认问题、模型或证明技术。没有将这里的反例、判据逐字归于上述作者。

## 二　从最大值原理走到投影

[1958 年原文第 329 页](https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf#page=3) 给出了很好的转折点。对双调和等高阶问题，二阶调和函数的最大值论证不能直接移植。Babuška 因此回顾变分、投影及积分方程路线。这一页和[原文书目](https://dml.cz/manakin/handle/10338.dmlcz/100308)可以向前追到以下节点。

| 年代 | 资料 | 阅读判断 |
|---|---|---|
| 1933 / 1950 | [Netyanun 与 Solmon，2006，p.644 及文献 13](https://www.math.utoronto.ca/almut/MAT1000/P1P2-2006.pdf#page=2) | 该历史说明把双投影结果追溯到 von Neumann 早期讲义。讲义流传和收入书籍的年份须分列。未直接核对讲义原件 |
| 1936 | Sobolev 的弹性力学论文，见 Babuška [2] 及 [Gander–Wanner 第 19 条](https://www.unige.ch/~gander/Preprints/gander_mini_11.pdf#page=8) | 俄文著录给出 236–238，法文著录给出 243–246。暂保留两种页码，未确认版本关系 |
| 1951 | Mikhlin，Doklady 77，569–571，见 Babuška [4] | 早期变分路线，二手引文。尚未核对原始定理的具体边界条件 |
| 1955–1957 | [Wiener](https://doi.org/10.1007/BF02564273)、[Morgenstern](https://doi.org/10.1002/zamm.19560360711)、[Babuška 的德文短文](https://doi.org/10.1002/zamm.19570370704) | 分别沿第 330 页脚注和书目 [11]、[6]、[8] 追出。仅据书目和原文引用定位相关性 |
| 1958 | [Babuška，Czechoslovak Mathematical Journal 8，328–343](https://doi.org/10.21136/CMJ.1958.100308) | 已读扫描件 pp.328–332 和 p.343。只移植 §1 的实 Hilbert 空间结果，后文关于具体微分算子的问题另列 |
| 1962 | Halperin 的有限多个投影定理，见[该文扫描本](https://acta.bibl.u-szeged.hu/38584/1/math_023_fasc_001_002.pdf#page=102)和 Netyanun–Solmon Theorem 1 | 有限多个空间的无速率极限是后续任务。已有 [Many](../DDM/Many.lean) 使用定量分解条件 |
| 1965 | [Miller，Numerical analogs to the Schwarz alternating procedure](https://doi.org/10.1007/bf01397683) | 数值离散方向的书目入口，需专门核对离散最大值原理 |

### 定理 1 与定理 2 究竟说了什么

令 $P_A,P_B$ 是正交投影。第 330 页定理 1 及脚注 1 对应

$$
\forall x\in H,\qquad (P_B P_A)^n x\longrightarrow P_{A\cap B}x.
$$

收敛逐向量成立。原文考虑辅助算子 $P_A P_B P_A$。本项目另循 [Bauschke、Matoušková 与 Reich，2004，第 721 页定理 3.1](https://www.math.toronto.edu/almut/MAT1000/P1P2-2004.pdf#page=7) 的几何证明，合并两个半步。在 $B$ 上用对称性做二步归纳，得到对 $m\ge n\ge1$ 的估计

$$
\|x_m-x_n\|^2\le \|x_n\|^2-\|x_m\|^2.
$$

仅知道每步变化趋零不足以证明收敛。上式控制任意两项的距离，配合能量单调有下界得到 Cauchy 性。极限为不动点，与公共子空间中每个向量的内积都保持初值，据此唯一确定投影。[查看完整证明](../DDM/VonNeumann.lean#L127)

第 331 页定理 2 把它变成一个可以执行的操作。先在 $U$ 中选校正量 $v$ 使 $\|x+v\|$ 最小，再换到 $W$。精确的平方展开迫使第一步为 $x-P_Ux$。取 $A=U^\perp$、$B=W^\perp$，得到 [两列最小化轨道的极限](../DDM/VonNeumann.lean#L211)。第 332 页的稠密条件由双正交补给出

$$
\big[\forall e_0,\ ((I-P_W)(I-P_U))^n e_0\to 0\big]
\quad\Longleftrightarrow\quad \overline{U+W}=H.
$$

这条[充要条件](../DDM/VonNeumann.lean#L229)没有给出统一的几何速率。要得到速率，还要研究子空间之间的角度、分解常数和具体区域的几何。针对实际 PDE，还需从函数空间证明局部求解确实对应这种投影。

## 三　1980 年代以来，分清重叠量、法向与时序

从 [1985 年的内外迭代论文](https://doi.org/10.1016/0167-8191%2885%2990003-1)、[Bjørstad–Widlund 1986](https://doi.org/10.1137/0723075)、[Zanolli](https://doi.org/10.1007/bf02679107)、[Canuto–Funaro](https://doi.org/10.1137/0725003)、[Funaro–Quarteroni–Zanolli](https://doi.org/10.1137/0725069) 和[重叠抉择问题](https://doi.org/10.1137/0910063)建立书目路径。具体取值时序和校正量以下列原文为准。

| 原典 | 关键位置与问题 | 复现边界 |
|---|---|---|
| [Lions I，1988](https://www.ddm.org/DD01/On_the_Schwarz_Alternating_Method._I.pdf#page=5) | pp.4–5，式 (3)–(11)。局部问题与正交补投影之间如何转换 | 抽象投影已证，具体 Sobolev 空间与局部边界问题的识别尚待完成 |
| [Lions II，1989](https://www.ddm.org/DD02/On_the_Schwarz_Alternating_Method_2_Stochastic_Interpretation_and_Order_properties.pdf#page=5) | p.51，命题 2，式 (12)–(13)。怎样把两个方向的衰减组合 | 本库在两个矩形上自行给出线性屏障。不移植随机解释 |
| [Bourgat、Glowinski、Le Tallec、Vidrascu，1989](https://www.ddm.org/DD02/Variational_Formulation_and_Algrithm_for_Trace_Operator_in_Domain_Decomposition_Calcula.pdf#page=3) | pp.3、5。校正载荷中有通量和的一半 | [W1](../DDM/Conventions.lean) 证明一维规范化后的更新与收敛区间换算 |
| [Lions III，1990](https://www.ddm.org/DD03/On_the_Schwarz_Alternating_Method_III_A_Variant_for_Nonoverlapping_Subdomains_%28Lions%29.pdf#page=5) | p.206，II 式 (3)–(4) 都使用邻域旧值。p.208，III 定理 1 讨论弱收敛 | [Robin](../DDM/Robin.lean) 一维、正参数、相同阻抗、连续源。一般区域的 $H^1$ 弱收敛仍未证明 |

**容易混淆的三件事**

1. 在 $c\in(0,L)$ 切开，先左 Dirichlet 再右 Neumann。左右统一用同向坐标导数时，两者相等。两侧各用外法向时，导数相加为零。令 $\omega$ 乘新值，误差因子是 $1-\omega L/c$。从所有初值收敛的区间为 $(0,2c/L)$。若参数乘旧值，应代入 $1-\omega$。取 $\omega=c/L$ 一步修正界面后，局部场还要按新界面值求解。
2. 对 N–N，若把两侧外向导数之和 $J$ 用作两边的校正载荷，则误差因子是 $1-\theta L^2/[c(L-c)]$。若改成 $J/2$，同一更新要求 $\rho=2\theta$。两种写法可以由同一条一维证明相互换算。共同导数作为未知量的一维对偶算法也得到同一倍率，本库没有据此认证离散 FETI。
3. 令 $R(p,d)=(pd-1)/(pd+1)$。[Gander 2008 的 §4.1 式 (4.1)](https://www.unige.ch/~gander/Preprints/SchwarzHistorical.pdf) 在第二次求解时使用刚更新的数据。因子 $R(p,c)R(p,L-c)$ 对应顺序一轮，但在 Lions III 所用的旧值传递中对应并行两轮。这里 $p>0$ 且 1D 外端有 Dirichlet 约束。两个方向的零重叠纯 Dirichlet 交换没有这种衰减。

## 四　从定性收敛到速率问题

- **1992–2005**　[Xu 1992，§4.1](https://numerik.mi.fu-berlin.de/wiki/SS_2020/NumericsIII_Dokumente/Xu92.pdf#page=12)、[Tang 1992](https://doi.org/10.1137/0913032)、[Griebel–Oswald 1995](https://doi.org/10.1007/s002110050115)、[Xu–Zikatanov 2002](https://doi.org/10.1090/S0894-0347-02-00398-3) 与 [Toselli–Widlund 2005，第 2 章假设 2.2](https://doi.org/10.1007/b137868) 是从分解到速度估计的路线。[Stable](../DDM/Stable.lean) 以平方和有界的稳定分解为假设，证明两空间精确校正的保守估计。完整 XZ 恒等式、网格无关常数尚待证明。
- **1997–2006**　[对称化问题](https://doi.org/10.1137/s0036142994275743)、[受限加法 Schwarz](https://doi.org/10.1137/s106482759732678x)、[Deng 1997](https://doi.org/10.1137/s1064827595286797)、[Deng 2003](https://doi.org/10.1137/s0036142902401281) 与 [Gander 2006](https://doi.org/10.1137/S0036142903425409) 为书目入口。不能把并行传边值、加法子空间校正和一个矩阵预条件器混成同一个命题。
- **2017–2018**　Ciaramella 与 Gander 的多域链论文 [I](https://doi.org/10.1137/16m1065215)、[II](https://doi.org/10.1137/17m1115885)、[III](https://etna.ricam.oeaw.ac.at/vol.49.2018/pp210-243.dir/pp210-243.pdf#page=11) 把问题推进到子域个数增长时的估计。第三篇 p.220 定理 2.6 对两个闭子空间给出三项等价关系，分别是和空间闭，和中每个 $v$ 有分解满足 $\max_i\|v_i\|\le C\|v\|$，以及两正交补之和闭。其式 (2.28) 给出的常数换成平方和界是 $2C^2$。若还知道和稠密，闭性才使它等于全空间。这个定理是把 V4 接到 Stable 的下一个缺口。
- **2022–2024**　[截断域综述](https://doi.org/10.1017/S0962492922000034)、[D–N 交叉点](https://doi.org/10.1007/s11075-022-01445-1) 与 [N–N 交叉点](https://doi.org/10.1007/978-3-031-50769-4_13) 列入后续核对。当前只有单一公共点的一维公式，无法说明多区域交叉点的适定性。
- **2025–2026**　精确局部解被截断后，早期的最大值论证何时还适用？[Reusken 预印本](https://arxiv.org/abs/2511.01616)定理 5.3 式 (5.7)–(5.9) 在 $N\ge4$ 时讨论圆盘上截断 Poisson 核在特定内部区域的非负性、归一化及边界极值控制。[Ghosh 预印本](https://arxiv.org/abs/2610.13793)定理 5.3 式 (5.13)–(5.15) 对三维球采用奇数 $N\ge4$ 和相应的内部半径。这两条都不能把估计直接延伸到全部边界层。这里仅核对命题，不把它们计入 Lean 成果。
- **回到基础算例**　[Gander 的作者稿](https://www.unige.ch/~gander/Preprints/7Things.pdf#page=8) §§2.1–2.4，pp.8–16，式 (1)–(17)，把不同方法放在同一个一维问题上比较。[出版版章节](https://doi.org/10.1007/978-3-032-17810-7_5) 为 pp.99–144。P、S、A、D、N、F、W 组从这里抽取问题或对照符号，个别构造和反例由本项目独立推导，未判定首创。

## 五　怎样沿引文追下去

参照 [Lean-PF 来源清单](https://github.com/dazhizhao/Lean-PF/blob/main/verification/sources.json) 和[形式化映射](https://github.com/dazhizhao/Lean-PF/blob/main/verification/formalization.json)，区分版本、原文位置、自然语言命题、实际声明和证明图。不以两个项目的边数比较数学覆盖率。没有对其他项目执行本地验证。

1. 以经典专著、论文、历史回顾和前期项目书目选定 40 个 DOI。每个起点读取一次登记参考文献，多条起点之间可串联回溯。当前 [Crossref 快照](crossref.json) 有 1,041 个引文字段，646 个带 DOI，合并端点后 644 对。395 个没有 DOI，另有 5 个标识符与返回 DOI 不一致，保留未匹配状态。
2. 实际路径示例为 [Gander 2026](https://doi.org/10.1007/978-3-032-17810-7_5) → [链式并行 II](https://doi.org/10.1137/17m1115885) → [链式并行 I](https://doi.org/10.1137/16m1065215) → [Optimized Schwarz](https://doi.org/10.1137/S0036142903425409) → [Bjørstad–Widlund](https://doi.org/10.1137/0723075)。四条记录在各自返回数组中排第 20、6、7、1，序号仅定位数据库字段。这里按读者往前追的顺序列出，图中箭头按被引文献指向施引文献。
3. [书目初筛](ClassicIndex.md) 有 512 条题名记录，166 条符合宽松的标题关键词。早期非英语文献、无 DOI 的报告和未进入数据库的引文还需人工补查。重复出版、译本与元数据冲突不自动合并。Gander 作者稿第 32 条的卷号 35 与 [SIAM 记录](https://doi.org/10.1137/0725069) 的 25 不同。第 76 条的年份 1988 与 [Calcolo 登记年份](https://doi.org/10.1007/BF02679107) 1987 不同。索引按标识符对应的出版记录，差异在此保留。
4. [人工阅读索引](reading.json) 记录 52 项，包含 12 个 Mathlib 源码入口。14 份 PDF 有原文定位及文件指纹，包括 2 份预印本。只对列明的页、节或定理作阅读声明。以上数字有交集，不能相加成论文总数。
5. [49 组命题](../Verification/formalization.json) 覆盖经典专题 190 条定理和 67 项定义。每条有适用范围、公式、证明思路和[来源对照](../Blueprint/sources.json)。编号 V1 等为本地索引。直接核对原文命题时另附编号，模型变体只列定位与差异。Lean 证明通过和数学原创性分别评估。
