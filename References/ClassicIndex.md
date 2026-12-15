# 经典域分解检索与定理索引

[原文导读](Classical.md) · [公式推导](../Blueprint/Classic.md) · [项目](../README.md)

由 Scripts/site.py 从声明和证据清单生成。链接中的行号对应本版本源码。文献中的编号写在定位栏，本地分组用字母和数字标注。

## 命题与证明 · 49 组

### P1　连续源与解的定义

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1 p.8 式 (1)

f 在实直线上连续，l<r。端点取普通导数。由文献的单位区间推广到一般区间，区间外只要求存在经典延拓。

[经典方程的局部条件](../DDM/Poisson.lean#L16)（定义） · [从零起算的原函数](../DDM/Poisson.lean#L19)（定义） · [构造特解](../DDM/Poisson.lean#L21)（定义） · [边界斜率校正](../DDM/Poisson.lean#L23)（定义） · [双端值求解算子](../DDM/Poisson.lean#L25)（定义）

### P2　从原函数到局部解

[Mathlib · intervalIntegral.integral_hasDerivAt_right](<https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean>) · intervalIntegral.integral_hasDerivAt_right

f 连续，仿射修正的斜率和截距任意。微积分基本定理是构造的起点，仅第一步直接调用该库定理。

[积分的导数](../DDM/Poisson.lean#L30)（定理） · [二次原函数的导数](../DDM/Poisson.lean#L34)（定理） · [仿射修正的一阶导数](../DDM/Poisson.lean#L38)（定理） · [仿射修正保持方程](../DDM/Poisson.lean#L44)（定理） · [构造出的函数满足方程](../DDM/Poisson.lean#L52)（定理）

### P3　边界条件和限制

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1 p.8 式 (1)–(2)

端值任意。右端恢复要求 l<r，限制要求子区间被包含。对具体构造直接检查。

[左端值恢复](../DDM/Poisson.lean#L55)（定理） · [右端值恢复](../DDM/Poisson.lean#L59)（定理） · [方程限制到子区间](../DDM/Poisson.lean#L63)（定理）

### P4　同源解差的刚性

[Mathlib · exists_hasDerivAt_eq_slope](<https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Calculus/Deriv/MeanValue.lean>) · exists_hasDerivAt_eq_slope

两个经典解的源项相同，x 在闭区间。涉及除法时 l<r。用一维中值定理补上误差为直线的理由。

[常斜率推出端点差](../DDM/Poisson.lean#L66)（定理） · [同源解的导数差不变](../DDM/Poisson.lean#L75)（定理） · [解之差为仿射函数](../DDM/Poisson.lean#L85)（定理） · [由端值误差得到导数差](../DDM/Poisson.lean#L93)（定理） · [解差的线性插值](../DDM/Poisson.lean#L99)（定理） · [相同端值时唯一](../DDM/Poisson.lean#L109)（定理） · [经典 Dirichlet 问题适定](../DDM/Poisson.lean#L115)（定理）

### S1　顺序子域求解

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1 p.8 式 (2)

0<b≤a<L，外边界值 g,h，初始右域在 a 的值 t。原文 α=b/L，β=a/L。按左后右更新。

[一轮界面值更新](../DDM/Schwarz.lean#L14)（定义） · [迭代输入](../DDM/Schwarz.lean#L17)（定义） · [第 n 轮左域解](../DDM/Schwarz.lean#L20)（定义） · [第 n 轮右域解](../DDM/Schwarz.lean#L23)（定义）

### S2　顺序误差公式

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1 pp.9–10 式 (3)–(4)

f 连续，0<b≤a<L，e=t−u(a)，s 为右域输入。与作者稿的误差符号相反，乘子不变。

[左域逐点误差](../DDM/Schwarz.lean#L28)（定理） · [右域逐点误差](../DDM/Schwarz.lean#L35)（定理） · [一整轮的精确乘子](../DDM/Schwarz.lean#L43)（定理） · [第 n 轮界面误差](../DDM/Schwarz.lean#L51)（定理）

### S3　重叠的必要性与充分性

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1 p.10 式 (4) 及其后讨论

0<b≤a<L。严格收敛取 b<a。全初值结论要求连续源。将零重叠作为边界情形。结论限于直接的值传递。

[零重叠的单步停滞](../DDM/Schwarz.lean#L60)（定理） · [任意轮数保持输入](../DDM/Schwarz.lean#L64)（定理） · [重叠率的严格界](../DDM/Schwarz.lean#L68)（定理） · [界面点收敛](../DDM/Schwarz.lean#L72)（定理） · [正重叠与全初值收敛等价](../DDM/Schwarz.lean#L84)（定理）

### S4　从点值收敛到一致收敛

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1 pp.9–10 式 (3) 后的两个误差场

求解区间长度为正，x 位于相应闭区间。双域极限取 f 连续和 0<b<a<L。补上全区间的 ε 控制。

[线性权重不放大](../DDM/Schwarz.lean#L99)（定理） · [左域控制](../DDM/Schwarz.lean#L104)（定理） · [右域控制](../DDM/Schwarz.lean#L110)（定理） · [两段解一致收敛](../DDM/Schwarz.lean#L116)（定理）

### A1　并行传递

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1 p.10 式 (5)

两侧读取同一旧轮，初值任意。0<b≤a<L，误差公式要求连续 f。与顺序算法的区别在于时间下标。

[并行求解一轮](../DDM/Parallel.lean#L11)（定义） · [两处界面误差](../DDM/Parallel.lean#L14)（定义） · [并行误差交换](../DDM/Parallel.lean#L19)（定理） · [两轮乘积恒等式](../DDM/Parallel.lean#L26)（定理） · [零重叠交换](../DDM/Parallel.lean#L35)（定理） · [零重叠二周期](../DDM/Parallel.lean#L39)（定理）

### A2　并行全序列的极限

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1 式 (5) 后对两条子列的说明

递推 eₖ₊₂=q eₖ，取极限时 0≤q<1。具体算法取 0<b<a<L 与连续源。将奇偶子列重组成完整极限。

[奇偶子列精确式](../DDM/Parallel.lean#L43)（定理） · [二步递推极限](../DDM/Parallel.lean#L50)（定理） · [并行双界面极限](../DDM/Parallel.lean#L73)（定理）

### D1　右域混合问题适定性

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.2 pp.11–12 式 (6)–(7)

f 连续，给出左端导数 d 和右端值 h。唯一性比较两个同源解。原文以右域外法向写出条件，本库化为同坐标导数。

[Neumann–Dirichlet 混合解](../DDM/Transmission.lean#L15)（定义） · [方程与两条边界数据](../DDM/Transmission.lean#L18)（定理） · [混合解的误差场](../DDM/Transmission.lean#L28)（定理） · [混合解唯一](../DDM/Transmission.lean#L35)（定理）

### D2　导数传递及法向约定

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §§2.2–2.3 式 (6)–(11)

f 连续，0<c<L，z=u(c)，e=t−z。左外法向为正，右外法向为负。新值权重写为 ω。

[左域导数误差](../DDM/Transmission.lean#L40)（定理） · [右域导数误差](../DDM/Transmission.lean#L47)（定理） · [右域接受导数](../DDM/Transmission.lean#L54)（定义） · [右域场误差](../DDM/Transmission.lean#L57)（定理） · [松弛 D–N 步](../DDM/Transmission.lean#L65)（定义） · [D–N 精确因子](../DDM/Transmission.lean#L68)（定理）

### D3　全初值收敛判据

[Mathlib · Specific limits](<https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/SpecificLimits/Basic.lean>) · tendsto_pow_atTop_nhds_zero_iff

T(t)−z=q(t−z)，判据中 q=1−w/s 且 s>0。本库对通用仿射迭代引入全初值量词。

[仿射误差的迭代](../DDM/Transmission.lean#L76)（定理） · [任意初值收敛的充要条件](../DDM/Transmission.lean#L82)（定理）

### D4　D–N 收敛、恢复和反例

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.2 pp.12–13 式 (7) 后的松弛与最优参数

f 连续，0<c<L。乘在新值上的权重为 ω。将作者稿的单位长度、旧值权重换算到一般区间。重算两域与界面校正分开计。

[D–N 精确收敛区间](../DDM/Transmission.lean#L110)（定理） · [一次校正得到准确界面值](../DDM/Transmission.lean#L115)（定理） · [校正后重算两域](../DDM/Transmission.lean#L121)（定理） · [上端点的周期反例](../DDM/Transmission.lean#L134)（定理）

### N1　两端 Dirichlet 解与 Neumann 校正

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.3 pp.13–14 式 (8)–(11)

公共界面值 t，0<c<L，J 为两侧外向导数之和。使用完整通量跳量，另有半跳量的文献约定。

[组装外向导数和](../DDM/Transmission.lean#L141)（定义） · [由位移误差得到导数跳量](../DDM/Transmission.lean#L144)（定理） · [左域校正函数](../DDM/Transmission.lean#L152)（定义） · [右域校正函数](../DDM/Transmission.lean#L153)（定义） · [校正子问题的解](../DDM/Transmission.lean#L155)（定理） · [N–N 更新](../DDM/Transmission.lean#L178)（定义）

### N2　N–N 倍率与最优权重

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.3 p.14 式 (12)

f 连续，0<c<L，s=c(L−c)/L²，使用完整跳量。原文的 α=c/L。全参数收敛区间由本库另行推导。

[N–N 误差传播](../DDM/Transmission.lean#L181)（定理） · [N–N 精确收敛区间](../DDM/Transmission.lean#L189)（定理） · [N–N 一步界面权重](../DDM/Transmission.lean#L195)（定理）

### F1　互换界面位移与导数的角色

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.4 p.15 式 (13)–(16)

f 连续，0<c<L，已知公共坐标导数 d。仅连续双区间的对偶模型，不涉及离散 FETI 的乘子空间。

[左域由导数恢复场](../DDM/Dual.lean#L13)（定义） · [左域混合边值条件](../DDM/Dual.lean#L16)（定理） · [固定左端时的误差](../DDM/Dual.lean#L26)（定理） · [位移跳量](../DDM/Dual.lean#L32)（定理） · [位移相容与准确通量等价](../DDM/Dual.lean#L45)（定理） · [以位移跳量驱动导数校正](../DDM/Dual.lean#L50)（定义） · [检查两个校正问题](../DDM/Dual.lean#L53)（定理） · [校正后的导数和](../DDM/Dual.lean#L61)（定理） · [对偶界面步](../DDM/Dual.lean#L65)（定义）

### F2　原始与对偶误差倍率相等

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.4 p.16 式 (17) 与 §2.3 式 (12)

f 连续，0<c<L，s=c(L−c)/L²。同一数值初误差下比较归一化倍率，不把位移与通量等同。

[对偶误差倍率](../DDM/Dual.lean#L68)（定理） · [对偶问题的收敛区间](../DDM/Dual.lean#L76)（定理） · [与 N–N 的单步误差比较](../DDM/Dual.lean#L82)（定理）

### W1　校正载荷归一化

[J.-F. Bourgat, R. Glowinski, P. Le Tallec, M. Vidrascu · Variational Formulation and Algorithm for Trace Operator in Domain Decomposition Calculations](<https://www.ddm.org/DD02/Variational_Formulation_and_Algrithm_for_Trace_Operator_in_Domain_Decomposition_Calcula.pdf>) · p.5 computation of the gradient / updating

两侧采用相同坐标和单位系数。收敛和最优值取连续 f、0<c<L。原始论文取一半外向通量和，比较 Gander §2.3 式 (9) 的完整跳量。

[半跳量步](../DDM/Conventions.lean#L13)（定义） · [两套迭代映射相同](../DDM/Conventions.lean#L18)（定理） · [半跳量精确收敛区间](../DDM/Conventions.lean#L24)（定理） · [半跳量的一步权重](../DDM/Conventions.lean#L30)（定理）

### W2　新旧值权重换算

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.2 pp.12–13 原始步与旧值权重

f 连续，0<c<L。补权重的恒等式不需要连续性。旧值的系数 θ 对应新值的 1−θ。

[旧值权重形式](../DDM/Conventions.lean#L34)（定义） · [补权重恒等式](../DDM/Conventions.lean#L37)（定理） · [最优旧值权重](../DDM/Conventions.lean#L42)（定理） · [不松弛的充要条件](../DDM/Conventions.lean#L46)（定理）

### W3　对称重叠宽度效应

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1 p.10 式 (4) 后的重叠宽度讨论

0<b≤a<L。对称情形以单位长度定义 d，比较时 0≤i<j<1。由收敛因子直接推导严格单调性，未主张一般几何最优。

[距停滞的差值](../DDM/Conventions.lean#L52)（定理） · [对称切分](../DDM/Conventions.lean#L60)（定义） · [对称情形倍率](../DDM/Conventions.lean#L62)（定理） · [加大重叠严格改善倍率](../DDM/Conventions.lean#L69)（定理）

### R1　无重叠 Robin 子问题

[P.-L. Lions · On the Schwarz Alternating Method III: A Variant for Nonoverlapping Subdomains](<https://www.ddm.org/DD03/On_the_Schwarz_Alternating_Method_III_A_Variant_for_Nonoverlapping_Subdomains_(Lions).pdf>) · II pp.205–206 式 (1)–(6)

单位扩散，0<c<L，p>0。构造解时 f 连续。把多域边界算子限制到一维共同正参数，plus 和 minus 采用相反法向。

[左域外法向数据](../DDM/Robin.lean#L15)（定义） · [右域外法向数据](../DDM/Robin.lean#L16)（定义） · [长度 d 的反射系数](../DDM/Robin.lean#L17)（定义） · [左域 Robin 求解](../DDM/Robin.lean#L19)（定义） · [右域 Robin 求解](../DDM/Robin.lean#L22)（定义） · [发出左域消息](../DDM/Robin.lean#L25)（定义） · [Robin 分母正性](../DDM/Robin.lean#L28)（定理） · [左域输入差](../DDM/Robin.lean#L31)（定理） · [右域输入差](../DDM/Robin.lean#L38)（定理） · [左解满足输入](../DDM/Robin.lean#L45)（定理） · [右解满足输入](../DDM/Robin.lean#L58)（定理） · [左 Robin 解唯一](../DDM/Robin.lean#L73)（定理） · [右 Robin 解唯一](../DDM/Robin.lean#L81)（定理）

### R2　顺序 Robin–Schwarz

[M. J. Gander · Schwarz Methods over the Course of Time](<https://www.unige.ch/~gander/Preprints/SchwarzHistorical.pdf>) · §4.1 式 (4.1)

f 连续，0<c<L，相同阻抗 p>0。局部反射只需两解同源且相应外端相同。顺序更新使用同轮左域数据。本库推导一维精确反射率。

[顺序 Robin 一轮](../DDM/Robin.lean#L26)（定义） · [左侧反射](../DDM/Robin.lean#L88)（定理） · [右侧反射](../DDM/Robin.lean#L96)（定理） · [一轮精确乘积](../DDM/Robin.lean#L105)（定理） · [单侧严格收缩](../DDM/Robin.lean#L116)（定理） · [顺序 Robin 数据收敛](../DDM/Robin.lean#L121)（定理） · [零乘子的充要条件](../DDM/Robin.lean#L137)（定理）

### R3　并行 Robin–Schwarz

[P.-L. Lions · On the Schwarz Alternating Method III: A Variant for Nonoverlapping Subdomains](<https://www.ddm.org/DD03/On_the_Schwarz_Alternating_Method_III_A_Variant_for_Nonoverlapping_Subdomains_(Lions).pdf>) · II p.206 式 (3)–(4)，III p.208 Theorem 1

相同正参数，0<c<L，连续源项。逐条对照旧轮传值方式。这里证明一维界面数据收敛，未证明原文一般区域的弱收敛。

[并行 Robin 更新](../DDM/Robin.lean#L143)（定义） · [并行一轮反射](../DDM/Robin.lean#L146)（定理） · [有符号二步递推](../DDM/Robin.lean#L161)（定理） · [两种 Robin 数据共同收敛](../DDM/Robin.lean#L171)（定理）

### M1　矩形比较原理的微积分准备

[H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · 印本 pp.275–276，辅助估计

沿每条坐标线在考察点邻域可微，导函数在考察点可微。用二阶导数给出自足的现代证明，不声称是 Schwarz 的逐句证明。

[沿坐标的二阶导数](../DDM/Maximum.lean#L13)（定义） · [闭矩形](../DDM/Maximum.lean#L16)（定义） · [矩形调和条件](../DDM/Maximum.lean#L18)（定义） · [一维局部极大的二阶条件](../DDM/Maximum.lean#L25)（定理） · [取负时曲率变号](../DDM/Maximum.lean#L51)（定理） · [相反数仍调和](../DDM/Maximum.lean#L57)（定理） · [二次扰动的曲率](../DDM/Maximum.lean#L63)（定理）

### M2　矩形最大值原理

[H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · 印本 p.275 的调和函数边界控制

0≤l，闭矩形上连续，内点两坐标二阶导数和为零，比较函数仅依赖 x。本库在矩形上证明线性屏障，不涵盖原文任意分段解析边界。

[仿射屏障比较](../DDM/Maximum.lean#L77)（定理） · [双边比较](../DDM/Maximum.lean#L120)（定理）

### B1　矩形上两次比较

[P.-L. Lions · On the Schwarz Alternating Method II: Stochastic Interpretation and Order Properties](<https://www.ddm.org/DD02/On_the_Schwarz_Alternating_Method_2_Stochastic_Interpretation_and_Order_properties.pdf>) · §2 p.51 Proposition 2 式 (12)–(13)

0<b<a<L，外边界为零，误差场在闭矩形连续、内部调和。M≥0。用矩形线性屏障给出显式上界。原文的区域正则性和几何假设不同。

[水平边齐次](../DDM/Strips.lean#L12)（定义） · [交替传递条件](../DDM/Strips.lean#L15)（定义） · [从右端输入的屏障](../DDM/Strips.lean#L22)（定理） · [从左端输入的屏障](../DDM/Strips.lean#L39)（定理） · [两次局部求解的传递](../DDM/Strips.lean#L56)（定理） · [界面几何衰减](../DDM/Strips.lean#L69)（定理） · [两域误差同时受控](../DDM/Strips.lean#L83)（定理） · [二维条带上一致趋零](../DDM/Strips.lean#L102)（定理）

### H1　相邻增量转化为零外边界问题

[H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · 印本 pp.277–279，交替构造与同域作差

两个重叠矩形，已有连续调和的局部解列，外边值逐轮不变，重叠部分的上下边值相容。沿用原作的同域增量法。原作图示为圆与正方形，当前域为等高矩形。

[同一子域相邻解之差](../DDM/Alternating.lean#L13)（定义） · [水平边固定](../DDM/Alternating.lean#L15)（定义） · [连续交替解列](../DDM/Alternating.lean#L18)（定义） · [曲率之差](../DDM/Alternating.lean#L27)（定理） · [缩小矩形](../DDM/Alternating.lean#L35)（定理） · [调和函数做差](../DDM/Alternating.lean#L41)（定理） · [增量满足齐次交换](../DDM/Alternating.lean#L49)（定理） · [初始界自动存在](../DDM/Alternating.lean#L65)（定理）

### H2　无需全局参考解的一致收敛

[H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · 印本 p.280，几何级数与重叠区一致性

0<b<a<L，H>0，存在满足局部调和条件、相容边界和交替传值的解列。H2 给出连续极限及重叠区相等，D6 与 C2 另证其调和性。C1 构造局部解。

[几何增量给出一致余项](../DDM/Alternating.lean#L75)（定理） · [同轮两域差的上界](../DDM/Alternating.lean#L99)（定理） · [两列一致极限在重叠区相等](../DDM/Alternating.lean#L117)（定理）

### V1　正交投影与一轮能量

[H. H. Bauschke, E. Matoušková, S. Reich · Projection and proximal point methods: convergence results and counterexamples](<https://www.math.toronto.edu/almut/MAT1000/P1P2-2004.pdf>) · p.721，§3 式 (8)–(10)

实内积空间，A 和 B 都有正交投影。用 T=P_B P_A 表示一整轮。对称性只在 B 上主张。

[先投影到 A 再到 B](../DDM/VonNeumann.lean#L18)（定义） · [一轮后的归属](../DDM/VonNeumann.lean#L20)（定理） · [沿子空间的内积守恒](../DDM/VonNeumann.lean#L23)（定理） · [在第二个子空间上的对称性](../DDM/VonNeumann.lean#L29)（定理） · [整轮能量不增](../DDM/VonNeumann.lean#L36)（定理） · [相邻迭代的内积界](../DDM/VonNeumann.lean#L40)（定理）

### V2　两轮间距与 Cauchy 收敛

[H. H. Bauschke, E. Matoušková, S. Reich · Projection and proximal point methods: convergence results and counterexamples](<https://www.math.toronto.edu/almut/MAT1000/P1P2-2004.pdf>) · p.721，Theorem 3.1 证明式 (11)

实内积空间，A、B 可正交投影。距离估计从第一整轮后开始。取原式的偶下标；利用 T 在 B 上的对称性按间距做二步归纳。

[任意间隔的内积界](../DDM/VonNeumann.lean#L46)（定理） · [距离平方受能量下降控制](../DDM/VonNeumann.lean#L60)（定理） · [不借助收缩常数证明 Cauchy 性](../DDM/VonNeumann.lean#L72)（定理）

### V3　von Neumann 两投影极限

[I. Babuška · On Schwarz’ algorithms in partial differential equations of mathematical physics](<https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf>) · §1，印本 pp.330–331，定理 1 及 p.330 脚注 1

实内积空间，A、B 可正交投影。交集投影和收敛结论另要求完备。逐向量范数收敛，并证明两个半步趋于同一极限。证明参照 2004 年的几何路线。

[不动点属于交集](../DDM/VonNeumann.lean#L93)（定理） · [公共方向的分量不变](../DDM/VonNeumann.lean#L105)（定理） · [可正交投影的子空间闭](../DDM/VonNeumann.lean#L112)（定理） · [交集上的正交投影存在](../DDM/VonNeumann.lean#L120)（定理） · [两次半步都趋于交集投影](../DDM/VonNeumann.lean#L127)（定理）

### V4　Schwarz 误差的不可消除分量

[I. Babuška · On Schwarz’ algorithms in partial differential equations of mathematical physics](<https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf>) · §1，印本 p.331，定理 1 推论；pp.331–332，定理 2 与推论

实 Hilbert 空间，A、B 可正交投影。误差每轮先校正 A，再校正 B。以 A、B 的正交补为投影空间，将全初值趋零改写为 A+B 稠密。

[乘法 Schwarz 的误差极限](../DDM/VonNeumann.lean#L149)（定理） · [全初值趋零的公共正交条件](../DDM/VonNeumann.lean#L158)（定理） · [稠密和的充要条件](../DDM/VonNeumann.lean#L229)（定理）

### V5　交替最小化等价于交替校正

[I. Babuška · On Schwarz’ algorithms in partial differential equations of mathematical physics](<https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf>) · §1，印本 pp.331–332，定理 2

实内积空间，局部校正子空间有正交投影。两列极限要求空间完备并逐轮精确最小化。明确写出每一步的可行性和任意竞争向量，推出两列半步的共同极限。

[所有可行校正中的最小范数](../DDM/VonNeumann.lean#L177)（定义） · [校正能量精确分解](../DDM/VonNeumann.lean#L181)（定理） · [唯一最优更新](../DDM/VonNeumann.lean#L189)（定理） · [任意交替最小化轨道的极限](../DDM/VonNeumann.lean#L211)（定理）

### I1　复平面坐标与两轴导数

[Mathlib v4.36.0 · RealDeriv](<https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Complex/RealDeriv.lean>) · RealDeriv · HasDerivAt.real_of_complex

复函数在开邻域内全纯。曲线沿实参数，平面点写成 x+iy。用实部的坐标二阶导数满足相反数关系来核对本库的调和定义。

[坐标嵌入](../DDM/Interior.lean#L15)（定义） · [复函数的实部](../DDM/Interior.lean#L17)（定义） · [嵌入连续](../DDM/Interior.lean#L19)（定理） · [沿复直线的曲率](../DDM/Interior.lean#L28)（定理） · [实部的调和方程](../DDM/Interior.lean#L47)（定理） · [整函数给出矩形调和函数](../DDM/Interior.lean#L62)（定理）

### I2　不交换极限与二阶导数

[Mathlib v4.36.0 · BorelCaratheodory](<https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Complex/BorelCaratheodory.lean>) · Complex.borelCaratheodory_zero 与 LocallyUniformLimit

整函数列的实部在给定集合上一致收敛。在集合内点取小圆盘。先在半径减半的圆盘上恢复全纯表示。完备性引理本身适用于任意非空完备度量值域。

[一致 Cauchy 列的极限](../DDM/Interior.lean#L21)（定理） · [中心归零](../DDM/Interior.lean#L68)（定义） · [小圆盘内的复值误差](../DDM/Interior.lean#L70)（定理） · [在内点恢复全纯函数](../DDM/Interior.lean#L91)（定理） · [整函数实部的一致极限调和](../DDM/Interior.lean#L135)（定理）

### E1　单边正弦模式的显式延拓

[Jeffrey R. Chasnov · Introduction to Differential Equations](<https://www.math.lamar.edu/faculty/maesumi/Syllabi/differential-equationsJeffreyRChasnov.pdf#page=124>) · §8.7.1，矩形 Dirichlet 问题

边长 h>0，带方向的法向距离 w≠0。用指数函数构造整函数实部。允许 w<0，零频单独返回零。

[单边精确延拓](../DDM/Edge.lean#L15)（定义） · [零数据](../DDM/Edge.lean#L23)（定理） · [单边解相加](../DDM/Edge.lean#L26)（定理） · [实数缩放](../DDM/Edge.lean#L37)（定理） · [切向角度](../DDM/Edge.lean#L46)（定义） · [任意整数频率](../DDM/Edge.lean#L48)（定理）

### E2　任意连续且端点为零的边值逼近

[Mathlib v4.36.0 · StoneWeierstrass](<https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean>) · ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints

边长 h>0，w≠0。最终边值函数连续且在两个端点为零。只使用有限和与一致逼近，不假定任意连续函数的 Fourier 级数一致收敛。

[能延拓全部加权正弦模式](../DDM/Edge.lean#L73)（定义） · [保持延拓能力的乘子代数](../DDM/Edge.lean#L76)（定义） · [余弦乘子](../DDM/Edge.lean#L90)（定义） · [余弦保持模式族](../DDM/Edge.lean#L93)（定理） · [角度所在区间](../DDM/Edge.lean#L105)（定理） · [乘子代数分点](../DDM/Edge.lean#L110)（定理） · [逼近带正弦权的函数](../DDM/Edge.lean#L117)（定理） · [逼近一般单边数据](../DDM/Edge.lean#L132)（定理）

### B2　四边数据合成

[Jeffrey R. Chasnov · Introduction to Differential Equations](<https://www.math.lamar.edu/faculty/maesumi/Syllabi/differential-equationsJeffreyRChasnov.pdf#page=124>) · §8.7.1 的矩形模型，四角处理为本库推导

l<r、高度 H>0，四条边上的数据各自连续且角点取值相容。构造能在闭矩形上定义的整函数实部，边界上达到任意给定正精度。

[四条连续边值](../DDM/Boundary.lean#L11)（定义） · [四边逼近证据](../DDM/Boundary.lean#L16)（定义） · [竖边构造](../DDM/Boundary.lean#L23)（定理） · [水平边构造](../DDM/Boundary.lean#L40)（定理） · [角点为零时合成四边](../DDM/Boundary.lean#L68)（定理） · [四角的双线性插值](../DDM/Boundary.lean#L84)（定理） · [一般相容边值的逼近](../DDM/Boundary.lean#L100)（定理）

### D5　从边界数据直接得到存在与唯一

[Jeffrey R. Chasnov · Introduction to Differential Equations](<https://www.math.lamar.edu/faculty/maesumi/Syllabi/differential-equationsJeffreyRChasnov.pdf#page=124>) · §8.7.1，四条一般连续边值的证明由本项目给出

0≤l<r，H>0。存在性要求四边连续且角点相容。唯一性在闭矩形上比较，不强求域外延拓相同。

[矩形边值问题](../DDM/Dirichlet.lean#L12)（定义） · [边界误差控制全域](../DDM/Dirichlet.lean#L19)（定理） · [闭矩形上的唯一性](../DDM/Dirichlet.lean#L34)（定理） · [连续 Dirichlet 问题存在性](../DDM/Dirichlet.lean#L47)（定理） · [存在且唯一](../DDM/Dirichlet.lean#L85)（定理）

### D6　一般调和解列的极限

[H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · 印本 p.280 的极限步骤，矩形版本

0≤l<r，H>0，调和函数列在闭矩形上一致收敛。无需给出复值代表，也无需预设极限可微。

[获取竖直截面](../DDM/Dirichlet.lean#L91)（定理） · [由闭矩形函数抽取边值](../DDM/Dirichlet.lean#L95)（定理） · [矩形上的一致极限调和](../DDM/Dirichlet.lean#L102)（定理）

### C1　由外边值递归生成交替解列

[H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · 印本 pp.277–280，交替解法结构

0<b<a<L，H>0。初始右迹 t 与连续外边值相容，四角取值一致。先证明可解性，再用选择函数逐轮生成。

[起始迹的相容条件](../DDM/Rectangle.lean#L12)（定义） · [两块上的精确迭代](../DDM/Rectangle.lean#L15)（定义） · [截线仍是相容初值](../DDM/Rectangle.lean#L23)（定理） · [从输入构造无限解列](../DDM/Rectangle.lean#L27)（定理） · [恢复左域外边值](../DDM/Rectangle.lean#L51)（定理） · [消去非零外边值](../DDM/Rectangle.lean#L62)（定理）

### C2　从四条连续边值到唯一真解和两域收敛

[H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · 印本 p.280，解的拼合与极限

0<b<a<L，H>0。主定理输入四角相容的连续边值及相容初迹。拼合命题单独以 Alternates 为输入。矩形 Laplace 方程，精确、串行、两块。未使用已知真解作为主定理前提。

[几何上界转成一致收敛](../DDM/Rectangle.lean#L87)（定理） · [二维矩形交替 Schwarz 完整定理](../DDM/Rectangle.lean#L96)（定理） · [拼合极限具有内部调和性](../DDM/Rectangle.lean#L124)（定理）

### T1　从整条界面的变化量证明停机可靠性

[A Posteriori Stopping Criteria for Optimized Schwarz Domain Decomposition Algorithms in Mixed Formulations](<https://doi.org/10.1515/cmam-2018-0010>) · 摘要，仅作停止判据背景

精确顺序交替的矩形问题，0<b<a<L，H>0。D 覆盖整条界面的相邻输入差。对比混合离散与 Robin 传值的后验估计。这里的结论从几何收缩独立推出。

[从任意轮重新编号](../DDM/Stopping.lean#L14)（定理） · [用可观测量控制当前误差](../DDM/Stopping.lean#L18)（定理） · [同时控制当前和未来两域误差](../DDM/Stopping.lean#L34)（定理） · [满足阈值即可停机](../DDM/Stopping.lean#L49)（定理）

### T2　验证完整正弦轨道

[M. J. Gander, L. Halpern, F. Hubert, S. Krell · Optimized Overlapping DDFV Schwarz Algorithms](<https://www.unige.ch/~gander/Preprints/fvca2020_recouvrement.pdf#page=5>) · §4，连续情形的模态分析

[0,2]×[0,π]，0<d<1，a=1+d，b=1−d，外边为零，初迹 sin y。这里的 r 是半轮系数。每个整轮传值两次。

[双曲正弦的两倍](../DDM/Thin.lean#L13)（定义） · [单次传值系数](../DDM/Thin.lean#L14)（定义） · [平移正弦模式](../DDM/Thin.lean#L15)（定义） · [第 n 轮左域解](../DDM/Thin.lean#L16)（定义） · [第 n 轮右域解](../DDM/Thin.lean#L17)（定义） · [正半轴上分母非零](../DDM/Thin.lean#L19)（定理） · [反射时变号](../DDM/Thin.lean#L22)（定理） · [模式解满足拉普拉斯方程](../DDM/Thin.lean#L24)（定理） · [齐次真解](../DDM/Thin.lean#L33)（定理） · [左域输入精确表达式](../DDM/Thin.lean#L40)（定理） · [显式两列确实逐次求解](../DDM/Thin.lean#L45)（定理）

### T3　迭代会收敛却可能过早停止

[M. J. Gander, L. Halpern, F. Hubert, S. Krell · Optimized Overlapping DDFV Schwarz Algorithms](<https://www.unige.ch/~gander/Preprints/fvca2020_recouvrement.pdf#page=5>) · §4 的分离变量思路，停机反例为另推

固定任意轮 n，任意 ε>0。允许几何半宽 d∈(0,1) 随 n 和 ε 改变。同一正重叠下长期收敛，与改变几何时的停机误判并存。

[每个固定几何都收敛](../DDM/Thin.lean#L65)（定理） · [固定轮数后振幅趋于一](../DDM/Thin.lean#L75)（定理） · [整条界面变化很小，误差仍接近一](../DDM/Thin.lean#L89)（定理）

### T4　重叠逐渐变薄时的充要条件

[M. J. Gander, L. Halpern, F. Hubert, S. Krell · Optimized Overlapping DDFV Schwarz Algorithms](<https://www.unige.ch/~gander/Preprints/fvca2020_recouvrement.pdf#page=5>) · §4 仅供核对分离变量背景，全数据等价命题为本库推导

[0,2]×[0,π]，dⱼ∈(0,1) 趋于 0，mⱼ 为整轮下标。初始输入误差最大值≤1，精确求解。对全体相容数据统一要求。无最优常数或首创性主张。

[定义全体数据上的精度](../DDM/Budget.lean#L15)（定义） · [几何因子的指数界](../DDM/Budget.lean#L23)（定理） · [精度的充分检验](../DDM/Budget.lean#L39)（定理） · [用真解列检验必要条件](../DDM/Budget.lean#L51)（定理） · [衰减指数至多为半宽的常数倍](../DDM/Budget.lean#L63)（定理） · [全数据一致收敛的充要条件](../DDM/Budget.lean#L88)（定理）

### L1　异质传输问题的存在与唯一

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.2，pp.12–13，式 (7) 及后文。两段材料系数不同的模型在本库另推。

0<c<L，左右系数 k,j>0，归一化源项 p,s 分别有实轴连续延拓。两外端值固定，右侧的导数按坐标正向取。直接求解两个常系数子问题，先证明固定点给出满足相容与守恒条件的唯一解对。

[原始传输问题](../DDM/Layers.lean#L13)（定义） · [左段 Dirichlet 解](../DDM/Layers.lean#L17)（定义） · [右段混合边值解](../DDM/Layers.lean#L18)（定义） · [两段的刚度比](../DDM/Layers.lean#L20)（定义） · [比值为正](../DDM/Layers.lean#L28)（定理） · [解差的精确表达式](../DDM/Layers.lean#L32)（定理） · [传值斜率来自原方程](../DDM/Layers.lean#L49)（定理） · [平衡界面值](../DDM/Layers.lean#L21)（定义） · [相容条件精确决定界面值](../DDM/Layers.lean#L57)（定理） · [两个子域上的存在性与唯一性](../DDM/Layers.lean#L65)（定理）

### L2　两段场一致收敛的精确松弛区间

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.2，pp.12–13，式 (7) 及后文。两段材料系数不同的模型在本库另推。

0<c<L，左右系数 k,j>0，归一化源项 p,s 分别有实轴连续延拓。两外端值固定，右侧的导数按坐标正向取。新值权重为 ω。界面更新一次与回代求两段场分别计算。

[更新界面值](../DDM/Layers.lean#L23)（定义） · [整轮误差](../DDM/Layers.lean#L95)（定理） · [一步得到正确界面值](../DDM/Layers.lean#L105)（定理） · [全初值迹收敛的充要条件](../DDM/Layers.lean#L112)（定理） · [两段场对任意初值均一致收敛的充要条件](../DDM/Layers.lean#L123)（定理） · [等长异质材料的反例](../DDM/Layers.lean#L163)（定理）

## 带文件指纹的原文 · 14 份

页数是下载的 PDF 页数。正文印刷页码、作者稿页码和封面偏移须按定位说明区分。指纹用于辨别版本，未在库中分发论文。

- 1870 · [H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · 17 页
  - 印本 pp. 275–280，辅助界、圆与正方形、奇偶增量及重叠区拼合。ETH 10.3931/e-rara-119443。
  - SHA-256 `b7c4db7f08b0bb2e2f11b80163bb0dbf9360ab1cf331a87b905725f5829e7bb6`
- 1958 · [I. Babuška · On Schwarz’ algorithms in partial differential equations of mathematical physics](<https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf>) · 17 页
  - pp.328–332、343。§1 定理 1、推论、定理 2 及推论。整轮极限、交替最小化与稠密条件。
  - SHA-256 `187bf4fe39a567a7b2508d61997ab4e60342c5a378803ec5c1eb255e63849ab1`
- 1988 · [P.-L. Lions · On the Schwarz Alternating Method I](<https://www.ddm.org/DD01/On_the_Schwarz_Alternating_Method._I.pdf>) · 42 页
  - pp. 4–5，式 (3)–(11)，从轮流边值问题到正交补上的投影。
  - SHA-256 `39e1c4332bfe7a9da309dc7e980e6eaddce947649a08db3df8289a37f0152fe6`
- 1989 · [J.-F. Bourgat, R. Glowinski, P. Le Tallec, M. Vidrascu · Variational Formulation and Algorithm for Trace Operator in Domain Decomposition Calculations](<https://www.ddm.org/DD02/Variational_Formulation_and_Algrithm_for_Trace_Operator_in_Domain_Decomposition_Calcula.pdf>) · 14 页
  - pp. 3、5，取两侧外向通量和的一半作为校正载荷，更新权重为 ρ。
  - SHA-256 `9b9cd38563183b6955bb650c6b35205352bf5bbf56586f73ad8f8e90ef97cf35`
- 1989 · [P.-L. Lions · On the Schwarz Alternating Method II: Stochastic Interpretation and Order Properties](<https://www.ddm.org/DD02/On_the_Schwarz_Alternating_Method_2_Stochastic_Interpretation_and_Order_properties.pdf>) · 24 页
  - pp. 49、51–52，第 2 节 Proposition 2，式 (12)–(13)。本库直接在矩形上推导显式界。
  - SHA-256 `74aa94151378c609eac5ce12efe9e09bd65e74ea38b6c9c98d222822c607bc78`
- 1990 · [P.-L. Lions · On the Schwarz Alternating Method III: A Variant for Nonoverlapping Subdomains](<https://www.ddm.org/DD03/On_the_Schwarz_Alternating_Method_III_A_Variant_for_Nonoverlapping_Subdomains_(Lions).pdf>) · 22 页
  - pp. 205–208，II (1)–(10)，III Theorem 1。式 (4) 取邻域旧值。一般弱收敛不在已证范围。
  - SHA-256 `572a24ee7501f45b05dfeb1dbca6f6cd2b66a4474d3039e8dbd3fd753c72df5f`
- 2004 · [H. H. Bauschke, E. Matoušková, S. Reich · Projection and proximal point methods: convergence results and counterexamples](<https://www.math.toronto.edu/almut/MAT1000/P1P2-2004.pdf>) · 24 页
  - p.721，Theorem 3.1，式 (8)–(11)。局部采用整轮版本的几何距离估计。
  - SHA-256 `f4bba3df8eb06ee2c4c01a11c3a74851d0c563b6a29d8bd57495b49b52c695c7`
- 2006 · [A. Netyanun, D. C. Solmon · Iterated Products of Projections in Hilbert Space](<https://www.math.utoronto.ca/almut/MAT1000/P1P2-2006.pdf>) · 6 页
  - p.644，开头历史及 Theorem 1，末页书目 [13]。有限多空间一般定理尚未复现。
  - SHA-256 `81a7de5fadda6847b76847e97b34de6b94e902e819aa27aa98a2ca65739d07b6`
- 2008 · [M. J. Gander · Schwarz Methods over the Course of Time](<https://www.unige.ch/~gander/Preprints/SchwarzHistorical.pdf>) · 28 页
  - 作者稿 §2.1 式 (2.2)，§2.2 及 §4.1 式 (4.1)。后者采用顺序 Robin 传递。ETNA 31, 228–255。
  - SHA-256 `d75fb2f7d8785a7e0b634b632ddc6150075de583212de248956a481ba71ae2a9`
- 2014 · [M. J. Gander, G. Wanner · The Origins of the Alternating Schwarz Method](<https://www.unige.ch/~gander/Preprints/gander_mini_11.pdf>) · 8 页
  - 作者稿 p.7 图 5、p.8 文献 18–19。出版版 pp.487–495。
  - SHA-256 `a359147eecb9e763cb90fc8cba80a0bde9efa50870084481c9b855fe1edc60fb`
- 2018 · [G. Ciaramella & M. J. Gander · Analysis of the Parallel Schwarz Method for Growing Chains of Fixed-Sized Subdomains, Part III](<https://etna.ricam.oeaw.ac.at/vol.49.2018/pp210-243.dir/pp210-243.pdf>) · 34 页
  - p. 220，Theorem 2.6，闭和与有界分解等价。全文的多域链常数尚未移植。
  - SHA-256 `8a1f189c8b1667f25495504b3dd786a6440e6e84891800fb7e5a445f07b9ccfb`
- 2025 · [A. Reusken · Analysis of a Schwarz-Fourier domain decomposition method](<https://arxiv.org/pdf/2511.01616>) · 25 页
  - arXiv 2511.01616，Theorem 5.3，式 (5.7)–(5.9)。投影后的最大值控制只适用于指定内部区域。
  - SHA-256 `2b9406db3dc5bc66329b3eb944a2c0d7d2672a7cae08c8038b2b178c7d419beb`
- 2026 · [M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · 46 页
  - 以作者稿为准，§§2.1–2.4，pp. 8–16，式 (1)–(17)。出版年按章节 DOI，印刷版页码 99–144。
  - SHA-256 `3e0ffe6d8c1756d022078617326c5647c5c36098deda06839fcdd38ceb2035f1`
- 2026 · [N. Ghosh · Analysis of an inexact Schwarz domain decomposition method in 3D](<https://arxiv.org/pdf/2610.13793>) · 15 页
  - arXiv 2610.13793，Theorem 5.3，式 (5.13)–(5.15)。三维球谐截断的适用半径另有限制。
  - SHA-256 `60ef8c27f7c16baa2e7ff4901a41c98af5ce1bad335ba585c0f998c56c15d47e`

## 引文检索起点 · 40 个 DOI

后两列为 Crossref 在该次查询中返回的参考文献字段数和其中含 DOI 的字段数。零表示该接口未给出记录，不代表作者没有引用。含前期收集的耦合与计算方法论文。

| 年 | 文献 | 引文字段 | 含 DOI |
|---|---|---:|---:|
| 1955 | [On the factorization of matrices](<https://doi.org/10.1007/bf02564273>) | 0 | 0 |
| 1956 | [Begründung des alternierenden Verfahrens durch Orthogonalprojektion](<https://doi.org/10.1002/zamm.19560360711>) | 6 | 3 |
| 1957 | [Über Schwarzsche Algorithmen in partiellen Differentialgleichungen der mathematischen Physik](<https://doi.org/10.1002/zamm.19570370704>) | 0 | 0 |
| 1958 | [On Schwarz' algorithms in partial differential equations of mathematical physics](<https://doi.org/10.21136/cmj.1958.100308>) | 0 | 0 |
| 1965 | [Numerical analogs to the Schwarz alternating procedure](<https://doi.org/10.1007/bf01397683>) | 8 | 4 |
| 1985 | [Inner/outer iterative methods and numerical Schwarz algorithms](<https://doi.org/10.1016/0167-8191%2885%2990003-1>) | 15 | 4 |
| 1986 | [Iterative Methods for the Solution of Elliptic Problems on Regions Partitioned into Substructures](<https://doi.org/10.1137/0723075>) | 35 | 20 |
| 1987 | [Domain decomposition algorithms for spectral methods](<https://doi.org/10.1007/bf02679107>) | 25 | 11 |
| 1988 | [An Iterative Procedure with Interface Relaxation for Domain Decomposition Methods](<https://doi.org/10.1137/0725069>) | 11 | 8 |
| 1988 | [Error bounds for the method of alternating projections](<https://doi.org/10.1007/bf02551235>) | 0 | 0 |
| 1988 | [The Schwarz Algorithm for Spectral Methods](<https://doi.org/10.1137/0725003>) | 29 | 17 |
| 1989 | [To Overlap or Not to Overlap: A Note on a Domain Decomposition Method for Elliptic Problems](<https://doi.org/10.1137/0910063>) | 25 | 11 |
| 1991 | [A method of finite element tearing and interconnecting and its parallel solution algorithm](<https://doi.org/10.1002/nme.1620320604>) | 18 | 8 |
| 1992 | [Generalized Schwarz Splittings](<https://doi.org/10.1137/0913032>) | 0 | 0 |
| 1992 | [Iterative Methods by Space Decomposition and Subspace Correction](<https://doi.org/10.1137/1034116>) | 58 | 33 |
| 1995 | [On the abstract theory of additive and multiplicative Schwarz algorithms](<https://doi.org/10.1007/s002110050115>) | 0 | 0 |
| 1997 | [Schwarz Methods: To Symmetrize or Not to Symmetrize](<https://doi.org/10.1137/s0036142994275743>) | 28 | 20 |
| 1997 | [Timely Communicaton: An Analysis for a Nonoverlapping Domain Decomposition Iterative Procedure](<https://doi.org/10.1137/s1064827595286797>) | 0 | 0 |
| 1998 | [A Schwarz auditive method with high order interface conditions and nonoverlapping subdomains](<https://doi.org/10.1051/m2an/1998320101071>) | 10 | 0 |
| 1999 | [A Restricted Additive Schwarz Preconditioner for General Sparse Linear Systems](<https://doi.org/10.1137/s106482759732678x>) | 16 | 10 |
| 2002 | [The method of alternating projections and the method of subspace corrections in Hilbert space](<https://doi.org/10.1090/s0894-0347-02-00398-3>) | 39 | 18 |
| 2003 | [A Preconditioner for Substructuring Based on Constrained Energy Minimization](<https://doi.org/10.1137/s1064827502412887>) | 16 | 6 |
| 2003 | [An Optimal Parallel Nonoverlapping Domain Decomposition Iterative Procedure](<https://doi.org/10.1137/s0036142902401281>) | 23 | 13 |
| 2004 | [Projection and proximal point methods: convergence results and counterexamples](<https://doi.org/10.1016/j.na.2003.10.010>) | 55 | 27 |
| 2005 | [Domain Decomposition Methods — Algorithms and Theory](<https://doi.org/10.1007/b137868>) | 0 | 0 |
| 2006 | [Optimized Schwarz Methods](<https://doi.org/10.1137/s0036142903425409>) | 41 | 22 |
| 2008 | [Fixed-point fluid–structure interaction solvers with dynamic relaxation](<https://doi.org/10.1007/s00466-008-0255-5>) | 41 | 31 |
| 2009 | [The Quasi-Newton Least Squares Method: A New and Fast Secant Method Analyzed for Linear Systems](<https://doi.org/10.1137/070710469>) | 30 | 23 |
| 2010 | [On the Similarities Between the Quasi-Newton Inverse Least Squares Method and GMRes](<https://doi.org/10.1137/090750354>) | 19 | 14 |
| 2010 | [Performance of partitioned procedures in fluid–structure interaction](<https://doi.org/10.1016/j.compstruc.2009.12.006>) | 54 | 45 |
| 2014 | [The Origins of the Alternating Schwarz Method](<https://doi.org/10.1007/978-3-319-05789-7_46>) | 20 | 3 |
| 2017 | [Analysis of the Parallel Schwarz Method for Growing Chains of Fixed-Sized Subdomains: Part I](<https://doi.org/10.1137/16m1065215>) | 27 | 22 |
| 2018 | [Analysis of the Parallel Schwarz Method for Growing Chains of Fixed-sized Subdomains: Part II](<https://doi.org/10.1137/17m1115885>) | 33 | 24 |
| 2018 | [Analysis of the parallel Schwarz method for growing chains of fixed-sized subdomains: Part III](<https://doi.org/10.1553/etna_vol49s210>) | 0 | 0 |
| 2020 | [A multi-vector interface quasi-Newton method with linear complexity for partitioned fluid–structure interaction](<https://doi.org/10.1016/j.cma.2019.112810>) | 46 | 26 |
| 2022 | [Cross-points in the Dirichlet-Neumann method I: well-posedness and convergence issues](<https://doi.org/10.1007/s11075-022-01445-1>) | 41 | 24 |
| 2022 | [Schwarz methods by domain truncation](<https://doi.org/10.1017/s0962492922000034>) | 150 | 115 |
| 2024 | [Cross-Points in the Neumann-Neumann Method](<https://doi.org/10.1007/978-3-031-50769-4_13>) | 0 | 0 |
| 2026 | [Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://doi.org/10.1007/978-3-032-17810-7_5>) | 77 | 63 |
| 2027 | [A non-overlapping Schwarz hybrid finite element–neural operator framework for solid mechanics on irregular domains](<https://doi.org/10.1016/j.cma.2026.119365>) | 45 | 21 |

## 标题初筛 · 166 / 512 项

以下清单与前两份有交集。只做标题关键词匹配，可能误收或漏收，不能充当已读清单。大小写不敏感，正则表达式如下。

    Schwarz|domain decomposition|alternating projection|dirichlet.neumann|neumann.neumann|subspace correction

| 年 | 作者 | 登记题名 |
|---|---|---|
| 1939 | Rolf Nevanlinna | [Über das alternierende Verfahren von Schwarz.](<https://doi.org/10.1515/crll.1939.180.121>) |
| 1957 | Ivo Babuška | [Über Schwarzsche Algorithmen in partiellen Differentialgleichungen der mathematischen Physik](<https://doi.org/10.1002/zamm.19570370704>) |
| 1958 | Ivo Babuška | [On Schwarz' algorithms in partial differential equations of mathematical physics](<https://doi.org/10.21136/cmj.1958.100308>) |
| 1965 | Keith Miller | [Numerical analogs to the Schwarz alternating procedure](<https://doi.org/10.1007/bf01397683>) |
| 1983 | R. Glowinski, Q.V. Dinh, J. Periaux | [Domain decomposition methods for nonlinear problems in fluid dynamics](<https://doi.org/10.1016/0045-7825%2883%2990045-2>) |
| 1984 | Q.V. Dihn, R. Glowinski, J. Périaux | [SOLVING ELLIPTIC PROBLEMS BY DOMAIN DECOMPOSITION METHODS WTIH APPLICATIONS](<https://doi.org/10.1016/b978-0-12-100560-3.50032-9>) |
| 1985 | Garry Rodrigue | [Inner/outer iterative methods and numerical Schwarz algorithms](<https://doi.org/10.1016/0167-8191%2885%2990003-1>) |
| 1987 | P. Zanolli | [Domain decomposition algorithms for spectral methods](<https://doi.org/10.1007/bf02679107>) |
| 1987 | Daniele Funaro | [Domain decomposition methods for pseudo spectral approximations](<https://doi.org/10.1007/bf01398883>) |
| 1988 | Daniele Funaro, Alfio Quarteroni, Paola Zanolli | [An Iterative Procedure with Interface Relaxation for Domain Decomposition Methods](<https://doi.org/10.1137/0725069>) |
| 1988 | Tony F. Chan, Diana C. Resasco | [Analysis of Domain Decomposition Preconditioners on L-Shaped and C- Shaped Regions](<https://doi.org/10.21236/ada199806>) |
| 1988 | Alfio Quarteroni, Giovanni Sacchi-Landriani | [Domain decomposition preconditioners for the spectral collocation method](<https://doi.org/10.1007/bf01066482>) |
| 1988 | Selahattin Kayalar, Howard L. Weinert | [Error bounds for the method of alternating projections](<https://doi.org/10.1007/bf02551235>) |
| 1988 | Thomas Hagstrom, R.P. Tewarson, Aron Jazcilevich | [Numerical experiments on a domain decomposition algorithm for nonlinear elliptic boundary value problems](<https://doi.org/10.1016/0893-9659%2888%2990097-3>) |
| 1988 | F.-X. Roux | [Tests on parallel machines of a domain decomposition method for a composite three-dimensional structural analysis problem](<https://doi.org/10.1145/55364.55391>) |
| 1988 | C. Canuto, D. Funaro | [The Schwarz Algorithm for Spectral Methods](<https://doi.org/10.1137/0725003>) |
| 1989 | L. D. Marini, A. Quarteroni | [A relaxation procedure for domain decomposition methods using finite elements](<https://doi.org/10.1007/bf01398917>) |
| 1989 | François-Xavier Roux | [Acceleration of the outer conjugate gradient by reorthogonalization for a domain decomposition method for structural analysis problems](<https://doi.org/10.1145/318789.318895>) |
| 1989 | Petter E. Bjørstad, Olof B. Widlund | [To Overlap or Not to Overlap: A Note on a Domain Decomposition Method for Elliptic Problems](<https://doi.org/10.1137/0910063>) |
| 1990 | MAKSYMILIAN DRYJA, OLOF B. WIDLUND | [Some Domain Decomposition Algorithms for Elliptic Problems](<https://doi.org/10.1016/b978-0-12-407475-0.50022-x>) |
| 1991 | James H. Bramble, Joseph E. Pasciak, Jun Ping Wang, Jinchao Xu | [Convergence estimates for product iterative methods with applications to domain decomposition](<https://doi.org/10.1090/s0025-5718-1991-1090464-8>) |
| 1992 | Xiao-Chuan Cai, Olof B. Widlund | [Domain Decomposition Algorithms for Indefinite Elliptic Problems](<https://doi.org/10.1137/0913013>) |
| 1992 | Wei Pai Tang | [Generalized Schwarz Splittings](<https://doi.org/10.1137/0913032>) |
| 1992 | Jinchao Xu | [Iterative Methods by Space Decomposition and Subspace Correction](<https://doi.org/10.1137/1034116>) |
| 1992 | Gundolf Haase, Ulrich Langer | [The non-overlapping domain decomposition multiplicative schwarz method](<https://doi.org/10.1080/00207169208804106>) |
| 1993 | Jan Mandel | [Balancing domain decomposition](<https://doi.org/10.1002/cnm.1640090307>) |
| 1993 | Wilhelm Heinrichs | [Domain Decomposition for Fourth-Order Problems](<https://doi.org/10.1137/0730021>) |
| 1993 | M. Griebel, P. Oswald | [On additive Schwarz preconditioners for sparse grid discretizations](<https://doi.org/10.1007/bf01385707>) |
| 1993 | H. H. Bauschke, J. M. Borwein | [On the convergence of von Neumann's alternating projection algorithm for two sets](<https://doi.org/10.1007/bf01027691>) |
| 1994 | Eric F. Van de Velde | [Domain Decomposition](<https://doi.org/10.1007/978-1-4612-0849-5_10>) |
| 1994 | Maksymilian Dryja, Olof B. Widlund | [Domain Decomposition Algorithms with Small Overlap](<https://doi.org/10.1137/0915040>) |
| 1994 | Tony F. Chan, Tarek P. Mathew | [Domain decomposition algorithms](<https://doi.org/10.1017/s0962492900002427>) |
| 1994 | H.H. Bauschke, J.M. Borwein | [Dykstra′s Alternating Projection Algorithm for Two Sets](<https://doi.org/10.1006/jath.1994.1136>) |
| 1995 | F. NATAF, F. ROGIER | [FACTORIZATION OF THE CONVECTION-DIFFUSION OPERATOR AND THE SCHWARZ ALGORITHM](<https://doi.org/10.1142/s021820259500005x>) |
| 1995 | M. Griebel, P. Oswald | [On the abstract theory of additive and multiplicative Schwarz algorithms](<https://doi.org/10.1007/s002110050115>) |
| 1995 | Xiao-Chuan Cai | [The Use of Pointwise Interpolation in Domain Decomposition Methods with Nonnested Meshes](<https://doi.org/10.1137/0916016>) |
| 1996 | Huosheng Sun, Wei-Pai Tang | [An Overdetermined Schwarz Alternating Method](<https://doi.org/10.1137/0917057>) |
| 1996 | Tony F. Chan, Barry F. Smith, Jun Zou | [Overlapping Schwarz methods on unstructured meshes using non-matching coarse grids](<https://doi.org/10.1007/s002110050189>) |
| 1997 | F. Nataf, F. Nier | [Convergence rate of some domain decomposition methods for overlapping and nonoverlapping subdomains](<https://doi.org/10.1007/s002110050243>) |
| 1997 | Michael Holst, Stefan Vandewalle | [Schwarz Methods: To Symmetrize or Not to Symmetrize](<https://doi.org/10.1137/s0036142994275743>) |
| 1997 | Qingping Deng | [Timely Communicaton: An Analysis for a Nonoverlapping Domain Decomposition Iterative Procedure](<https://doi.org/10.1137/s1064827595286797>) |
| 1998 | Patrick Le Tallec, Jan Mandel, Marina Vidrascu | [A Neumann--Neumann Domain Decomposition Algorithm for Solving Plate and Shell Problems](<https://doi.org/10.1137/s0036142995291019>) |
| 1998 | Frédéric Nataf | [A Schwarz auditive method with high order interface conditions and nonoverlapping subdomains](<https://doi.org/10.1051/m2an/1998320101071>) |
| 1998 | Xiao-Chuan Cai, Charbel Farhat, Marcus Sarkis | [A minimum overlap restricted additive Schwarz preconditioner and applications in 3D flow simulations](<https://doi.org/10.1090/conm/218/03046>) |
| 1998 | Bjorn Engquist, Hong-Kai Zhao | [Absorbing boundary conditions for domain decomposition](<https://doi.org/10.1016/s0168-9274%2898%2900019-1>) |
| 1998 | Xiao-Chuan Cai, Mario A. Casarin, Frank W. Elliott, Olof B. Widlund | [Overlapping Schwarz algorithms for solving Helmholtz’s equation](<https://doi.org/10.1090/conm/218/03034>) |
| 1998 | Jinchao Xu, Jun Zou | [Some Nonoverlapping Domain Decomposition Methods](<https://doi.org/10.1137/s0036144596306800>) |
| 1999 | Xiao-Chuan Cai, Marcus Sarkis | [A Restricted Additive Schwarz Preconditioner for General Sparse Linear Systems](<https://doi.org/10.1137/s106482759732678x>) |
| 1999 | Alfio Quarteroni, Alberto Valli | [Domain Decomposition Methods for Compressible Flows](<https://doi.org/10.1007/978-94-011-4647-0_11>) |
| 1999 | Alfio Quarteroni, Alberto Valli | [Domain Decomposition Methods for Partial Differential Equations](<https://doi.org/10.1093/oso/9780198501787.001.0001>) |
| 1999 | Qingping Deng, Xiaobing Feng | [Two-level overlapping Schwarz methods for plate elements on unstructured meshes using non-matching coarse grids](<https://doi.org/10.1090/crmp/021/10>) |
| 2000 | Axel Klawonn, Olof B. Widlund | [A Domain Decomposition Method with Lagrange Multipliers and Inexact Solvers for Linear Elasticity](<https://doi.org/10.1137/s1064827599352495>) |
| 2000 | Charbel Farhat, Michael Lesoinne, Kendall Pierson | [A scalable dual-primal domain decomposition method](<https://doi.org/10.1002/1099-1506%28200010/12%297:7/8%3C687::aid-nla219%3E3.0.co;2-s>) |
| 2000 | Francis Collino, Souad Ghanemi, Patrick Joly | [Domain decomposition method for harmonic wave propagation: a general presentation](<https://doi.org/10.1016/s0045-7825%2899%2900228-5>) |
| 2002 | Martin J. Gander, Frédéric Magoulès, Frédéric Nataf | [Optimized Schwarz Methods without Overlap for the Helmholtz Equation](<https://doi.org/10.1137/s1064827501387012>) |
| 2002 | Jinchao Xu, Ludmil Zikatanov | [The method of alternating projections and the method of subspace corrections in Hilbert space](<https://doi.org/10.1090/s0894-0347-02-00398-3>) |
| 2003 | Heinz Bauschke, Frank Deutsch, Hein Hundal, Sung-Ho Park | [Accelerating the convergence of the method of alternating projections](<https://doi.org/10.1090/s0002-9947-03-03136-2>) |
| 2003 | Qingping Deng | [An Optimal Parallel Nonoverlapping Domain Decomposition Iterative Procedure](<https://doi.org/10.1137/s0036142902401281>) |
| 2003 | Y. Boubendir, A. Bendali | [Dealing with Cross-Points in a Non-Overlapping Domain Decomposition Solution of the Helmholtz Equation](<https://doi.org/10.1007/978-3-642-55856-6_51>) |
| 2003 | Martin J. Gander, Laurence Halpern, Frédéric Nataf | [Optimal Schwarz Waveform Relaxation for the One Dimensional Wave Equation](<https://doi.org/10.1137/s003614290139559x>) |
| 2003 | Evridiki Efstathiou, Martin J. Gander | [Why Restricted Additive Schwarz Converges Faster than Additive Schwarz](<https://doi.org/10.1023/b:bitn.0000014563.33622.1d>) |
| 2005 | Andrea Toselli, Olof B. Widlund | [Domain Decomposition Methods — Algorithms and Theory](<https://doi.org/10.1007/b137868>) |
| 2006 | Chokri Chniti, Frédéric Nataf, Francis Nier | [Improved interface conditions for a non-overlapping domain decomposition of a non-convex polygonal domain](<https://doi.org/10.1016/j.crma.2006.03.024>) |
| 2006 | Lizhen Qin, Xuejun Xu | [On a Parallel Robin‐Type Nonoverlapping Domain Decomposition Method](<https://doi.org/10.1137/05063790x>) |
| 2006 | Martin J. Gander | [Optimized Schwarz Methods](<https://doi.org/10.1137/s0036142903425409>) |
| 2007 | M. J. Gander, L. Halpern, F. Magoulès | [An optimized Schwarz method with two‐sided Robin transmission conditions for the Helmholtz equation](<https://doi.org/10.1002/fld.1433>) |
| 2007 | Achim Schädle, Lin Zschiedrich, Sven Burger, Roland Klose, Frank Schmidt | [Domain decomposition method for Maxwell’s equations: Scattering off periodic structures](<https://doi.org/10.1016/j.jcp.2007.04.017>) |
| 2007 | A. St-Cyr, M. J. Gander, S. J. Thomas | [Optimized Multiplicative, Additive, and Restricted Additive Schwarz Preconditioning](<https://doi.org/10.1137/060652610>) |
| 2008 | S. H. Lui | [A Lions non-overlapping domain decomposition method for domains with an arbitrary interface](<https://doi.org/10.1093/imanum/drm011>) |
| 2008 | Chokri Chniti, Frédéric Nataf, Francis Nier | [Improved Interface Conditions for 2D Domain Decomposition with Corners: Numerical Applications](<https://doi.org/10.1007/s10915-008-9234-4>) |
| 2008 | Qin LiZhen, Shi ZhongCi, Xu XueJun | [On the convergence rate of a parallel nonoverlapping domain decomposition method](<https://doi.org/10.1007/s11425-008-0103-2>) |
| 2008 | Abdessamad Qaddouri, Lahcen Laayouni, Sébastien Loisel, Jean Côté, Martin J. Gander | [Optimized Schwarz methods with an overset grid for the shallow-water equations: preliminary results](<https://doi.org/10.1016/j.apnum.2007.01.015>) |
| 2009 | D. Bennequin, M. J. Gander, L. Halpern | [A homographic best approximation problem with application to optimized Schwarz waveform relaxation](<https://doi.org/10.1090/s0025-5718-08-02145-5>) |
| 2009 | Sébastien Loisel, Daniel B. Szyld | [On the geometric convergence of optimized Schwarz methods with applications to elliptic problems](<https://doi.org/10.1007/s00211-009-0261-3>) |
| 2009 | V. Dolean, M.J. Gander, L. Gerardo-Giorda | [Optimized Schwarz Methods for Maxwell's Equations](<https://doi.org/10.1137/080728536>) |
| 2010 | Victorita Dolean, Martin J. Gander | [Can the Discretization Modify the Performance of Schwarz Methods?](<https://doi.org/10.1007/978-3-642-11304-8_11>) |
| 2010 | Felix Kwok | [Is Additive Schwarz with Harmonic Extension Just Lions’ Method in Disguise?](<https://doi.org/10.1007/978-3-642-11304-8_51>) |
| 2010 | Xuejun Xu, Lizhen Qin | [Spectral Analysis of Dirichlet–Neumann Operators and Optimized Schwarz Methods with Robin Transmission Conditions](<https://doi.org/10.1137/080713653>) |
| 2011 | M. J. Gander | [On the influence of geometry on optimized Schwarz methods](<https://doi.org/10.1007/bf03322582>) |
| 2011 | Felix Kwok | [Optimized Additive Schwarz with Harmonic Extension as a Discretization of the Continuous Parallel Schwarz Method](<https://doi.org/10.1137/090781632>) |
| 2012 | Y. Boubendir, X. Antoine, C. Geuzaine | [A quasi-optimal non-overlapping domain decomposition algorithm for the Helmholtz equation](<https://doi.org/10.1016/j.jcp.2011.08.007>) |
| 2012 | Martin J. Gander, Felix Kwok | [Best Robin Parameters for Optimized Schwarz Methods at Cross Points](<https://doi.org/10.1137/110837218>) |
| 2012 | M. El Bouajaji, V. Dolean, M. J. Gander, S. Lanteri | [Optimized Schwarz Methods for the Time-Harmonic Maxwell Equations with Damping](<https://doi.org/10.1137/110842995>) |
| 2013 | Zhiming Chen, Xueshuang Xiang | [A Source Transfer Domain Decomposition Method for Helmholtz Equations in Unbounded Domain](<https://doi.org/10.1137/130917144>) |
| 2013 | Zhiming Chen, Xueshuang Xiang | [A Source Transfer Domain Decomposition Method for Helmholtz Equations in Unbounded Domain Part II: Extensions](<https://doi.org/10.4208/nmtma.2013.1217nm>) |
| 2013 | Christiaan C. Stolk | [A rapidly converging domain decomposition method for the Helmholtz equation](<https://doi.org/10.1016/j.jcp.2013.01.039>) |
| 2013 | Sébastien Loisel | [Condition Number Estimates for the Nonoverlapping Optimized Schwarz Method and the 2-Lagrange Multiplier Method for General Domains and Cross Points](<https://doi.org/10.1137/100803316>) |
| 2013 | Eric Cancès, Yvon Maday, Benjamin Stamm | [Domain decomposition for implicit solvation models](<https://doi.org/10.1063/1.4816767>) |
| 2013 | Filippo Lipparini, Benjamin Stamm, Eric Cancès, Yvon Maday, Benedetta Mennucci | [Fast Domain Decomposition Algorithm for Continuum Solvation Models: Energy and First Derivatives](<https://doi.org/10.1021/ct400280b>) |
| 2013 | Murthy N Guddati, Senganal Thirunavukkarasu | [Improving the Convergence of Schwarz Methods for Helmholtz Equation](<https://doi.org/10.1007/978-3-642-35275-1_22>) |
| 2013 | Martin J. Gander, Laurence Halpern, Kévin Santugini Repiquet | [Non Shape Regular Domain Decompositions: An Analysis Using a Stable Decomposition in $$H^{1}_{0}$$](<https://doi.org/10.1007/978-3-642-35275-1_57>) |
| 2013 | Martin J. Gander, Felix Kwok | [On the Applicability of Lions’ Energy Estimates in the Analysis of Discrete Optimized Schwarz Methods with Cross Points](<https://doi.org/10.1007/978-3-642-35275-1_56>) |
| 2014 | I. Maier, B. Haasdonk | [A Dirichlet–Neumann reduced basis method for homogeneous domain decomposition problems](<https://doi.org/10.1016/j.apnum.2013.12.001>) |
| 2014 | Yongxiang Liu, Xuejun Xu | [A Robin-type Domain Decomposition Method with Red-Black Partition](<https://doi.org/10.1137/130933915>) |
| 2014 | Martin J. Gander, Soheil Hajian | [Block Jacobi for Discontinuous Galerkin Discretizations: No Ordinary Schwarz Methods](<https://doi.org/10.1007/978-3-319-05789-7_27>) |
| 2014 | A. Vion, C. Geuzaine | [Double sweep preconditioner for optimized Schwarz methods applied to the Helmholtz problem](<https://doi.org/10.1016/j.jcp.2014.02.015>) |
| 2014 | Martin J. Gander, Yingxiang Xu | [Optimized Schwarz Methods for Circular Domain Decompositions with Overlap](<https://doi.org/10.1137/130946125>) |
| 2014 | Martin J. Gander, Olivier Dubois | [Optimized Schwarz methods for a diffusion problem with discontinuous coefficient](<https://doi.org/10.1007/s11075-014-9884-2>) |
| 2014 | Matthieu Lecouvez, Bruno Stupfel, Patrick Joly, Francis Collino | [Quasi-local transmission conditions for non-overlapping domain decomposition methods for the Helmholtz equation](<https://doi.org/10.1016/j.crhy.2014.04.005>) |
| 2014 | Martin J. Gander, Gerhard Wanner | [The Origins of the Alternating Schwarz Method](<https://doi.org/10.1007/978-3-319-05789-7_46>) |
| 2015 | Ali Vaziri Astaneh, Murthy N. Guddati | [A two‐level domain decomposition method with accurate interface conditions for the Helmholtz problem](<https://doi.org/10.1002/nme.5164>) |
| 2015 | Victorita Dolean, Pierre Jolivet, Frédéric Nataf | [An Introduction to Domain Decomposition Methods](<https://doi.org/10.1137/1.9781611974065>) |
| 2015 | Martin J. Gander, Soheil Hajian | [Analysis of Schwarz Methods for a Hybridizable Discontinuous Galerkin Discretization](<https://doi.org/10.1137/140961857>) |
| 2015 | Martin J. Gander, Laurence Halpern, Kévin Santugini | [Continuous analysis of the additive Schwarz method: A stable decomposition in H 1 with explicit constants](<https://doi.org/10.1051/m2an/2014043>) |
| 2015 | Seungil Kim, Hui Zhang | [Optimized Schwarz Method with Complete Radiation Transmission Conditions for the Helmholtz Equation in Waveguides](<https://doi.org/10.1137/140980491>) |
| 2016 | Soheil Hajian | [An Optimized Schwarz Algorithm for a Discontinuous Galerkin Method](<https://doi.org/10.1007/978-3-319-18827-0_24>) |
| 2016 | Christiaan C. Stolk | [An improved sweeping domain decomposition preconditioner for the Helmholtz equation](<https://doi.org/10.1007/s10444-016-9475-y>) |
| 2016 | Zhiming Chen, Martin J. Gander, Hui Zhang | [On the Relation Between Optimized Schwarz Methods and Source Transfer](<https://doi.org/10.1007/978-3-319-18827-0_20>) |
| 2016 | Martin J. Gander, Yingxiang Xu | [Optimized Schwarz Method with Two-Sided Transmission Conditions in an Unsymmetric Domain Decomposition](<https://doi.org/10.1007/978-3-319-18827-0_65>) |
| 2016 | Martin J. Gander, Yingxiang Xu | [Optimized Schwarz Methods for Model Problems with Continuously Variable Coefficients](<https://doi.org/10.1137/15m1053943>) |
| 2016 | Martin J. Gander, Hui Zhang | [Optimized Schwarz Methods with Overlap for the Helmholtz Equation](<https://doi.org/10.1137/15m1021659>) |
| 2016 | Martin Gander, Yingxiang Xu | [Optimized Schwarz methods with nonoverlapping circular domain decomposition](<https://doi.org/10.1090/mcom/3127>) |
| 2016 | Seungil Kim, Hui Zhang | [Optimized double sweep Schwarz method by complete radiation boundary conditions](<https://doi.org/10.1016/j.camwa.2016.07.024>) |
| 2017 | R. Haferssas, P. Jolivet, F. Nataf | [An Additive Schwarz Method Type Theory for Lions's Algorithm and a Symmetrized Optimized Restricted Additive Schwarz Method](<https://doi.org/10.1137/16m1060066>) |
| 2017 | Martin Gander, Soheil Hajian | [Analysis of Schwarz methods for a hybridizable discontinuous Galerkin discretization: The many-subdomain case](<https://doi.org/10.1090/mcom/3293>) |
| 2017 | G. Ciaramella, M. J. Gander | [Analysis of the Parallel Schwarz Method for Growing Chains of Fixed-Sized Subdomains: Part I](<https://doi.org/10.1137/16m1065215>) |
| 2017 | Alejandro Mota, Irina Tezaur, Coleman Alleman | [The Schwarz alternating method in solid mechanics](<https://doi.org/10.1016/j.cma.2017.02.006>) |
| 2018 | Faycal Chaouqui, Martin J. Gander, Kévin Santugini-Repiquet | [A Coarse Space to Remove the Logarithmic Dependency in Neumann–Neumann Methods](<https://doi.org/10.1007/978-3-319-93873-8_13>) |
| 2018 | Alexander Heinlein, Axel Klawonn, Jascha Knepper, Oliver Rheinbach | [An Adaptive GDSW Coarse Space for Two-Level Overlapping Schwarz Methods in Two Dimensions](<https://doi.org/10.1007/978-3-319-93873-8_35>) |
| 2018 | G. Ciaramella, M. J. Gander | [Analysis of the Parallel Schwarz Method for Growing Chains of Fixed-sized Subdomains: Part II](<https://doi.org/10.1137/17m1115885>) |
| 2018 | Gabriele Ciaramella, Martin J. Gander | [Analysis of the parallel Schwarz method for growing chains of fixed-sized subdomains: Part III](<https://doi.org/10.1553/etna_vol49s210>) |
| 2018 | Victorita Dolean, Martin J. Gander, Erwin Veneros | [Asymptotic analysis of optimized Schwarz methods for maxwell’s equations with discontinuous coefficients](<https://doi.org/10.1051/m2an/2018041>) |
| 2018 | Petter E. Bjørstad, Martin J. Gander, Atle Loneland, Talal Rahman | [Does SHEM for Additive Schwarz Work Better than Predicted by Its Condition Number Estimate?](<https://doi.org/10.1007/978-3-319-93873-8_10>) |
| 2018 | Alexandre Vion, Christophe Geuzaine | [Improved sweeping preconditioners for domain decomposition algorithms applied to time-harmonic Helmholtz and Maxwell problems](<https://doi.org/10.1051/proc/201861093>) |
| 2018 | Alexander Heinlein, Axel Klawonn, Jascha Knepper, Oliver Rheinbach | [Multiscale coarse spaces for overlapping Schwarz methods based on the ACMS space in 2D](<https://doi.org/10.1553/etna_vol48s156>) |
| 2018 | Leonardo Zepeda-Nún͂ez, Laurent Demanet | [Nested Domain Decomposition with Polarized Traces for the 2D Helmholtz Equation](<https://doi.org/10.1137/15m104582x>) |
| 2019 | Martin J. Gander, Hui Zhang | [A Class of Iterative Solvers for the Helmholtz Equation: Factorizations, Sweeping Preconditioners, Source Transfer, Single Layer Potentials, Polarized Traces, and Optimized Schwarz Methods](<https://doi.org/10.1137/16m109781x>) |
| 2019 | Erkki Heikkola, Kazufumi Ito, Jari Toivanen | [A Parallel Domain Decomposition Method for the Helmholtz Equation in Layered Media](<https://doi.org/10.1137/18m1230906>) |
| 2019 | Wei Leng, Lili Ju | [An Additive Overlapping Domain Decomposition Method for the Helmholtz Equation](<https://doi.org/10.1137/18m1196170>) |
| 2019 | Xueshuang Xiang | [Double Source Transfer Domain Decomposition Method For Helmholtz Problems](<https://doi.org/10.4208/cicp.oa-2018-0063>) |
| 2019 | Martin J. Gander, Tommaso Vanzan | [Heterogeneous Optimized Schwarz Methods for Second Order Elliptic PDEs](<https://doi.org/10.1137/18m122114x>) |
| 2020 | Wei Leng, Lili Ju | [A Diagonal Sweeping Domain Decomposition Method with Source Transfer for the Helmholtz Equation](<https://doi.org/10.4208/cicp.oa-2020-0169>) |
| 2020 | Xavier Claeys, Francis Collino, Patrick Joly, Emile Parolin | [A Discrete Domain Decomposition Method for Acoustics with Uniform Exponential Rate of Convergence Using Non-local Impedance Operators](<https://doi.org/10.1007/978-3-030-56750-7_35>) |
| 2020 | Faycal Chaouqui, Martin J. Gander, Kévin Santugini-Repiquet | [A Local Coarse Space Correction Leading to a Well-Posed Continuous Neumann-Neumann Method in the Presence of Cross Points](<https://doi.org/10.1007/978-3-030-56750-7_8>) |
| 2020 | Yu Du, Haijun Wu | [A Pure Source Transfer Domain Decomposition Method for Helmholtz Equations in Unbounded Domain](<https://doi.org/10.1007/s10915-020-01249-2>) |
| 2020 | A. Modave, A. Royer, X. Antoine, C. Geuzaine | [A non-overlapping domain decomposition method with high-order transmission conditions and cross-point treatment for Helmholtz problems](<https://doi.org/10.1016/j.cma.2020.113162>) |
| 2020 | Martin J. Gander, Hui Zhang | [Analysis of Double Sweep Optimized Schwarz Methods: the Positive Definite Case](<https://doi.org/10.1007/978-3-030-56750-7_5>) |
| 2020 | Bo Song, Yao-Lin Jiang, Xiaolong Wang | [Analysis of two new parareal algorithms based on the Dirichlet-Neumann/Neumann-Neumann waveform relaxation method for the heat equation](<https://doi.org/10.1007/s11075-020-00949-y>) |
| 2020 | Martin J. Gander, Felix Kwok, Bankim C. Mandal | [Dirichlet–Neumann waveform relaxation methods for parabolic and hyperbolic problems in multiple subdomains](<https://doi.org/10.1007/s10543-020-00823-2>) |
| 2020 | Ivan G. Graham, Euan A. Spence, Jun Zou | [Domain Decomposition with Local Impedance Conditions for the Helmholtz Equation with Absorption](<https://doi.org/10.1137/19m1272512>) |
| 2020 | Shihua Gong, Ivan G Graham, Euan A Spence | [Domain decomposition preconditioners for high-order discretizations of the heterogeneous Helmholtz equation](<https://doi.org/10.1093/imanum/draa080>) |
| 2020 | Francis Collino, Patrick Joly, Matthieu Lecouvez | [Exponentially convergent non overlapping domain decomposition methods for the Helmholtz equation](<https://doi.org/10.1051/m2an/2019050>) |
| 2020 | R. Brunet, V. Dolean, M. J. Gander | [Natural Domain Decomposition Algorithms for the Solution of Time-Harmonic Elastic Waves](<https://doi.org/10.1137/19m125858x>) |
| 2020 | Martin J. Gander, Serge Van Criekingen | [New Coarse Corrections for Optimized Restricted Additive Schwarz Using PETSc](<https://doi.org/10.1007/978-3-030-56750-7_56>) |
| 2021 | Marcella Bonazzoli, Xavier Claeys, Frédéric Nataf, Pierre-Henri Tournier | [Analysis of the SORAS Domain Decomposition Preconditioner for Non-self-adjoint or Indefinite Problems](<https://doi.org/10.1007/s10915-021-01631-8>) |
| 2021 | Seungil Kim, Hui Zhang | [Convergence Analysis of the Continuous and Discrete Non-overlapping Double Sweep Domain Decomposition Method Based on PMLs for the Helmholtz Equation](<https://doi.org/10.1007/s10915-021-01640-7>) |
| 2021 | B. Després, A. Nicolopoulos, B. Thierry | [Corners and stable optimized domain decomposition methods for the Helmholtz problem](<https://doi.org/10.1007/s00211-021-01251-2>) |
| 2021 | Xavier Claeys | [Non-local variant of the optimised Schwarz method for arbitrary non-overlapping subdomain partitions](<https://doi.org/10.1051/m2an/2020083>) |
| 2021 | Xin Chen, Martin J. Gander, Yingxiang Xu | [Optimized Schwarz Methods with Elliptical Domain Decompositions](<https://doi.org/10.1007/s10915-020-01394-8>) |
| 2022 | Shihua Gong, Martin J. Gander, Ivan G. Graham, Euan A. Spence | [A Variational Interpretation of Restricted Additive Schwarz With Impedance Transmission Condition for the Helmholtz Problem](<https://doi.org/10.1007/978-3-030-95025-5_30>) |
| 2022 | Anthony Royer, Christophe Geuzaine, Eric Béchet, Axel Modave | [A non-overlapping domain decomposition method with perfectly matched layer transmission conditions for the Helmholtz equation](<https://doi.org/10.1016/j.cma.2022.115006>) |
| 2022 | Shihua Gong, Martin J. Gander, Ivan G. Graham, David Lafontaine, Euan A. Spence | [Convergence of parallel overlapping domain decomposition methods for the Helmholtz equation](<https://doi.org/10.1007/s00211-022-01318-8>) |
| 2022 | Shihua Gong, Ivan Graham, Euan Spence | [Convergence of restricted additive Schwarz with impedance transmission conditions for discretised Helmholtz problems](<https://doi.org/10.1090/mcom/3772>) |
| 2022 | Bastien Chaudet-Dumas, Martin J. Gander | [Cross-points in the Dirichlet-Neumann method I: well-posedness and convergence issues](<https://doi.org/10.1007/s11075-022-01445-1>) |
| 2022 | François Cuvelier, Martin J. Gander, Laurence Halpern | [Fundamental Coarse Space Components for Schwarz Methods with Crosspoints](<https://doi.org/10.1007/978-3-030-95025-5_4>) |
| 2022 | Ruiyang Dai, Axel Modave, Jean-François Remacle, Christophe Geuzaine | [Multidirectional sweeping preconditioners with non-overlapping checkerboard domain decomposition for Helmholtz problems](<https://doi.org/10.1016/j.jcp.2021.110887>) |
| 2022 | Xavier Claeys, Emile Parolin | [Robust treatment of cross-points in optimized Schwarz methods](<https://doi.org/10.1007/s00211-022-01288-x>) |
| 2022 | Martin J. Gander, Hui Zhang | [Schwarz methods by domain truncation](<https://doi.org/10.1017/s0962492922000034>) |
| 2022 | Wei Leng, Lili Ju | [Trace transfer-based diagonal sweeping domain decomposition method for the Helmholtz equation: Algorithms and convergence analysis](<https://doi.org/10.1016/j.jcp.2022.110980>) |
| 2024 | Martin J. Gander, Veronique Martin | [An Introduction to Heterogeneous Domain Decomposition Methods for Multi-Physics Problems](<https://doi.org/10.1007/978-3-031-50769-4_25>) |
| 2024 | Bastien Chaudet-Dumas, Martin J. Gander | [Cross-Points in the Neumann-Neumann Method](<https://doi.org/10.1007/978-3-031-50769-4_13>) |
| 2024 | Martin J. Gander, Laurence Halpern | [Piece-wise Constant, Linear and Oscillatory: a Historical Introduction to Spectral Coarse Spaces with Focus on Schwarz Methods](<https://doi.org/10.1007/978-3-031-50769-4_22>) |
| 2025 | Alejandro Mota, Daria Koliesnikova, Irina Tezaur, Jonathan Hoy | [A Fundamentally New Coupled Approach to Contact Mechanics via the Dirichlet‐Neumann Schwarz Alternating Method](<https://doi.org/10.1002/nme.70039>) |
| 2026 | Martin J. Gander | [Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://doi.org/10.1007/978-3-032-17810-7_5>) |
| 2027 | Wei Wang, Abhinav Gupta, Haihui Ruan, Somdatta Goswami | [A non-overlapping Schwarz hybrid finite element–neural operator framework for solid mechanics on irregular domains](<https://doi.org/10.1016/j.cma.2026.119365>) |
| 待核 | Achim Schädle, Lin Zschiedrich | [Additive Schwarz Method for Scattering Problems Using the PML Method at Interfaces](<https://doi.org/10.1007/978-3-540-34469-8_21>) |
