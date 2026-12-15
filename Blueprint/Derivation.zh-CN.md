# 为什么迭代停了，界面仍可能不平衡？

[仓库首页](../README.md) · [文献与原文定位](../LiteratureSurvey.md) · [实验](../Experiments/README.md) · [逐条声明](../TheoremInventory.json)

设想你把一个有限元子域交给神经算子。外域传入位移，内域返回力。真正要厘清三个问题。准确的反力从哪里来？换成近似反力后，迭代还能收敛吗？它停下来的位置还能代表准确模型吗？

下文用有限维模型回答这些问题。为避免混淆，$\delta$ 在重叠公式中表示几何宽度，在矩阵验收一节单独表示力的偏差。$D,N$ 分别代表给定位移的子域刚度和接收力的子域刚度。界面反力统一采用两侧各自外法向。

## 1　弱解到离散解

取实 Hilbert 空间 $V$、有界强制双线性型 $a$ 及以 $f$ 表示的右端。复用 Lax–Milgram 得到唯一 $u$ 满足 $a(u,v)=\langle f,v\rangle$。已给定离散子空间 $W$ 及 $u_h\in W$，若它满足离散方程，则相减得 $a(u-u_h,v_h)=0$，对每个 $v_h\in W$ 成立。任取 $w_h\in W$，令 $e=u-u_h$，利用正交性得到

$$
\alpha\|e\|^2\le a(e,e)=a(e,u-w_h)\le M\|e\|\|u-w_h\|.
$$

若 $e=0$ 结论直接成立。否则消去 $\|e\|$，得 $\|u-u_h\|\le(M/\alpha)\|u-w_h\|$。

[Lean · weak_solution、galerkin、cea](../DDM/Projection.lean)。这里没有构造特定 PDE 的 Sobolev 空间，也没有从单元积分正式推出下节的刚度假设。二维实验用独立的单元组装程序做数值核对。

## 2　从内部自由度到界面反力

设实对称正定块矩阵 $K$ 表示一个已处理约束的子域。内部位移 $u$ 与界面位移 $v$ 满足

$$
\begin{pmatrix} A & B\\ B^\top & H\end{pmatrix}
\binom{u}{v}=\binom{f}{g}.
$$

把 $w\ne0$ 延拓为 $(w,0)$，有 $w^\top Aw>0$，所以 $A$ 可逆。第一行给出 $u=A^{-1}(f-Bv)$，第二行给出

$$S=H-B^\top A^{-1}B,\qquad b=g-B^\top A^{-1}f,\qquad Sv=b.$$

反代两行可回到原问题。若 $v$ 由另一子域指定，则第二行剩下的量就是 $r(v)=Sv-b$。它是已装配的节点反力。为说明 $S$ 的物理含义，在无载荷二次型中配方

$$
\binom{u}{v}^{\!\top}K\binom{u}{v}
=(u+A^{-1}Bv)^\top A(u+A^{-1}Bv)+v^\top Sv .
$$

第一项非负，且只在 $u=-A^{-1}Bv$ 时为零。因此固定界面自由度后的最小能量为 $v^\top Sv$。若 $v\ne0$，取到最小值时整个位移仍非零，故 $S\succ0$。

[Lean · Schur](../DDM/Schur.lean) 中 energy_split 调用 Mathlib 的矩阵恒等式，minimum 与 unique_minimum 分别给出最小值和唯一性，positive 与 condensation 分别证明正定和消元等价。[Interface.recovered_reaction](../DDM/Interface.lean) 把消元后的量与原系统反力连在一起。

## 3　两个准确子域如何达到平衡

共用界面位移 $x$ 表示已满足相容性。外向反力为 $r_N=Nx-b$、$r_D=Dx-c$。令

$$F(x)=r_N(x)+r_D(x)=(N+D)x-(b+c).$$

若 $N\succ0,D\succeq0$，则 $N+D\succ0$，存在唯一 $z$ 使 $F(z)=0$。接收带偏差的反力时，给定 $\omega\ne0$，

$$x^+=x-\omega N^{-1}(F(x)+\delta),\qquad x^+=x\iff F(x)=-\delta.$$

若 $\delta=0$，固定点就是物理解。若偏差非零，观察到固定点恰恰说明真实残差与该偏差相抵。[Lean · wellposed、fixed_iff、schur_fixed](../DDM/Interface.lean)。[多子域版本](../DDM/Assembly.lean) 使用 $\sum_i D_i$，并假设已完成公共坐标装配。

### 先用不等刚度的杆算一遍

标量 $D=3,N=1,f=b+c=1$，真解 $z=1/4$。无误差时

$$e_{k+1}=q e_k,\quad q=1-\omega\frac{D+N}{N},\quad e_k=q^k e_0.$$

非零初始误差下，$|q|<1$ 等价于 $0<\omega<2N/(D+N)=1/2$。若 $|q|\ge1$，误差绝对值至少等于初始值。$\omega=1/4$ 一步到真解，$\omega=1/2$ 在真解两侧振荡。交换两侧改变分母 $N$，同一松弛参数的效果也会改变。

- 取 $\omega=1/4$，让返回力多出 $1/5$。任意初值都直接到 $1/5$，随后增量为零，真实残差为 $-1/5$，位移误差绝对值为 $1/20$。
- 若力误差为 $8(x-1/4)$，真解处没有偏差，其他点的误差每步变成原来的 $-2$ 倍。

[Lean · convergence_iff、bias_example、slope_example](../DDM/Bar.lean)。标量极限证明显式写出了所需阿基米德性质，两个反例使用有理数。

## 4　什么误差决定闭环收缩

取标量映射 $G_b(x)=qx+c-gb(x)$。所有允许的偏差函数都满足 $|b(x)-b(y)|\le L|x-y|$。三角不等式给出

$$|G_b(x)-G_b(y)|\le(|q|+|g|L)|x-y|.$$

分别代入 $b(x)=Lx$ 和 $b(x)=-Lx$，两个斜率的绝对值最大值恰为 $|q|+|g|L$。因此这是对整个允许类的最小统一因子。单个已训练模型的实际因子可以更小。

令 $g=\omega/N>0$，$K=D+N$。把 $q=1-gK$ 代入，解除绝对值得

$$
\boxed{\,L<K,\qquad \omega(K+L)<2N\,}.
$$

当 $0\le L<K$ 时，两条仿射分支在 $g=1/K$ 交汇，最坏因子为 $L/K$。对于正实区间 $[a,b]$ 上相互独立的一簇模态，取两端点最坏值，得到

$$
R(g)=\max\{1-g(a-L),\ g(b+L)-1\},\qquad
g_*=\frac{2}{a+b},\quad R_*=\frac{b-a+2L}{a+b}.
$$

这些公式可分别在 [Robust](../DDM/Robust.lean)、[Coupling](../DDM/Coupling.lean) 与 [Modes](../DDM/Modes.lean) 中检验。Modes 也处理了 Robin 符号 $(p-t)/(p+t)$ 在区间上的最小最大绝对值问题，最优 $p=\sqrt{ab}$。该命题以模态符号为输入。

### 偏差与收缩可以分开

若真解处 $b(z)=0$，且统一因子 $R<1$，则误差趋零。否则

$$
|x_n-z|\le R^n|x_0-z|+|g b(z)|\frac{1-R^n}{1-R}.
$$

即便 $R$ 很小，常值偏差也会导致误差带。对随步变化的偏差，误差带不能保证存在单一极限。取基础因子零，外部扰动交替为 $1,-1$ 即为反例。[Lean · Error](../DDM/Error.lean)。

进一步，取 $b_\varepsilon(x)=\varepsilon\sin(8(x-1/4)/\varepsilon)$，任意 $\varepsilon>0$。该函数在全实线上幅值不超过 $\varepsilon$，且在 $1/4$ 处为零。更新 $G(x)=1/4-b_\varepsilon(x)/4$ 的导数却为 $G'(1/4)=-2$。若某邻域存在收缩因子 $r<1$，则该点的导数绝对值也应不超过 $r$，矛盾。[Lean · Sensitivity](../DDM/Sensitivity.lean)。这里反驳的是局部严格收缩，未断言所有轨道都发散。

## 5　重叠 Schwarz 需要换一个误差量

在一维 $(0,\ell)$ 上取左域 $(0,a)$ 与右域 $(b,\ell)$，$0<b<a<\ell$。齐次误差的仿射延拓使两次传值因子依次为 $\alpha=b/a$ 和 $\beta=(\ell-a)/(\ell-b)$。一次完整顺序扫的误差因子 $\alpha\beta$ 严格小于一。

若第一侧返回 $\alpha x+d(x)$，第二侧精确传递，最坏因子为 $\beta(\alpha+L)$，其中 $L$ 约束的是位移误差的斜率。单位区间、对称重叠宽度 $\delta$ 时，$\alpha=\beta=(1-\delta)/(1+\delta)$，严格收缩条件化成

$$L<1/\beta-\alpha=\frac{4\delta}{1-\delta^2}.$$

该 $L$ 与前面反力误差的 $L$ 量纲不同。这个模型不能直接决定实际二维网格所需重叠层数。

从几何传值推广到抽象能量空间时，以正交投影 $P_i$ 校正。一次校正损失的能量为 $\|P_i x\|^2$。若分解成本满足 $\sum_i\|u_i\|^2\le C\|x\|^2$，则 $\sum_i\|P_i x\|^2\ge\|x\|^2/C$。对 $m$ 个空间，平均加法步的能量因子至多 $1-1/(Cm)$。长度为 $k$、允许重复编号的乘法扫，因子至多 $1-1/(Cmk)$。更紧的双空间界及一般列表的归纳法见 [Stable](../DDM/Stable.lean)、[Many](../DDM/Many.lean) 和[证明细节](Many.md)。

## 6　当网络把模态混合在一起

在实赋范空间上令 $T$ 为线性基准误差算子，$g,L\ge0$，考察 $x\mapsto Tx-ge(x)$。对所有 $L$-Lipschitz 向量映射都满足因子 $r$ 的充要条件为

$$\forall v,\qquad \|Tv\|+gL\|v\|\le r\|v\|.$$

充分性来自三角不等式。为证必要性，固定任一 $v$，若 $Tv\ne0$，选 $e(y)=-L\|y\|Tv/\|Tv\|$，由反三角不等式知它合格，在 $0,v$ 这对点上达到最坏值。若 $Tv=0$，改取 $e(y)=Ly$。这是按方向分别构造最坏误差，未要求同一个映射在所有方向同时取等号。[Lean · Vector.sharp](../DDM/Vector.lean)。

若只在闭球上有可微性和导数范数上界，球内平均值不等式仍可给出所需的斜率控制。再加 $e(0)=0$ 和 $0\le r<1$，球自动保持不变，球内初值收敛到零。[局部证明](Sensitivity.md)。

## 7　如何验收和回退

**直接使用真残差**。对已知 $F(z)=0$ 的强单调界面算子，设 $\langle x-z,F(x)\rangle\ge\alpha\|x-z\|^2$，$\alpha>0$。展开 $\|F(x)-\alpha(x-z)\|^2\ge0$ 得

$$\boxed{\ \|x-z\|\le\|F(x)\|/\alpha\ }.$$

若目标位移误差为 $\tau\ge0$，检验 $\|F(x)\|^2\le\alpha^2\tau^2$ 即可。测量向量的编号应无遗漏且不重复。该证书针对离散界面，局部应力和连续体误差另需分析。[Guard](../DDM/Guard.lean) 与 [Pair](../DDM/Pair.lean) 给出任意候选序列的有理双自由度验证。

**采用相对误差验收**。记 $A=N+D$，$Q_M(x)=x^\top Mx$。设 $N\succ0,D\succeq0,A\preceq\Lambda N$。提议修正 $v=N^{-1}(F(x)+\delta)$，修正误差 $t=N^{-1}\delta$。若 $Q_N(t)\le\eta^2Q_N(v)$ 就采用，否则用准确步。对 $0\le\eta<1$，统一收敛的严格范围为

$$
0<\omega<\frac{2(1-\eta)}{\Lambda}.
$$

能量因子上界是 $1-\omega[2(1-\eta)-\omega\Lambda]/(1+\eta)^2$。令 $D=(\Lambda-1)N$，零载荷，$\delta=\eta\Lambda Nx/(1-\eta)$，验收取等号。每步乘以 $1-\omega\Lambda/(1-\eta)$，达到临界值时不再衰减。该例说明不能对整个允许类放宽上端点。完整推导见 [MatrixEnergy](MatrixEnergy.md)，[Lean 原文](../DDM/MatrixEnergy.lean)。

**复用准确反力**。若每轮都要先求出 $F(x)$ 才能验收，计算收益可能有限。于是保存上一次准确反力并预测反力增量，通过另外的线性近似误差界，在接受分支中避开当前准确反力。证明需要同时保持缓存一致性和相对误差安全性。[缓存推导](Refresh.md)与 [Lean 原文](../DDM/Refresh.lean) 分别给出判据及递归实现。二维实验仍为每步记录真残差，不能据此推断速度提升。

## 8　加速器能修正哪一类误差

用固定点残差 $r(x)=G(x)-x$。一列历史、非零残差差时，最小二乘系数为 $-r(y)/(r(y)-r(x))$。将它乘以输出列差 $G(y)-G(x)$ 并加到 $G(y)$，得到割线点。在 $y=G(x)$ 时它也等于 Aitken 的 $\Delta^2$。对斜率不为一的仿射映射，两点不同即一步到其根。若代理有常偏差 $b$，准确残差仍然等于 $-b$。[Lean · Acceleration](../DDM/Acceleration.lean)。

多列情形对仿射残差 $r(y)=Ay-b$，记当前观测偏差 $\delta$、历史列组合偏差 $d$、最小二乘剩余向量 $\ell$。直接展开给出

$$r(y^+)=\ell+A\ell-\delta-d.$$

若最小二乘能达到零且确实取到最优解，则真实平衡当且仅当 $\delta+d=0$。所以历史列线性相关和当前反力偏差是不同问题。[详细推导](Extensions.md)与 [Lean · Multisecant](../DDM/Multisecant.lean)。这里的固定点残差要经过预条件与松弛换算才能和反力比较。

## 阅读结论

如果只做一次工程核验，先保存每轮界面位移、返回反力、相邻增量和同一位移下的参考反力。用参考残差和误差轨迹检验何时发生有偏停滞。再把导数作用在典型方向，评估是否存在高增益分量。最后比较刷新次数、参考调用成本、总耗时和应力误差。抽样和数值验算可以推翻错误判断，但不能证明无限多个输入上的不等式。[二维四组对照](../Experiments/README.md) 提供了可复现实验。
