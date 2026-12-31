# Weighted measurements under arbitrary switching

[Equal weights](Exchange.md) · [Fixed matrices](Spectral.md) · [Figure](weighted-switch.svg) · [Data](weighted-switch.csv) · [Source comparisons](ScalingSources.md#common-quadratic-bounds-for-weighted-switching)

The [finite-product formula](Coupling/Weights.md) sharpens the two bounds below. It gives the least transverse weight for arbitrary switching and distinguishes it from the least weight for a common axial quadratic energy.

## Exact stability threshold in finite dimensions

Let $E$ be a real inner product space of finite dimension at least two. Fix an orthonormal basis $(e_i)$, a distinguished axis $z=e_j$, a shift $t\ge0$ and a squared measurement budget $B\ge0$. Set

```math
\begin{aligned}
 L&=t+2,& k&=2t+1,\\[6pt]
 s&=Lk,& M&=2t+2.
\end{aligned}
```

Normalize the measurement weights so that $q_j=1$. Assume $q_i\ge g$ for all $i\ne j$, with $g\ge s^2$. The two subdomain reactions $I-A_n$ and $I$ share the same equilibrium at every exchange. With relaxation $1/L$, each [admissible exchange](DualPrimal.lean#L22181) satisfies

```math
\begin{aligned}
 L u_{n+1}&=t u_n+A_nu_n,\\[6pt]
 \langle x,A_nx\rangle&\le\lVert x\rVert^2 \quad\text{for all }x\in E,\\[6pt]
 \sum_i q_i\lVert A_ne_i\rVert^2&\le B.
\end{aligned}
```

Each $A_n$ is linear and may depend on the current error and the history. [Uniform exponential decay](DualPrimal.lean#L22303) holds **exactly when** $B<M^2$. More precisely, there exist $K>0$ and $0\le\rho<1$ such that every admissible trajectory satisfies $\lVert u_n\rVert^2\le K\rho^n\lVert u_0\rVert^2$ at every $n$ if and only if the budget is below this threshold.

For $B\le M^2$, define

```math
\begin{gathered}
 D=M^2-B,\qquad \rho=1-\frac{D}{kL^3},\\[6pt]
 \mathcal E(u)=\lVert u\rVert^2+(s-1)\langle z,u\rangle^2.
\end{gathered}
```

The [one-step estimate](DualPrimal.lean#L22217) gives $\mathcal E(u_{n+1})\le\rho\mathcal E(u_n)$. Since $\lVert u\rVert^2\le\mathcal E(u)\le s\lVert u\rVert^2$, [iteration](DualPrimal.lean#L22258) yields the stated bound with $K=s$. The factor is nonnegative and is strictly below one for $B<M^2$.

Conversely, the [rank-one discrepancy](DualPrimal.lean#L22277) $Ax=-M\langle z,x\rangle z$ has cost $M^2$, satisfies the work inequality and sends $z$ to $-z$ under the relaxed update. Repeating it rules out decay at and above the threshold. The critical budget is therefore sharp in the stated range of weights. The condition $g\ge s^2$ is sufficient, and the estimate for $\rho$ need not be optimal.

## Two planes through the same axis

Write the input as $xz+yv$ and the output as $Xz+Yw$, where $v$ and $w$ are unit vectors orthogonal to $z$. A zero transverse component allows any such direction. The two planes may differ. With $\theta=\langle w,v\rangle$, define

```math
\begin{pmatrix}a&b\\c&d\end{pmatrix}
=\begin{pmatrix}
\langle z,Az\rangle & \langle z,Av\rangle\\[6pt]
\langle w,Az\rangle & \langle w,Av\rangle
\end{pmatrix}.
```

Projection gives $LX=(t+a)x+by$ and $LY=cx+(t\theta+d)y$. The work inequality implies $a\le1$. Applying [weighted Parseval and Bessel estimates](DualPrimal.lean#L22186) to these input and output directions gives

```math
 a^2+c^2+g(b^2+d^2)\le B.
```

In particular, $|a|\le M$ and $|d|\le1$ because $B\le M^2\le s^2\le g$. The [diagonal estimate](DualPrimal.lean#L21964) follows from

```math
\begin{aligned}
 &k\bigl(L^2-(t+a)^2\bigr)-(M^2-a^2)\\[6pt]
 &\qquad=2t(1-a)(M+a)\ge0.
\end{aligned}
```

Set $H=(t+a)^2+Lsb^2$. Since $kLs=s^2\le g$, the [column bound](DualPrimal.lean#L21972) gives $k(L^2-H)\ge D+c^2$. Also $|t\theta+d|\le t+1$. Cauchy–Schwarz applied to the two rows yields

```math
\begin{aligned}
 Ls(LX)^2&\le H(Ls x^2+y^2),\\[6pt]
 (LY)^2&\le Lc^2x^2+L(L-1)y^2.
\end{aligned}
```

Multiply the first inequality by $k$ and the second by $kL$. Adding and substituting the bound on $H$ gives the [common energy estimate](DualPrimal.lean#L22021)

```math
 sX^2+Y^2\le\rho(sx^2+y^2).
```

Both sides use the same quadratic form on $E$ because it depends only on the full norm and the component along $z$. The proof needs no invariant plane.

## A necessary weight in the plane

Suppose that every budget below $M^2$ is to give uniform decay for weights $(1,g)$. Then [necessarily](DualPrimal.lean#L22990) $g\ge(t+1)^2$. To see this, take $1\le g<(t+1)^2$ and define

```math
\begin{aligned}
 p&=\sqrt g,&h&=M-2p,\\[6pt]
 \varepsilon&=\frac{h}{2p},&a&=-M+\varepsilon,\\[6pt]
 b&=\frac{\sqrt h}{p},&c&=-\sqrt h.
\end{aligned}
```

Let $A$ have rows $(a,b)$ and $(c,0)$ and let $J=\mathrm{diag}(-1,1)$. Since $p\ge1$, we have $(b+c)^2\le h\le4(1-a)$. [Completing the square](DualPrimal.lean#L22939) proves the work inequality. Reflection preserves this inequality and the [column cost](DualPrimal.lean#L22968),

```math
\begin{aligned}
 C_g(A)&=C_g(JAJ)\\[4pt]
 &=M^2-\varepsilon(2h-\varepsilon)\lt M^2.
\end{aligned}
```

For $u=(1,c/2)^\top$, the identity $bc=-2\varepsilon$ gives $(tI+A)u=LJu$. Using $JAJ$ next [restores the input](DualPrimal.lean#L22945). The squared error stays at $1+c^2/4$. In the terminology of [Rump, equation (8) and Theorem 3.1](ScalingSources.md#common-quadratic-bounds-for-weighted-switching), the signed step has a real eigenvalue equal to one. The budget calculation shows when that sign pattern can be realized by admissible exchanges.

Whenever $M^2\le(2t+4)(1+g)$ also holds, the [fixed-matrix threshold](Spectral.md#the-two-crossings-of-the-unit-circle) equals $M^2$. This gives a [strict separation](DualPrimal.lean#L23012) between fixed and changing matrices throughout

```math
\begin{gathered}
 g_0\le g<(t+1)^2,\\[6pt]
 g_0=\max\left\{1,\frac{2(t+1)^2}{t+2}-1\right\}.
\end{gathered}
```

At $t=2$ this is $7/2\le g<9$. For instance, at $g=4$ the same reflection test with $(a,b,c)=(-5,1,-2)$ returns $(1,-1)^\top$ in two steps at cost $33$, below $36$.

## Changes of measurement basis and relaxation

At step $i$, let $t_i\ge0$, $L_i=t_i+2$, $k_i=2t_i+1$ and $s_i=L_i k_i$. In the current orthonormal basis give the unit vector $z_i$ weight $c_i>0$ and all remaining directions weights at least $c_i s_i^2$. For $0\le B_i/c_i\le(2t_i+2)^2$, [normalization](DualPrimal.lean#L23100) gives

```math
 \rho_i=1-\frac{(2t_i+2)^2-B_i/c_i}{k_iL_i^3}.
```

The sum and difference of two unit directions are orthogonal. Factor the [difference of squared projections](DualPrimal.lean#L23055) and use Bessel's inequality on these two vectors after normalization. Its magnitude is bounded by $D_i\lVert x\rVert^2$, where $D_i$ is the absolute sine of the angle. Parallel and antiparallel directions give zero. The [change in energy](DualPrimal.lean#L23078) at a common state costs at most a factor $C_i$,

```math
\begin{aligned}
 D_i&=\tfrac12\lVert z_{i+1}+z_i\rVert\lVert z_{i+1}-z_i\rVert,\\[6pt]
 C_i&=1+(s_{i+1}-1)D_i\\[3pt]
    &\quad+\max\{s_{i+1}-s_i,0\}.
\end{aligned}
```

Only the transitions between successive exchanges enter the [product bound](DualPrimal.lean#L23119),

```math
 \lVert u_{n+1}\rVert^2\le
 s_0\rho_n\left(\prod_{i=0}^{n-1}C_i\rho_i\right)\lVert u_0\rVert^2.
```

Thus even when each step decreases its own energy, a change of axes can offset the decrease. With constant $t=2$ and normalized budget $25$, the comparison factor is $1+19D_i$ and the step factor is $309/320$. A uniform bound $D_i\le d<11/5871$ gives geometric decay. This sufficient condition comes from the product estimate. [Combettes and Vũ, Definition 3.1](ScalingSources.md#common-quadratic-bounds-for-weighted-switching), treat successive metrics under a summability condition.

## Two quarter-step examples

For $t=2$, the sufficient weight is $400$ and the critical budget is $36$. At weights $(1,400)$ and budget $25$, take

```math
\begin{gathered}
 A=\begin{pmatrix}-3&0\\4&0\end{pmatrix},\\[7pt]
 u_0=(1,0)^\top,\qquad u_1=(-1/4,1)^\top.
\end{gathered}
```

The [first exchange](DualPrimal.lean#L22121) increases the squared Euclidean norm to $17/16$. The energy falls to $9/80$ of its initial value. The [figure](weighted-switch.svg) compares the two squared norms, each divided by its initial value, with the uniform energy bound $(309/320)^n$. The trajectory uses this single matrix for five exchanges. The bound holds for arbitrary switching.

For weights $(1,2)$, the [fixed-matrix spectral threshold](Spectral.md#the-two-crossings-of-the-unit-circle) is $24$. At budget $23$, [a periodic trajectory](DualPrimal.lean#L22158) exists even though every admissible fixed matrix is spectrally stable. Put $b=\sqrt5-1$ and alternate

```math
 A=\begin{pmatrix}0&-b\\2+b&0\end{pmatrix}
 \quad\text{and}\quad A^\top.
```

The two costs are $18-2\sqrt5$ and $18+2\sqrt5$. Starting at $(2+b,b)^\top$, the first exchange swaps the coordinates and the second restores them. The squared norm stays at $12$. The weight comparison in panel (a) gives separate necessary and sufficient bounds. Neither determines the exact transition between them.

## Relation to the literature

In [Theorem 2.2](ScalingSources.md#common-quadratic-bounds-for-weighted-switching), Parrilo and Jadbabaie bound growth for a finite matrix family using a common homogeneous polynomial. Here a single quadratic inequality holds throughout the admissible family, and the sign reversal supplies the matching obstruction. The [transpose argument for equal weights](Exchange.md#why-two-coordinates-suffice) requires care because transposition can change the measured cost.
