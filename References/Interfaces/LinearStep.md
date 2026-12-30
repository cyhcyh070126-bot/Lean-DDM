# A sharp error bound for a linear interface step

[Probe design](ProbeDesign.md) · [Directional tradeoff](Corners.md) · [Lean statements](Proofs.md) · [Exact data](step.csv)

Suppose a computed reaction map has been tested on a block of displacement vectors. How much can the discrepancies measured on that block change a linear interface iteration? The answer depends on the least observed direction of the damaged block. The trace fit used to compare probe designs plays no role in this estimate.

## A reaction discrepancy

Let $S_L,S_R$ be linear maps on the interface, with $S_R$ invertible. Write $K=S_L$, let $N$ be the map used in its place and set $A=K-N$. For a relaxed Dirichlet–Neumann update with weight $\omega$ the error about a common fixed point satisfies

```math
\begin{aligned}
 T&=I-\omega S_R^{-1}(S_L+S_R),\\[6pt]
 M&=\omega S_R^{-1},\\[6pt]
 x_{m+1}&=(T+MA)x_m.
\end{aligned}
```

Indeed replacing $S_L$ by $N$ adds $MA$ to the exact iteration matrix. If the affine load changes the fixed point, a separate forcing term is needed. The formal [matrix step](DualPrimal.lean#L17622) starts from $T,M,A$. The subdomain equations above identify one application.

For $n,r\ge1$, fix $W=[w_1,\ldots,w_r]$ and $s_j\ge1$. A [loss pattern](DualPrimal.lean#L11196) satisfies $\theta_j\ge0$ and $\sum_j\theta_j\le1$. The [measured block](DualPrimal.lean#L11198) has columns

```math
 (W_\theta)_j=\sqrt{1-\theta_j/s_j}w_j.
```

Let $D(W)$ be the smallest squared directional response over all unit vectors and single-column losses. Single-column patterns suffice because $\lVert W_\theta^\top x\rVert_2^2$ is affine in $\theta$, with nonpositive coefficients. Equivalently [every reaction discrepancy](DualPrimal.lean#L12596) satisfies

```math
 d\lVert Ax\rVert_2^2\le
 \lVert x\rVert_2^2\lVert AW_\theta\rVert_F^2
```

for all $x$ and all patterns if and only if $d\le D(W)$ for a prescribed $d\ge0$.

## A necessary and sufficient test

Fix $\rho\ge0$ and $\eta,\varepsilon,\tau>0$. For every pattern, consider all triples of real square matrices satisfying

```math
\begin{aligned}
 \lVert T\rVert_2&\le\rho,\qquad
 \lVert M\rVert_2\le\eta,\\[6pt]
 \lVert A W_\theta\rVert_F&\le\varepsilon.
\end{aligned}
```

The [uniform guarantee](DualPrimal.lean#L17625) is that each such triple satisfies $\lVert T+MA\rVert_2\le\rho+\tau$. Lean proves the [equivalence](DualPrimal.lean#L17744)

```math
 \boxed{D(W)\ge(\eta\varepsilon/\tau)^2.}
```

The quantifiers matter. The discrepancy need only pass the measurement for the pattern under consideration. Requiring a single discrepancy to pass every possible measurement gives a different problem. Necessity here concerns the full matrix class, with $T$ and $M$ free to vary independently under the bounds. For a specified physical pair the same condition remains sufficient.

For [sufficiency](DualPrimal.lean#L17652) apply the reaction estimate with $d=(\eta\varepsilon/\tau)^2$. It gives $\lVert Ax\rVert_2\le(\tau/\eta)\lVert x\rVert_2$. The triangle inequality now bounds the step. For a fixed triple the [geometric estimate](DualPrimal.lean#L17749) gives

```math
 \lVert x_m\rVert_2^2\le
 (\rho+\tau)^{2m}\lVert x_0\rVert_2^2.
```

For [necessity](DualPrimal.lean#L17715), suppose a single-column pattern and a nonzero $x$ violate the directional test. Put $P=\lVert W_\theta^\top x\rVert_2^2$. The strict inequality allows a $c>\tau/\eta$ close enough to $\tau/\eta$ that $c^2P<\varepsilon^2\lVert x\rVert_2^2$. Take

```math
 T=\rho I,\quad M=\eta I,\quad
 A=c\frac{xx^\top}{\lVert x\rVert_2^2}.
```

The [measured squared loss](DualPrimal.lean#L17688) is $c^2P/\lVert x\rVert_2^2$, while the [gain](DualPrimal.lean#L17702) along $x$ is $\rho+\eta c>\rho+\tau$. This argument also works when $P=0$.

## Six probes

Take $n=r=6$, $h_j=23+j$, $s_j=1+1/h_j$ for $1\le j\le6$, and require $\sum_j\lVert w_j\rVert_2^2=1$. In the coordinate directions $e_j$ the [optimal design](DualPrimal.lean#L17799) is

```math
 w_j=\sqrt{\frac{1+h_j}{165}} e_j.
```

The weakened column has squared length $1/165$ whichever column is selected. This attains the [directional ceiling](DualPrimal.lean#L17049). Set $S_L=S_R=I$ and $\omega=1/4$, so $T=I/2$ and $M=I/4$. With $\rho=1/2$ and $\eta=1/4$, the [smallest attainable gain bound](DualPrimal.lean#L17761) is

```math
 g(\varepsilon)=\frac12+\frac{\sqrt{165}}4\varepsilon.
```

To attain it, multiply the first probe by $1/5$ and take $A=\varepsilon\sqrt{165} e_1e_1^\top$. The [rank-one example](DualPrimal.lean#L17828) gives squared loss $\varepsilon^2$ and gain $g(\varepsilon)$ on $e_1$. With the first probe intact, the same discrepancy would have squared loss $25\varepsilon^2$.

<p align="center">
  <a href="step.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/step-mobile.svg">
      <img src="step.svg" width="1080" alt="The uniform gain reaches one at a probe error of 0.1557. After twelve steps the relative error is 1/4096 with exact reactions, 0.0940 at probe error 0.10 and 1.7139 at probe error 0.17.">
    </picture>
  </a>
</p>

**Fig. 1. One measured loss and twelve updates.** The open diamond marks $\varepsilon=2/\sqrt{165}\approx0.15570$. At that value the first mode is stationary. Starting at $e_1$, the relative norm after twelve updates is $1/4096$ for the exact map, approximately 0.09396 at $\varepsilon=0.10$, and approximately 1.71393 at $\varepsilon=0.17$. The right panel uses a logarithmic axis. Markers are two updates apart. $k$ counts updates.

The trial map $N=I-A$ has first eigenvalue $1-\varepsilon\sqrt{165}$. At both positive errors shown above it is indefinite. This is an extremal linear example with a common fixed point. It does not measure an error distribution for a trained operator or impose positive definiteness on the trial map.

In [step.csv](step.csv) each pair of fields ending in `base` and `root` represents $a+b\sqrt{165}$. The [generator](scaling.py#L1160) applies the six-dimensional matrix at each step. The [independent check](check_scaling.py) compares the recorded path with a binomial expansion in the same quadratic field.

## Positive semidefinite reactions

A stiffness model imposes structure on the admissible discrepancy. Suppose $T=\rho I$ with $\rho\in\mathbb R$, $M=\eta I$ and $K=\kappa I$ with $\eta,\kappa\ge0$. The trial map $N=\kappa I-A$ is symmetric positive semidefinite. The [equivalent work conditions](DualPrimal.lean#L17888) are reciprocity of $A$ and $\langle x,Ax\rangle\le\kappa\lVert x\rVert_2^2$ for every $x$.

Let $d>0$ be the **largest** attainable directional score among unit-energy designs. For $\varepsilon>0$ set $c=\varepsilon/\sqrt d$. Minimize the uniform gain bound over those designs, allowing every loss pattern and every admissible $N$ that passes the measurement for that pattern. The [exact minimum](DualPrimal.lean#L18087) is

```math
 \max\bigl(\rho+\eta\min(c,\kappa), \eta c-\rho\bigr).
```

**Upper bound.** Any design attaining $d$ has $\lVert A\rVert_2\le c$ under the measurement constraint. Write $B=\rho I+\eta A$ and denote the displayed maximum by $g$. The [quadratic form estimate](DualPrimal.lean#L17957) bounds the absolute work of $B$ by $g\lVert x\rVert_2^2$. Applying it to $u+v$ and $u-v$ gives the [polarization inequality](DualPrimal.lean#L17907)

```math
 2\langle u,Bv\rangle\le
 g(\lVert u\rVert_2^2+\lVert v\rVert_2^2).
```

Take $u=Bx$ and $v=gx$ when $g>0$, or $v=x$ when $g=0$. This proves the [norm bound](DualPrimal.lean#L17922) and hence [sufficiency](DualPrimal.lean#L17984).

**Lower bound.** In a poorly observed unit direction $v$, take $A=t vv^\top$. The [work constraint](DualPrimal.lean#L18001) holds for $t\le\kappa$. The two [endpoint tests](DualPrimal.lean#L18033) use $t=\min(c,\kappa)$ and $t=-c$. For any $0<b<c$, a unit-energy design must fail the directional test at $\varepsilon^2/b^2>d$. On a witnessing direction both endpoint tests with $b$ in place of $c$ pass the measurement. Let $b$ increase to $c$. This gives the [matching lower bound](DualPrimal.lean#L18068) for every design, without assuming that the chosen design attains $d$.

### Equal exact stiffnesses

For the six probes above, take $\kappa=1$, $\rho=1/2$, $\eta=1/4$ and $c=\sqrt{165}\varepsilon$. The [optimal gain](DualPrimal.lean#L18136) has the following [three branches](DualPrimal.lean#L18146), including the [zero-error endpoint](DualPrimal.lean#L18169).

```math
 \Psi(c)=\begin{cases}
 (2+c)/4,&0\le c<1,\\[6pt]
 3/4,&1\le c\le5,\\[6pt]
 (c-2)/4,&c>5.
 \end{cases}
```

Both endpoints are attainable. Multiply the first probe by $1/5$ and leave the others intact. With $P=e_1e_1^\top$, take

```math
\begin{aligned}
 N_{\mathrm{soft}}&= I-\min(c,1)P,\\[6pt]
 N_{\mathrm{stiff}}&= I+cP.
\end{aligned}
```

The squared measured losses are $\min\lbrace c,1\rbrace ^2/165$ and $c^2/165$, respectively. For $c>1$ the low endpoint has zero stiffness in the first mode and its loss is strictly less than $\varepsilon^2$. At the high endpoint the first multiplier decreases through zero at $c=2$ and reaches $-3/4$ at $c=5$. At $c=6$ the first mode alternates without decay. Thus the sharp uniform gain is strictly below one [precisely when](DualPrimal.lean#L18183) $\varepsilon<6/\sqrt{165}$. The unrestricted threshold for these exact subdomains was $2/\sqrt{165}$.

<p align="center">
  <a href="passive.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/passive-mobile.svg">
      <img src="passive.svg" width="1080" alt="The positive semidefinite gain plateaus at 0.75 from levels 1 to 5. Odd updates show decay at levels 1 and 5, constant negative values at 6, and increasing magnitude at 6.25.">
    </picture>
  </a>
</p>

**Fig. 2. Two reactions with the same worst gain.** In (a) the horizontal coordinate and legend levels denote $c$. The dashed curve allows any reaction matrix. The solid curve imposes symmetry and positive semidefiniteness. In (b) each trajectory starts at $x_0=e_1$ and uses one fixed reaction. The plotted quantity is $e_1^\top x_m$ at odd indices. Level 1 uses the low endpoint and levels 5, 6 and 6.25 use the high endpoint. The four [signed multipliers](DualPrimal.lean#L18157) are $3/4$, $-3/4$, $-1$ and $-17/16$. The first two trajectories agree at every even update. $k$ counts updates.

The [table](passive.csv) records both reaction endpoints at $c=j/16$ for $0\le j\le112$. Each level contains the initial state and twelve subsequent iterates. The [generator](scaling.py) compares the rational recurrences with explicit six-dimensional matrix products. An [independent calculation](check_scaling.py) checks every field by taking exact powers and reads back the plotted coordinates.

### The role of reciprocity

Positive work alone does not imply the plateau. Let $A=(9/5)e_2e_1^\top$. The trial reaction $N=I-A$ has [strictly positive work](DualPrimal.lean#L18476) on every nonzero displacement, since

```math
 \langle x,Nx\rangle\ge\lVert x\rVert_2^2/10.
```

It [fails reciprocity](DualPrimal.lean#L18490). After attenuation of the first probe the discrepancy passes at $c=9/5$. For $x=2e_1+e_2$ the updated vector is $e_1+(7/5)e_2$. The [squared norm ratio for this input](DualPrimal.lean#L18505) is $74/125>9/16$. This example concerns one-step amplification. All eigenvalues of its triangular iteration matrix are $1/2$. The [planar calculation](Oblique.md) gives the exact cost of losing contraction without reciprocity for two orthogonal tests.

### Choosing the relaxation

Return to symmetric positive semidefinite reactions. For a common relaxation $\omega\ge0$ let $m=2-\min(c,1)$ and $L=2+c$. With $\varepsilon>0$ the [least uniform gain over designs](DualPrimal.lean#L18417) is

```math
 \max(1-\omega m,\omega L-1).
```

The two affine bounds have opposite slopes. Balancing them yields the [unique optimum](DualPrimal.lean#L18445) and the [strict contraction](DualPrimal.lean#L18431)

```math
 \omega_*=\frac{2}{m+L},\qquad
 g_*=\frac{L-m}{L+m}<1.
```

This is the [classical Richardson choice](ScalingSources.md#relaxation-and-errors-in-nested-solves). Here rank-one discrepancies realize both endpoints under the probe constraint. For [example](DualPrimal.lean#L18464), at $c=6$ the fixed weight $1/4$ gives gain one. Replacing it by $2/9$ gives $7/9$. This comparison assumes the discrepancy budget is held fixed as the weight varies.

## Optimal trace score at the minimax gain

Return to the fixed relaxation $\omega=1/4$. Keep the six strengths and vary the probe directions and lengths under the same unit energy budget. First minimize the largest gain over all admissible attenuations and all symmetric positive semidefinite trial reactions that pass the measurement. Among designs attaining this minimum, maximize the [trace score](ProbeDesign.md#observations-and-order-of-optimization) $G(W)$. Denote this second optimum by $J(z)$, with

```math
z=\frac{165\varepsilon^2}{25}=\frac{c^2}{25}>0.
```

For a design with $D(W)>0$, the largest gain is $\Psi(\varepsilon/\sqrt{D(W)})$. Choose a single loss and a unit direction $v$ attaining $D(W)$, which exist by finiteness and compactness. Substituting $vv^\top$ for $P$ in the two endpoint examples attains the larger gain. A zero directional score leaves an unobserved direction on which the trial stiffness can be arbitrarily large. Since $D(W)\le1/165$, the smallest possible argument of $\Psi$ is $c$. Outside the plateau $1\le c\le5$, any increase in that argument raises the gain. On the plateau the argument may increase to 5 without changing the gain.

The [full set of minimizing designs](DualPrimal.lean#L18215) is characterized by $D(W)\ge d_{\mathrm{req}}(z)$, where

```math
165d_{\mathrm{req}}(z)=
\begin{cases}
z, & 1/25\le z\le 1,\\[6pt]
1, & \text{otherwise}.
\end{cases}
```

Let $F(d)$ be the [best trace score](DualPrimal.lean#L18225) among all designs with $D(W)\ge d$. The [six-branch formula](Corners.md#five-corners-in-six-dimensions) gives

```math
\begin{aligned}
J(z)&=F\bigl(d_{\mathrm{req}}(z)\bigr),\\[7pt]
J((1/25)^-)
 &=\frac{17100720}{92932807},\\[7pt]
J(1/25)&=\frac{171007200}{927004397}.
\end{aligned}
```

The [left limit](DualPrimal.lean#L18272) equals $F(1/165)$ and the [value at the jump](DualPrimal.lean#L18277) equals $F(0)$. At $z=1/25$ the requirement falls to $1/4125$. The design with squared lengths $h_i/159$ in the coordinate directions has directional score $8/1325$, well above that requirement. It retains the optimal trace score until $z=264/265$. The [jump](DualPrimal.lean#L18283) in $J$ arises because the set of gain-minimizing designs expands at the threshold. The relative jump, normalized by $F(0)$, is exactly $211243/84484370$. Lean proves [existence](DualPrimal.lean#L18305) for every positive $c$ and [discontinuity](DualPrimal.lean#L18292) at $c=1$. The worst gain for each fixed design with positive directional score remains continuous.

<p align="center">
  <a href="allowance.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/allowance-mobile.svg">
      <img src="allowance.svg" width="1080" alt="At a normalized allowance of 0.04 the required floor drops from 1 to 0.04 on the displayed scale. The relative trace loss vanishes until 264/265 and then rises continuously through five corners.">
    </picture>
  </a>
</p>

**Fig. 3. A discontinuous requirement and a continuous recovery.** Both panels use $z$ on the horizontal axis. Panel (a) shows $165d_{\mathrm{req}}(z)$. Panel (b) reports $100(1-J(z)/F(0))$ in percent. The open circle marks the left limit and the square marks the value at $z=1/25$. The loss drops from approximately 0.25004% to zero. The inset resolves the continuous rise near one, with [exactly five interior corners](DualPrimal.lean#L18391) in the open interval $1/25<z<1$, at

```math
\frac{264}{265},\:
\frac{825}{827},\:
\frac{715}{716},\:
\frac{1485}{1486},\:
\frac{4620}{4621}.
```

The [table](allowance.csv) contains 336 distinct positive allowances and one additional row for the excluded left limit. The [generator](scaling.py) computes the six optimal squared lengths and records both the required floor and the attained directional score. The [independent check](check_scaling.py) evaluates the rational score on each branch, compares the 241 inset values with the [original frontier](corners.csv) and checks the separate vector paths at the discontinuity.
