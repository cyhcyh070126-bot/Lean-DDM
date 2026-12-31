# Loss of contraction without reciprocity

[Linear interface step](LinearStep.md) · [Source comparisons](ScalingSources.md#a-planar-step-without-reciprocity) · [Proofs](Proofs.md) · [Data](oblique.csv)

Consider two interface coordinates, identity reference stiffness on each side and relaxation $1/4$. Replace the first reaction by $N=I-A$ and keep the fixed point unchanged. The displacement error then evolves by

```math
 T=\frac{3I-N}{4}=\frac{2I+A}{4}.
```

Suppose $x^\top N x\ge0$ for every real $x$. The reaction may be nonsymmetric. Measure the discrepancy on two orthogonal displacements of lengths $1$ and $\sqrt g$, with $g\ge1$. The squared cost is

```math
 C_g(A)=\lVert Ae_1\rVert_2^2+g\lVert Ae_2\rVert_2^2.
```

**Question.** How small can this cost be if a unit error fails to shrink in a single step? A unit singular value can occur even if every eigenvalue has modulus less than one. The criterion here concerns the Euclidean norm of one step.

## Exact boundary

Let $r$ be the [unique nonnegative solution](DualPrimal.lean#L19082) of the equation below. Define $a(b)=2+4/(2+b)$ and $f_g(b)=a(b)^2+gb^2$. Then

```math
\begin{aligned}
 g r(2+r)^3 &=8(r+4),\\[7pt]
 c_{\min}(g)^2&= f_g(r)=\min_{b\ge0} f_g(b).
\end{aligned}
```

For every real budget $B$, a [failure](DualPrimal.lean#L18960) with $C_g(A)\le B$ exists [if and only if](DualPrimal.lean#L19069) $B\ge c_{\min}(g)^2$. In particular equality suffices. The Lean statement quantifies over all four real matrix parameters and over the input direction.

At $g=25$, the [root](DualPrimal.lean#L18857) and [squared cost](DualPrimal.lean#L18872) satisfy the strict rational bounds

```math
\begin{aligned}
 0&\lt r-0.1358345673678\lt 10^{-13},\\[7pt]
 0&\lt f_{25}(r)-15.45988830143\\[3pt]
  &\quad\lt 10^{-11}.
\end{aligned}
```

Thus testing only discrepancies with $Ae_2=0$ overestimates the critical cost. The weighted problem has a threshold near $3.93191$, below the first-column threshold of four.

## Lower bound

Write a general real matrix as a sum of a conformal and an anticonformal part. This [classical split](ScalingSources.md#a-planar-step-without-reciprocity) gives

```math
\begin{aligned}
 A&=\begin{pmatrix}u&-z\\z&u\end{pmatrix}
    +\begin{pmatrix}v&w\\w&-v\end{pmatrix},\\[6pt]
 p&=\sqrt{u^2+z^2},\qquad q=\sqrt{v^2+w^2},\\[6pt]
 a&=p+q,\qquad b=\lvert p-q\rvert.
\end{aligned}
```

The [work constraint](DualPrimal.lean#L18967) is exactly $u+q\le1$. Each component sends a unit vector to a vector of length $p$ or $q$. The sum of the two squared column lengths is $a^2+b^2$ and the second column has length at least $b$. Consequently the [weighted cost](DualPrimal.lean#L18946) is at least $a^2+gb^2$.

Let $t^2=(2+u)^2+z^2$ with $t\ge0$. If a unit input fails to contract, the [triangle inequality](DualPrimal.lean#L18902) gives $4\le t+q\le 2+a$. For $q<4$ square $4-q\le t$ and use the work constraint to obtain

```math
\begin{aligned}
 8 &\le p^2-q^2+4q\\[4pt]
   &=2a+(p-q)(a-2)\\[4pt]
   &\le 2a+b(a-2).
\end{aligned}
```

For $q\ge4$ the last bound follows directly from $a\ge4$. Thus [every failure](DualPrimal.lean#L18932) satisfies $(a-2)(b+2)\ge4$. When the second column vanishes, $b=0$ and the first column has length at least four.

## Unique minimum and equality

On $b\ge0$, the polynomial $gb(2+b)^3-8b$ [increases strictly](DualPrimal.lean#L18787) from zero. It reaches 32 in $[0,2]$. The [tangent inequality](DualPrimal.lean#L18808) for $a(b)$ at $r$ gives the following [quantitative lower bound](DualPrimal.lean#L18819) for any feasible pair of lengths,

```math
\begin{aligned}
 &a^2+gb^2-f_g(r)\\[5pt]
 &\quad\ge (a-a(r))^2+g(b-r)^2.
\end{aligned}
```

This also identifies the [unique minimizing pair of ordered singular values](DualPrimal.lean#L18842). It does not require uniqueness of the matrix. In the scalar geometry of [Noferini and Poloni](ScalingSources.md#a-planar-step-without-reciprocity), rescale by $\delta=g^{1/4}$. On the boundary set $\alpha=(a-2)/(2\delta)$ and $\beta=\delta(b+2)/2$. Then $\alpha\beta=1$ and the cost becomes $4\sqrt{g}$ times the squared distance from $(\alpha,\beta)$ to $(-1/\delta,\delta)$.

For an [attaining matrix](DualPrimal.lean#L19015), set $a=a(r)$ and take

```math
\begin{aligned}
 p&=(a+r)/2,\qquad q=(a-r)/2,\\[6pt]
 u&=1-q,\qquad z=\sqrt{p^2-u^2},\\[6pt]
 (v,w)&=\frac{q}{p}(u,z).
\end{aligned}
```

The columns have lengths $a,r$ and the work constraint holds at equality. Now $t=4-q$. The [constructed unit direction](DualPrimal.lean#L18992) aligns the two components of the shifted matrix, so the step has norm one. At $r=0$ the same construction gives the first-column example with cost four.

## One step and many steps

As a direct illustration take $g=1$ and $r=\sqrt{5}-1$. The root equation gives $a=\sqrt{5}+1$ and $c_{\min}=\sqrt{12}$. The attaining construction gives

```math
 A=\begin{pmatrix}
 0&1-\sqrt{5}\\[3pt]1+\sqrt{5}&0
 \end{pmatrix}.
```

Here $x^\top N x=(x_1-x_2)^2$ and the step has norm one. Yet $A^2=-4I$, so $T^2=A/4$ and $T^4=-I/4$. Every four steps reduce the norm by a factor of four. The [spectral threshold](Spectral.md) gives the exact distinction and extends the one-step calculation to all relaxations in $(0,1/2]$.

## How the threshold varies with the weight

<p align="center">
  <a href="oblique.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/oblique-mobile.svg">
      <img src="oblique.svg" width="1080" alt="The critical cost increases from the square root of twelve toward four. With second column weight 25 the squared cost reaches a minimum of 15.45989 at a second column norm of 0.13583.">
    </picture>
  </a>
</p>

**Fig. 1. Cost at the boundary of strict contraction.** The horizontal axis in (a) is logarithmic. The critical cost increases from $\sqrt{12}$ at $g=1$ toward $4$. For $g=25$ the cost is approximately $3.93191$. Panel (b) shows the squared cost along the family with unit step norm at that weight. The point marked in both panels has second column norm $b\approx0.13583$ and squared cost $15.45989$ to five decimal places. Restricting the discrepancy to its first column gives squared cost $16$. $g$ weights the second column in the measurement cost.

Let $m(g)=c_{\min}(g)^2$ and let $r_g$ denote its minimizing smaller singular value. For $h>g$ evaluate each cost at the other minimizer. This gives

```math
 r_h^2\le\frac{m(h)-m(g)}{h-g}\le r_g^2.
```

The left side is positive. On $0\le b\le2$ we have $a(b)\ge4-b$, so $m(g)\ge16-16/(g+1)$ by completing the square. Setting $b=0$ gives $m(g)\le16$. These scalar consequences explain the horizontal asymptote.

The [table](oblique.csv) contains 211 weights from 1 to 1000 and 161 samples at $g=25$ with $b=j/500$ for $0\le j\le160$. For each weight the [generator](scaling.py) brackets the unique stationary point by rational bisection on $[0,2]$. The final interval $[l,h]$ has width $2^{-48}$. Writing $a(b)=2+4/(2+b)$, monotonicity of its two cost terms gives the enclosure

```math
\begin{aligned}
 a(h)^2+g l^2 &\le m(g)\\[5pt]
 &\le f_g\left(\frac{l+h}{2}\right).
\end{aligned}
```

The interval for each squared minimum has width below $10^{-12}$. The curve in (a) uses the square root of the upper endpoint. In (b) each tabulated cost is exact. The highlighted point uses the bracket midpoint and its cost.

The [checker](check_scaling.py) verifies the derivative signs at both endpoints, the displayed rounding and the exported curve coordinates. For every row it also tests a matrix with the two tabulated column norms. With $A=R\mathrm{diag}(a,b)$ and rotation cosine $(2-a+b)/(a+b)$, the matrices

```math
\begin{aligned}
 P&=2I-A-A^\top,\\[6pt]
 Q&=16I-(2I+A)^\top(2I+A)
\end{aligned}
```

have nonnegative diagonal entries and zero determinant. Their squared off-diagonal entries are rational, so both tests use exact arithmetic. They certify nonnegative work and a Euclidean step norm of one for each sampled matrix.
