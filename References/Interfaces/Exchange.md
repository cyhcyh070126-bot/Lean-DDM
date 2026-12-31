# Sharp error bounds for changing interface reactions

[Fixed reaction](Spectral.md) · [Source comparisons](ScalingSources.md#switching-and-optimal-relaxation) · [Proof dependencies](Proofs.md) · [Figures on pages 37, 39 and 40](scaling.pdf?raw=1)

At quarter relaxation, a fixed reaction can reduce an interface error to $1/64$ of its initial norm in twelve exchanges. Alternating that reaction with its transpose can preserve the entire error. Both reactions satisfy the same work inequality and the same measurement bound. The distinction matters when a subdomain solver changes during an iteration.

Consider two subdomains with identity reference reactions and a common fixed point. The second reaction stays equal to the identity. At exchange $j$ the first reaction is $N_j=I-A_j$. On a real inner product space of finite dimension at least two, fix an orthonormal basis $(e_i)$. Each [admissible discrepancy](DualPrimal.lean#L20799) satisfies

```math
\begin{aligned}
 \langle x,N_jx\rangle &\ge 0 \quad\text{for every }x,\\[6pt]
 \lVert A_j\rVert_F^2 &= \sum_i \lVert A_je_i\rVert^2 \le B.
\end{aligned}
```

The budget $B\ge0$ applies separately at every exchange. All columns have equal weight. For a constant relaxation $0<\omega\le 1/2$, the error evolves by

```math
\begin{aligned}
 t &= \omega^{-1}-2\ge 0,\\[5pt]
 T(A) &= I-\omega(2I-A)=\frac{tI+A}{t+2},\\[6pt]
 x_{j+1}&=T(A_j)x_j.
\end{aligned}
```

## A two-step return

In the plane, a [nonzero error can return](DualPrimal.lean#L19770) to its starting value after two exchanges precisely when $B\ge4(t+1)$. At least one of the two steps must preserve or increase the norm. The [one-step threshold](DualPrimal.lean#L19721) therefore gives the necessary budget.

To attain that budget, put $b=\sqrt{1+2t}-1$, so $b(2+b)=2t$. The [transpose pair](DualPrimal.lean#L19760) uses the discrepancy

```math
 A=\begin{pmatrix}0&-b\\[3pt]2+b&0\end{pmatrix}.
```

Its squared cost is $\lVert A\rVert_F^2=4(t+1)$. Both $I-A$ and $I-A^\top$ have quadratic work $(x_1-x_2)^2$. For $v=(2+b,b)^\top$ the two exchanges give

```math
 v\xrightarrow{\ T(A)\ }
 \begin{pmatrix}b\\[3pt] 2+b\end{pmatrix}
 \xrightarrow{\ T(A^\top)\ } v.
```

Combining this construction with the [fixed-matrix spectral test](Spectral.md#two-distinct-failures) gives the [exact interval](DualPrimal.lean#L19778) in which such a return is possible even though every admissible fixed planar step has spectral radius below one.

```math
\begin{aligned}
 4(t+1)&\le B\lt s_t,\\[5pt]
 s_t&=\min\lbrace(2t+2)^2,\,4t+8\rbrace.
\end{aligned}
```

The interval is nonempty for [every positive shift](DualPrimal.lean#L19784). At $\omega=1/4$ it is $[12,16)$. At $\omega=1/2$ the two thresholds coincide.

<p align="center">
  <a href="switching.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/switching-mobile.svg">
      <img src="switching.svg" width="1080" alt="A fixed step reduces the error norm to one sixty-fourth after twelve exchanges. The transpose pair keeps it at one. At quarter relaxation the two-step return first occurs at budget 12 and fixed-matrix spectral failure at 16.">
    </picture>
  </a>
</p>

**Fig. 1. Fixed and alternating reactions.** In (a), $t=2$, $b=\sqrt5-1$ and $x_0=(2+b,b)^\top/\sqrt{12}$. The vertical scale is logarithmic. Here $A^2=-4I$, so $T(A)^4=-I/4$. This identity reproduces the [fixed trajectory](cycle.csv) from its first four states. In (b), the shaded region includes the lower [return threshold](cycle_thresholds.csv) and excludes the upper spectral threshold. Both curves show squared cost. $k$ counts exchanges, $\omega$ is the relaxation factor and $B$ the squared cost.

## The sharp gain at every horizon

Write $R=\sqrt{4t(t+1)+B}$. For any nonnegative integer $k$, the [largest attainable norm ratio](DualPrimal.lean#L20908) is

```math
\begin{gathered}
 \max \frac{\lVert x_k\rVert}{\lVert x_0\rVert}=L(t,B)^k,\\[10pt]
 L(t,B)=
 \begin{cases}
 \dfrac{t+\sqrt B}{t+2}, & B\le1,\\[10pt]
 \dfrac{R-t}{t+2}, & B>1.
 \end{cases}
\end{gathered}
```

The maximum ranges over all nonzero initial errors and all [admissible sequences](DualPrimal.lean#L20864). At $k=0$ the ratio is one. Lean states the result for squared norms. The inequality $\lVert x_k\rVert^2\le K\lVert x_0\rVert^2$ holds for every sequence of length $k$ if and only if $K\ge (L(t,B)^2)^k$.

The [uniform decay criterion](DualPrimal.lean#L20924) allows a fixed prefactor $C>0$. There exist such a $C$ and a rate $0\le\sigma<1$ with

```math
 \lVert x_k\rVert^2\le C\sigma^k\lVert x_0\rVert^2
```

for every $k$ and every admissible sequence exactly when $B<4(t+1)$, or equivalently $\omega<4/(B+4)$. Below the budget threshold take $C=1$ and $\sigma=L(t,B)^2$. At or above it, repeating the lifted two-step return rules out decay.

<p align="center">
  <a href="exchange-envelope.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/exchange-envelope-mobile.svg">
      <img src="exchange-envelope.svg" width="1080" alt="At quarter relaxation the maximum one-step gain is 0.75 at budget 1 and reaches one at budget 12. After twelve exchanges the worst norm ratios are 0.341, 1 and 2.550 at budgets 8, 12 and 16.">
    </picture>
  </a>
</p>

**Fig. 2. Attained gains at quarter relaxation.** In (a), the maximizing discrepancy first reaches the work constraint at $B=1$. The gain reaches one at $B=12$. In (b), the logarithmic scale separates decay, exact preservation and growth. After twelve steps the three norm ratios are $0.34086$, $1$ and $2.55022$. The [data](exchange-envelope.csv) give 401 one-step examples and three trajectories, including their initial states. The [independent check](check_scaling.py) computes the largest singular value from the trace and determinant of $T^\top T$ and checks each matrix update. $B$ is the measurement budget per exchange and $k$ the number of exchanges.

## Why two coordinates suffice

For each nonzero input, [compress the discrepancy](DualPrimal.lean#L20809) to a plane containing both the input and its output. If they are collinear, extend their span by one orthogonal direction. The compression preserves the two norms and the work inequality. Orthogonal projection cannot increase the Frobenius cost. This reduces the upper bound to a [planar calculation](DualPrimal.lean#L19855), even if the plane changes from step to step.

For $B\le1$, the [triangle inequality](DualPrimal.lean#L19799) gives $\lVert tI+A\rVert_2\le t+\sqrt B$. The [rank-one example](DualPrimal.lean#L19885) with every entry equal to $\sqrt B/2$ attains equality on $(1,1)^\top$.

For $B>1$, write the planar matrix as in the [one-step analysis](Oblique.md#lower-bound).

```math
\begin{aligned}
 A&=\begin{pmatrix}u+v&w-z\\ w+z&u-v\end{pmatrix},\\[7pt]
 q^2&=v^2+w^2,\\[4pt]
 r^2&=(t+u)^2+z^2,
\end{aligned}
```

where $q,r\ge0$. The conformal and anticonformal parts of $tI+A$ map a unit vector to vectors of lengths $r$ and $q$, respectively. Since $u+q\le1$, the [upper bound](DualPrimal.lean#L19820) follows from

```math
\begin{aligned}
 (r+q+t)^2
 &\le 2r^2+2(q+t)^2\\[4pt]
 &=\lVert A\rVert_F^2+4t(t+u+q)\\[4pt]
 &\le B+4t(t+1).
\end{aligned}
```

For [equality](DualPrimal.lean#L19901) choose

```math
\begin{aligned}
 q&=R/2-t,\\[5pt]
 z&=\sqrt{(2t+1)(2q-1)},\\[7pt]
 A&=\begin{pmatrix}1-q&q-z\\ q+z&1-q\end{pmatrix}.
\end{aligned}
```

Here $q>1/2$, the quadratic work is $q(x_1-x_2)^2$ and the squared cost is $B$. Let $P$ interchange the two coordinates. For $x=(t+q+z,t+1-q)^\top$ one has $T(A)x=L(t,B)Px$ and $PAP=A^\top$. Alternating the two matrices therefore [attains every power](DualPrimal.lean#L19955) of the one-step gain. Extending each discrepancy by zero on the orthogonal complement [realizes the same trajectory](DualPrimal.lean#L20894) in every dimension at least two.

**A direct check of the bound.** For unit vectors $x,y$ choose $e=(x+y)/\lVert x+y\rVert$ when $x+y\ne0$. Otherwise take any unit vector $e$ orthogonal to $x$. With $H=A+2t ee^\top$, the identity $2(y^\top e)(e^\top x)=1+y^\top x$ gives

```math
\begin{gathered}
 y^\top(tI+A)x+t=y^\top Hx\le\lVert H\rVert_F,\\[6pt]
 \lVert H\rVert_F^2=\lVert A\rVert_F^2+4te^\top Ae+4t^2.
\end{gathered}
```

Since $e^\top Ae\le\min\lbrace 1,\sqrt B\rbrace$, this recovers both branches of the upper bound in any dimension. The compression argument above is the one used in the Lean proof.

The [joint spectral radius](ScalingSources.md#partial-attenuation-and-switched-products) concerns long products. In this example the same pair also attains the norm bound for every finite length. The role of the transpose is classical. [Plischke and Wirth](ScalingSources.md#switching-and-optimal-relaxation) prove Euclidean extremality for semigroups closed under adjoints. [Dai's finite-family criterion](ScalingSources.md#switching-and-optimal-relaxation) applies to the maximizing pair through the product $T^\top T$. Here the shared column budget determines the value of the gain. With unequal column weights, transposition can change the cost.

## Optimal constant relaxation

The [forward-step estimate of Ryu, Hannah and Yin](ScalingSources.md#switching-and-optimal-relaxation) is sharp for a class specified by strong monotonicity and a Lipschitz bound. Here $2I-A$ is $1$-strongly monotone and $(2+\sqrt B)$-Lipschitz. Those two constants alone lose the restriction on the sum of the squared lengths of the columns of $A$. The [two-point construction of Ryu, Taylor, Bergeling and Giselsson](ScalingSources.md#switching-and-optimal-relaxation) illustrates why. Its planar scaled rotation has two columns of equal length. Under the present budget a single column of length $\sqrt B$ forces every other column to vanish.

Retaining the full budget, [substitute](DualPrimal.lean#L20031) $t=\omega^{-1}-2$ in $L(t,B)$. With $D=4-12\omega+(B+8)\omega^2$ the gain becomes

```math
 G_B(\omega)=
 \begin{cases}
 1+(\sqrt B-2)\omega, & B\le1,\\[6pt]
 \sqrt D+2\omega-1, & B>1.
 \end{cases}
```

Half relaxation remains optimal up to $B_{\ast}=6-2\sqrt5$. For $B>B_{\ast}$ set $s=\sqrt{(B-1)/(B+4)}$. The [unique minimizer](DualPrimal.lean#L20104) over $0<\omega\le1/2$ is

```math
 \omega_{\ast}(B)=
 \begin{cases}
 \dfrac12, & B\le B_{\ast},\\[9pt]
 \dfrac{6-4s}{B+8}, & B>B_{\ast}.
 \end{cases}
```

The [minimum is below one](DualPrimal.lean#L20140) for every finite $B\ge0$. The same choice uniquely minimizes the [worst gain over any positive number of exchanges](DualPrimal.lean#L20163) among constant relaxations.

For $B\le1$ the gain decreases linearly. For $B>1$ put $v=\omega_{\ast}(B)$ and $d=\sqrt{4-12v+(B+8)v^2}$. The [strict comparison](DualPrimal.lean#L20059) uses the identity

```math
\begin{aligned}
 &D-[d+2(v-\omega)]^2\\[5pt]
 &\quad=(B+4)(v-\omega)^2\\[4pt]
 &\qquad+2[6-(B+8)v-2d]\,(v-\omega).
\end{aligned}
```

At $v=1/2$, $d=\sqrt B/2$. The bracket is nonnegative precisely when $B+2\sqrt B\le4$, which gives the [transition budget](DualPrimal.lean#L20047). Above it, the [interior choice](DualPrimal.lean#L20070) has $d=2s$ and the bracket vanishes. In both cases the difference is positive for every other admissible $\omega$. Taking square roots yields $G_B(\omega)>G_B(v)$.

<p align="center">
  <a href="optimal-exchange.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/optimal-exchange-mobile.svg">
      <img src="optimal-exchange.svg" width="1080" alt="Half relaxation remains optimal up to budget 1.52786. At budget 12 the optimum is 0.13417 and reduces the maximum gain from one to 0.92665.">
    </picture>
  </a>
</p>

**Fig. 3. Relaxation and gain.** $B$ is the measurement budget and $\omega$ the relaxation factor. Panel (a) shows the change from the endpoint to the interior optimum. Panel (b) compares this choice with quarter relaxation. At the return threshold $B=12$ for the quarter step,

```math
\begin{aligned}
 \omega_{\ast} &= \frac{6-\sqrt{11}}{20}\approx0.13417,\\[6pt]
 G_{12}(\omega_{\ast})&=\frac{2(\sqrt{11}-1)}5\approx0.92665.
\end{aligned}
```

The worst norm ratio after twelve exchanges falls from $1$ to approximately $0.40086$. The [603 sampled budgets](optimal-exchange.csv) include $B_{\ast}$ and the point $18-2\sqrt{41}$ where quarter relaxation is optimal. The [numerical check](check_scaling.py) compares the formula with a golden-section search in the shift representation and checks both endpoints, using the limiting gain at zero relaxation.
