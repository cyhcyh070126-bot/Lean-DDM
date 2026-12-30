# Spectral stability of a relaxed interface iteration

[One-step threshold](Oblique.md) · [Source comparisons](ScalingSources.md#spectral-stability-of-the-planar-step) · [Direct proof dependencies](Proofs.md)

Consider two subdomains with two interface degrees of freedom and identity reference reactions. The trial reaction on the first subdomain is $N=I-A$ and the second reaction remains the identity. The reference and trial iterations have the same fixed point. Assume $x^\top N x\ge0$ for every real $x$, without imposing symmetry. The trial matrix stays fixed during the iteration. For relaxation $0<\omega\le 1/2$ and second weight $g\ge 1$ write

```math
\begin{aligned}
 t &= \frac{1}{\omega}-2\ge0,\\[6pt]
 T_\omega &= (1-2\omega)I+\omega A
           =\frac{tI+A}{t+2},\\[6pt]
 C_g(A) &= \lVert Ae_1\rVert_2^2+g\lVert Ae_2\rVert_2^2.
\end{aligned}
```

The measurement bound is $C_g(A)\le B$. We call $\sqrt{C_g(A)}$ the cost and use $c\ge0$ for its upper bound, so $B=c^2$. The two thresholds below refer to the same set of matrices and the same budget.

## Two distinct failures

Let $m_t(g)$ be the least squared cost for which a unit input fails to shrink in Euclidean norm. Let $s_t(g)$ be the least squared cost for which a characteristic root of the step has modulus at least one. Let $r$ be the unique nonnegative solution of the second equation below. The [one-step threshold](DualPrimal.lean#L19479) satisfies

```math
\begin{aligned}
 m_t(g)&=\left(2+\frac{2t}{2+r}\right)^2+gr^2,\\[7pt]
 gr(2+r)^3&=4t(2+r+t).
\end{aligned}
```

The [spectral threshold](DualPrimal.lean#L19223) is the lower of two costs.

```math
\begin{aligned}
 s_t(g)&=\min\{s_{-},s_{\mathrm{rot}}\},\\[6pt]
 s_{-}&=(2t+2)^2,\\[4pt]
 s_{\mathrm{rot}}&=(2t+4)(1+g).
\end{aligned}
```

Both minima are attained. For a cost budget $c$, every admissible fixed step has spectral radius strictly below one [if and only if](DualPrimal.lean#L19235)

```math
 \omega(c+2)<2,\qquad \omega c^2<2(1+g).
```

At $c=4$ and $g=1$, a quarter step already admits a rotation. At the same cost and $g=25$, both spectral inequalities hold at $\omega=1/4$, although a single step can still fail to contract. A whole interval of budgets allows transient growth or equality in one step while excluding spectral failure. The result concerns powers of a fixed matrix. Products of changing matrices require a separate analysis.

## The two crossings of the unit circle

Use the [planar decomposition](Oblique.md#lower-bound)

```math
\begin{aligned}
 A&=\begin{pmatrix}u+v&w-z\\ w+z&u-v\end{pmatrix},\\[7pt]
 p^2&=u^2+z^2,\qquad q^2=v^2+w^2,
\end{aligned}
```

where $p,q\ge0$. Nonnegative work is [equivalent](DualPrimal.lean#L18967) to $u+q\le1$. Set $a=p+q$ and $b=p-q$, keeping the sign of $b$ for this calculation. The column estimate gives $C_g(A)\ge a^2+gb^2$.

The proof uses real coordinates for a complex root. Write $\lambda=(x+iy)/(t+2)$. Expanding the characteristic equation gives the [three tests for a failing root](DualPrimal.lean#L19100)

```math
\begin{aligned}
 (x-t-u)^2+z^2&=y^2+q^2,\\[5pt]
 (x-t-u)y&=0,\\[5pt]
 x^2+y^2&\ge (t+2)^2.
\end{aligned}
```

A real root has $x\le t+u+q\le t+1$, so it cannot exit at $+1$. A nonreal root has $x=t+u$. These facts [reduce failure](DualPrimal.lean#L19107) to at least one of two inequalities, in agreement with the [planar Schur test](ScalingSources.md#spectral-stability-of-the-planar-step).

```math
\begin{aligned}
 \det((2t+2)I+A)&\le0,\\[5pt]
 \text{or}\qquad \det(tI+A)&\ge(t+2)^2.
\end{aligned}
```

One scaled real root is at most $-(t+2)$. If the other is at least $-(t+2)$, the characteristic polynomial at that endpoint is nonpositive. Otherwise the product of the roots is at least $(t+2)^2$.

**Negative real crossing.** The first inequality gives $2t+2+u\le q$. Since $-u\le p$, we obtain $a\ge2t+2$. The [diagonal witness](DualPrimal.lean#L19213) has $A=\mathrm{diag}(-2t-2,0)$, squared cost $(2t+2)^2$ and a step eigenvalue of $-1$.

**Determinant crossing.** The second inequality and $u\le1-q$ imply

```math
\begin{aligned}
 ab&=p^2-q^2\\[4pt]
   &\ge 2t+4+2tq\\[4pt]
   &=2t+4+t(a-b).
\end{aligned}
```

For $1\le g\le2t$ the [weighted estimate](DualPrimal.lean#L19133) gives $a^2+gb^2\ge(2t+4)(1+g)$. If $b\ge2+t/2$, both squares already exceed or equal $2t+4$. Otherwise the surplus is at least

```math
 (a-b)\left[t(1+g)+a-gb\right].
```

The bracket dominates $2t+(g-1)(t-b)$. For $b>t$ this is bounded below by $(t-5/4)^2+7/16$. For $b\le t$ both terms are nonnegative. If $g>2t\ge1$, evaluating the bound at $2t$ gives $(2t+4)(1+2t)=(2t+2)^2+2t$. Increasing the weight preserves the lower bound. If $2t<1$, use $a^2+gb^2\ge2ab\ge4t+8\ge(2t+2)^2$. This proves the [lower bound](DualPrimal.lean#L19184) by the smaller of the two costs.

The [rotation witness](DualPrimal.lean#L19202) attains the second cost. Its reaction has zero quadratic work.

```math
\begin{aligned}
 A&=\begin{pmatrix}
 1&-\sqrt{2t+3}\\[3pt]
 \sqrt{2t+3}&1
 \end{pmatrix},\\[8pt]
 \lambda_\pm&=\frac{t+1\pm i\sqrt{2t+3}}{t+2}.
\end{aligned}
```

For $\omega=1/4$, [the squared threshold](DualPrimal.lean#L19230) is $\min\lbrace36,8(1+g)\rbrace$. The conjugate pair costs less for $g<7/2$ and the negative real root costs less for $g>7/2$.

## Strict separation

Return to the unsigned second length $b=|p-q|$. For unit gain the [geometric bound](DualPrimal.lean#L19293) is $(a-2)(2+b)\ge2t$. To see this, set $d^2=(t+u)^2+z^2$, $d\ge0$. Unit gain implies $t+2\le d+q\le t+a$, so $a\ge2$. If $q<t+2$, square $t+2-q\le d$ and use $u+q\le1$ to obtain

```math
\begin{aligned}
 2t+4&\le p^2-q^2+4q\\[4pt]
     &=2a+(p-q)(a-2)\\[4pt]
     &\le2a+b(a-2).
\end{aligned}
```

For $q\ge t+2$, use $a\ge t+2$ directly.

Put $a_t(b)=2+2t/(2+b)$. The equation defining $r$ above has a [unique nonnegative root](DualPrimal.lean#L19375). To [bracket it](DualPrimal.lean#L19318), take $R\ge0$ with $R(2+R)=2t$. At weight one the residual factors as

```math
 \left[b(2+b)-2t\right]\left[(2+b)^2+2t\right].
```

Increasing the weight preserves the nonnegative sign at $R$. Continuity supplies a root between zero and $R$. The [tangent inequality](DualPrimal.lean#L19352) gives

```math
\begin{aligned}
 &a^2+gb^2-m_t(g)\\[4pt]
 &\quad\ge (a-a_t(r))^2+g(b-r)^2.
\end{aligned}
```

This identifies the unique minimizing pair of ordered singular values of $A$. Equal weights need not determine the column norms of every minimizing matrix. For [attainment](DualPrimal.lean#L19415), use the construction in the [quarter-step case](Oblique.md#unique-minimum-and-equality) with $a=a_t(r)$. The shifted component has length $t+2-q$ and the constructed unit input aligns both components.

For $t>0$, evaluate the scalar objective at zero and at $R$ to get the [strict bounds](DualPrimal.lean#L19487)

```math
\begin{aligned}
 m_t(g)&\le (2+t)^2 < (2+2t)^2,\\[6pt]
 m_t(g)&\le 4+4t+(g-1)R^2\\[3pt]
       &< (2t+4)(1+g).
\end{aligned}
```

The second comparison uses $R^2\le2t$. Consequently a [budget interval](DualPrimal.lean#L19500) with $m_t(g)\le B<s_t(g)$ [exists precisely when](DualPrimal.lean#L19506) $t>0$. At $t=0$ both squared thresholds equal four. These are worst-case existence statements. A particular matrix within the budget may have much smaller gain.

<p align="center">
  <a href="gainwindow.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/gainwindow-mobile.svg">
      <img src="gainwindow.svg" width="1080" alt="The lower one-step and upper spectral thresholds coincide at cost two for half relaxation. For a quarter step the two costs are 3.46410 and 4 at equal weights, compared with 3.93191 and 6 at weight 25.">
    </picture>
  </a>
</p>

**Fig. 1. Separation of the thresholds.** Both panels plot cost $c$ on the same logarithmic scale against relaxation $\omega$. The shaded interval includes the solid curve $c=\sqrt{m_t(g)}$ and excludes the dashed curve $c=\sqrt{s_t(g)}$. Throughout that interval every admissible fixed step has spectral radius below one, although some fail to contract in one step. At $\omega=1/4$ the two costs are $\sqrt{12}$ and $4$ for equal weights, and approximately $3.93191$ and exactly $6$ for $g=25$. The diamond marks the common value $2$ at $\omega=1/2$. $\omega$ is the relaxation factor.

The [table](gainwindow.csv) contains 201 relaxation values for each weight. For positive $t$, [rational bisection](scaling.py) on $[0,4]$ encloses the stationary point in an interval of width $2^{-52}$. At $t=0$ the root is zero. The two bounds on the squared one-step cost differ by less than $10^{-12}$. The plot uses the square root of the upper bound. The [independent checks](check_scaling.py) verify derivative signs, the two spectral margins, the equal-weight identity $m_t(1)=4(1+t)$ and the exported curves and shaded polygons.

## A comparison at equal weights

<p align="center">
  <a href="spectral.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/spectral-mobile.svg">
      <img src="spectral.svg" width="1080" alt="The spectral cost rises from four to six at weight 3.5, then stays at six. At equal weights the norm example loses a factor of four every four steps. The rotation maintains unit gain.">
    </picture>
  </a>
</p>

**Fig. 2. Critical costs and powers of the attaining matrices.** In (a) the horizontal scale is logarithmic and the vertical axis gives the square root of the weighted squared cost. The diamond marks the tie at $g=7/2$. The two markers at $g=1$ correspond to the matrices in (b), where the vertical scale is logarithmic with base two. $g$ weights the second column and $k$ counts steps.

Write $T_0=(2I+A_0)/4$ for the [example at the norm boundary](Oblique.md#one-step-and-many-steps) and $T_1$ for the rotation at the spectral boundary. The matrices are

```math
\begin{aligned}
 A_0&=\begin{pmatrix}
 0&1-\sqrt{5}\\[3pt]1+\sqrt{5}&0
 \end{pmatrix},\\[8pt]
 T_1&=\frac{1}{4}\begin{pmatrix}
 3&-\sqrt{7}\\[3pt]\sqrt{7}&3
 \end{pmatrix}.
\end{aligned}
```

Since $A_0^2=-4I$, we have $T_0^2=A_0/4$ and $T_0^4=-I/4$. Let $G_k=\lVert T_0^k\rVert_2$. For each integer $j\ge0$ the four successive gains are

```math
 (G_{4j+i})_{i=0}^3
 =4^{-j}\left(1,1,\frac{1+\sqrt{5}}4,\frac12\right).
```

Each gain is the largest ratio of final to initial Euclidean norm over nonzero initial errors. The maximizing error can depend on the power. The rotation $T_1$ preserves the Euclidean norm of every vector. The two sequences of gains agree at steps zero and one, although the spectral radii are $1/\sqrt{2}$ and $1$, respectively.

The [data](spectral.csv) contain 141 weights from 1 to 100 and 13 pairs of powers. The one-step costs use the square roots of the upper endpoints from the [rational enclosures](oblique.csv). The spectral costs use the lesser of the two exact squared costs before taking the square root. The [generator](scaling.py) writes each power of $T_0$ as $aI+bA_0$ with rational coefficients. It stores the two terms in the norm as an offset and a radicand,

```math
 \lVert aI+bA_0\rVert_2=|b|+\sqrt{a^2+5b^2}.
```

The [checker](check_scaling.py) verifies the larger singular value from the trace and determinant of the Gram matrix. It independently reconstructs the rotation powers by the binomial theorem and reads both curves and their markers back from the exported SVG.

## The upper limit on relaxation

For $0<\omega\le1/2$ and cost budget $c\ge0$, the supremum of the relaxation parameters that guarantee strict spectral stability is

```math
 \omega_{\mathrm{sup}}=
 \min\left\{\frac12,\frac{2}{c+2},\frac{2(1+g)}{c^2}\right\}.
```

At $c=0$ omit the last term. The supremum itself is admissible exactly when $c<2$. At $c=2$ the real eigenvalue already reaches $-1$ at $\omega=1/2$.

<p align="center">
  <a href="spectral_cap.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/spectral-cap-mobile.svg">
      <img src="spectral_cap.svg" width="1080" alt="The supremum of the relaxation at cost four is one quarter for equal weights and one third for second weights 3.5 and 25. The three branches leave the common real curve near 3.236, 6 and 27.866.">
    </picture>
  </a>
</p>

**Fig. 3. The active constraint changes with cost.** In (a) the filled marker starts the allowed segment at relaxation $1/2$. The open marker at $c=2$ excludes that endpoint. The two open markers at $c=4$ give the strict upper limits $1/4$ for $g=1$ and $1/3$ for $g=7/2$ and $25$.

Panel (b) uses logarithmic scales on both axes. Starting at $c=2$, follow the solid real-eigenvalue curve until it meets the broken curve for the chosen weight. The crossing solves $c^2=(1+g)(c+2)$. The three positive roots are

```math
\begin{aligned}
 c_1&=1+\sqrt{5},\\[5pt]
 c_{7/2}&=6,\\[5pt]
 c_{25}&=13+\sqrt{221}.
\end{aligned}
```

Above each crossing the conjugate pair determines the relaxation limit. At every cost in (b) strict stability requires a relaxation below the plotted curve for that weight.

The [generator](scaling.py) evaluates [769 rational costs per weight](spectral_cap.csv) at increments of $1/40$ up to cost 8 and $1/8$ thereafter through cost 64. The two irrational crossings are inserted from the root formula at plotting time. The [checker](check_scaling.py) verifies that all three slacks are nonnegative at the reported supremum, that at least one vanishes and that the two spectral slacks are both positive precisely on the included segment. It also checks the displayed crossings and the exported SVG coordinates.

## Independent check on a finite grid

The [integer check](check_planar.py) takes every matrix $2A$ with entries in $\lbrace-12,\ldots,12\rbrace$ and retains the 90,413 matrices satisfying the work constraint. For each matrix it checks the five shifts $0,1/4,1,2,5$. Strict single-step contraction is tested by positive definiteness of $I-T_\omega^\top T_\omega$. The spectral check uses the trace and determinant of the original step directly.

Of the 452,065 matrix and shift pairs, 342,675 fail the norm test and 276,651 fail the spectral test. The difference of 66,024 counts pairs that remain spectrally stable. These counts describe a prescribed grid. They do not estimate how often a physical solver exhibits transient growth.

The script compares each cost against both bounds at $g=1,7/2,25$, for a total of 1,356,195 weighted cases. Eight times the squared measurement is an integer on this grid. The one-step cutoff uses rational bounds that agree after upward rounding to this integer scale. At equal weights the identity $m_t(1)=4(1+t)$ follows by substituting $r=R$ in the stationary equation above.

```sh
python References/Interfaces/check_planar.py
```

## Weighted measurements in higher dimensions

Let $(e_i)$ be an orthonormal basis of a real inner product space of finite dimension at least two. Given positive weights $q_i$, let $a\le b$ denote the two smallest, counting multiplicities. Charge a discrepancy $A$ the squared cost

```math
 C(A)=\sum_i q_i\lVert A e_i\rVert^2.
```

Write $g=b/a$. The smallest costs allowing [one-step failure](DualPrimal.lean#L20663) and [spectral failure](DualPrimal.lean#L20634) are respectively

```math
\begin{aligned}
 M &= a\,m_t(g),\\[6pt]
 S &= a\,s_t(g).
\end{aligned}
```

For a failing unit input take a plane containing the input and its image. For an eigenvalue use the span of the real and imaginary parts of the eigenvector. A one-dimensional span can be extended in either construction. Choose an orthonormal pair $x,y$ in the plane with $y$ perpendicular to a measured axis of weight $a$. For any vector $v$, [Bessel's inequality and the weight gap](DualPrimal.lean#L20193) give

```math
\begin{aligned}
 &a\langle v,x\rangle^2+b\langle v,y\rangle^2\\[6pt]
 &\qquad\le\sum_i q_i\langle v,e_i\rangle^2.
\end{aligned}
```

Apply the inequality to $A^\top x$ and $A^\top y$. The resulting [projected cost](DualPrimal.lean#L20216) is at most $C(A)$. The work inequality holds on the plane. The [unit input](DualPrimal.lean#L20368) or the [two real eigenvector equations](DualPrimal.lean#L20468) now give the planar lower bound. Conversely, extend a planar witness on the two cheapest axes by zero on their orthogonal complement. This attains the same cost, including the case $a=b$.

The fixed-matrix calculation leads to [products of changing reactions](Exchange.md) at equal weights and to [probe selection under partial loss](Allocation.md) at unequal weights.
