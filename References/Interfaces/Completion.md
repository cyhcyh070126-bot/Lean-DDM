# Minimum norm of a reaction with one prescribed column

[Source comparison](ScalingSources.md#minimum-norm-with-one-prescribed-column) · [Direct dependencies](Proofs.md) · [Plot data](completion.csv)

A single imposed displacement fixes one column of a linear reaction. Nonnegative work constrains the other column. How small can the Frobenius norm be while matching the measurement exactly?

## A discrepancy in the minimum-norm formula

Take $x=e_1$ and $y=(1,3)^\top$. Require $Mx=y$ and $M+M^\ast\succeq0$, allowing any complex second column. These vectors are nonzero and $\mathrm{Re}(x^\ast y)=1$. The minimum-norm expression in [Baghel, Gillis and Sharma, Corollary 3.3, (3.16), preprint v1](ScalingSources.md#minimum-norm-with-one-prescribed-column) evaluates to

```math
 2\frac{\lVert y\rVert_2^2}{\lVert x\rVert_2^2}
 -\frac{|x^\ast y|^2}{\lVert x\rVert_2^4}=19.
```

The [postprint deposited at the University of Mons](ScalingSources.md#minimum-norm-with-one-prescribed-column) has the same expression in Corollary 1, equation (19). The two editions refer to one study. This comparison concerns the asserted minimum in those editions. The measurement passes the feasibility test.

The [minimum squared Frobenius norm](DualPrimal.lean#L19595) is **12**. Compare the following two feasible matrices.

```math
\begin{aligned}
 H&=\begin{pmatrix}1&-3\\3&0\end{pmatrix},
 &\lVert H\rVert_F^2&=19,\\[8pt]
 M_\star&=\begin{pmatrix}1&-1\\3&1\end{pmatrix},
 &\lVert M_\star\rVert_F^2&=12.
\end{aligned}
```

For a complex vector $z$, the real parts of the two quadratic forms are $|z_1|^2$ and $|z_1+z_2|^2$. Forcing the bottom right entry to zero produces a feasible matrix but restricts the off-diagonal entries. Allowing a positive entry there can reduce their combined cost.

Write the second column as $(u+is,v+it)^\top$ with real coordinates. Testing the [work condition](DualPrimal.lean#L19526) at $(-1,1)^\top$ gives $v-u\ge2$. The [excess over 12](DualPrimal.lean#L19540) has the expansion

```math
\begin{aligned}
 \lVert M\rVert_F^2-12
 &= (u+1)^2+(v-1)^2\\[5pt]
 &{}+s^2+t^2+2(v-u-2).
\end{aligned}
```

All terms are nonnegative. Hence [equality](DualPrimal.lean#L19549) forces the second column to be $(-1,1)^\top$. The same real witness attains the minima over both fields.

## Geometry of the real completions

<p align="center">
  <a href="completion.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/completion-mobile.svg">
      <img src="completion.svg" width="1080" alt="The feasible set lies above a parabola. The circle of cost twelve shares the tangent at minus one, one. On the right the cost falls from nineteen at minus three to twelve at minus one.">
    </picture>
  </a>
</p>

**Fig. 1. A common tangent.** Panel (a) shows real second columns $(u,v)^\top$. Nonnegative work is equivalent to $4v\ge(u+3)^2$. The dashed circle has equation $u^2+v^2=2$, so each point on it has squared Frobenius norm 12. The dotted line $v=u+2$ supports the feasible set and is tangent to the circle at $(-1,1)$. Both axes have the same scale. The variable second column has upper entry $u$ and lower entry $v$.

For each fixed $u$, the least feasible $v$ is nonnegative and hence minimizes $v^2$. Panel (b) plots the resulting squared cost $F=F(u)$. Subtracting its minimum gives the factorization

```math
 \begin{aligned}
 F&=10+u^2+\frac{(u+3)^4}{16},\\[7pt]
 F-12&=\frac{(u+1)^2\big((u+5)^2+24\big)}{16}.
 \end{aligned}
```

The square marks $(-3,0)$, the only feasible second column with lower entry zero. The filled circle marks $(-1,1)$. This geometric argument concerns the real plane. The quadratic work estimate also controls the imaginary parts of a complex completion.

The [table](completion.csv) contains 501 samples of the parabola and 330 rational points on the level circle. The [generator](scaling.py) uses a rational rotation to sample the arc, with the irrational clipping point $(-\sqrt{7}/2,-1/2)$ inserted at rendering. The [checker](check_scaling.py) verifies both constraints, the factorization, the tangent point, the shaded boundary and the coordinates in the exported SVG.

## An arbitrary real first column with positive leading entry

Let the measured column be $(a,b)^\top$ with $a>0$ and $b$ real. There is a [unique real root](DualPrimal.lean#L19624) $r$ of the strictly increasing cubic relation below. The [minimum-norm completion](DualPrimal.lean#L19679) and its work are

```math
\begin{aligned}
 b&=a(r^3+2r),\\[6pt]
 M_\star&=\begin{pmatrix}a&-ar^3\\b&ar^2\end{pmatrix},\\[6pt]
 \mathrm{Re}(z^\ast M_\star z)&=a|z_1+r z_2|^2.
\end{aligned}
```

Again allow a complex second column $(u+is,v+it)^\top$. Nonnegative work tested at $(-r,1)^\top$ gives $L=ar^2-r(u+b)+v\ge0$. Write $D=\lVert M\rVert_F^2-\lVert M_\star\rVert_F^2$. The [identity](DualPrimal.lean#L19650)

```math
\begin{aligned}
 D &= (u+ar^3)^2+(v-ar^2)^2\\[5pt]
 &\quad+s^2+t^2+2ar^2L
\end{aligned}
```

proves the [bound and uniqueness](DualPrimal.lean#L19657). The [exact excess](DualPrimal.lean#L19686) in the quoted expression is

```math
 a^2+2b^2-\lVert M_\star\rVert_F^2
 =a^2(3r^4+4r^2).
```

It is positive for $r\ne0$, equivalently $b\ne0$. The example in the figure has $a=r=1$. This family assumes a real first column and two rows.

## Relation to the real Procrustes problem

For real matrices the result also follows by specializing [Gillis and Sicilia, equation (11) and Theorem 3.4](ScalingSources.md#minimum-norm-with-one-prescribed-column). With the measured direction $e_1$, the interpolation residual is zero. The variable part of the squared norm reduces to

```math
 f(Y)=(Y-b)^2+\frac{Y^4}{16a^2}.
```

The corresponding column has $u=Y-b$ and $v=Y^2/(4a)$. Substitution of $Y=2ar$ in $f'(Y)=0$ gives the same cubic equation. The proof above uses a single test vector and controls the imaginary parts of both free entries. The Lean development checks the specific minimization problem and its comparison with the numerical expression. The source identification and the reduction from the published notation are separate mathematical checks.
