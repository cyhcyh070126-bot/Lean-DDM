# Single losses in a redundant tight frame

[Weighted interface tests](Spectral.md#weighted-measurements-in-higher-dimensions) · [Figure](redundant-frame.svg) · [Data](redundant-frame.csv) · [Source comparisons](ScalingSources.md#partial-loss-in-a-redundant-tight-frame)

## Two failure thresholds

Let $w_1,\ldots,w_m$ form a [tight frame](DualPrimal.lean#L22705) of bound $b>0$ in a real inner product space of finite dimension $n\ge2$. Thus $\sum_i\langle x,w_i\rangle^2=b\lVert x\rVert^2$ for every $x$. In scenario $i$, only probe $i$ loses a fraction $\ell_i\in[0,1]$ of its squared response. The [measured squared cost](DualPrimal.lean#L22709) of a linear discrepancy $A$ is

```math
 C_i(A)=\sum_j\lVert Aw_j\rVert^2-\ell_i\lVert Aw_i\rVert^2.
```

Assume $\langle x,Ax\rangle\le\lVert x\rVert^2$ for every $x$. The relaxed step is $T=(tI+A)/(t+2)$ with $t\ge0$. For a budget $B$, consider two separate tests over all scenarios and all admissible $A$ with $C_i(A)\le B$.

* [One-step contraction fails](DualPrimal.lean#L22712) if some such $T$ maps a unit input to a vector of norm at least one.
* [Spectral stability fails](DualPrimal.lean#L22716) if some such fixed $T$ has an eigenvalue of modulus at least one. The Lean statement uses the real and imaginary parts of a complex eigenvector.

Set $d=\max_i\ell_i\lVert w_i\rVert^2$, assume $a=b-d>0$ and put $g=b/a$. Let $r$ be the [unique nonnegative root](DualPrimal.lean#L19479) of $gr(2+r)^3=4t(2+r+t)$. The [least squared costs](DualPrimal.lean#L22787) for these failures are

```math
\begin{gathered}
 M=a\left(2+\frac{2t}{2+r}\right)^2+br^2,\\[6pt]
 S=\min\{4(t+1)^2a,2(t+2)(a+b)\}.
\end{gathered}
```

One-step failure is possible exactly for $B\ge M$, and spectral failure exactly for $B\ge S$. The two tests can use different discrepancies. These formulas allow different losses at different indices and require no strict redundancy as long as $a>0$.

## Reduction to two weights

Apply the tight-frame identity to every row of $A$ in an orthonormal basis $(e_j)$. [Summing the rows](DualPrimal.lean#L22724) gives $\sum_j\lVert Aw_j\rVert^2=b\sum_j\lVert Ae_j\rVert^2$, where the sums range over the probes and the basis, respectively. In scenario $i$, choose $e_1$ along $w_i$, using any axis for a zero probe. Then [the cost becomes](DualPrimal.lean#L22764)

```math
\begin{aligned}
 C_i(A)&=(b-\ell_i\lVert w_i\rVert^2)\lVert Ae_1\rVert^2\\[6pt]
 &\quad+b\sum_{j=2}^n\lVert Ae_j\rVert^2.
\end{aligned}
```

The first weight is at least $a$ in every scenario and equals $a$ at a maximizing index. Applying the [one-step](DualPrimal.lean#L20663) and [spectral](DualPrimal.lean#L20634) thresholds with weights $a,b,\ldots,b$ gives the lower bounds. The corresponding witnesses attain them in the basis for that maximizing index.

## Equal energies under a common loss

Fix $m>n$, $b$ and a common loss fraction $\ell$. The [trace identity](DualPrimal.lean#L22736) gives $\sum_i\lVert w_i\rVert^2=nb$. For [equal squared lengths](DualPrimal.lean#L22849) $nb/m$, the least weight is $a=b(1-\ell n/m)>0$ even for complete erasure.

For $0<\ell<1$, an unequal tight frame has a [longest probe](DualPrimal.lean#L22892) with squared length strictly above $nb/m$ and [at most](DualPrimal.lean#L22837) $b$. Hence its least weight is positive and strictly smaller. Both thresholds [increase strictly](DualPrimal.lean#L22876) with $a$ at fixed $b$. For $M$, evaluate the objective for the smaller weight at the minimizer for the larger one. For $S$, both affine branches increase strictly. Consequently [every unequal tight frame](DualPrimal.lean#L22912) has smaller margins under a common positive partial loss.

This comparison fixes the tight-frame bound and the number of probes. It does not select a unique orientation or compare against all non-tight frames. The equal-energy threshold theorem assumes a frame with the prescribed lengths. Existence follows from the [frame construction of Cahill et al., Theorem 2 and the following majorization criterion](ScalingSources.md#partial-loss-in-a-redundant-tight-frame).

## Four probes in the plane

Take two orthonormal bases separated by $45^\circ$. Scale each vector in the first basis to squared length $p/2$ and each in the second to $(1-p)/2$, with $0\le p\le1$. The total energy is one, the frame bound is $b=1/2$ and $a=(1-\ell\max(p,1-p))/2$. At either endpoint one pair vanishes. Use a quarter step, so $t=2$.

The [first panel](redundant-frame.svg) fixes $p=1/2$. As $\ell$ increases from zero to one, $M$ falls from $6$ to approximately $3.25718$ and $S$ from $8$ to $6$. The second panel fixes $\ell=5/6$. At $p=1/2$, $M\approx3.73536$ and $S=19/3$. The spectral branches tie at $36/7$ when $p=1/7$ or $6/7$. Between these points a complex conjugate pair reaches the unit circle first. The [262 samples](redundant-frame.csv) include both crossings. Rational bounds enclose each contraction margin within $10^{-14}$.

## Relation to the literature

The [single-erasure formula of Goyal, Kovačević and Kelner, equation (25)](ScalingSources.md#partial-loss-in-a-redundant-tight-frame) subtracts one outer product from the frame operator. Partial loss scales that term by $\ell_i$. After Parseval normalization, the statistic $d/b$ is the weighted maximum of squared column lengths studied in [Loukili and Maslouhi, equations (24)–(25) and Proposition 4.7](ScalingSources.md#frames-and-optimal-design-under-one-loss). Here that statistic determines the thresholds for two failures of a relaxed linear interface step.
