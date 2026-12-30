# Optimal probe energies after a single partial loss

[Planar thresholds](Spectral.md) · [Nonreciprocal reactions](Oblique.md) · [Direct proof dependencies](Proofs.md)

For the quarter-relaxed interface step, the probe energies that best protect spectral stability differ from those that best protect contraction in one step. Under the attenuation bounds below, an orthogonal design with equal retained energies maximizes the spectral margin. Maximizing the contraction margin requires the least attenuated probe to retain **less** energy than the others. A unique crossing of two planar costs determines the ratio. Every contraction maximizer has pairwise orthogonal columns.

[Complete erasures and information criteria](ScalingSources.md#partial-attenuation-and-switched-products) lead to different design objectives. Here each test remains present and the adversary can attenuate one test at a time.

## Measurements and failure costs

Let $E$ be a real inner product space of dimension $n\ge 2$. Use $n$ probes $w_i$ with $\sum_i\lVert w_i\rVert^2=1$. Write the interface reaction as $I-A$ and the fixed step as $T=(2I+A)/4$. Nonnegative work means $\langle h,Ah\rangle\le\lVert h\rVert^2$ for every $h$. The linear discrepancy $A$ need not be symmetric.

In scenario $z$, probe $w_z$ is scaled by $1/\sqrt{k_z}$. Its squared response receives weight $1/k_z$. All other probes retain their original weights. The [squared measurement cost](DualPrimal.lean#L21352) is

```math
 B_z(A)=\frac{\lVert Aw_z\rVert^2}{k_z}
       +\sum_{i\ne z}\lVert Aw_i\rVert^2.
```

A [contraction margin](DualPrimal.lean#L21364) $F$ guarantees $B_z(A)\ge F$ whenever some unit error has $\lVert Th\rVert\ge 1$. A [spectral margin](DualPrimal.lean#L21370) $S$ gives the corresponding guarantee when an eigenvalue of $T$ has modulus at least one. Each statement quantifies over every scenario and every admissible $A$. Both margins are squared costs. A budget strictly below a margin excludes that failure.

Distinguish one probe, indexed by $0$, from the remaining probes indexed by a nonempty finite set $\mathcal I$. Denote the smallest attenuation parameter by $k=k_0$, the remaining parameters by $c_i=k_i$, and choose $j\in \mathcal I$ with $c_j=\ell=\min_{i\in \mathcal I} c_i$. Put $C=\sum_{i\in \mathcal I} c_i$. The result assumes that some $N\ge 1$ satisfies

```math
\begin{aligned}
 \lvert \mathcal I\rvert&\le N,\qquad  k\ge 8,\\[6pt]
 4N&\le k<\ell\le c_i\le 5N
 \qquad (i\in \mathcal I).
\end{aligned}
```

For example, the ordered list $4n+1,\ldots,5n$ satisfies these conditions with $N=n$. The minimum within $\mathcal I$ may occur more than once.

## Optimal allocation

For $g\ge1$ let $r_g$ be the unique nonnegative solution of the [planar critical equation](DualPrimal.lean#L18796). Write $f(g)$ for the least squared cost of losing contraction for an orthogonal pair of squared lengths $1$ and $g$.

```math
\begin{aligned}
 P(r)&=\left(2+\frac{4}{2+r}\right)^2,\\[6pt]
 g r_g(2+r_g)^3&=8(r_g+4),\\[6pt]
 f(g)&=P(r_g)+g r_g^2.
\end{aligned}
```

The [crossing ratio](DualPrimal.lean#L21319) $\tau_{\ast}$ is the unique solution in $(3/4,1)$ of

```math
 \tau_{\ast} f(\ell/\tau_{\ast})=f(k\tau_{\ast}).
```

For $\tau_{\ast}\le\tau\le1$, set $v=1/(k\tau+C)$ and $u=\tau v$. Choose any orthonormal basis $e_i$ and assign the [probe vectors](DualPrimal.lean#L21385)

```math
\begin{aligned}
 w_0&=\sqrt{ku}e_0,\\[6pt]
 w_i&=\sqrt{c_i v}e_i\quad(i\in \mathcal I).
\end{aligned}
```

Their [total energy](DualPrimal.lean#L21398) is $ku+Cv=1$. This design achieves the simultaneous margins

```math
\begin{aligned}
 F(\tau)&=v f(k\tau),\\[6pt]
 S(\tau)&=36u.
\end{aligned}
```

**[Sharpness](DualPrimal.lean#L21794).** At $\tau_{\ast}$, no design of unit energy has a larger contraction margin. For each $\tau$ from $\tau_{\ast}$ to $1$, the same [comparison](DualPrimal.lean#L21737) holds among designs that guarantee at least $S(\tau)$. Equality forces the displayed squared lengths and pairwise orthogonality. The common orientation of the basis remains free.

## The two weakest directions

In an orthogonal design, let $0\lt a\le b$ be the two smallest squared lengths after attenuation, counting distinct indices even when their weights coincide. Then the [one-step threshold](DualPrimal.lean#L20663) and [spectral threshold](DualPrimal.lean#L20634) at quarter relaxation are

```math
 a f(b/a),\qquad
 \min\lbrace 36a,8(a+b)\rbrace.
```

The first threshold follows by [compressing](DualPrimal.lean#L20368) a unit input and its image to a plane. For spectral failure one can work with the [real and imaginary parts](DualPrimal.lean#L20468) of an eigenvector. Extending an attaining planar map by zero on the orthogonal complement gives the reverse bounds.

For the proposed design the [two smallest squared lengths](DualPrimal.lean#L21438) follow directly from the index of the damaged probe.

```math
 (a,b)=
 \begin{cases}
 (u,\ell v),& z=0,\\[6pt]
 (v,ku),& z\in \mathcal I.
 \end{cases}
```

In both cases $b/a\ge 6$, so the spectral threshold is $36a$. Its smaller value across scenarios is $36u$. The two contraction costs are $v\tau f(\ell/\tau)$ and $vf(k\tau)$. They agree at $\tau_{\ast}$, and the second is smaller for $\tau>\tau_{\ast}$. This proves the [two guarantees for every loss](DualPrimal.lean#L21509).

## A unique crossing

Let $\Delta(t)=t f(\ell/t)-f(kt)$ for $3/4\le t\le1$. Both terms are minima of affine functions of $t$.

```math
\begin{aligned}
 t f(\ell/t)&=\min_{r\ge0}\left[t P(r)+\ell r^2\right],\\[6pt]
 f(kt)&=\min_{s\ge0}\left[P(s)+kt s^2\right].
\end{aligned}
```

A trial minimizing at the left endpoint of an interval gives an upper bound at the right endpoint. Interchanging the endpoints bounds the secant from the other side.

At an active trial the first slope is $P(r_{\ell/t})\in[9,16]$. The second is $ks^2$ with $s=r_{kt}$. The critical equation gives $kt s\le4$, hence $ks\le16/3$ and $s\le2/3$. The second slope is therefore at most $4$. Subtracting the [secant bounds](DualPrimal.lean#L21234) gives, for $3/4\le t\le t'\le1$,

```math
 5(t'-t)\le \Delta(t')-\Delta(t)\le16(t'-t).
```

At the [left endpoint](DualPrimal.lean#L21272), the zero trial gives $(3/4)f(4\ell/3)\le12$. The estimate $P(s)\ge16-8s$ yields $f(3k/4)\ge16-8s+6s^2>12$ at the minimizing $s$. At the [right endpoint](DualPrimal.lean#L21291), testing $f(k)$ at $r_{\ell}>0$ gives $\Delta(1)\ge(\ell-k)r_{\ell}^2>0$. Continuity and strict increase prove existence, uniqueness and the [order of the two costs](DualPrimal.lean#L21337).

## A bound for arbitrary probe directions

Fix a competing design. The argument allows dependent columns. Denote the energy retained by each probe after its own loss by

```math
 x=\frac{\lVert w_0\rVert^2}{k},\qquad
 y_i=\frac{\lVert w_i\rVert^2}{c_i}.
```

Thus $kx+\sum_{i\in \mathcal I}c_i y_i=1$. For a loss at $z$ and a partner $m\ne z$, [choose a unit vector](DualPrimal.lean#L21544) $e$ normal to every probe except possibly $w_z$. At most $n-1$ vectors constrain $e$. Replace $w_z$ by $e$ and repeat the construction with $m$ omitted. This gives a [second unit vector](DualPrimal.lean#L21565) $d$ perpendicular to $e$ and to every probe outside the pair.

For any $0\le r\le2$, a [planar discrepancy](DualPrimal.lean#L20751) attains unit gain on some input and satisfies the work condition. Its squared response on any vector is

```math
 \lVert Ah\rVert^2=P(r)\langle e,h\rangle^2
                     +r^2\langle d,h\rangle^2.
```

Only the selected pair contributes to the cost. The $e$ component of $w_m$ vanishes. Bessel's inequality and $P(r)>r^2$ give the [trial bound](DualPrimal.lean#L21635)

```math
 F\le B_z(A)
 \le P(r)\frac{\lVert w_z\rVert^2}{k_z}
      +r^2\lVert w_m\rVert^2.
```

If the outer terms agree, [equality in the first column](DualPrimal.lean#L21611) forces $w_z=\langle e,w_z\rangle e$. In particular, $w_z$ is orthogonal to every other probe. This implication will determine the directions at the optimum.

For the spectral test, $Ah=-6\langle e,h\rangle e$ gives $Te=-e$. The [resulting upper bound](DualPrimal.lean#L21660) is $S\le36\lVert w_z\rVert^2/k_z$ for every $z$. Requiring $S\ge36u$ therefore forces $x\ge u$.

## Why the energy allocation is forced

Set $r=r_{\ell/\tau}$ and $s=r_{k\tau}$. Write $a=P(r)$, $b=r^2$, $p=P(s)$ and $q=s^2$. Apply the trial bound first to $(0,j)$ and then to $(i,0)$ for every $i\in \mathcal I$. The nonnegative slacks are

```math
\begin{aligned}
 \phi &= a x+b\ell y_j-F,\\[6pt]
 \psi_i &= p y_i+kq x-F.
\end{aligned}
```

The [price estimates](DualPrimal.lean#L21066) give $kb\lt a$ and $Cq\lt p$. Indeed both ratios are at least $3N$, so the critical equation bounds $r$ and $s$ by $4/(3N)$. Since $k,C\le5N^2$, both products are at most $80/9$, whereas $a,p\ge9$.

Write $R=\sum_{i\in \mathcal I}c_i\psi_i$, $L=k(p-Cq)>0$ and $F(\tau)=pv+kqu$. Subtracting the two energy budgets yields the [weighted identity](DualPrimal.lean#L20987)

```math
 C\left[F(\tau)-F\right]=R+L(x-u).
```

If the spectral requirement is in force, both terms on the right are nonnegative. Equality gives $x=u$ and $R=0$. All slacks $\psi_i$ then vanish, so [each retained energy](DualPrimal.lean#L21005) is $y_i=v$.

At $\tau_{\ast}$ the same conclusion holds without imposing the spectral requirement. The crossing gives $au+b\ell v=pv+kqu$. Put $D=ap-k\ell bq$ and $W=pL+(D-Lb)C+Lb(C-\ell)$. The [dual identity](DualPrimal.lean#L20942) is

```math
\begin{aligned}
 W\left[F(\tau_{\ast})-F\right]
   &=pL\phi+(D-Lb)R\\[6pt]
   &\quad+Lb(R-\ell\psi_j).
\end{aligned}
```

Here $D-Lb=p(a-kb)+kbq(C-\ell)>0$, so $W>0$. The last difference is the weighted sum over $i\ne j$. This proves the upper bound and again forces $R=0$ at equality. The weighted identity now gives $x=u$.

Every trial with $z=i\in \mathcal I$ and $m=0$ is tight at equality. The first-column equality condition therefore applies to every probe in $\mathcal I$. This proves [pairwise orthogonality](DualPrimal.lean#L21711) and fixes the entire Gram matrix.

## The spectral endpoint and the shape of the frontier

The [spectral bound](DualPrimal.lean#L21832) follows by multiplying the estimate for each lost probe by its attenuation parameter and summing. The unit energy constraint gives

```math
 (k+C)S\le36.
```

The design at $\tau=1$ attains equality. From $\tau_{\ast}$ to $1$ the spectral margin [increases strictly](DualPrimal.lean#L21926), while the best contraction margin decreases strictly.

The curve is also [strictly concave](DualPrimal.lean#L21912) in the squared margins. Fix a ratio $\tau$, set $s=r_{k\tau}$ and use the same plane parameter $s$ at a different ratio $\sigma$. Put $M=k\left[P(s)-Cs^2\right]$. The [strict supporting inequality](DualPrimal.lean#L21886) is

```math
 C\left[F(\sigma)-F(\tau)\right]
 < M\left[u(\tau)-u(\sigma)\right].
```

Equality would require a common minimizing parameter for $k\tau$ and $k\sigma$. The positive root of the critical equation determines its weight uniquely. Thus the supporting line touches the curve at only one point. Applying the inequality at the middle of three ordered ratios places that point strictly above the chord joining the other two. This curvature statement uses $S=36u$ as the horizontal coordinate.

These finite-dimensional statements use one partial loss at a time and exactly as many probes as dimensions. The upper comparison allows dependent probes. The lower construction uses a complete orthonormal basis. Extra probes would change the dimension count in the normal-vector argument.

## Six probes and a test of curvature

<p align="center">
  <a href="optimal-probes.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/optimal-probes-mobile.svg">
      <img src="optimal-probes.svg" width="1080" alt="With six probes the best contraction margin occurs at a ratio of 0.998776. The improvement and the spectral cost both decrease across the sampled dimensions.">
    </picture>
  </a>
</p>

**Fig. 1. [Six probes](Allocation.md#optimal-allocation).** A single test loses energy at each trial. Its squared response is divided by the corresponding entry of $(25,26,27,28,29,30)$. Relative to equal retained energies, the optimum raises the contraction margin by **0.014895%** and lowers the spectral margin by **0.103895%**. Panel (b) uses a logarithmic vertical scale and the lists $4n+1,\ldots,5n$ for [ten dimensions](balance_examples.csv). Both changes are percentages. $n$ is the dimension. Changes in the margin are relative to the baseline design.

The [exact arithmetic](balance.py) brackets the positive root at each trial with rational endpoints. For the crossing it compares both branches and bounds the optimum with [explicit multipliers](balance_exact.json). The decimal tables give plotting values. The spectral coordinate ranges from the upper bracket of the maximizing ratio to equal retention, with 101 points equally spaced in $S$. This choice keeps the samples on the active branch. Both endpoints have zero chord error by definition.

<p align="center">
  <a href="probe-chord.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/probe-chord-mobile.svg">
      <img src="probe-chord.svg" width="1080" alt="The best contraction margin decreases as the required spectral margin rises. Subtracting the chord reveals a positive gap of about nine ten-billionths at the midpoint.">
    </picture>
  </a>
</p>

**Fig. 2. [Trade-off between the margins](Allocation.md#the-spectral-endpoint-and-the-shape-of-the-frontier).** The optimal contraction margin is strictly concave in the required spectral margin. In (a) the curve nearly coincides with its chord. Panel (b) multiplies their difference by $10^9$. At the midpoint the gap is about $9.062\times10^{-10}$. [Rational bounds](probe-chord.csv) give a positive gap at all 99 interior samples.
