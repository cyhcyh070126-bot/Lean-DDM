# Displacement probes under partial loss

[Matrix approximation](BlockTests.md) · [Interior corners](Corners.md) · [Interface iteration](LinearStep.md) · [Source comparisons](ScalingSources.md#frames-and-optimal-design-under-one-loss) · [Lean dependencies](Proofs.md)

A test of a subdomain reaction map uses prescribed interface displacements. If one displacement is poorly measured, how should a fixed test budget be distributed? Two questions lead to different designs. The first asks how strongly the observations constrain a fitted matrix of prescribed trace. The second asks how well the worst displacement direction is observed. The [joint problem](DualPrimal.lean#L12781) maximizes the first guarantee subject to a lower bound on the second.

## Observations and order of optimization

Let $W$ have columns $w_j\in\mathbb R^n$, with $n,r\ge1$ and $\sum_{j=1}^r\lVert w_j\rVert_2^2=1$. Fix strengths $s_j\ge1$. After the design is fixed, scenario $i$ multiplies column $i$ by $\sqrt{1-1/s_i}$ and leaves all other columns unchanged. The resulting block $W_i$ is measured at its reduced energy. Define

```math
\begin{aligned}
 Q &= WW^\top,\\[5pt]
 Q_i &= Q-\frac{w_iw_i^\top}{s_i},\\[7pt]
 G(W)&=\min_i\min_{R\in\mathcal R}
           \lVert R W_i\rVert_F^2,\\[7pt]
 D(W)&=\min_i\lambda_{\min}(Q_i).
\end{aligned}
```

Here $\mathcal R$ consists of real symmetric matrices of trace $n$. Equivalently $R=I-X$ for symmetric traceless $X$. The residual may depend on the damaged index, but within that scenario it acts on every column. The direction bound means that $\lVert W_i^\top u\rVert_2^2\ge D(W)\lVert u\rVert_2^2$ for every $u$ and every $i$. The A criterion maximizes $G$ and the E criterion maximizes $D$. The [linear step estimate](LinearStep.md) uses the latter and allows an arbitrary reaction discrepancy.

The same guarantees apply when a loss budget is split among columns. Replace the amplitude factor on column $i$ by $\sqrt{1-\theta_i/s_i}$, with $\theta_i\ge0$ and $\sum_i\theta_i\le1$. For fixed $R$ or fixed $u$, the squared observation is affine in $\theta$. Its values at the origin and at the single-loss vertices determine its minimum. The [trace test](DualPrimal.lean#L11259) and [directional test](DualPrimal.lean#L12528) therefore give the same thresholds. This budget allows one complete erasure only when the affected strength equals one.

## The fitted loss

For an invertible moment $Q$, put $H=Q^{-1}$. The unique fit and its exact remainder are

```math
\begin{aligned}
 R_*&=\frac{nH}{\mathrm{tr}(H)},\\[7pt]
 \lVert RW\rVert_F^2
 &=\frac{n^2}{\mathrm{tr}(H)}\\[3pt]
 &\quad+\lVert(R-R_*)W\rVert_F^2.
\end{aligned}
```

The cross term vanishes because $`R_*Q`$ is scalar and $`R-R_*`$ has zero trace. For a singular moment a unit null vector $v$ gives a residual $nvv^\top$ of zero loss. Lean proves the [gap identity](DualPrimal.lean#L9729), [uniqueness](DualPrimal.lean#L9753) and [singular case](DualPrimal.lean#L9645) directly in coordinates. Applying these results to $W_i$ gives $G_i=n^2/\mathrm{tr}(Q_i^{-1})$ in a nonsingular scenario.

Let $a_i=w_i^\top H w_i$ be the leverage, $p_i=\lVert w_i\rVert_2^2$ the probe energy and $b_i=\lVert H w_i\rVert_2^2$ the dual energy. They satisfy

```math
\begin{aligned}
 &0\le a_i\le1,\qquad \sum_i a_i=n,\\[5pt]
 &a_i^2\le b_i p_i,\qquad \sum_i p_i=1,\\[5pt]
 &\sum_i b_i=\mathrm{tr}(H).
\end{aligned}
```

For $a_i<s_i$, the [rank-one update](DualPrimal.lean#L9906) adds $b_i/(s_i-a_i)$ to the [inverse trace](DualPrimal.lean#L9884). The [criterion for a positive score](DualPrimal.lean#L9970) includes the singular boundary. Set $v=n^2/g-\sum_i b_i$ for a requested $g>0$. Then $G(W)\ge g$ exactly when $b_i\le v(s_i-a_i)$ for all $i$. Testing the directional bound at $H w_i$ gives the additional necessary inequality

```math
 d b_i\le a_i-\frac{a_i^2}{s_i}.
```

These [row conditions](DualPrimal.lean#L13677) are used to obtain an equivalent design problem. They need not characterize directional safety for an arbitrary fixed block.

## The separate optima

If $r<n$, or if $r=n$ and any $s_i=1$, an adversary can leave a singular block. Both best scores are then zero. Otherwise choose $q>1$ so that

```math
\begin{aligned}
 \ell_i&=\min(1,s_i/q),\qquad \sum_i\ell_i=n,\\[5pt]
 h_i&=\frac{\ell_i}{s_i-\ell_i}.
\end{aligned}
```

The [common profile](DualPrimal.lean#L11888) is well defined. When $r=n$, use $q=\min_i s_i$ for the tight-frame formula below. All admissible levels in this square case give the same $\ell_i=1$. A [Parseval frame](DualPrimal.lean#L11013) with $\sum_i v_iv_i^\top=I$ and $\lVert v_i\rVert_2^2=\ell_i$ exists. The construction uses finite plane rotations.

For the trace score choose $L_0>0$ and $y_i$ by the [scalar balance](DualPrimal.lean#L10187)

```math
\begin{aligned}
 y_i&=\max(1,L_0 h_i),\\[5pt]
 1&=\sum_i (s_i-\ell_i)(y_i^2-1),\\[5pt]
 S&=\sum_i\ell_i y_i .
\end{aligned}
```

The [trace optimum](DualPrimal.lean#L12635) and [directional optimum](DualPrimal.lean#L12688) have the following scores and squared probe lengths.

```math
\begin{aligned}
 G_A&=\frac{n^2}{S^2},\\[5pt]
 p_i^A&=\frac{\ell_i y_i}{S},\\[9pt]
 d_E&=\frac{1}{\sum_j\ell_j(1+h_j)},\\[5pt]
 p_i^E&=d_E\ell_i(1+h_i).
\end{aligned}
```

In either case take $w_i=\sqrt{p_i/\ell_i} v_i$. The energies are necessary at equality for [A](DualPrimal.lean#L10471) and [E](DualPrimal.lean#L10746). A [common optimizer](DualPrimal.lean#L12718) exists exactly when the two energy vectors agree. In the E construction every damaged block has a [direction attaining the floor](DualPrimal.lean#L11439).

The A estimate is quantitative. If $G(W)\ge g>0$, the [squared residual bound](DualPrimal.lean#L10080) is

```math
 \sum_i\lVert y_i H w_i-Sw_i\rVert_2^2
 \le \frac{n^2}{g}-S^2 .
```

Its right side vanishes at $G_A$. The [equality characterization](DualPrimal.lean#L10482) recovers the Parseval representation. For comparison, imposing $Q=I/n$ gives the [tight-frame optimum](DualPrimal.lean#L12390) $n(q-1)/(1+n(q-1))$. Without this restriction, $G_A$ is at most $(B-n)/(B-n+1)$ when $B=\sum_i s_i>n$. The [bound](DualPrimal.lean#L10125) allows real strengths. The [volume-sampling comparison](ScalingSources.md#integer-strengths) explains the same ceiling for integer strengths.

<p align="center">
  <a href="retention.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/retention-mobile.svg">
      <img src="retention.svg" width="1080" alt="In the plane all three curves coincide up to 16/7. The unrestricted score reaches 36/49 at x = 19/7. In four dimensions it reaches 400/529 at x = 23/12.">
    </picture>
  </a>
</p>

**Fig. 1. Tight and unrestricted frames.** The horizontal value is $x=s_1$. Panel (a) uses $s=(x,9/7,1)$. The unrestricted and tight scores coincide through $16/7$, then separate. The unrestricted score reaches $36/49$ at $19/7$. In (b), $s=(x,11/6,22/15,1,1)$ and the second plateau is $400/529$ from $23/12$ onward. The corresponding tight scores are $18/25$ and $44/59$. See the [planar](DualPrimal.lean#L12660) and [four-dimensional](DualPrimal.lean#L12676) formulas. $x$ is the parameter of the first probe.

<p align="center">
  <a href="allocation.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/allocation-mobile.svg">
      <img src="allocation.svg" width="1080" alt="The first probe takes half the energy at 16/7 in the plane, then its share falls to 3/7. In four dimensions the last two probes receive equal energy.">
    </picture>
  </a>
</p>

**Fig. 2. Energy allocation.** The two profiles are the same as above, over different parameter ranges. The first coordinate reaches its largest share in (a) when the leverage cap first binds. In (b), the two lowest-strength probes have equal shares. The [data](retention.csv) give the undamaged and damaged losses for 244 designs. $x$ is the parameter of the first probe.

## Redistribution of leverage

Write $F(d)=\max_{D(W)\ge d}G(W)$ under the same unit budget. Suppose the positive profile exists and $0\le d\le d_E$. The problem over unrestricted vectors has the [exact scalar form](DualPrimal.lean#L14116)

```math
\begin{aligned}
 F(d)&=\frac{n^2}{\min_{x,t} L(x,t)},\\[6pt]
 L(x,t)&=\sum_i\frac{\ell_i}{x_i}+t.
\end{aligned}
```

The constraints are

```math
\begin{aligned}
 &x_i>0,\qquad \sum_i\ell_i x_i=1,\\[5pt]
 &x_i\ge d(1+h_i),\qquad t x_i\ge h_i .
\end{aligned}
```

Here $x_i$ is a squared scale. Its energy contribution is $\ell_i x_i$. Above $d_E$ the [feasible set is empty](DualPrimal.lean#L15188).

**Necessity.** Normalize each triple $(a_i,p_i,b_i)$ by $s_i$. The moment inequality is a positive semidefinite constraint of order two. The trace ceiling is linear, and the directional inequality bounds a linear expression by a concave quadratic. All three survive mixtures in these normalized coordinates.

[Exchange portions of the strengths](DualPrimal.lean#L13265) using a nonnegative array $B$ with row and column sums $s$. The mixed leverage is prescribed by

```math
 \sum_j B_{ij}\frac{a_j}{s_j}=\ell_i.
```

To see the exchange, let $`\delta_i=(\ell_i-a_i)_+`$ and $`\sigma_j=(a_j-\ell_j)_+`$. Their common sum is $P$. For a deficit and a surplus, $a_i/s_i<1/q<a_j/s_j$. When $P>0$, transfer equal capacities in both directions,

```math
 B_{ij}=B_{ji}=
 \frac{\delta_i\sigma_j}{P(a_j/s_j-a_i/s_i)} .
```

The [capacity inequalities](DualPrimal.lean#L13187) leave nonnegative diagonal entries. If $P=0$ the diagonal coupling suffices. Applying the [same mixture](DualPrimal.lean#L13371) to the energies and dual energies preserves their [totals](DualPrimal.lean#L13338). A [second mixture](DualPrimal.lean#L13427) can make $p'_i/\ell_i$ constant on the unsaturated rows $\ell_i<1$.

Put $x_i=p'_i/\ell_i$. The mixed moment bound gives $b'_i\ge\ell_i/x_i$. Replacing $b'_i$ by that smaller quantity relaxes the required trace bound and preserves the directional inequality for $d\ge0$. This gives [scalar feasibility](DualPrimal.lean#L13714).

**Realization.** For a feasible surcharge $t>0$ the [optimal redistribution](DualPrimal.lean#L14067) has a common lower level $u>0$ chosen to exhaust the budget. This surcharge is feasible exactly when

```math
 \sum_i\ell_i\max(h_i/t,d(1+h_i))\le1.
```

The common level determines the scales.

```math
 x_i=\max\bigl(u,h_i/t,d(1+h_i)\bigr).
```

The [reciprocal tangent inequality](DualPrimal.lean#L14042) shows why clipping minimizes the cost at fixed $t$. All unsaturated rows have $h_i=1/(q-1)$, hence the same scale. Every unit-length vector in a Parseval frame is [orthogonal to the other columns](DualPrimal.lean#L10155). Therefore $Q$ for $w_i=\sqrt{x_i}v_i$ acts by $x_i$ on $v_i$. The resulting leverage and dual energy are $\ell_i$ and $\ell_i/x_i$. The [construction](DualPrimal.lean#L13649) attains both guarantees. Thus [one scalar search](DualPrimal.lean#L14130) suffices, with the inner level fixed by the budget up to equivalent choices on a plateau.

## Equality and stability

Set $f_i=d(1+h_i)$. A certificate consists of nonnegative $\gamma_i$ and a budget multiplier $\mu$ satisfying

```math
\begin{aligned}
 &\sum_i\ell_i\gamma_i=1,\\[5pt]
 &\gamma_i>0 \Longrightarrow h_i/x_i=t,\\[6pt]
 &c_i=1+\gamma_i h_i,\qquad
      c_i/x_i^2\le\mu,\\[5pt]
 &x_i>f_i \Longrightarrow c_i/x_i^2=\mu .
\end{aligned}
```

An [optimal pair and a certificate](DualPrimal.lean#L15195) exist for every $0\le d\le d_E$, including the endpoint. For any feasible competitor $(z,v)$, the [supported comparison](DualPrimal.lean#L13819) gives

```math
\begin{aligned}
 &L(z,v)-L(x,t)\\[4pt]
 &\quad\ge\sum_i\ell_i c_i
   \frac{(z_i-x_i)^2}{z_i x_i^2}.
\end{aligned}
```

Indeed, replace $v$ by the lower bound $\sum_i\ell_i\gamma_i h_i/z_i$. Expand each reciprocal about $x_i$. The linear term with coefficient $\mu$ cancels by the common budget, and the remaining linear terms are nonnegative on floor rows. Equality of prices forces [uniqueness of the scalar pair](DualPrimal.lean#L13837).

The stronger [rigidity result](DualPrimal.lean#L15358) applies to the original vectors. After one redistribution the scalar pair must be optimal and every mixed Cauchy inequality must be tight. For a contributing input $j$ to a mixed row $i$, the nonnegative defect is

```math
 \lVert w_j-x_i H w_j\rVert_2^2
   =p_j-2x_i a_j+x_i^2 b_j .
```

The [vanishing of its mixture](DualPrimal.lean#L15304) makes each contributing defect zero. An excess leverage $a_j>\ell_j$ would force both $x_i t>1/(q-1)$ and $x_i>dq/(q-1)$, contradicting the [scale bound](DualPrimal.lean#L15247). All leverages consequently equal their prescribed values. Reapplying the scalar equality argument without mixing gives $p_i=\ell_i x_i$ and $w_i=x_i H w_i$. The [full set of optimal blocks](DualPrimal.lean#L15451) consists of exactly the scaled Parseval frames above. Directions need not be unique.

## Determining the surcharge

For $0\le d<d_E$ write $f_i=d(1+h_i)$. For each $\theta\ge0$ the [continuous budget level](DualPrimal.lean#L14278) $u(\theta)>0$ satisfies

```math
\begin{aligned}
 y&=\theta u(\theta),\\[5pt]
 x_i&=\max(u(\theta),yh_i,f_i),\\[5pt]
 \sum_i\ell_i x_i&=1.
\end{aligned}
```

Define $C_i=\max(0,\theta^2 h_i-1/h_i)$. Form two sums, distinguished by the treatment of ties.

```math
\begin{aligned}
 S(\theta)&=\sum_{yh_i> f_i}\ell_i C_i,\\[6pt]
 W(\theta)&=\sum_{yh_i\ge f_i}\ell_i C_i.
\end{aligned}
```

At a positive parameter with $S\le1\le W$, allocate $C_i$ on strict rows, zero on excluded rows and a common fraction of capacity on tied rows, choosing the fraction so the weighted sum equals one. This gives a [certificate](DualPrimal.lean#L13973) with $t=1/y$ and $\mu=1/u^2$. The [existence proof](DualPrimal.lean#L14795) uses the openness of the sets $S>1$ and $W<1$. It allows jumps at ties. The [endpoint argument](DualPrimal.lean#L15161) treats $d=d_E$ separately.

Both sums are [nondecreasing](DualPrimal.lean#L14859). Start at $[0,T]$ with $S(T)>1$. At the midpoint $m$, keep the right half when $W(m)<1$, the left half when $S(m)>1$, and otherwise return $m$. After $k$ steps the [bisection bound](DualPrimal.lean#L14977) puts the midpoint within $T/2^{k+1}$ of a supporting parameter. The comparisons are exact. The bound concerns the parameter and gives no rounding-error estimate for a numerical implementation.

The parameter can range over an [interval](Corners.md#why-the-test-is-strict) even though the scales are unique.

## A planar tradeoff

For $s=(x,9/7,1)$ with $x\ge16/7$, choose the first axis perpendicular to the other two probes and give them energies $9(1-p)/16$ and $7(1-p)/16$. Take $0<p<1$ for the energy of the first probe. At $p=0$ or $p=1$ the block is singular and $G=D=0$. For $p\ge9/(7x+2)$ the last two scenarios attain the worst score. In this range

```math
\begin{aligned}
 G&=\frac4{1/p+16/(9(1-p))},\\[8pt]
 D&=\min\left(\frac{x-1}{x}p,\frac9{16}(1-p)\right).
\end{aligned}
```

<p align="center">
  <a href="direction.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/direction-mobile.svg">
      <img src="direction.svg" width="1080" alt="The first energy shares meet at 16/7 and 4. At 3 the E design raises the weakest squared response from 2/7 to 18/59.">
    </picture>
  </a>
</p>

**Fig. 3. Two objectives.** The first share maximizing the trace score is $\max(3/7,9/(7x+2))$. Maximizing the floor gives $9x/(25x-16)$. The allocations [coincide](DualPrimal.lean#L13116) at $16/7$ and $4$. The [paired data](direction.csv) include both profiles in the first figure. $x$ is the parameter of the first probe. The gain floor is the minimum squared gain.

For smaller $p$, replace the denominator of $G$ by $x/((x-1)p)+1/(1-p)$. The [constrained optimum](DualPrimal.lean#L13053) uses the projection of the trace-optimal share onto $[dx/(x-1),1-16d/9]$ for $0\le d\le d_E$. Along this path the displayed value is exact.

<p align="center">
  <a href="frontier.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/frontier-mobile.svg">
      <img src="frontier.svg" width="1080" alt="The A score falls slowly near the A optimum. At a first parameter of 3 the E design gains 6.78% in the weakest direction and costs 0.339% of the A score. At 5 the gain is 2.75% and the cost is 0.102%.">
    </picture>
  </a>
</p>

**Fig. 4. Cost of directional protection.** The vertical coordinate is $100(1-G/G_A)$, with $G_A=36/49$ in these panels. At $x=3$ a gain of 6.78% in $D$ costs 0.339% in $G$. At $x=5$ the changes are 2.75% and 0.102%. The [relative loss](DualPrimal.lean#L13132) on these paths is $(7p-3)^2/(9+7p)$. The [338 points](frontier.csv) use rational inputs including the endpoints. The abscissa gives the minimum squared gain. The ordinate measures the relative loss in the A score in percent.

The [corner test](Corners.md) treats the dependence on the required floor rather than only the efficient portion of a tradeoff curve.
