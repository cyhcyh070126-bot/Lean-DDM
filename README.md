<h1 align="center">Lean-DDM</h1>

<p align="center"><strong>Domain decomposition in Lean 4</strong><br>Schwarz iteration, interface preconditioning and field reconstruction</p>

When do small interface updates guarantee an accurate field? Lean-DDM [proves error bounds](docs/Proofs.md) for Schwarz and interface iterations and [tests them](#numerical-experiments) against global finite element (FE) solutions.

[Schwarz](#schwarz-iteration-and-interface-error-estimates) · [BDDC](#vertex-bddc-under-mesh-refinement) · [Probe design](#displacement-tests-under-partial-loss) · [Reconstruction](#optimal-reconstruction-after-two-parallel-updates) · [Learned reactions](#learned-and-exact-reactions) · [Reproduce the results](#reproduce-the-results)

<p align="center">
  <a href="docs/figures/proof-graph.svg?raw=1" title="Open the rotating graph">
    <picture>
      <source media="(prefers-reduced-motion: reduce) and (max-width: 680px)" srcset="docs/figures/proof-graph-mobile.png">
      <source media="(prefers-reduced-motion: reduce)" srcset="docs/figures/proof-graph.png">
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/proof-graph-mobile.svg">
      <img src="docs/figures/proof-graph.svg" width="1080" alt="A single Lean dependency graph with 30 labels. The graph rotates from a front view with the Poisson equation and Schur complement at the base, Schwarz methods in the middle and hybrid solvers at the top.">
    </picture>
  </a>
</p>
<p align="center"><em>The graph spans 218 Lean modules and 3,970 source locations. The dark path runs from Schur elimination to acceleration using past interface updates.</em></p>

<p align="center">
  <a href="Visualization/proof-graph.html?raw=1"><strong>Interactive graph</strong></a> &nbsp;·&nbsp;
  <a href="docs/figures/proof-graph.pdf?raw=1">Vector PDF</a> &nbsp;·&nbsp;
  <a href="Visualization/media/proof-graph.mp4?raw=1">Film · 60 fps</a> &nbsp;·&nbsp;
  <a href="Visualization/README.md#theory-labels">30&nbsp;theory&nbsp;labels</a> &nbsp;·&nbsp;
  <a href="docs/FIGURES.md">All figures</a>
</p>

The [figure book](docs/FigureBook.pdf?raw=1) contains 112 plates linked to their calculations. [Repository guide](docs/README.md) · [Proof index](docs/Foundations.md) · [Numerical results](docs/Results.md) · [Figure index](docs/FIGURES.md) · [Literature](docs/LiteratureSurvey.md)

| Test | Result |
|---|---|
| [Changing reactions](#changing-the-reaction-between-exchanges) | After twelve exchanges, the fixed step leaves **1/64** of the initial error norm. Alternating it with its transpose restores the initial error. [Optimal relaxation](#optimal-relaxation-for-changing-reactions) bounds the worst twelve-step ratio by **0.401**. |
| [Interface weights](#what-determines-the-best-bddc-weight) | At contrast 64, any scalar rule using only the diagonal blocks gives a condition number at least **16.50** times optimal on one of two systems. A matrix weight attains both optima. [Two-weight example](#two-diagonal-weights) |
| [Vertex BDDC](#vertex-bddc-under-mesh-refinement) | On reflected meshes with at least two intervals per edge and contrast 16, coefficient weighting lowers the condition number from **4.515625** to **1**. [BDDC and FETI-DP spectra](#spectra-of-bddc-and-feti-dp) |
| [Reconstruction](#optimal-reconstruction-after-two-parallel-updates) | On a heterogeneous grid, row-dependent cuts reduce the worst normalized error by **15.17%** relative to the best straight cut. |

<details>
<summary>Sharp thresholds, counterexamples and probe counts</summary>

With [bounded weights](#bounded-diagonal-weights), fixed and jump-dependent optima agree up to a half-width of **1/8**. The gap reaches **7/68** at **4/17**. [Near-axis asymptotics](#directions-near-a-coordinate-axis) locate the residual peak.

[Varying primal stiffness](#primal-stiffness-and-diagonal-averaging) gives a sharp ratio of $8-4\sqrt3$. The [worst direction](#direction-selection-near-a-tie) can jump. [Two tests](#two-tests-for-a-fixed-operator) recover the optimum, and [excess conditioning](#sensitivity-of-the-condition-number) bounds the weight error.

In a [symmetric matrix family](#how-many-test-vectors-are-necessary), any set of fewer than $n$ tests in dimension $n$ admits a perfect fit, yet the best fixed operator has error **1**. [Two counterexamples](References/Interfaces/BlockTests.md) specify the quantifiers.

Under partial loss, the optimal trace score has at most $n-1$ [interior corners](#how-many-corners-can-the-optimal-score-have) in dimension $n$, attainable for every probe count $r\ge n$. [Linear gain](#a-sharp-bound-for-a-linear-interface-step) · [Positive reactions](#positive-semidefinite-reactions) · [Nonsymmetric reactions](#a-sharp-threshold-without-symmetry) · [Cancellation](#cancellation-in-nested-iterations)

For a fixed planar reaction with nonnegative work and budget $c=4$, raising the second weight from 1 to 25 increases the [spectral threshold](#one-step-and-spectral-stability) from $1/4$ to $1/3$. In a [one-column example](#completing-a-dissipative-matrix), the minimum squared norm is 12 where the published formula gives 19.

</details>

**Why check forces?** In the [Poisson test](#learned-and-exact-reactions-on-the-same-mesh), both runs reached relative increments below $10^{-8}$ at step 27. Checking predictions against FE reactions reduced the force imbalance from **5.45%** to $1.40\times10^{-8}$.

<a id="the-model"></a>
<a id="what-is-proved"></a>
<a id="when-can-schwarz-iteration-stop"></a>

## Schwarz iteration and interface error estimates

Overlapping Schwarz exchanges Dirichlet data. Nonoverlapping Dirichlet–Neumann exchanges reaction forces and displacements.

<p align="center">
  <a href="docs/Results.md#the-model">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/first-exchange-mobile.svg">
      <img src="Experiments/Figures/first_exchange.svg" alt="A unit trace error falls to four ninths after two overlapping solves. On a split rod the raw update reverses the sign and doubles the error.">
    </picture>
  </a>
</p>

**Overlapping intervals (a).** On a length-2 domain with overlap $[4/5,6/5]$, affine Poisson errors contract by $2/3$ per transfer and $4/9$ per sweep.

**Coupled rods (b).** For stiffnesses 2 and 1, unit junction error gives reaction 2 and displacement $-2$. Relaxation weight $1/3$ cancels the error.

Let $U_n$ and $V_n$ be exact alternating Dirichlet iterates for Laplace’s equation on $[0,a]\times[0,H]$ and $[b,L]\times[0,H]$, with $0<b<a<L$, $H>0$ and compatible boundary data and initial trace. Given global solution $u$, let $E_n$ denote the larger local uniform error relative to $u$.

The trace change at $x=a$ is

```math
D_n=\sup_{0\le y\le H}
\bigl|U_{n+1}(a,y)-U_n(a,y)\bigr|.
```

With contraction factor $\rho=b(L-a)/[a(L-b)]$, the [a posteriori estimate](DDM/Stopping.lean#L34) for integers $k\ge 0$ is

```math
E_{n+k}\le \frac{\rho^k}{1-\rho}\,D_n.
```

At $k=0$, $D_n\le(1-\rho)\tau$ implies $E_n\le\tau$. This test needs the full trace at sweep $n+1$. Discrete sensors require a bound on variation between sites.

As overlap shrinks to an interior point, $\rho$ approaches one. For any fixed $n$ and $\varepsilon>0$, a [thin positive overlap](DDM/Thin.lean#L89) permits $D_n<\varepsilon$ with exchange-boundary midpoint error above $1-\varepsilon$.

Without overlap, [Schur elimination](DDM/Schur.lean#L101) reduces the FE system to a finite nonempty interface with stiffness matrices $N\succ 0$ and $D\succeq 0$.

If $\beta$ is the largest generalized eigenvalue of $(N+D,N)$, [relaxed Dirichlet–Neumann](DDM/SharpDN.lean#L269) converges from every initial trace exactly when

```math
0<\omega<\frac{2}{\beta}.
```

[Assembly](DDM/Interface.lean#L60) recovers the block equations from the interface fixed point.

For orthogonal [subspace corrections](https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Xu1992.pdf#page=7), the [Xu–Zikatanov identity](docs/Blueprint/XZ.md) relates the error operator norm to vector decomposition cost.

For a real H-matrix choose positive weights $w_i$ with maximum weighted off-diagonal row ratio $\mu<1$. Let $R$ bound the incoming weighted maximum error. On each selected row the output error $y$ of an [inexact solve](References/WeightedSchwarz.md) must satisfy

```math
\lvert (Ay)_i\rvert\le\varepsilon\,\lvert a_{ii}\rvert w_i R.
```

Assume each row belongs to at least one and at most $q$ patches. For $0<\theta q\le1$ and $\mu+\varepsilon<1$, additive and successive sweep errors relative to $R$ satisfy

```math
\begin{aligned}
q_{\mathrm{add}} &\le 1-\theta(1-\mu-\varepsilon),\\[0.75em]
q_{\mathrm{succ}} &\le \mu+\varepsilon.
\end{aligned}
```

At $\mu+\varepsilon=1$ a [two-site example](References/SchwarzEndpoint.lean#L74) passes every local test with nonzero error unchanged.

<p align="center">
  <a href="References/Figures/weighted.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/weighted-mobile.svg">
      <img src="References/Figures/weighted.svg" alt="Both the additive and multiplicative three-site examples preserve a constant error when the relative row allowance reaches 0.4.">
    </picture>
  </a>
</p>

**Three sites.** Two patches share the middle site. At $\mu=0.6$ both bounds reach one for $\varepsilon=0.4$.

<p align="center">
  <a href="References/Figures/weighted_proof.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/weighted-proof-mobile.svg">
      <img src="References/Figures/weighted_proof.svg" alt="The row and patch bounds lead to convergence for both sweep orders. The right branch shows a stationary error at the limiting residual.">
    </picture>
  </a>
</p>

**Proof dependencies.** The [19 weighted Schwarz theorems](References/ProofIndex.md#weightedrows) have 21 direct dependencies. The right branch proves sharpness.

<p align="center">
  <a href="References/Figures/increments.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/increments-mobile.svg">
      <img src="References/Figures/increments.svg" alt="A shrinking element hides a fixed trace error. A penalty on a fixed spring chain improves the residual bound only up to a strict ceiling.">
    </picture>
  </a>
</p>

**Mesh refinement (a).** As reciprocal element length $1/h$ grows, trace error stays at one while the $L^2$ norms of the displacement increments sum to $2\sqrt{h/3}$. A [fixed volume tolerance](References/FieldStop.md) loses trace control.

**Interface stiffness (b).** Raising curvature penalty $k$ in a [four-piece chain](References/SchurAudit.md) improves the sharp coefficient $s$ in $sE^2\le\lVert r\rVert_2^2$. It remains below $4-\sqrt{40/3}$.

### When does a patch have a unique solution?

Let $w_{ij}\ge0$ weight the directed edge from $i$ to $j$. Coupling to prescribed data contributes $d_i\ge0$. Pins satisfy $d_i>0$.

```math
(Au)_i=d_i u_i+\sum_j w_{ij}(u_i-u_j).
```

On finite patches, [invertibility](References/Columns/ColumnCut.lean#L1315) and [comparison](References/Columns/ColumnCut.lean#L1325) each hold exactly when every site reaches a pin along positive edges. Shortest distance gives the [least decreasing rank](References/Columns/ColumnCut.lean#L1255).

<p align="center">
  <a href="References/Interfaces/grounding.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/grounding-mobile.svg">
      <img src="References/Interfaces/grounding.svg" alt="Paths to the boundary on a grounded patch and a twelve-site component with no path to a pin">
    </picture>
  </a>
</p>

**Connectivity.** Squares mark unknowns. (a) Four edges connect the marked site to the boundary. (b) The isolated 12-site block’s indicator has [zero residual](References/Interfaces/README.md#grounding-on-a-patch). For continuous nondecreasing local reactions vanishing at zero, [reachability suffices](References/Columns/ColumnCut.lean#L1364) with nonnegative trace-supported loads bounded by pinned weights.

## Vertex BDDC under mesh refinement

Two reflected squares separate the effects of mesh refinement and averaging.

Take constant positive diffusivities $a$ (left) and $b$ (right), zero Dirichlet data on vertical outer sides and zero flux on horizontal sides. Reflected linear triangle meshes have $n$ intervals per side. Balancing domain decomposition by constraints (BDDC) shares endpoints while keeping interior trace nodes local in the auxiliary solve.

<p align="center">
  <a href="References/Interfaces/assembly.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/assembly-mobile.svg">
      <img src="References/Interfaces/assembly.svg" alt="Reflected grids and the two shared corners of a partially assembled interface">
    </picture>
  </a>
</p>

**Four intervals.** Two five-node traces share corners, reducing ten unknowns to eight. Condensing interiors gives the [assembled Schur form](References/Interfaces/DualPrimal.lean#L814)

```math
S_\Gamma=aS+bS=(a+b)S,
```

where reflection gives both squares the same unit-coefficient form $S$.

<p align="center">
  <a href="References/Interfaces/coarse.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/coarse-mobile.svg">
      <img src="References/Interfaces/coarse.svg" alt="Lower and upper minimum-energy vertex functions">
    </picture>
  </a>
</p>

**Vertex functions.** Corner values one (square) and zero uniquely determine the [minimum-energy extension](References/Interfaces/DualPrimal.lean#L838). The [coarse space](References/Interfaces/DualPrimal.lean#L564) has dimension two, its [corner-free complement](References/Interfaces/DualPrimal.lean#L567) dimension $n-1$.

Split $u=c+d$ into coarse $c$ and corner-free $d$. With left weight $t$ and right weight $1-t$, the [constrained solve](References/Interfaces/Mesh.md#the-constrained-solve) gives the preconditioned action $K_t$.

```math
K_tu=c+\gamma d.
```

The fine component scales by

```math
\gamma=(a+b)\left(\frac{t^2}{a}+\frac{(1-t)^2}{b}\right).
```

For $n\ge 2$, both eigenvalues occur, giving the [spectral condition number](References/Interfaces/DualPrimal.lean#L862)

```math
\kappa(K_t)=1+\frac{((a+b)t-a)^2}{ab}.
```

<p align="center">
  <a href="References/Interfaces/refinement.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/refinement-mobile.svg">
      <img src="References/Interfaces/refinement.svg" alt="Spectral conditioning for six mesh sizes and a sweep of averaging weights">
    </picture>
  </a>
</p>

**Refinement and contrast.** (a) Six meshes (2 to 64 intervals per side) illustrate the [refinement theorem](References/Interfaces/DualPrimal.lean#L868). Conditioning is independent of $n$ at fixed weight and coefficients. (b) Circles mark 41 equally spaced weights at $n=16$ and $b/a=16$. Across [101 comparisons](References/Interfaces/refinement.csv) the maximum absolute eigenvalue discrepancy was $3.70\times10^{-13}$.

<p align="center">
  <a href="References/Interfaces/correction.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/correction-mobile.svg">
      <img src="References/Interfaces/correction.svg" alt="Separate coarse and fine trace components and the result of applying two averaging rules">
    </picture>
  </a>
</p>

**One application.** At $a=1$ and $b=16$, equal weights preserve $c$ and scale $d$ by $289/64=4.515625$. The [coefficient weight](References/Interfaces/DualPrimal.lean#L644) $t=1/17$ gives $K_tu=u$ at all 17 nodes (green). Exact recovery uses proportional Schur forms. General partitions require averaging energy estimates.

<p align="center">
  <a href="References/Interfaces/weight_detail.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/weight-detail-mobile.svg">
      <img src="References/Interfaces/weight_detail.svg" alt="The two sampled weights nearest the minimum and the signed error along the interface">
    </picture>
  </a>
</p>

**Resolution (a).** The minimizer lies between the best of 41 samples, $t=0.05$, and its upper neighbor.

| Left weight | Spectral condition number |
|---|---:|
| Equal, $1/2$ | 4.515625 |
| Best sample, $1/20$ | 1.00140625 |
| Coefficient, $1/17$ | 1 |

**Nodal error (b).** Equal weights give [peak absolute error](References/Interfaces/Mesh.md#weight-resolution-and-nodal-error) $495/256$ with opposite signs at $1/4$ and $3/4$. Coefficient weighting is exact throughout.

[Derivation and sources](References/Interfaces/Mesh.md) · [Matrix calculations](References/Interfaces/mesh.py) · [Nodal values](References/Interfaces/correction.csv) · [Five vector figures](References/Interfaces/mesh.pdf?raw=1)

## What determines the best BDDC weight?

Beyond [proportional forms](#vertex-bddc-under-mesh-refinement), stiffness data determine the optimal weights. Choose left weight $t$ and right weight $1-t$ to minimize the preconditioned spectral condition number $\kappa(t)$.

**Material uncertainty.** Suppose reflected triangle pairs have positive coefficients with left-to-right ratios in $[l,u]$, $l>0$. The [unique minimax weight](References/Interfaces/DualPrimal.lean#L1542) and endpoint factors are

```math
\begin{aligned}
t_{\mathrm{rob}}&=\frac{\sqrt{lu}}{1+\sqrt{lu}},\\[7pt]
g(r,t)&=(1+r)\left(\frac{t^2}{r}+(1-t)^2\right).
\end{aligned}
```

<p align="center">
  <a href="References/Interfaces/envelope.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/envelope-mobile.svg">
      <img src="References/Interfaces/envelope.svg" width="1080" alt="The two proportional endpoint spectra cross at two thirds. A different weight minimizes the measured condition number for each mixed grid.">
    </picture>
  </a>
</p>

**Sharp at every resolution.** With right material fixed, the larger of $g(l,t)$ and $g(u,t)$ is worst over admissible left materials. For $l=1/4$ and $u=16$ they meet at $t=2/3$ with value $85/36$. [Seven mixed grids](References/Interfaces/contrast.csv) compare three averaging rules.

**Known interface.** For real symmetric positive definite trace forms $A$ and $B$, write $A[d]=d^\top A d$. For each nonzero admissible jump $d$, minimize $A[x]+B[y]$ under $x-y=d$ to obtain $J_d$, allowing shared primal values to vary. For any nonzero proper linear jump space $D$, the [single-jump theorem](References/Interfaces/DualPrimal.lean#L2283) gives

```math
\min_t\kappa(t)=
\max_{0\ne d\in D}
\frac{A[d]B[d]}{(A[d]+B[d])J_d}.
```

A maximizing $`d_*`$ determines $`t_*=A[d_*]/(A[d_*]+B[d_*])`$. The [derivation](References/Interfaces/Contrast.md#the-spectral-problem) bounds losses at other weights.

<p align="center">
  <a href="References/Interfaces/saddle.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/saddle-mobile.svg">
      <img src="References/Interfaces/saddle.svg" width="1080" alt="The even and odd jump quotients cross with opposite slopes. The stationary combination has its minimum at the crossing.">
    </picture>
  </a>
</p>

**Coincident worst modes.** For an [interface inclusion](References/Interfaces/Contrast.md#two-active-modes-on-a-p1-grid) (three intervals per side), optimal weights 0.88747 and 0.67067 occur at crossings of even and odd modes with opposite slopes. Their stationary combination ties. Soft-inclusion conditioning improves from **2.08696** (robust) to **1.02998** (optimal). [Rational energies](References/Interfaces/parity.csv) locate both crossings.

**Hidden couplings.** Two grounded four-variable trace networks share all four primal and dual diagonal blocks but differ in [coupling](References/Interfaces/Contrast.md#four-visible-blocks). For conductance ratio $p\ge1$, scalar rules using only these blocks incur [sharp relative cost](References/Interfaces/Contrast.md#the-price-of-a-common-weight)

```math
\min_t\max_{i\in\{0,1\}}
\frac{\kappa_i(t)}{\min_s\kappa_i(s)}
=\frac{(p+1)^2}{4p}.
```

<p align="center">
  <a href="References/Interfaces/price.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/price-mobile.svg">
      <img src="References/Interfaces/price.svg" width="1080" alt="Two networks prefer opposite weights. The cost of a common weight grows with the conductance ratio.">
    </picture>
  </a>
</p>

**Missing data.** At $p=4$ the optima are 0.2 and 0.8. Equal weights minimize worst relative cost. Circles in (b) mark [nine matrix tests](References/Interfaces/penalty.csv). Even with fixed primal constraints, [no uniform factor](References/Interfaces/DualPrimal.lean#L2934) holds across contrasts for such rules.

**Matrix weights.** For jump $d=x-y$ and restricted stiffness forms $A_D,B_D$, both rules return $x-w$. The [deluxe correction](References/Interfaces/Contrast.md#matrix-weights-on-the-same-data) solves on the jump space.

```math
\begin{aligned}
w_{\mathrm{scalar}}&=(1-t)d,\\[7pt]
(A_D+B_D)w_{\mathrm{deluxe}}&=B_Dd.
\end{aligned}
```

In finite dimensions, suppose energy ratios lie between $1/p$ and $p$ on a nonzero proper jump subspace. Equal averaging costs at most $(p+1)^2/(4p)$ times the optimal matrix condition number. This [bound](References/Interfaces/DualPrimal.lean#L3286) is [sharp](References/Interfaces/DualPrimal.lean#L3314) for scalar rules using four diagonal blocks. A [single matrix](References/Interfaces/DualPrimal.lean#L3356) using only dual blocks attains **65** on both networks at $p=64$.

<p align="center">
  <a href="References/Interfaces/deluxe.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/deluxe-mobile.svg">
      <img src="References/Interfaces/deluxe.svg" width="1080" alt="Two traces yield a jump and a correction. As the hidden couplings change, the optimal scalar weight moves from 0.2 to 0.8 while the matrix correction remains fixed.">
    </picture>
  </a>
</p>

**Scalar and matrix corrections.** (a,b) Jump operators. (c,d) At contrast four, [left coupling share](References/Interfaces/corrections.csv) changes only off-diagonal entries. Optimal condition numbers coincide at both endpoints. Equal coupling gives **1.66015625** (scalar) and **1.0625** (matrix). Panel (d) normalizes by the corresponding matrix value.

**Full information.** Varying $q,r$ independently from zero to four preserves all diagonal blocks. Matching the matrix optimum at $(4,0)$ and $(0,4)$ requires different scalars. Along $q=r$ the [optimal scalar](References/Interfaces/DualPrimal.lean#L3721) still costs $25/16$ times the matrix optimum.

<p align="center">
  <a href="References/Interfaces/links.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/links-mobile.svg">
      <img src="References/Interfaces/links.svg" width="1080" alt="Optimal weight and condition number ratio for independent left and right couplings. The white circle marks two equal strengths.">
    </picture>
  </a>
</p>

**Independent couplings.** (a) [Unique optimal scalar](References/Interfaces/DualPrimal.lean#L3866). (b) Its condition number relative to deluxe. Dashes trace $q+r=4$, the circle its [midpoint](References/Interfaces/DualPrimal.lean#L3730). The [formula](References/Interfaces/Contrast.md#independent-links) matches [1,681 assembled spectra](References/Interfaces/links.csv). Let $W_0$ map jumps to deluxe corrections. For $p\ge1$ fix dual blocks $\mathrm{diag}(p,1)$ and $\mathrm{diag}(1,p)$ with two primal coordinates. All positive definite completions give the [same relative cost](References/Interfaces/DualPrimal.lean#L3529) for equal weighting.

```math
\frac{\kappa(1/2)}{\kappa(W_0)}
=\frac{(p+1)^2}{4p}.
```

<a id="two-diagonal-weights"></a>

**Two weights.** Of [three coordinates](References/Interfaces/Contrast.md#two-diagonal-weights), two may jump and one is shared. Let $R$ be complementary energy divided by minimum input energy for jump $d$ and real diagonal weights $w=(s,t)$.

```math
\begin{aligned}
\min_w\max_{d\ne0} R(w,d)&=\frac74,\\[9pt]
\max_{d\ne0}\min_w R(w,d)&=\frac{28}{17}.
\end{aligned}
```

<p align="center">
  <a href="References/Interfaces/gap.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/gap-mobile.svg">
      <img src="References/Interfaces/gap.svg" width="1080" alt="Two fixed tests meet at a quotient of seven fourths. Every jump optimized separately has a lower quotient, even at the isolated axis values.">
    </picture>
  </a>
</p>

**Order of choices.** (a) On $s=t$, curves for $(1,1)$ and $(1,-1)$ cross at the [unique global optimum](References/Interfaces/DualPrimal.lean#L3960) $s=t=5/8$. (b) Weights adapt to direction (degrees). Filled dots indicate axis values, open circles excluded limits. The [strict gap](References/Interfaces/DualPrimal.lean#L4005) shows one real jump can underestimate fixed cost.

## Bounded diagonal weights

On the [same interface](References/Interfaces/Bounded.md#the-trace-problem), restrict weights to $I_h=[1/2-h,1/2+h]$, $h\ge0$. Then $h=0$ forces equal averaging and $h=1/2$ allows all convex combinations. For nonzero jump $d$ let $m_h(d)$ be the minimum fitted quotient.

```math
\begin{aligned}
 C(h)&=\min_{w\in I_h^2}\max_{d\ne0}R(w,d),\\[7pt]
 V(h)&=\max_{d\ne0}m_h(d).
\end{aligned}
```

The [minimum eigenvalue](References/Interfaces/DualPrimal.lean#L5085) is one. The [optimal condition number](References/Interfaces/DualPrimal.lean#L5001) $C(h)$ requires both weights to equal $1/2+\min(h,1/8)$. Fitting per jump gives lower bound $V(h)$ but may violate linearity.

<p align="center">
  <a href="References/Interfaces/bounded.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/bounded-mobile.svg">
      <img src="References/Interfaces/bounded.svg" width="1080" alt="The two values separate above one eighth. An interval of maximizing ratios at the first switch gives way to a single ratio that falls to zero at four seventeenths.">
    </picture>
  </a>
</p>

**One-jump certification.** (a) [Two thresholds](References/Interfaces/DualPrimal.lean#L4734). (b) $r$ is the smaller absolute jump component divided by the larger. At $h=1/8$, [ratios from one half to one](References/Interfaces/DualPrimal.lean#L4844) maximize the same-sign fit (vertical tie). From $4/17$ onward [only axes](References/Interfaces/DualPrimal.lean#L4850) maximize it.

| Half-width | Best fixed value | Worst fitted value | Maximizing ratio for the fit |
|---|---:|---:|---:|
| $0$ | $28/13$ | $28/13$ | $1$ |
| $1/8$ | $7/4$ | $7/4$ | $[1/2,1]$ |
| $3/16$ | $7/4$ | $1.68220702$ | $0.40404925$ |
| $4/17$ to $1/2$ | $7/4$ | $28/17$ | $0$ |

Decimals are rounded. A quadratic’s double root gives the [interior formula](References/Interfaces/Bounded.md#two-thresholds). [1,089 half-widths](References/Interfaces/bounded.csv) span both transitions. The [largest gap](References/Interfaces/DualPrimal.lean#L4716) is $7/4-28/17=7/68$.

## Directions near a coordinate axis

With unrestricted real weights giving $m_\infty$, take the difference $E_h=m_h-m_\infty$ before the supremum $S(h)=\sup_{d\ne0}E_h(d)$. For aligned jumps of positive ratio $r\le1$ set $a=4h$ and $`v_+=\max(0,v)`$.

```math
\begin{aligned}
 D(r)&=17(1+r^2)-8r,\\[6pt]
 E_h(1,r)&=\frac{7[(r-a)_+^2+(1-ar)_+^2]}{D(r)}.
\end{aligned}
```

<p align="center">
  <a href="References/Interfaces/excess.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/excess-mobile.svg">
      <img src="References/Interfaces/excess.svg" width="1080" alt="On the axis the excess is zero. Nearby it tends to seven seventeenths. The fixed-direction errors eventually vanish but their supremum does not.">
    </picture>
  </a>
</p>

**Axis discontinuity.** (a) The [open point](References/Interfaces/DualPrimal.lean#L5634) marks right limit $7/17$, the filled point $E_h(1,0)=0$. (b) Horizontal positions scale as $\sqrt h$ with ticks labeled $h$. The diamond marks $(17-\sqrt{273})/16$. From $h=1/17$ the [supremum](References/Interfaces/DualPrimal.lean#L5560) $7/17$ is unattained. For fixed positive ratios, excess [vanishes](References/Interfaces/DualPrimal.lean#L5272) at $h=1/(4r)$. [Three branches](References/Interfaces/Bounded.md#the-cost-of-restricting-a-fit) · [Data](References/Interfaces/excess.csv)

For $h\ge1/4$ positive excess requires $0<r<1/(4h)$. Rescale by $t=4hr$ and define $G_h(t)=E_h(1,t/(4h))$ and $H_h(t)=h[G_h(t)-g(t)]$. On $0<t\le1$ the [limit and first correction](References/Interfaces/DualPrimal.lean#L5830) are

```math
\begin{aligned}
 g(t)&=\frac{7(1-t)^2}{17},\\[6pt]
 c(t)&=\frac{14t(1-t)^2}{289}.
\end{aligned}
```

Set $g(0)=c(0)=0$. For $h\ge1$ the uniform bound includes the axis.

```math
 \left|G_h(t)-g(t)-\frac{c(t)}h\right|
 \le\frac{1}{500h^2}.
```

<p align="center">
  <a href="References/Interfaces/layer.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/layer-mobile.svg">
      <img src="References/Interfaces/layer.svg" width="1080" alt="A magnified interval reveals the limiting profile. The rescaled discrepancy approaches a cubic with a maximum at one third.">
    </picture>
  </a>
</p>

**Rescaled error.** (a) Inset compares finite profiles. (b) $H_h$ approaches $c$, with [limiting peak](References/Interfaces/DualPrimal.lean#L5859) $56/7803$ at $t=1/3$. Width means half-width $h$. Values above $1/2$ permit signed weights. [Derivation](References/Interfaces/Bounded.md#directions-near-an-axis) · [601 rescaled ratios](References/Interfaces/layer.csv)

<p align="center">
  <a href="References/Interfaces/finite.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/finite-mobile.svg">
      <img src="References/Interfaces/finite.svg" width="1080" alt="The unique maximizer at each finite half-width moves toward one third from below. Its displacement times the half-width approaches twenty-five over eight hundred sixteen.">
    </picture>
  </a>
</p>

**Peak location.** For $h\ge1$ the [unique maximizer](References/Interfaces/DualPrimal.lean#L6035) $t_h$ of $H_h$ lies strictly between zero and one third and [increases with width](References/Interfaces/DualPrimal.lean#L6138). At $h=1$, $t_h\approx0.295386$. The [leading shift](References/Interfaces/DualPrimal.lean#L6090) and [next term](References/Interfaces/DualPrimal.lean#L6207) satisfy

```math
\begin{aligned}
 s_h&=h(1/3-t_h),\\[6pt]
 \lim_{h\to\infty}s_h&=\frac{25}{816},\\[7pt]
 \lim_{h\to\infty} h\left(s_h-\frac{25}{816}\right)
 &=\frac{49771}{5992704}.
\end{aligned}
```

Logarithmic horizontal axes show the first 321 of [513 half-widths](References/Interfaces/finite.csv) through $h=32$. At $h=256$, $s_h\approx0.03066969$. The limit is $0.03063725$. For these matrices the [scaled shift](References/Interfaces/DualPrimal.lean#L6183) always exceeds its limit.

[Derivation and numerical checks](References/Interfaces/Bounded.md#peak-location-at-finite-width) · [Interface figures](References/Interfaces/scaling.pdf?raw=1) · [Source comparisons](References/Interfaces/ScalingSources.md)

## Primal stiffness and diagonal averaging

Change only the primal diagonal of each [trace matrix](References/Interfaces/Phases.md#elimination-of-the-primal-coordinate) from $14$ to $\tau/2$. Both remain positive definite for $\tau>16$. On the original energy scale let $C_\tau$ denote optimal fixed conditioning and $V_\tau$ the worst fitted quotient. The [derivation](References/Interfaces/Phases.md) cancels $(1+b)/3$.

The coupling $b$ determines two critical half-widths.

```math
\begin{aligned}
 b&=\frac{16}{3\tau-16},\\[8pt]
 h_1&=\begin{cases}
 \dfrac{b}{1+\sqrt{1-4b^2}}, & b<2/5,\\[7pt]
 1/4,& b\ge2/5,
 \end{cases}\\[9pt]
 h_2&=\min(b,1/4).
\end{aligned}
```

Both [optimal fixed weights](References/Interfaces/DualPrimal.lean#L7347) on the right trace equal $1/2+\min(h,h_1)$. For $b<2/5$ a gap [opens](References/Interfaces/DualPrimal.lean#L6569) above $h_1$ and [saturates](References/Interfaces/DualPrimal.lean#L8647) at $h_2$. For $b\ge2/5$ both values always agree.

<p align="center">
  <a href="References/Interfaces/phase.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/phase-mobile.svg">
      <img src="References/Interfaces/phase.svg" width="1080" alt="Thresholds in the half-width of the weight interval and the saturated difference between fixed and fitted values">
    </picture>
  </a>
</p>

**Sharp comparison.** (a) Black points recover $1/8$ and $4/17$ at $\tau=28$. (b) Saturated gap across [438 couplings](References/Interfaces/phase.csv). The family satisfies [sharp bounds](References/Interfaces/DualPrimal.lean#L8663)

```math
\begin{aligned}
 \frac{C_\tau}{V_\tau}&\le 8-4\sqrt3,\\[9pt]
 C_\tau-V_\tau&\le
  \frac{5}{12}(4-2\sqrt3)^2 .
\end{aligned}
```

Both attain equality exactly at $\tau=80/3$ and $h\ge1/4$. Maximum ratio and difference are approximately $1.07180$ and $0.11966$ respectively.

<p align="center">
  <a href="References/Interfaces/primal.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/primal-mobile.svg">
      <img src="References/Interfaces/primal.svg" width="1080" alt="Assembled eigenvalues versus primal stiffness and relative fitted energy versus component ratio">
    </picture>
  </a>
</p>

**Worst jump.** (a) Saturated values against log-scaled stiffness. Dots mark assembled eigenvalues. (b) $r$ is the smaller absolute jump component divided by the larger. [Curves](References/Interfaces/primal.csv) are normalized by their axis values. At $b=h=1/4$ all aligned ratios [tie for the maximum](References/Interfaces/DualPrimal.lean#L6714). At $b=1/4$ and $h=1/2$ only [the endpoints](References/Interfaces/DualPrimal.lean#L6719) do.

### Direction selection near a tie

Fix $0<r<1$, set $a=4h$ and increase $a$ toward one with $r<a<1$. Define

```math
 b_r(a)=
 \frac{a(1-r^2)+(1-a^2)r}
      {4-(3+a^2)r^2}.
```

This [coupling](References/Interfaces/DualPrimal.lean#L7416) keeps the unique maximizing ratio at $r$. All paths share an endpoint, ruling out [continuous selection](References/Interfaces/DualPrimal.lean#L7476) there.

<p align="center">
  <a href="References/Interfaces/fan.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/fan-mobile.svg">
      <img src="References/Interfaces/fan.svg" width="1080" alt="Parameter paths approach the same tie with four distinct prescribed worst ratios and a fifth limit along fixed coupling">
    </picture>
  </a>
</p>

**Four directions.** The dotted path fixes $b=1/4$ with [limiting ratio](References/Interfaces/DualPrimal.lean#L7592) $\sqrt6-2\approx0.44949$. The vertical segment marks the endpoint tie. [141 widths](References/Interfaces/fan.csv) include that limit. From $a<1$, the [rate formula](References/Interfaces/Phases.md#rate-of-approach) covers finite and infinite limiting rates.

### Two tests for a fixed operator

Common weights on [a mixture](References/Interfaces/DualPrimal.lean#L8082) of [at most two jumps](References/Interfaces/DualPrimal.lean#L8141) recover the fixed optimum. A strict gap [requires two independent real directions](References/Interfaces/DualPrimal.lean#L8047).

At $\tau=28$ and $h=1/4$, normalize each jump energy by its minimum input energy. Assign probabilities $p$ to $(1,1)$ and $1-p$ to $(1,-1)$. Minimizing over both weights gives the [mean quotient](References/Interfaces/DualPrimal.lean#L8241)

```math
 E(p)=\frac74-\frac{3(13-20p)^2}{52(13+8p)}.
```

<p align="center">
  <a href="References/Interfaces/mixed.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/mixed-mobile.svg">
      <img src="References/Interfaces/mixed.svg" width="1080" alt="Two individual jumps and their mean with common offsets, followed by the best mean for each probability">
    </picture>
  </a>
</p>

**Shared weights.** (a) Horizontal positions give four times either weight’s deviation from $1/2$. At $p=13/20$ both optimal right weights equal $5/8$. (b) Independent fits at [401 probabilities](References/Interfaces/mixed.csv) peak at $7/4$. The optimized mean $E(p)$ exceeds single-jump maximum $28/17$ [exactly for](References/Interfaces/DualPrimal.lean#L8394) $13/34<p<143/150$.

### Sensitivity of the condition number

Let $d$ be four times the larger absolute weight error. Set $z=4h_1$ and $\Delta=1+z^2-2bz$. For $0<b<2/5$ and $h>h_1$ every admissible pair has condition number $\kappa$ satisfying

```math
\begin{aligned}
 \kappa-C_\tau&\ge S d+T d^2,\\[7pt]
 S&=\frac{1+b}{3}\,\frac{2z(1-z^2)}{\Delta},\\[7pt]
 T&=\frac{1+b}{3}\,\frac{z^2}{\Delta}.
\end{aligned}
```

The [linear coefficient](References/Interfaces/DualPrimal.lean#L8539) is sharp. Excess condition number at most $\varepsilon$ bounds each weight error by $\varepsilon/(4S)$.

<p align="center">
  <a href="References/Interfaces/sharp.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/sharp-mobile.svg">
      <img src="References/Interfaces/sharp.svg" width="1080" alt="Sharp growth coefficient and the slope of the excess along a perturbation of the reference weights">
    </picture>
  </a>
</p>

**Linear growth.** (a) The [slope peaks](References/Interfaces/DualPrimal.lean#L8850) near [coupling](References/Interfaces/DualPrimal.lean#L8894) $0.271838$. The gap peaks at $1/4$. (b) Excess divided by $d$ along the [perturbation](References/Interfaces/Phases.md#sensitivity-of-a-fixed-operator) at $\tau=28$ gives [secant slopes](References/Interfaces/sharp.csv) approaching $7/23$ as $d$ tends to zero.

<p align="center">
  <a href="References/Interfaces/contact.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/contact-mobile.svg">
      <img src="References/Interfaces/contact.svg" width="1080" alt="The actual and predicted excess in condition number coincide at two distinct displacements">
    </picture>
  </a>
</p>

**Finite displacement.** At $\tau=208/9$ and $h=1/4$ decrease one offset from $2/3$, fixing the other. The [quadratic coefficient](References/Interfaces/DualPrimal.lean#L9091) $26/141$ is sharp for fixed $S$. At $d=7/24$ the condition number rises by $91/864$. Panel (b) magnifies the prediction error. [481 displacements](References/Interfaces/contact.csv) include both contacts.

**Vanishing displacement.** At [reference stiffness](References/Interfaces/Phases.md#sharp-curvature-at-the-reference-stiffness) $\tau=28$ let $d$ measure the larger absolute offset change from $s=t=1/2$. For $h>1/8$ the [sharp quadratic coefficient](References/Interfaces/DualPrimal.lean#L9189) at fixed slope $7/23$ is

```math
\begin{aligned}
 \kappa(s,t)&\ge\frac74+\frac7{23}d+T_{\ast}d^2,\\[8pt]
 T_{\ast}&=\frac{5075}{36501}.
\end{aligned}
```

A [varying test direction](References/Interfaces/DualPrimal.lean#L9122) improves $7/69$ by 37.05%. [Equality requires](References/Interfaces/DualPrimal.lean#L9179) $d=0$.

<p align="center">
  <a href="References/Interfaces/tilt.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/tilt-mobile.svg">
      <img src="References/Interfaces/tilt.svg" width="1080" alt="The curvature ratio tends to 5075/36501 from above. The gap on the tangent ray is bounded by a linear function of the displacement.">
    </picture>
  </a>
</p>

**Sharp limit.** For $h=1/4$ and $(s,t)=(1/2-d,1/2+7d/23)$, subtract $7/4+(7/23)d$ from the condition number and divide by $d^2$. (a) Open circle at the limit. (b) Positive excess above it and [upper bound](References/Interfaces/DualPrimal.lean#L9159) $7d/13$. [Data](References/Interfaces/tilt.csv) extend down to $2^{-40}$.

[Proofs and formulas](References/Interfaces/Phases.md) · [Source comparisons](References/Interfaces/ScalingSources.md#sharp-growth-of-the-fixed-quotient) · [Interface figures](References/Interfaces/scaling.pdf?raw=1)

## How many test vectors are necessary?

Approximate the identity by a real symmetric matrix $X$ with $\mathrm{tr}(X)=0$. For $r$ inputs $w_j$ of unit total squared norm, define

```math
 F_r(X,w)=\sum_{j=1}^r\|(I-X)w_j\|_2^2 .
```

Fit one matrix after seeing all $r$ inputs or fix it beforehand. In dimension $n$, [the two orders](References/Interfaces/BlockTests.md) give

```math
\begin{aligned}
 \max_w\min_X F_r(X,w)
    &=\begin{cases}
       0,&1\le r<n,\\[4pt]
       1,&r\ge n,
      \end{cases}\\[10pt]
 \min_X\max_w F_r(X,w)&=1\qquad(r\ge1).
\end{aligned}
```

For $r<n$, take a [unit vector](References/Interfaces/DualPrimal.lean#L9432) $v$ orthogonal to all inputs. Then $I-X=nvv^\top$ annihilates them. The [normalized coordinate frame](References/Interfaces/DualPrimal.lean#L9505) forces squared loss at least one, attained by the zero matrix. For $r>n$, append zeros or use a [normalized tight frame](References/Interfaces/DualPrimal.lean#L9763).

<p align="center">
  <a href="References/Interfaces/blocktest.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/blocktest-mobile.svg">
      <img src="References/Interfaces/blocktest.svg" width="1080" alt="Separate fits follow a circle in the coefficient plane. For dimension n, the matrix of optimal losses first reaches one at n inputs.">
    </picture>
  </a>
</p>

**Exact fits.** (a) For input $(\cos\theta,\sin\theta)$ at abscissa $\theta/\pi$, entries $\cos(2\theta)$ and $\sin(2\theta)$ specify a matrix fixing that input. (b) The [36 normalized coordinate tests](References/Interfaces/blocktest.csv) show how two probes can miss the full fixed error in dimension three.

For [one input in dimension two](References/Interfaces/DualPrimal.lean#L9398), the two-dimensional approximation space gives 0 and 1, contradicting Faber, Liesen and Tichý’s (2026) [Conjecture 23](https://depositonce.tu-berlin.de/bitstreams/f1c1a6dd-068c-40e8-a7dd-19bf270155bd/download#page=23) for real matrices. The pair appears in [Ambrozie, Kuzma and Müller, Example 3.1](https://www.imar.ro/~purice/Inst/2013/CAmbrozie/proc10184.pdf#page=7). [Two inputs in dimension three](References/Interfaces/DualPrimal.lean#L9524) contradict the unrestricted two-copy equality in [Theorem 24, (4.3)](https://depositonce.tu-berlin.de/bitstreams/f1c1a6dd-068c-40e8-a7dd-19bf270155bd/download#page=24). Both gaps survive square roots. GMRES uses more structured polynomial spaces.

[Proof](References/Interfaces/BlockTests.md) · [Published statements](References/Interfaces/ScalingSources.md#two-real-tests-in-matrix-approximation)

## Displacement tests under partial loss

Test the reaction on $r$ displacements in $\mathbb R^n$ with $\sum_i\lVert w_i\rVert_2^2=1$. In scenario $i$, only probe $i$ loses energy, a fraction $1/s_i$ with $s_i\ge1$. For the attenuated block $W_i$ and moment $Q_i=W_i W_i^\top$, fit one residual $R$.

```math
\begin{aligned}
Q_i&=\sum_j w_jw_j^\top-\frac{w_iw_i^\top}{s_i},\\[9pt]
G_i&=\min_{R=R^\top, \mathrm{tr}R=n}
       \lVert R W_i\rVert_F^2 .
\end{aligned}
```

The [minimum](References/Interfaces/DualPrimal.lean#L9724) $G_i$ equals $n^2/\mathrm{tr}(Q_i^{-1})$ for invertible moments and [zero](References/Interfaces/DualPrimal.lean#L9645) otherwise. Criterion A maximizes $G=\min_i G_i$ to expose prescribed-trace errors. Criterion E maximizes the weakest squared response $D=\min_i\lambda_{\min}(Q_i)$, controlling **any fixed linear reaction error**, even nonsymmetric ones.

<p align="center">
  <a href="References/Interfaces/retention.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/retention-mobile.svg">
      <img src="References/Interfaces/retention.svg" width="1080" alt="In the plane all three curves coincide up to 16/7. The unrestricted score reaches 36/49 at x = 19/7. In four dimensions it reaches 400/529 at x = 23/12.">
    </picture>
  </a>
</p>

**Unequal losses.** Vary $x=s_1$ horizontally in (a) $(x,9/7,1)$ and (b) $(x,11/6,22/15,1,1)$. The dashed curves impose $\sum_i w_iw_i^\top=I/n$. Unrestricted scores eventually exceed them by 2.04% [in the plane](References/Interfaces/DualPrimal.lean#L12660) and 1.39% [in four dimensions](References/Interfaces/DualPrimal.lean#L12676). The upper bound is $(B-n)/(B-n+1)$ for $B=\sum_i s_i$.

<p align="center">
  <a href="References/Interfaces/allocation.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/allocation-mobile.svg">
      <img src="References/Interfaces/allocation.svg" width="1080" alt="The first probe takes half the energy at 16/7 in the plane, then its share falls to 3/7. In four dimensions the last two probes receive equal energy.">
    </picture>
  </a>
</p>

**Optimal squared lengths.** (a) The first share peaks at $1/2$ for $x=16/7$, then falls to $3/7$ at $x=19/7$. (b) The last two coincide. [244 allocations](References/Interfaces/retention.csv) cover 930 scenarios. [Designs and equality conditions](References/Interfaces/ProbeDesign.md)

### The cost of protecting the weakest direction

For $x\ge16/7$ in the plane, probes two and three lie perpendicular to the first and split energy $9:7$. The optimal first shares are

```math
\begin{aligned}
 p_A&=\max\left(\frac37,\frac{9}{7x+2}\right),\\[8pt]
 p_E&=\frac{9x}{25x-16}.
\end{aligned}
```

<p align="center">
  <a href="References/Interfaces/direction.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/direction-mobile.svg">
      <img src="References/Interfaces/direction.svg" width="1080" alt="The first energy shares meet at 16/7 and 4. At 3 the E design raises the weakest squared response from 2/7 to 18/59.">
    </picture>
  </a>
</p>

At $x=3$, increasing the first share from $3/7$ to $27/59$ raises $D$ from $2/7$ to $18/59$ and lowers $G$ from $36/49$ to $216/295$. Both criteria [agree](References/Interfaces/DualPrimal.lean#L13116) at $x=16/7$ and $x=4$. [Paired tests](References/Interfaces/direction.csv) cover 481 planar and 435 four-dimensional cases.

For $D\ge d$, [optimize the first share](References/Interfaces/DualPrimal.lean#L13053) by projecting $p_A$ onto this interval if nonempty.

```math
 \frac{dx}{x-1}\le p\le 1-\frac{16d}{9}.
```

<p align="center">
  <a href="References/Interfaces/frontier.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/frontier-mobile.svg">
      <img src="References/Interfaces/frontier.svg" width="1080" alt="The A score falls slowly near the A optimum. At a first parameter of 3 the E design gains 6.78% in the weakest direction and costs 0.339% of the A score. At 5 the gain is 2.75% and the cost is 0.102%.">
    </picture>
  </a>
</p>

**Planar tradeoff.** Both panels plot $100(1-G/G_A)$ vertically with $G_A=36/49$ across [338 points from A to E](References/Interfaces/frontier.csv). At $x=3$, gaining 6.78% in weakest response costs 0.339% in score. At $x=5$, a smaller first share gains 2.75% for 0.102%.

### How many corners can the optimal score have?

Let $F(d)$ be the maximum of $G$ subject to $D\ge d$. An interior corner admits two distinct upper supporting lines at a positive floor below the feasibility limit. Active constraints can change without a slope jump.

<p align="center">
  <a href="References/Interfaces/switches.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/switches-mobile.svg">
      <img src="References/Interfaces/switches.svg" width="1080" alt="The optimal score stays at 81/289 until the first threshold, then falls to about 0.25664. The second scenario's multiplier drops from 36/91 to zero while the third rises from 55/91 to one.">
    </picture>
  </a>
</p>

**Three probes in three dimensions.** For $s=(2,103/91,100/91)$, [four branches](References/Interfaces/DualPrimal.lean#L14527) meet at $72/1751$, $180/4223$ and $36/829$. At the middle tie between scenarios 2 and 3, the second weight vanishes. [Adjacent differences](References/Interfaces/DualPrimal.lean#L14552) vanish quadratically. [193 samples](References/Interfaces/switches.csv) include all three transitions.

**Sharp bound.** Dimension $n$ permits [at most](References/Interfaces/DualPrimal.lean#L16972) $n-1$ interior corners, [attained](References/Interfaces/DualPrimal.lean#L17517) for every $r\ge n$. For arbitrary real directions allowing positive scores, the [scalar reduction](References/Interfaces/DualPrimal.lean#L14116) clips leverage to $\ell_i=\min(1,s_i/q)$ with $q>1$ and $\sum_i\ell_i=n$. Set $h_i=\ell_i/(s_i-\ell_i)$. Only nonmaximal values $k$ among the $h_i$ can give corners, at floors

```math
\begin{aligned}
A_k&=1+1/k,\\[5pt]
d_k&=\frac{1}{\sum_i\ell_i\max(1+h_i,A_kh_i)}.
\end{aligned}
```

The [corner test](References/Interfaces/Corners.md#the-finite-test) uses two sums over $h_i>k$.

<p align="center">
  <a href="References/Interfaces/corners.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/corners-mobile.svg">
      <img src="References/Interfaces/corners.svg" width="1080" alt="The relative loss in trace score has five corners. The first slope jump is about 0.052 and the fifth is about 0.827 in percentage points per unit of normalized gain.">
    </picture>
  </a>
</p>

**Five corners in six dimensions.** For $h_i=24,\ldots,29$ and $s_i=1+1/h_i$, the first corner $d_1=8/1325$ and ceiling $d_E=1/165$ differ by $1/43725$. With horizontal coordinate $\xi=(d-d_1)/(d_E-d_1)$, loss $100(1-F(d)/F(d_1))$ reaches 0.25004%. Panel (b) plots slopes in $\xi$ on a square-root scale with actual slope labels. Open circles and filled squares mark [left and right limits](References/Interfaces/corners.csv) at [five levels](References/Interfaces/DualPrimal.lean#L17042).

### Allocating energy to protect an interface iteration

For $n$ probes in $n$ dimensions with unit total squared length, a single partial loss favors [different allocations](References/Interfaces/Allocation.md) for two quarter-step margins. The contraction margin measures the least squared response cost permitting gain of at least one. The spectral margin uses eigenvalue modulus instead.

Let $k$ and $\ell$ be the two smallest divisors of squared response, with $k<\ell$. Under [these bounds](References/Interfaces/Allocation.md#measurements-and-failure-costs), contraction optimizers have orthogonal probes. When affected individually, the first retains energy $u$ and each other probe $v$. Let $f(g)$ denote the [contraction failure cost](References/Interfaces/Allocation.md#optimal-allocation) for an orthogonal pair of squared lengths $1$ and $g$. Then $\tau=u/v$ uniquely solves

```math
 \tau f(\ell/\tau)=f(k\tau),
 \qquad \frac34<\tau<1.
```

As the spectral requirement tightens, the optimal ratio rises to one, where equal retained energies maximize the spectral margin.

<p align="center">
  <a href="References/Interfaces/optimal-probes.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/optimal-probes-mobile.svg">
      <img src="References/Interfaces/optimal-probes.svg" width="1080" alt="With six probes the best contraction margin occurs at a ratio of 0.998776. The improvement and the spectral cost both decrease across the sampled dimensions.">
    </picture>
  </a>
</p>

**[Six probes](References/Interfaces/Allocation.md#optimal-allocation).** Divide one squared response per trial by its entry in $(25,26,27,28,29,30)$. Relative to equal retained energies, the contraction margin rises **0.014895%** and the spectral margin falls **0.103895%**. Panel (b) plots percentage changes on a logarithmic vertical scale for $4n+1,\ldots,5n$ across [ten dimensions](References/Interfaces/balance_examples.csv).

<p align="center">
  <a href="References/Interfaces/probe-chord.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/probe-chord-mobile.svg">
      <img src="References/Interfaces/probe-chord.svg" width="1080" alt="The best contraction margin decreases as the required spectral margin rises. Subtracting the chord reveals a positive gap of about nine ten-billionths at the midpoint.">
    </picture>
  </a>
</p>

**[Strict concavity](References/Interfaces/Allocation.md#the-spectral-endpoint-and-the-shape-of-the-frontier).** The best contraction margin nearly follows its chord as the spectral requirement rises (a). Panel (b) magnifies the gap by $10^9$. The midpoint gap is about $9.062\times10^{-10}$. [Rational bounds](References/Interfaces/probe-chord.csv) certify positivity at all 99 interior samples.

## Spectra of BDDC and FETI-DP

$T$ embeds assembled traces into the energy space, $L$ averages copies, $M$ measures jumps and $S$ lifts them. Assume $LT=I$, $MS=I$ and $TL+SM=I$. In [finite dimensions](References/Interfaces/README.md#setting), local adjoints use the energy inner product. The preconditioned operators are

```math
\begin{aligned}
K_p &= LL^{\ast}T^{\ast}T,\\[6pt]
K_d &= S^{\ast}SMM^{\ast}.
\end{aligned}
```

Algebraic multiplicities $m_p(\lambda)$ and $m_d(\lambda)$ [agree](References/Interfaces/DualPrimal.lean#L311) for real roots [except at one](References/Interfaces/DualPrimal.lean#L318).

```math
m_p(\lambda)=m_d(\lambda)\qquad(\lambda\ne1).
```

```math
m_p(1)-m_d(1)=\dim U-\dim W,
```

where $U$ and $W$ denote assembled and multiplier spaces. [Three copies of one scalar](References/Interfaces/README.md#three-copies-of-a-shared-scalar) with two independent jumps give unit multiplicities one and two.

<p align="center">
  <a href="References/Interfaces/spectra.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/spectra-mobile.svg">
      <img src="References/Interfaces/spectra.svg" alt="Shared roots at matched projections and the effect of changing the dual weight">
    </picture>
  </a>
</p>

**Dual lift.** (a) Nonunit eigenvalues coincide at all 32 stiffness ratios. Dashes mark the extra primal unit root. (b) At ratio eight with fixed averaging, only the midpoint lift preserves complementarity. An [exact test](References/Interfaces/README.md#a-pair-of-local-interface-matrices) compares polynomial coefficients. For general partitions the averaging map’s energy norm bounds the spectrum via the projection estimate.

## Optimal reconstruction after two parallel updates

With two subdomains, two parallel restricted additive Schwarz (RAS) exchanges return trace errors to their original interface. Let $T$ be the one-step error map and $P$ the [product of interface map norms](References/TwoPass.md). In finite dimensions,

```math
\rho(T^2)\le P,\qquad \rho(T)\le\sqrt{P}.
```

[Gander, Loisel and Szyld (2012), Theorem 3.2](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9) use powers of $T^2$. The [four-node Poisson example](References/PoissonFour.lean#L48) distinguishes updates from pairs.

<p align="center">
  <a href="References/Figures/parallel.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/parallel-mobile.svg">
      <img src="References/Figures/parallel.svg" alt="The peak of a four-point error falls from one to one quarter to one sixteenth. The dashed curve predicts twice the actual number of error halvings.">
    </picture>
  </a>
</p>

**Error decay.** $(1,2,2,1)$ scales by $1/4$ per update and $1/16$ per pair.

In the overlap, interior errors can decay more slowly than trace errors during the first pair.

<p align="center">
  <a href="References/Figures/retained.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/retained-mobile.svg">
      <img src="References/Figures/retained.svg" alt="The first pair scales both exchanged errors by one tenth. At site 5 it scales the error by one quarter. After the first reconstruction every site follows the one-tenth law.">
    </picture>
  </a>
</p>

**Trace and interior.** (a) Two updates reduce unit interior errors to 0.10 at nodes 2 and 8 and 0.25 at node 5. (b) Starting one update later, rescaled profiles agree by [the identity](References/TwoPass.md#a-check-using-the-discrete-residual) $T^3=T/10$.

### Where to join two local solutions

On a uniform Poisson grid with $L$ intervals and integer endpoints $0<b<a<L$, solve Dirichlet problems on $[0,a]$ and $[b,L]$ in parallel.

An integer cut $b\le m<a$ keeps left values through $m$ and right values from $m+1$. For one-step error operator $T_m$ and $s=L-a$, the two-step gain $G(m)=\lVert T_m^2\rVert_\infty$ satisfies

```math
G(m)=\frac{\max\{sm,b(L-m-1)\}}{a(L-b)}.
```

As $m$ increases, the left term grows and the right shrinks.

Let $\mathcal M$ collect cuts minimizing $G$. For $D=s+b$, divide $bL$ by $D$, obtaining $bL=kD+r$ with $0\le r<D$. [Comparing neighbors](References/TwoPass.md#a-direct-integer-formula) gives

```math
\mathcal M
=\begin{cases}
\{k\}, & r>0,\\[0.55em]
\{k-1,k\}, & r=0.
\end{cases}
```

<p align="center">
  <a href="References/Figures/cuts.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/cuts-mobile.svg">
      <img src="References/Figures/cuts.svg" alt="The dashed line marks the crossing. Rings mark the optimal integer cuts at 3 and 4 in (a) and at 1 and 2 in (b).">
    </picture>
  </a>
</p>

**Both examples have two minimizers.** (a) Moving from 5 to 4 lowers peak error from 0.25 to 0.20 at trace factor 0.10. (b) The better central cut still costs 1.5 times the minimum. [Independent stencil check](References/check_stencil.py) · [715 cuts](References/Figures/cuts.csv)

Compare admissible integers bracketing $x=b(L-1)/D$. In [one example](References/TwoPass.md#a-counterexample-to-rounding) with $(L,a,b)=(12,6,1)$, $11/7$ rounds to 2, yet $G(1)=5/33$ and $G(2)=2/11$.

Only the first pair matters here. After reconstruction, the [cubic identity](References/OptimalCut.lean#L306) gives every cut the same two-step factor.

<p align="center">
  <a href="References/Figures/cut_proof.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/cut-proof-mobile.svg">
      <img src="References/Figures/cut_proof.svg" alt="The norm estimates and the integer comparison determine the optimal cuts. Arrows show direct proof references.">
    </picture>
  </a>
</p>

**OptimalCut.** The diagram shows 16 of 23 theorems and 21 direct references. [Assembly](References/OptimalCut.lean#L287) derives the operator from both local residual equations.

[Derivation](References/TwoPass.md#where-to-join-the-reconstructed-fields) · [Diagram PDF](References/Figures/cut_proof.pdf?raw=1) · [Proof inputs](References/cut_graph.csv)

### Unequal edge resistances

For $N$ edges with $r_e>0$ and exchange nodes $0<b<a<N$, cumulative resistance $X_i$ through node $i$ is

```math
X_0=0,\qquad X_i=\sum_{e=0}^{i-1}r_e.
```

Total resistance is $D=X_N$, with exterior resistances $p=X_b$ and $r=D-X_a$.

For $b\le m<a$ the [two-step gain](References/Columns/ColumnCut.lean#L650) is

```math
G(m)=\frac{\max\{rX_m,p(D-X_{m+1})\}}{X_a(D-p)}.
```

Shifting the cut one step changes one node’s contribution. Its two values coincide at $rY=p(D-Y)$, giving the target

```math
Y=\frac{pD}{p+r}=\frac{X_bX_N}{X_N-X_a+X_b}.
```

[Optimal intervals](References/Columns/ColumnCut.lean#L714) contain the target.

```math
m\in\mathcal M
\quad\Longleftrightarrow\quad
X_m\le Y\le X_{m+1}.
```

Only a nodal target gives two adjacent minimizers.

<p align="center">
  <a href="References/Columns/graded.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/graded-mobile.svg">
      <img src="References/Columns/graded.svg" alt="A graded chain with the resistance target and the six exact gains">
    </picture>
  </a>
</p>

**[Graded chain](References/Columns/ColumnCut.md#a-chain-with-unequal-resistances).** Since $Y=19/2$ lies between $X_4=8$ and $X_5=10$, cut 4 alone minimizes error. Uniform-grid cuts 5 and 6 exceed this minimum by 11.1% and 33.3%.

### Straight cuts on a finite grid

On a finite nonempty grid, $c_i$ locates node $i$ by column. Left map $P$ reads only column $a$, right map $Q$ only $b$, with $b<a$. A cut $b\le m<a$ retains left values through $m$ and right values thereafter.

Fix reference $z$ and nonempty componentwise box $\ell\le u\le h$. For either composition $F$, measure the worst deviation of $F_i(u)$ at node $i$.

```math
E_i(F)=\sup_{\ell\le u\le h}\bigl|F_i(u)-z_i\bigr|.
```

Two parallel updates give left and right errors

```math
\begin{aligned}
L_i &= E_i(P\circ Q),\\[6pt]
R_i &= E_i(Q\circ P).
\end{aligned}
```

Assume finite suprema throughout. Let $A_i$ track peak left error through column $c_i$.

```math
A_i=\max_{j:\,c_j\le c_i}L_j.
```

Mark $c_i<a$ whenever some node there satisfies $R_i>A_i$. Let $\mathcal C$ collect marked columns.

A [straight cut](References/Columns/ColumnCut.lean#L532) minimizing peak error is

```math
m^\star=\max\bigl(\{b\}\cup\mathcal C\bigr).
```

Without marks beyond $b$, choose $b$.

<p align="center">
  <a href="References/Columns/straight.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/straight-mobile.svg">
      <img src="References/Columns/straight.svg" alt="Same scale for the straight and row-dependent reconstructions, with exchange columns in blue">
    </picture>
  </a>
</p>

**Row-dependent cuts.** On a heterogeneous $15\times9$ interior grid at unit radius, straight cut 9 minimizes peak error at 0.05520. [Individual row cuts](References/Columns/ColumnCut.lean#L555) reduce it by 15.17% to 0.04683 with no boundary-length penalty. [Independent calculations](References/Columns/matrix.py) reproduce row choices and [ten straight-cut gains](References/Columns/limits.svg).

### How far must the cut move between rows?

Allowing one column of movement per row lowers two-step gain from 0.05520 to 0.05322. Two columns attain the unrestricted 0.04683.

<p align="center">
  <a href="References/Columns/movement.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/movement-mobile.svg">
      <img src="References/Columns/movement.svg" alt="Minimum linear gain for three step allowances and smallest allowance attaining the independent-row optimum at eleven input radii">
    </picture>
  </a>
</p>

**Movement limits.** (a) The horizontal axis bounds movement between rows. (b) For the cubic reaction below, the vertical axis gives the least bound preserving optimality at each sampled radius. [Rational checks](References/Columns/movement.py) compare formula and path calculations at both endpoints of [120 gain intervals](References/Columns/movement.csv).

End the left solution at column $t_p$ in row $p$. For allowance $s$, require $b\le t_p<a$ and $|t_p-t_q|\le s|p-q|$. If the right error at $i$ exceeds $v$, row $r_i$ must reach $c_i$. In row $q$ the [smallest candidate](References/Columns/ColumnCut.lean#L827) is

```math
t_q(v)=\max\bigl(\{b\}\cup B_q(v)\bigr),
```

where forced left choices impose

```math
B_q(v)=\{c_i-s|r_i-q|:R_i>v\}.
```

If this cut breaches the boundary or error limit, none works. Incompatible site pairs determine the [exact optimum](References/Columns/Corridor.md) for any fixed positive number of simultaneous updates. Solvers read only their exchange columns. Fix the schedule before choosing the initial field. [Absolute site score errors](References/Columns/ColumnCut.lean#L1148) bounded by $\varepsilon$ cost at most $2\varepsilon$ above optimum, [sharp for general tables](References/Columns/ColumnCut.lean#L1189).

### Evaluating the error at the corners of the box

If $P$ and $Q$ preserve componentwise order, either composition $F$ satisfies

```math
F_i(\ell)\le F_i(u)\le F_i(h).
```

Both endpoints are attainable, giving [peak error](References/Columns/ColumnCut.lean#L177) at $i$.

```math
E_i(F)=\max\!\{z_i-F_i(\ell),F_i(h)-z_i\}.
```

[Existence and comparison](References/Columns/ColumnCut.lean#L443) require sign, grounding, continuity and boundary-weight conditions. [Signed transfers](References/Columns/ColumnCut.lean#L475) can invalidate the formula.

A cubic reaction acts on the first six columns.

<p align="center">
  <a href="References/Columns/reacting.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/reacting-mobile.svg">
      <img src="References/Columns/reacting.svg" alt="Normalized full-field errors and optimal cuts for three cubic-reaction cases">
    </picture>
  </a>
</p>

**Cubic reaction.** Radii 1, 4 and 16 give optimal columns 9, 10 and 11, respectively. Color gives absolute error divided by radius.

<p align="center">
  <a href="References/Columns/amplitude.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/amplitude-mobile.svg">
      <img src="References/Columns/amplitude.svg" alt="Gains for each candidate and the minimizing column for eleven sampled radii">
    </picture>
  </a>
</p>

**Sampled radii.** [Verification](References/Columns/verify.py) isolates each of eleven optima using 10,368 rational residual inequalities. Transition radii remain unknown.

[Derivation](References/Columns/ColumnCut.md) · [Proof map](References/Columns/proof.svg) · [Literature](References/Columns/Sources.md)

<a id="when-a-neural-operator-predicts-the-reaction"></a>

## Inexact interface solves and learned reactions

The outward FE reactions $r_N(x)$ and $r_D(x)$ at displacement $x$ include applied loads. Equilibrium requires $r(x)=r_N(x)+r_D(x)=0$. Replacing $r_D$ by $\widehat r_D$ introduces error $\delta(x)=\widehat r_D(x)-r_D(x)$.

For symmetric positive definite receiving stiffness $N$ and nonzero relaxation $\omega$, the [update](DDM/Interface.lean#L43) is

```math
x^+=x-\omega N^{-1}\bigl(r(x)+\delta(x)\bigr).
```

Invertibility of $N$ gives the [fixed-point condition](DDM/Interface.lean#L46)

```math
x^+=x \quad\Longleftrightarrow\quad r(x)=-\delta(x).
```

Prediction error can mask imbalance. The [solver](docs/Results.md#learned-reactions-on-the-poisson-mesh) checks each prediction against the FE reaction at the same displacement. With $\lVert v\rVert_{N^{-1}}^2=v^\top N^{-1}v$, acceptance requires

```math
\lVert\delta(x)\rVert_{N^{-1}}
\le\eta\,\lVert r(x)+\delta(x)\rVert_{N^{-1}}.
```

Otherwise use the FE reaction. For the predicted side’s stiffness $D\succeq0$, assume $N+D\preceq\Lambda N$ with $\Lambda\ge1$. For $\eta\ge0$, the [iteration converges in energy](DDM/MatrixEnergy.lean#L199) to the unique equilibrium for any predictions if

```math
0<\omega\Lambda<2(1-\eta).
```

In the Poisson test, both acceptance and the [nodal stopping bound](#learned-and-exact-reactions-on-the-same-mesh) require FE evaluation.

### A sharp bound for a linear interface step

Let $T$ and $M$ denote the exact Dirichlet–Neumann error map and relaxed exterior compliance. Replacing interior stiffness $K$ by $N$ gives $T+M(K-N)$. Assume a common fixed point, Euclidean gain bounds $\rho$ and $\eta$ for $T$ and $M$, and measured block $W'$ satisfying $\lVert(K-N)W'\rVert_F\le\varepsilon$.

For $\rho\ge0$ and positive $\eta,\varepsilon,\tau$, vary $T$, $M$ and $A=K-N$ independently within these bounds. The [gain](References/Interfaces/DualPrimal.lean#L17744) is at most $\rho+\tau$ for all admissible losses and triples exactly when

```math
 D\ge\left(\frac{\eta\varepsilon}{\tau}\right)^2.
```

With [six modes](References/Interfaces/LinearStep.md), identity stiffnesses and relaxation $1/4$, the directional optimum gives $D=1/165$ and the sharp uniform bound

```math
 q(\varepsilon)=\frac12+\frac{\sqrt{165}}4\varepsilon.
```

<p align="center">
  <a href="References/Interfaces/step.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/step-mobile.svg">
      <img src="References/Interfaces/step.svg" width="1080" alt="The uniform gain reaches one at a probe error of 0.1557. After twelve steps the relative error is 1/4096 with exact reactions, 0.0940 at probe error 0.10 and 1.7139 at probe error 0.17.">
    </picture>
  </a>
</p>

**Sharpness.** With the first probe attenuated, gain reaches one at $\varepsilon=2/\sqrt{165}$. Starting along the first axis gives twelve-step relative errors 0.0940 at $\varepsilon=0.10$ and 1.7139 at $\varepsilon=0.17$ (log vertical scale in b). Both use a prescribed [rank-one discrepancy](References/Interfaces/DualPrimal.lean#L17828) and an indefinite reaction. The [260 rows](References/Interfaces/step.csv) exclude trained models.

### Positive semidefinite reactions

For symmetric positive semidefinite $N$ in this example, set $c=\sqrt{165} \varepsilon$. The [sharp gain](References/Interfaces/LinearStep.md#positive-semidefinite-reactions) becomes

```math
\Psi(c)=
\begin{cases}
\dfrac{1}{2}+\dfrac{c}{4}, & 0\le c\le 1,\\[7pt]
\dfrac{3}{4}, & 1<c\le 5,\\[7pt]
\dfrac{c}{4}-\dfrac{1}{2}, & c>5.
\end{cases}
```

<p align="center">
  <a href="References/Interfaces/passive.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/passive-mobile.svg">
      <img src="References/Interfaces/passive.svg" width="1080" alt="The largest one-step gain is 0.75 between levels 1 and 5. The positive semidefinite bound reaches one at level 6, compared with 2 without the constraint. The first mode alternates at level 6 and grows in magnitude at level 6.25.">
    </picture>
  </a>
</p>

At weight $1/4$, symmetry and positive semidefiniteness triple the [threshold](References/Interfaces/DualPrimal.lean#L18183). (a) The horizontal axis and legend use $c$. Gain reaches one at $c=2$ (dashed) and $c=6$ (solid). (b) Starting at one, the signed first component has multipliers $3/4$, $-3/4$, $-1$ and $-17/16$. Odd steps separate the first two trajectories, which coincide at even steps. [Initial state and twelve updates](References/Interfaces/passive.csv)

The [optimal weight](References/Interfaces/DualPrimal.lean#L18445) is $2/(4+c-\min(c,1))$. At $c=6$, changing $1/4$ (unit gain) to $2/9$ gives [gain](References/Interfaces/DualPrimal.lean#L18464) $7/9$. [Positive work alone is insufficient](References/Interfaces/LinearStep.md#the-role-of-reciprocity).

### Optimal trace score at the minimax gain

Fix $\omega=1/4$. Let $F(d)$ be the [best trace score](References/Interfaces/Corners.md#five-corners-in-six-dimensions) with directional floor $d$. For normalized squared allowance $z=165\varepsilon^2/25>0$, the [best score](References/Interfaces/LinearStep.md#optimal-trace-score-at-the-minimax-gain) among minimax six-probe designs is $F(d_{\mathrm{req}})$, where

```math
165d_{\mathrm{req}}=
\begin{cases}
z, & 1/25\le z\le 1,\\[6pt]
1, & \text{otherwise}.
\end{cases}
```

<p align="center">
  <a href="References/Interfaces/allowance.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/allowance-mobile.svg">
      <img src="References/Interfaces/allowance.svg" width="1080" alt="At a normalized allowance of 0.04 the required floor drops from 1 to 0.04 on the displayed scale. The relative trace loss falls to zero and stays there until 264/265. The inset shows five corners on the continuous rise to 0.25004 percent.">
    </picture>
  </a>
</p>

**[Trace score jump](References/Interfaces/DualPrimal.lean#L18283).** The continuous minimax gain plateaus at $z=1/25$, relaxing the floor in (a). Loss relative to $F(0)$ in (b) drops from 0.25004% to zero, stays zero through $z=264/265$, then rises continuously to 0.25004% at $z=1$. [One-sided values](References/Interfaces/allowance.csv)

### A sharp threshold without symmetry

For real planar $A$, assume $x^\top(I-A)x\ge 0$ for all $x$. Weight the second column by $g\ge1$ in $c^2=\lVert Ae_1\rVert_2^2+g\lVert Ae_2\rVert_2^2$. The [least cost](References/Interfaces/Oblique.md) for unit Euclidean operator norm of $(2I+A)/4$ follows from the unique nonnegative root $r$.

```math
\begin{aligned}
 g r(2+r)^3 &= 8(r+4),\\[7pt]
 a &= 2+\frac{4}{2+r},\\[7pt]
 c_{\min}(g)^2 &= a^2+g r^2.
\end{aligned}
```

The [minimizer](References/Interfaces/Oblique.md#unique-minimum-and-equality) has column lengths $a,r$. With equal weights, a [threshold matrix](References/Interfaces/Oblique.md#one-step-and-many-steps) quarters every error norm in four steps.

<p align="center">
  <a href="References/Interfaces/oblique.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/oblique-mobile.svg">
      <img src="References/Interfaces/oblique.svg" width="1080" alt="The critical cost rises from 3.46410 toward four as the second column weight increases. At weight 25 a second column of norm 0.13583 minimizes the squared cost at 15.45989.">
    </picture>
  </a>
</p>

(a) The horizontal $g$ axis is logarithmic. At $g=25$ the threshold is about $3.93191$. (b) Among unit-gain examples, $b\approx0.13583$ minimizes squared cost at $15.45989$. Using only the first column gives $b=0$ and costs $16$. [Rational bounds and exact samples](References/Interfaces/oblique.csv)

### One step and spectral stability

Under the same planar constraint, $c_{\mathrm{spec}}$ is the [least cost](References/Interfaces/Spectral.md) for a fixed $T=(2I+A)/4$ to reach unit spectral radius.

```math
 c_{\mathrm{spec}}(g)=
 \begin{cases}
   \sqrt{8(1+g)} & 1\le g\le 7/2,\\[6pt]
   6 & g>7/2.
 \end{cases}
```

<p align="center">
  <a href="References/Interfaces/spectral.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/spectral-mobile.svg">
      <img src="References/Interfaces/spectral.svg" width="1080" alt="The spectral threshold exceeds the norm threshold, increasing from four to six at weight 3.5 and then staying constant. With equal weights, the norm example has gains of one quarter, one sixteenth and one sixty-fourth at four, eight and twelve steps. A rotation preserves the norm.">
    </picture>
  </a>
</p>

(a) The $g$ axis is logarithmic. Below $g=7/2$, a conjugate pair on the unit circle attains the spectral threshold. Above it, eigenvalue $-1$ does. (b) At $g=1$, vertical ticks show $\lVert T^k\rVert_2$ in successive halvings. At cost $\sqrt{12}$ the [norm example](References/Interfaces/Oblique.md#one-step-and-many-steps) satisfies $T^4=-I/4$. Cost $4$ permits a norm-preserving rotation. [141 weights and powers zero through twelve](References/Interfaces/spectral.csv)

For $0<\omega\le1/2$ set $T_\omega=(1-2\omega)I+\omega A$. Given $c\ge0$, every fixed admissible $A$ costing at most $c$ satisfies $\rho(T_\omega)<1$ [exactly when](References/Interfaces/Spectral.md)

```math
 \omega(c+2)<2,\qquad \omega c^2<2(1+g).
```

<p align="center">
  <a href="References/Interfaces/spectral_cap.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/spectral-cap-mobile.svg">
      <img src="References/Interfaces/spectral_cap.svg" width="1080" alt="Relaxation one half is admissible until the cost reaches two. At cost four the limit is one quarter for equal weights and one third for weights 3.5 and 25. A conjugate pair becomes critical beyond the labeled crossing for each weight.">
    </picture>
  </a>
</p>

(a) Only the initial plateau includes the stability limit. At $c=4$, equal weights require $\omega<1/4$ and $g=25$ allows $\omega<1/3$. (b) On log–log axes, each weight follows the solid curve until its marked cost, then its broken curve. [Limit attainment](References/Interfaces/spectral_cap.csv)

Set $t=1/\omega-2$. The [least squared cost for unit gain](References/Interfaces/Spectral.md#strict-separation) is

```math
\begin{aligned}
 m_t(g)&=\left(2+\frac{2t}{2+r}\right)^2+gr^2,\\[7pt]
 gr(2+r)^3&=4t(2+r+t),\qquad r\ge0.
\end{aligned}
```

The [spectral threshold](References/Interfaces/Spectral.md#two-distinct-failures) has squared cost

```math
\begin{aligned}
 s_t(g)&=\min\{s_{-},s_{\mathrm{rot}}\},\\[6pt]
 s_{-}&=(2t+2)^2,\\[4pt]
 s_{\mathrm{rot}}&=(2t+4)(1+g).
\end{aligned}
```

For every $\omega<1/2$ in this range, the unit-gain threshold is lower. At $\omega=1/2$ both thresholds equal $c=2$.

<p align="center">
  <a href="References/Interfaces/gainwindow.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/gainwindow-mobile.svg">
      <img src="References/Interfaces/gainwindow.svg" width="1080" alt="The lower one-step and upper spectral thresholds coincide at cost two for half relaxation. For a quarter step the two costs are 3.46410 and 4 at equal weights, compared with 3.93191 and 6 at weight 25.">
    </picture>
  </a>
</p>

**[Spectral stability without guaranteed one-step contraction](References/Interfaces/Spectral.md#strict-separation).** Both panels plot log-scaled cost $c$ against relaxation $\omega$. Shading includes $c=\sqrt{m_t(g)}$ (solid) and excludes $c=\sqrt{s_t(g)}$ (dashed). At $\omega=1/4$ the thresholds are $\sqrt{12}$ and $4$ for equal weights, about $3.93191$ and exactly $6$ for $g=25$. The diamond marks $2$ at $\omega=1/2$.

### Changing the reaction between exchanges

All exchanges share a fixed point. Reactions $I-A_j$ and $I$ have nonnegative work. Each $A_j$ has squared Frobenius norm at most $B$ in an orthonormal basis. For constant relaxation $0<\omega\le1/2$,

```math
 t=\omega^{-1}-2,\qquad
 x_{j+1}=\frac{tI+A_j}{t+2}\,x_j.
```

At quarter relaxation, set $b=\sqrt5-1$ and alternate this matrix with its transpose.

```math
 A=\begin{pmatrix}0&-b\\[3pt]2+b&0\end{pmatrix},
 \qquad \lVert A\rVert_F^2=12.
```

<p align="center">
  <a href="References/Interfaces/switching.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/switching-mobile.svg">
      <img src="References/Interfaces/switching.svg" width="1080" alt="A fixed step reduces the error norm to one sixty-fourth after twelve exchanges. The transpose pair keeps it at one. At quarter relaxation the two-step return first occurs at budget 12 and fixed-matrix spectral failure at 16.">
    </picture>
  </a>
</p>

**[Two-step return](References/Interfaces/Exchange.md#a-two-step-return).** The update swaps the components of the unit vector along $(2+b,b)^\top$. The transpose restores them. Repeating the original step multiplies norms by $1/4$ every four steps. All fixed steps remain spectrally stable across the shaded band $12\le B<16$ in (b).

Under arbitrary switching, the [maximum norm ratio](References/Interfaces/Exchange.md#the-sharp-gain-at-every-horizon) after $m$ exchanges is $L^m$. Set $R=\sqrt{4t(t+1)+B}$. In real inner product spaces of finite dimension at least two,

```math
 (t+2)L=
 \begin{cases}
  t+\sqrt B, & B\le1,\\[6pt]
  R-t, & B>1.
 \end{cases}
```

<p align="center">
  <a href="References/Interfaces/exchange-envelope.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/exchange-envelope-mobile.svg">
      <img src="References/Interfaces/exchange-envelope.svg" width="1080" alt="At quarter relaxation the maximum one-step gain is 0.75 at budget 1 and reaches one at budget 12. After twelve exchanges the worst norm ratios are 0.341, 1 and 2.550 at budgets 8, 12 and 16.">
    </picture>
  </a>
</p>

Uniform exponential decay holds exactly for $B<4(t+1)$. At $\omega=1/4$, [worst twelve-step ratios](References/Interfaces/exchange-envelope.csv) are about $0.341$, $1$ and $2.550$ for budgets $8$, $12$ and $16$ respectively. Panel (b) uses a logarithmic vertical scale.

### Optimal relaxation for changing reactions

One [constant relaxation](References/Interfaces/Exchange.md#optimal-constant-relaxation) uniquely minimizes worst-case growth at every positive horizon. Set $B_0=6-2\sqrt5$ and, for $B>B_0$, $s=\sqrt{(B-1)/(B+4)}$. Then

```math
 \omega_{\ast}(B)=
 \begin{cases}
  \dfrac12, & B\le B_0,\\[10pt]
  \dfrac{6-4s}{B+8}, & B>B_0.
 \end{cases}
```

<p align="center">
  <a href="References/Interfaces/optimal-exchange.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/optimal-exchange-mobile.svg">
      <img src="References/Interfaces/optimal-exchange.svg" width="1080" alt="Half relaxation remains optimal up to budget 1.52786. At budget 12 the optimum is 0.13417 and reduces the maximum gain from one to 0.92665.">
    </picture>
  </a>
</p>

At $B=12$ the [optimum](References/Interfaces/optimal-exchange.csv) $(6-\sqrt{11})/20\approx0.13417$ reduces the worst one-step gain from $1$ to about $0.92665$, giving $0.40086$ after twelve linear exchanges. Bias at the common fixed point adds a forcing term.

### Completing a dissipative matrix

For first column $(1,3)^\top$ and nonnegative work, the [minimum squared Frobenius norm](References/Interfaces/Completion.md) is $12$ even over complex matrices. The [2021 preprint, (3.16)](References/Interfaces/ScalingSources.md#minimum-norm-with-one-prescribed-column) gives $19$. Feasible second columns $(-1,1)^\top$ and $(-3,0)^\top$ yield $12$ and $19$, respectively.

```math
 \begin{aligned}
 M&=\begin{pmatrix}1&u\\[3pt]3&v\end{pmatrix},\\[6pt]
 \lVert M\rVert_F^2&=10+u^2+v^2
 \qquad (u,v\in\mathbb{R}).
 \end{aligned}
```

<p align="center">
  <a href="References/Interfaces/completion.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/completion-mobile.svg">
      <img src="References/Interfaces/completion.svg" width="1080" alt="The circle of squared cost twelve touches the feasible region at the second column minus one, one. Fixing the lower entry at zero forces the upper entry to minus three and raises the cost to nineteen.">
    </picture>
  </a>
</p>

(a) Feasible real columns satisfy $4v\ge(u+3)^2$. The circle $u^2+v^2=2$ touches the boundary at $(-1,1)$. (b) [Minima for fixed upper entries](References/Interfaces/completion.csv) lie on the boundary. The square at $(-3,0)$ costs $19$. The unique minimizer (dot) costs $12$.

For real $(a,b)^\top$ with $a>0$, write $b=a(r^3+2r)$. The [unique optimal column](References/Interfaces/Completion.md#an-arbitrary-real-first-column-with-positive-leading-entry) is $(-ar^3,ar^2)^\top$. The quoted squared norm exceeds the minimum by $a^2(3r^4+4r^2)$. Gillis and Sicilia’s later analysis also implies the real minimum.

### Cancellation in nested iterations

For $F(x)=x/2$ and $S(y)=-y/2$, zero is fixed. Inner and outer errors of one and $\delta$ give

```math
\begin{aligned}
x_{m+1} &= S(F(x_m)+1)+\delta\\[5pt]
        &= -\frac{x_m}{4}+\delta-\frac{1}{2},\\[8pt]
x_\infty &= \frac{4}{5}\left(\delta-\frac{1}{2}\right).
\end{aligned}
```

<p align="center">
  <a href="References/Interfaces/nested.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/nested-mobile.svg">
      <img src="References/Interfaces/nested.svg" width="1080" alt="Three sequences start at one. Outer errors of zero, one half and one yield limits of minus 0.4, zero and 0.4. At exact cancellation the upper bound on the absolute error is four thirds.">
    </picture>
  </a>
</p>

**Persistent errors can cancel.** (a) Starting at $x_0=1$, the outer map turns the inner error into $-1/2$. At $\delta=1/2$ every iterate matches the unperturbed run. (b) The signed limit (solid) has magnitude bounded by $4(\delta+1/2)/3$ (dashed) for $0\le\delta\le1$. Bound (17) remains valid at cancellation, giving $4/3$. This [counterexample](References/Interfaces/DualPrimal.lean#L18643) refutes pointwise necessity of separate decay in [Birken’s preprint, v2, Theorem 4](References/Interfaces/NestedErrors.md#the-pointwise-converse). [41 rational samples](References/Interfaces/nested.csv)

For a contractive composition, a convergent run has the exact limit precisely when the [signed full-step error](References/Interfaces/DualPrimal.lean#L18553) tends to zero. Consider [two convergent runs](References/Interfaces/NestedErrors.md#two-trajectories-with-opposite-outer-errors) with identical inner and opposite outer errors. If the outer map has a Lipschitz inverse on its range, both limits are exact if and only if both errors tend to zero.

### Newton steps on the full and reduced systems

For bounded linear restriction $R$ and differentiable full and reduced residuals $F$ and $G$, assume $R\circ F=G\circ R$ globally. The [chain rule](References/RestrictedNewton.lean#L39) gives $RF'(u)=G'(Ru)R$. With equal initial traces, exact Newton solves and injective reduced derivatives at each iterate, [traces stay equal](References/RestrictedNewton.lean#L56).

Start inexact solves at $v=Ru$ with relative tolerance $\eta\ge0$. Bound each linear residual norm by $\eta$ times its nonlinear counterpart.

If $\lVert G'(v)w\rVert\ge\beta\lVert w\rVert$ for all $w$ with $`\beta>0`$, the [one-step gap](References/NewtonBudget.lean#L17) satisfies

```math
\lVert v^+-Ru^+\rVert
\le \frac{2\eta\lVert R\rVert\lVert F(u)\rVert}{\beta}.
```

The [factor two is sharp](References/NewtonBudget.lean#L40). Learned errors in the reduced residual and its derivative add [two terms](References/NewtonDefect.lean#L23).

<p align="center">
  <a href="References/Figures/newton.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/newton-mobile.svg">
      <img src="References/Figures/newton.svg" alt="Two residuals equal one at zero but have distinct roots. Equal relative solver tolerances also permit different updates.">
    </picture>
  </a>
</p>

(a) At zero, $F(x)=1+x$ and $G(x)=1+2x$ agree in value yet yield exact Newton iterates $-1$ and $-1/2$. With unit slopes in [panel (b)](References/Figures/README.md#starting-at-the-same-trace), opposite linear residuals at tolerance attain the bound. Equal residuals close the gap.

### Robin transmission and directional sampling

For uncoupled impedances $t_1=1$ and $t_2=16$, each pass uses common positive $p$ and additive perturbations with Lipschitz bounds $\varepsilon_i\ge0$ per mode $i$. The sharp round-trip Lipschitz constant is

```math
Q(p)=\max_{i=1,2}
\left(\left|\frac{p-t_i}{p+t_i}\right|+\varepsilon_i\right)^2.
```

<p align="center">
  <a href="References/Figures/transmission.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/transmission-mobile.svg">
      <img src="References/Figures/transmission.svg" alt="Exact reflection curves have their best common parameter at four. With a defect on impedance one the optimum is two and the original choice can amplify errors.">
    </picture>
  </a>
</p>

Exact reflections minimize the factor at $9/25$ for $p=4$. With $\varepsilon_1=4/9$ and $\varepsilon_2=0$, this choice permits $(47/45)^2$ amplification. The minimum becomes $49/81$ at $p=2$. [Finite bands](References/RobinBand.md) and [parameter intervals](References/ModeBudget.md) assume prescribed uncoupled modes.

<p align="center">
  <a href="References/Figures/unpaired.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/unpaired-mobile.svg">
      <img src="References/Figures/unpaired.svg" alt="Aligned modes give the best parameter at four. Replacing the second pair by one and sixteen moves the minimum to 8.5 and makes four unstable.">
    </picture>
  </a>
</p>

For [one Robin–Neumann exchange](References/UnpairedRobin.md) over independent ranges $f\ge1$ and $1\le g\le16$, the worst $`|p-g|/(p+f)`$ attains its minimum at $p=8.5$ with factor $15/19$. At $p=4$, $(f,g)=(1,16)$ gives 2.4.

For a fixed linear map, [random probes](References/PowerTests.md) estimate asymptotic growth by choosing the horizon before the sample count. Uniform bounds over bounded linear maps on a real Hilbert space require [directional coverage](References/ProbeCoverage.md). If each unit vector has absolute inner product at least $c>0$ with some unit probe $x_j$, then

```math
\lVert A\rVert\le\frac{\max_j \lVert A x_j\rVert}{c}.
```

<p align="center">
  <a href="References/Figures/sampling.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/sampling-mobile.svg">
      <img src="References/Figures/sampling.svg" alt="The power estimates approach 0.6. Two coordinate probes underestimate the norm most strongly near 45 degrees.">
    </picture>
  </a>
</p>

(a) As horizon $K$ grows, transient amplification gives way to an asymptotic factor of 0.6. In [panel (b)](References/Figures/README.md#long-run-growth-and-a-finite-test) the larger measured gain at 45 degrees rounds to 0.849. Before rounding, $c=1/\sqrt{2}$ recovers the norm 1.2. The uniform bound also implies coverage.

[All 18 panels and data](References/Figures/README.md) · [Vector PDF](References/Figures/examples.pdf?raw=1) · [Source editions](References/EditionNotes.md) · [Proof register](References/Companions.md)

### Reconstruction from a limited number of reactions

Solve $Ax=f$ on finite-dimensional real $V$ with known $f$ and symmetric positive definite $B$. Allow any symmetric $A$ satisfying $B\preceq A\preceq q^2 B$ for $q>1$.

Deterministic adaptive queries at $x$ return exact $Ax$. Set $t=(q-1)/(q+1)$. The initial compliance width is

```math
\Delta_0=(1-q^{-2})f^\top B^{-1}f.
```

After $n$ queries these minimax bounds are attainable and sharp for every indicated dimension $d=\dim V$.

| Quantity | Dimension | Bound |
|---|---:|---:|
| [Compliance width](Supplements/Probes/GameOptimal.lean#L59) for $f^\top A^{-1}f$ | $d\ge 2n+1$ | $t^{2n}\Delta_0$ |
| [Squared energy error](Supplements/Probes/GameEnergy.lean#L99) | $d\ge 2n+2$ | $t^{2n+1}\Delta_0$ |

For $q=2$, $t=1/3$. Under the first dimension bound, one optimal query leaves one ninth of the initial worst-case width.

Reconstruction $y$ incurs squared energy error $(y-A^{-1}f)^\top A(y-A^{-1}f)$. Only unknown-operator queries count. Solves with known matrices are free. The [heavy-ball construction](Supplements/Probes/Momentum.md) uses a specific starting pair. Restricted physical families may be easier to identify.

[Derivation and example](Supplements/Probes/Adaptive.md) · [Source comparisons](Supplements/Probes/Sources.md) · [Limits on priority claims](Supplements/Probes/Sources.md#source-status-and-priority)

## Numerical experiments

On a [Poisson mesh](docs/Proofs.md#one-poisson-problem-on-a-common-mesh) of 4,096 linear triangles, each method starts from zero interface data and stops when the maximum absolute nodal error against global FE first reaches $10^{-8}$ or less.

<p align="center">
  <a href="docs/figures/poisson-figures.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/png" srcset="docs/figures/comparison-mobile.png">
      <img src="docs/figures/comparison.png" alt="Global FE solution, reconstructed solution and absolute error for overlapping Schwarz, Dirichlet–Neumann and Robin–Robin on the same mesh.">
    </picture>
  </a>
</p>

**Poisson solutions.** Fields share a color scale. Panels (c), (f) and (i) interpolate absolute nodal errors in units of $10^{-9}$. Schwarz, Dirichlet–Neumann and Robin–Robin take 24, 27 and 11 sweeps.

Adding [vertical mode 15](docs/Proofs.md#dependence-of-sweep-counts-on-the-test-problem) raises only the Robin count, to 61 at fixed impedance. Work per sweep varies.

[Eight figures with captions](docs/figures/poisson-figures.pdf?raw=1) · [Local fields and reconstruction](docs/figures/schwarz.png) · [Convergence histories](docs/figures/rates.png) · [Sweep records](docs/figures/poisson.csv)

<a id="learned-and-exact-reactions-on-the-same-mesh"></a>

### Learned and exact reactions

With mesh, load, relaxation and right solve fixed, a DeepONet (seed 617) maps 31 displacements to the homogeneous left reaction. The load term is exact.

The direct method (a) accepts every prediction. The fallback method (b) [tests reactions](#inexact-interface-solves-and-learned-reactions) with $\eta=1/4$.

<p align="center">
  <a href="docs/figures/reaction-check.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/reaction-check-mobile.svg">
      <img src="docs/figures/reaction-check.svg" alt="Direct prediction leaves a 5.45% force imbalance at update 27 despite a tiny displacement change. With FE fallback from update 6 the relative force imbalance falls to 1.40 times ten to the minus eight.">
    </picture>
  </a>
</p>

**Step 27.** Relative increments reach $6.51\times10^{-9}$ in (a) and $9.03\times10^{-9}$ in (b). Circles show increment norms relative to the reference trace norm. Squares show FE force imbalances relative to the condensed load norm.

| Method | Maximum absolute nodal error | Relative FE force imbalance |
|---|---:|---:|
| Exact FE | $8.05\times10^{-9}$ | $7.45\times10^{-9}$ |
| Direct | $1.33\times10^{-2}$ | $5.45\times10^{-2}$ |
| Fallback | $1.04\times10^{-8}$ | $1.40\times10^{-8}$ |

Let $S$ denote interface stiffness, $g$ the condensed load and $r_k=Sx_k-g$. With exact interior recovery the [discrete maximum principle](docs/Proofs.md#a-field-error-bound-without-a-reference-solve) equates the maximum nodal error $E_k$ to the trace error on this mesh.

```math
E_k=\lVert S^{-1}r_k\rVert_\infty.
```

Precomputing the inverse norm gives a residual stopping test.

```math
E_k\le B_k=\lVert S^{-1}\rVert_\infty\,\lVert r_k\rVert_\infty.
```

The floating-point bound first met $10^{-8}$ at **step 29** (five predictions, 24 FE corrections). The bound was $B_k=8.67\times10^{-9}$ and the measured error $2.61\times10^{-9}$.

Without fallback, the imbalance remained 5.45% at step 64.

[Vector PDF](docs/figures/reaction-check.pdf?raw=1) · [Full fields](docs/figures/trace-fields.svg) · [Decision history](docs/figures/decisions.png) · [All updates](docs/figures/matched.csv) · [Training and linear control](docs/Results.md#learned-reactions-on-the-poisson-mesh)

<details>
<summary>Nonmatching trace grids and a change in diffusivity</summary>

Five DeepONets predict left reactions from seven displacements. Linear interpolation transfers displacement to ten right trace nodes. Its transpose returns reactions.

Nominal increments fell below $10^{-11}$. After a material change all five frozen traces failed the squared energy tolerance $10^{-3}$. One exact reaction per trace certified failure and supplied the correction data.

<p align="center">
  <a href="docs/figures/reaction-bounds.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/reaction-bounds-mobile.svg">
      <img src="docs/figures/reaction-bounds.svg" alt="For all five seeds the original error interval lies above tolerance and the corrected upper bound lies below it. A separate experiment tracks the compliance interval.">
    </picture>
  </a>
</p>

**Nonmatching grids.** (a) Offset symbols distinguish the two meshes. (b) Trial, corrected and target traces for seed 617. (c) Trial intervals (orange) and independent FE errors (dots) exceed tolerance. Every corrected upper bound is below $7.2\times10^{-4}$.

**Compliance.** Panel (d) starts without a learned trace. Weighted-center queries bound the interval width (solid) by $\Delta_0/9^k$ after $k$ queries. Filled circles indicate rational arithmetic and open circles indicate 90-digit arithmetic.

[Vector PDF](docs/figures/reaction-bounds.pdf?raw=1) · [Problem, training and checks](Experiments/ReactionBounds/README.md) · [Numerical values](Experiments/ReactionBounds/results.json)

For 16 materials and seven starting traces, both corrections share a load solve and use one measured response plus one reference solve. Conditioning tightens stiffness bounds using that response.

<p align="center">
  <a href="docs/figures/material-catalogue.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/material-catalogue-mobile.svg">
      <img src="docs/figures/material-catalogue.svg" alt="Seven starts on sixteen materials. The reference bound certifies three corrections. The conditioned bound certifies all 112.">
    </picture>
  </a>
</p>

**Squared energy bounds.** Dark and white quadrants have diffusivities 2 and $1/2$. Columns 617–621 use learned traces. FE and Ref. use the nominal and scaled solutions, respectively. Bounds round up in units of $10^{-6}$, with tolerance 1,000.

For material `0000` and seed 617 the bound fell from 1,614 to 5.

Independent FE checks found 84 successful reference corrections (3 certified) and 112 successful conditioned corrections (all certified). Counts include both FE starts and exclude prediction cost.

[Original target](Experiments/ReactionBounds/README.md) · [All 112 cases](Visualization/catalogue.csv) · [Exact arithmetic and controls](docs/ReactionReuse.md#finite-catalogue-check) · [Mesh refinement](docs/ReactionReuse.md#under-mesh-refinement)

</details>

<a id="a-three-dimensional-tube"></a>

### Three-dimensional tube

For the [quarter tube of Wang et al. (2026), Section 3.4](https://arxiv.org/html/2606.08796v2#S3.SS4), the [published DeepONet](Supplements/Refinement/README.md#network-and-finite-element-models-for-the-tube) predicts inner displacements. The displacement gradient determines strain and the elastic law gives stress. The outer FE solver receives the opposite integrated traction.

<p align="center">
  <a href="docs/Results.md#a-three-dimensional-tube">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/tube-section-mobile.svg">
      <img src="docs/figures/tube-section.svg" alt="Tube cross sections, displacement differences and convergence histories for relaxation and IQN-ILS.">
    </picture>
  </a>
</p>

**Displacement at $z=2$.** Panels (a) and (b) share a scale for $10^3\lVert u\rVert_2$. Panel (c) shows $10^3\lVert u-u_{\mathrm{FE}}\rVert_2$. IQN-ILS cuts updates from 118 to 24 with unchanged trace error and force imbalance.

The P2 runs use fixed relaxation $0.1$ or IQN-ILS with history depth 8. Trace and force errors are relative.

| P2 | Fixed | IQN-ILS |
|---|---:|---:|
| Updates | 118 | 24 |
| Residual | $9.46\times10^{-8}$ | $7.13\times10^{-8}$ |
| Trace | 2.094% | 2.094% |
| Force | 23.16% | 23.16% |

[Wang et al., Eq. (27)](https://arxiv.org/html/2606.08796v2#S2.E27) sums two subdomain displacement increments in $L^2$. Here the residual uses the unaccelerated map $T$ and the tied FE trace $x_{\mathrm{FE}}$.

```math
\frac{\lVert T(x)-x\rVert_2}{\lVert x_{\mathrm{FE}}\rVert_2}.
```

We normalize the norm of the summed outward FE reactions at the final trace by the inner reaction norm at the reference solution.

The [reference-free test](docs/TubeBalance.md) divides by the sum of both current reaction norms.

<details>
<summary>Additional tests with nonmatching meshes and nonlinear local solves</summary>

| Experiment | Observation under the stated protocol |
|---|---|
| [Seven-node interface](Supplements/Stopping/README.md) | At the increment threshold the force imbalance spans 1.34%–1.85% across ten fits. |
| [Nonmatching grids](docs/Results.md#three-strips-on-nonmatching-grids) | An inconsistent force transfer changes the trace by 2.402% under the forward load, even with exact subdomain solves. |
| [Plane strain](docs/Results.md#plane-strain-with-predicted-stresses) | The checked IQN-ILS run for seed 17 takes nine updates and three left FE calls. |

[Suite C](docs/Results.md#nonlinear-interior-prediction) counts **local Newton calls** over 96 cases per load. Both hybrids require more calls at the lowest load. Counts exclude training and residual checks.

The baseline takes two Picard steps. Each network supplies the initial prediction for one Picard step. The two readouts differ in whether they include a linear term. Each total covers 288 runs.

| Load | Picard | With term | Without term |
|---|---:|---:|---:|
| 0.03 | **28** | 96 | 88 |
| 0.65 | 484 | **234** | 236 |
| 3.5 | 440 | **237** | 238 |
| Total | 952 | 567 | **562** |

[Detailed results and figures](docs/Results.md#numerical-experiments) · [Numerical records](docs/FIGURES.md#numerical-records) · [Seven solver figures](docs/figures/solver-figures.pdf?raw=1)

</details>

<a id="scope-of-the-verification"></a>

## Proofs and sources

[Lean coverage](docs/Coverage.md) and [proof review](docs/ScientificReview.md) distinguish mathematical results from [numerical evidence](docs/Results.md). The proofs exclude Python implementations, floating-point arithmetic and trained networks. [Figure checks](docs/FigureAudit.md)

[Classical theory](References/Classical.md) · [Schwarz (1870)](https://www.e-rara.ch/download/pdf/29398852.pdf#page=11) · [Lions (1988)](https://www.ddm.org/DD01/On_the_Schwarz_Alternating_Method._I.pdf#page=5) · [Xu (1992)](https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Xu1992.pdf#page=7) · [Xu and Zikatanov (2002)](https://geodesic.mathdoc.fr/articles/10.1090/S0894-0347-02-00398-3/) · [Toselli and Widlund (2005)](https://link.springer.com/book/10.1007/b137868)

The [interface source register](References/Interfaces/ScalingSources.md) compares 185 passages from 123 PDF editions. [Literature survey](docs/LiteratureSurvey.md) · [Hypotheses](References/ClaimAudit.md) · [Edition notes](docs/LiteratureSurvey.md#editions-and-online-access) · [Historical records](References/Archive/README.md) · [Theory guide](docs/ROADMAP.md)

<details>
<summary>Proof counts and dependencies</summary>

The [joint graph](Visualization/README.md#reading-the-graph) contains 8,732 declarations in 218 modules, including [24 root modules](docs/Foundations.md#root-modules). Its 37,661 direct references connect 752 ordered module pairs. Of the [3,970 source locations](Visualization/README.md#counting-the-theorem-points), 3,956 are explicit theorem declarations, 13 are proof-field projections and one is an instance.

[Explore type and proof references](Visualization/explorer.html?raw=1) · [88 step-by-step proofs](docs/Foundations.md) · [90 proof paths](Supplements/Atlas/Paths.md)

The [companion index](References/ProofIndex.md#how-to-read-the-evidence) relates 167 theorems to the literature. Adding [71 results on grounded patches and cuts](References/Columns/Proofs.md) and [1,383 on interface and matrix spectra, probes and iteration](References/Interfaces/Proofs.md) gives 1,621 entries in the companion search.

</details>

## Reproduce the results

<a id="lean-and-the-proof-graph"></a>

Use [Lean 4.36.0](lean-toolchain), [Mathlib fc4f59e](lake-manifest.json), [elan](https://github.com/leanprover/elan) and Python 3.13. From a configured checkout, replay the interface proofs and check all 41 plates.

```sh
lake env python References/Interfaces/replay.py
python References/Interfaces/check_scaling.py --plates
```

<details>
<summary>Full kernel replay and source checks</summary>

```sh
python Verification/Scripts/verify.py --cache
lake env python Verification/Scripts/recheck_atlas.py
python Verification/Scripts/foundations.py
python Verification/Scripts/check_scope.py
python Verification/Scripts/check_readme.py
python References/check_passages.py
lake env python References/check_field.py
python References/check_schur_notes.py
lake env python References/check_schur.py
python References/check_review.py
python References/check_paths.py
lake env python References/check_models.py
lake env python References/check_parallel.py
lake env python References/check_weighted.py
lake env python References/check_newton.py
python References/Archive/check.py
```

The [kernel audit](Verification/README.md) permits only `propext`, `Classical.choice` and `Quot.sound`. The parallel and Schur checks replay [column cuts](References/Columns/Proofs.md) and [interface spectra](References/Interfaces/Proofs.md), respectively. [CI results](https://github.com/cyhcyh070126-bot/Lean-DDM/actions)

</details>

<a id="numerical-checks"></a>

<details>
<summary>Numerical experiments and figure checks</summary>

Run in a Python 3.13 virtual environment.

```sh
python -m pip install -r Experiments/Figures/requirements.txt
python -m pip install sympy==1.14.0 mpmath==1.3.0
python References/check_chain.py
python References/Interfaces/check.py
python References/Interfaces/mesh.py
python References/Interfaces/scaling.py
python References/Interfaces/check_scaling.py
python Experiments/ReactionBounds/study.py
python Experiments/ReactionBounds/stress.py
python Visualization/catalogue.py
python Visualization/check_points.py
```

</details>

[Other numerical checks](docs/Results.md#numerical-checks) · [Graph and film reproduction](Visualization/README.md#reproduce-the-animations) · [Progress log](docs/PROGRESS.md)
