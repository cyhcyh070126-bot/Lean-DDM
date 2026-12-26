<h1 align="center">Lean-DDM</h1>

<p align="center"><strong>Domain decomposition in Lean 4</strong><br>Schwarz iteration, interface preconditioning and field reconstruction</p>

Lean-DDM studies how interface data determine the accuracy and conditioning of domain decomposition methods. The [proofs](docs/Proofs.md) cover Schwarz iteration, discrete interface operators and error bounds for fields reconstructed from subdomain solves. The [numerical studies](#numerical-experiments) compare the reconstructed fields with global finite element (FE) solutions.

**Changing subdomain solves.** A solver that changes between exchanges can preserve an error even when every fixed solver in the same class is stable. In the [two-dimensional example](#changing-the-reaction-between-exchanges), the fixed step reduces the norm to **1/64** in twelve exchanges. Alternating it with its transpose returns the initial error every two exchanges. A [different relaxation](#optimal-relaxation-for-changing-reactions) bounds the worst twelve-step ratio by **0.401** in every finite dimension of at least two.

**Interface averaging.** Two subdomain pairs can have identical diagonal stiffness blocks and require different averaging weights. In a [four-variable example](#what-determines-the-best-bddc-weight), a rule using only those blocks incurs a worst-case condition number at least **16.50 times** the informed optimum at a conductance ratio of 64. The same blocks suffice to construct a matrix weight that attains the optimum on both systems. A [second example](#two-diagonal-weights) shows why testing a single jump can miss the best fixed choice of two weights, even when the entire stiffness matrix is known.

For nonoverlapping subdomains, the [vertex BDDC calculation](#vertex-bddc-under-mesh-refinement) gives an exact condition number on two reflected triangular meshes. With a coefficient ratio of 16, the condition number is **4.515625** under equal averaging and **1** under coefficient weighting at every resolution with at least two intervals per edge. A [separate spectral argument](#spectra-of-bddc-and-feti-dp) relates BDDC and FETI-DP through complementary projections.

In the [two-weight example](#bounded-diagonal-weights), fitting the weights separately for each jump gives the exact fixed optimum through a half-width of **1/8**. The two values then separate. Their difference reaches **7/68** at **4/17**. The [near-axis calculation](#directions-near-a-coordinate-axis) locates the peak of the remaining error and gives the first two terms of its displacement.

Varying the [stiffness of the common primal coordinate](#primal-stiffness-and-diagonal-averaging) gives a sharp ratio of $8-4\sqrt3$ between the two optima in this matrix family. The [worst direction](#direction-selection-near-a-tie) can change discontinuously. A [two-jump test](#two-tests-for-a-fixed-operator) recovers the fixed optimum. A separate [growth estimate](#sensitivity-of-the-condition-number) bounds the error in each weight using the excess condition number.

**Testing a fixed operator.** How many input vectors can detect its worst error? In a [real symmetric matrix family](#how-many-test-vectors-are-necessary), any collection of fewer than $n$ vectors in dimension $n$ admits a perfect fit, yet the best fixed operator has error **1**. This gives counterexamples to two general statements on spectral approximation. The [proofs and sources](References/Interfaces/BlockTests.md) specify the matrix spaces and the order of optimization.

**Partial observations.** Suppose one displacement test loses a prescribed fraction of its energy. As the required directional floor rises, the maximum worst-case trace score has at most $n-1$ [interior corners](#how-many-corners-can-the-optimal-score-have) in dimension $n$. This bound is attained for every number of probes $r\ge n$. The [linear iteration bound](#a-sharp-bound-for-a-linear-interface-step) translates a measured reaction discrepancy into a sharp worst-case gain. Requiring a symmetric positive semidefinite reaction changes the [contraction threshold](#positive-semidefinite-reactions). In a [planar model without symmetry](#a-sharp-threshold-without-symmetry), a discrepancy in both columns can cost less than one confined to the less expensive column. A [two-solve counterexample](#cancellation-in-nested-iterations) shows how persistent local errors can cancel.

**Choosing a relaxation parameter.** In two dimensions, losing [single-step contraction](#one-step-and-spectral-stability) can precede spectral instability. With a fixed reaction of nonnegative work and a measurement budget $c=4$, equal weights require relaxation below $1/4$ for a uniform spectral guarantee. Raising the second weight to 25 lifts the limit to $1/3$. With only one measured column, a [minimum-norm calculation](#completing-a-dissipative-matrix) gives a squared norm of 12 where two editions of an earlier study give 19.

For overlapping subdomains, the [reconstruction criterion](#optimal-reconstruction-after-two-parallel-updates) determines where to join the local fields after two parallel exchanges. On a heterogeneous grid, allowing the cut to vary by row reduces the worst normalized error by **15.17%** relative to the best straight cut.

In a [Poisson test](#learned-and-exact-reactions-on-the-same-mesh) with a learned subdomain reaction, two runs reached relative displacement increments below $10^{-8}$ at step 27. The relative force imbalance was **5.45%** when the solver used every prediction. Checking each prediction against a finite element reaction reduced it to $1.40\times10^{-8}$.

[Repository guide](docs/README.md) · [Proof index](docs/Foundations.md) · [Numerical results](docs/Results.md) · [Figures](docs/FIGURES.md) · [Literature](docs/LiteratureSurvey.md) · [Reproduction](#reproduce-the-results)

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
<p align="center"><em>Dependencies among 218 Lean modules. The dark path runs from Schur elimination to acceleration with previous interface updates. The 3,970 small points mark declarations with known source locations.</em></p>

<p align="center">
  <a href="Visualization/proof-graph.html?raw=1"><strong>Interactive graph</strong></a> &nbsp;·&nbsp;
  <a href="docs/figures/proof-graph.pdf?raw=1">Vector PDF</a> &nbsp;·&nbsp;
  <a href="Visualization/media/proof-graph.mp4?raw=1">Film · 60 fps</a> &nbsp;·&nbsp;
  <a href="Visualization/README.md#theory-labels">30&nbsp;theory&nbsp;labels</a> &nbsp;·&nbsp;
  <a href="docs/FIGURES.md">All figures</a>
</p>

The [figure book](docs/FigureBook.pdf?raw=1) contains 112 plates with links to the underlying calculations. Plates 12–14 compare trace and field errors, plates 15–22 compare FE reconstructions, and plates 58–64 show optimal cuts on graded chains and nonlinear grids. Plates 65–66 test graph connectivity and interface spectra. Plates 67–71 follow vertex BDDC from element assembly to the error at each interface node. Plates 72–80 compare scalar and matrix weights on heterogeneous grids, grounded networks and a pair of positive definite trace matrices. Plates 81–84 trace the two thresholds, the near-axis error and the finite-width peak. Plates 85–90 show the effect of primal stiffness, selection of worst directions, two-jump tests and sharp bounds on the condition number. Plates 91–92 show a sharp curvature limit and the number of test inputs required in a matrix approximation problem. Plates 93–99 compare partially observed tests and show how their directional gain bounds a linear interface step. Plates 100–102 show the effect of nonnegative stiffness, the change of optimal design and cancellation between solves. Plates 103–105 compare loss of single-step contraction with spectral instability and give the admissible relaxation range. Plate 106 shows a minimum-norm reaction consistent with a single observation. Plate 107 locates the gap between the two stability thresholds as the relaxation varies. Plates 108–112 compare fixed and varying reactions, the best constant relaxation and the allocation of probe energy.

<a id="the-model"></a>
<a id="what-is-proved"></a>
<a id="when-can-schwarz-iteration-stop"></a>

## Schwarz iteration and interface error estimates

On overlapping subdomains, each Dirichlet solve supplies the boundary values for the next solve. For nonoverlapping subdomains, the Dirichlet–Neumann method transfers a reaction force in one direction and a displacement in the other.

<p align="center">
  <a href="docs/Results.md#the-model">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/first-exchange-mobile.svg">
      <img src="Experiments/Figures/first_exchange.svg" alt="A unit trace error falls to four ninths after two overlapping solves. On a split rod the raw update reverses the sign and doubles the error.">
    </picture>
  </a>
</p>

**Overlapping intervals (a).** The error for the one-dimensional Poisson equation is affine on each interval. The overlap is $[4/5,6/5]$ in a domain of length 2. Each transfer multiplies the trace error by $2/3$, giving $4/9$ per alternating sweep.

**Coupled rods (b).** A unit error at the junction of two rods with stiffnesses 2 and 1 gives a reaction of 2 and a returned displacement of $-2$. Relaxation with weight $1/3$ cancels the error in this scalar example.

The interval calculation extends to rectangles. Let $U_n$ and $V_n$ be the exact alternating Dirichlet iterates for Laplace's equation on $[0,a]\times[0,H]$ and $[b,L]\times[0,H]$, with $0<b<a<L$ and $H>0$. Assume compatible boundary data and initial trace. Let $u$ denote the global solution and $E_n$ the larger of the two local uniform errors relative to $u$.

Measure the change in the trace on the exchange boundary at $x=a$ by

```math
D_n=\sup_{0\le y\le H}
\bigl|U_{n+1}(a,y)-U_n(a,y)\bigr|.
```

The overlap determines the contraction factor $\rho=b(L-a)/[a(L-b)]$. For every integer $k\ge 0$, the [a posteriori estimate](DDM/Stopping.lean#L34) gives

```math
E_{n+k}\le \frac{\rho^k}{1-\rho}\,D_n.
```

For the current sweep, take $k=0$. If $D_n\le(1-\rho)\tau$, then $E_n\le\tau$. This criterion uses the trace from sweep $n+1$ along the entire exchange boundary. Measurements at finitely many points also require a bound on the variation between sensors.

The factor $\rho$ tends to one as the overlap shrinks to an interior point. For any fixed sweep $n$ and any $\varepsilon>0$, the [thin-overlap example](DDM/Thin.lean#L89) admits a positive overlap for which $D_n<\varepsilon$ while the pointwise error at the midpoint of the exchange boundary exceeds $1-\varepsilon$.

For a nonoverlapping partition, [Schur elimination](DDM/Schur.lean#L101) reduces the FE system to an equation for the trace. Let $N\succ 0$ and $D\succeq 0$ denote the two interface stiffness matrices on a nonempty finite interface.

If $\beta$ is the largest generalized eigenvalue of $(N+D,N)$, the [relaxed Dirichlet–Neumann iteration](DDM/SharpDN.lean#L269) converges from every initial trace precisely when

```math
0<\omega<\frac{2}{\beta}.
```

The [assembly proof](DDM/Interface.lean#L60) recovers the original block equations from the interface fixed point.

The [subspace correction framework](https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Xu1992.pdf#page=7) treats a local solve as a correction in a subspace. For a sweep of orthogonal projections, the [Xu–Zikatanov identity](docs/Blueprint/XZ.md) relates the norm of the error operator to the cost of decomposing a vector into subspace components.

For a real H-matrix, choose positive weights $w_i$ so that the largest weighted off-diagonal row ratio is $\mu<1$. Let $R$ bound the incoming weighted maximum error. On each selected row, require the output error $y$ of the [inexact local solve](References/WeightedSchwarz.md) to satisfy

```math
\lvert (Ay)_i\rvert\le\varepsilon\,\lvert a_{ii}\rvert w_i R.
```

Suppose the patches cover every row at most $q$ times and at least once. Choose the additive damping so that $0<\theta q\le1$. If $\mu+\varepsilon<1$, the additive and successive sweeps have the following error bounds in units of $R$.

```math
\begin{aligned}
q_{\mathrm{add}} &\le 1-\theta(1-\mu-\varepsilon),\\[0.75em]
q_{\mathrm{succ}} &\le \mu+\varepsilon.
\end{aligned}
```

The condition is sharp. At $\mu+\varepsilon=1$, the [two-site construction](References/SchwarzEndpoint.lean#L74) satisfies every local test and preserves a nonzero error.

<p align="center">
  <a href="References/Figures/weighted.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/weighted-mobile.svg">
      <img src="References/Figures/weighted.svg" alt="Both the additive and multiplicative three-site examples preserve a constant error when the relative row allowance reaches 0.4.">
    </picture>
  </a>
</p>

**Overlapping patches.** In the three-site example, $\mu=0.6$ and the two patches share the middle site. Both curves reach one at $\varepsilon=0.4$.

<p align="center">
  <a href="References/Figures/weighted_proof.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/weighted-proof-mobile.svg">
      <img src="References/Figures/weighted_proof.svg" alt="The row and patch bounds lead to convergence for both sweep orders. The right branch shows a stationary error at the limiting residual.">
    </picture>
  </a>
</p>

**Proof dependencies.** The [19 weighted Schwarz theorems](References/ProofIndex.md#weightedrows) have 21 direct proof dependencies. The right branch gives the example at the limiting tolerance.

The next two tests illustrate how mesh size and stiffness affect the interpretation of a stopping tolerance.

<p align="center">
  <a href="References/Figures/increments.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/increments-mobile.svg">
      <img src="References/Figures/increments.svg" alt="A shrinking element hides a fixed trace error. A penalty on a fixed spring chain improves the residual bound only up to a strict ceiling.">
    </picture>
  </a>
</p>

**Mesh refinement (a).** As the reciprocal element length $1/h$ increases, the trace error stays at one. The sum of the two displacement increments measured in $L^2$ decreases as $2\sqrt{h/3}$. A [fixed volume tolerance](References/FieldStop.md) therefore loses control of the trace error.

**Interface stiffness (b).** Increasing the curvature penalty $k$ in a [four-piece spring chain](References/SchurAudit.md) improves the coefficient $s$ in the residual bound $sE^2\le\lVert r\rVert_2^2$. For this family the sharp coefficient remains strictly below $4-\sqrt{40/3}$.

### When does a patch have a unique solution?

A patch can lose uniqueness before an interface iteration even starts. Let $w_{ij}\ge0$ be the weight of a directed edge from site $i$ to site $j$. The diagonal term $d_i\ge0$ accounts for coupling to prescribed data. A site with $d_i>0$ is pinned.

```math
(Au)_i=d_i u_i+\sum_j w_{ij}(u_i-u_j).
```

On a finite patch, [invertibility](References/Columns/ColumnCut.lean#L1315) and the [comparison principle](References/Columns/ColumnCut.lean#L1325) are each equivalent to a path from every site to a pin along positive edges. The shortest distance supplies the [least decreasing rank](References/Columns/ColumnCut.lean#L1255) used in the proof.

<p align="center">
  <a href="References/Interfaces/grounding.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/grounding-mobile.svg">
      <img src="References/Interfaces/grounding.svg" alt="Paths to the boundary on a grounded patch and a twelve-site component with no path to a pin">
    </picture>
  </a>
</p>

**Grounded and disconnected patches.** Each square represents an unknown. A path of four edges connects the marked interior site to the boundary in (a). Removing all edges around the orange block in (b) leaves a nonzero field with zero residual. Set the field to one on those 12 sites and zero elsewhere. The [exact stencil calculation](References/Interfaces/README.md#grounding-on-a-patch) checks every row. For continuous nondecreasing local reactions vanishing at zero, [the patch theorem](References/Columns/ColumnCut.lean#L1364) uses reachability as a sufficient condition together with nonnegative, trace-supported loads bounded by the pinned weights.

## Vertex BDDC under mesh refinement

How much of the conditioning comes from the mesh, and how much comes from averaging the two subdomain solutions? Two reflected squares give a case in which the effects can be separated exactly.

Consider scalar diffusion with positive constants $a$ on the left and $b$ on the right. The outer vertical sides have zero Dirichlet data. The horizontal sides have zero flux. Each half has a reflected mesh of linear triangles with $n$ intervals per side. Balancing domain decomposition by constraints (BDDC) identifies the two endpoint values and keeps the interior trace nodes local during the auxiliary solve.

<p align="center">
  <a href="References/Interfaces/assembly.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/assembly-mobile.svg">
      <img src="References/Interfaces/assembly.svg" alt="Reflected grids and the two shared corners of a partially assembled interface">
    </picture>
  </a>
</p>

**Assembly for four intervals.** Five values describe the continuous edge. The two local copies have ten values before assembly. Identifying the two corners gives eight unknowns. Condensing the interior nodes on each square gives the [assembled Schur form](References/Interfaces/DualPrimal.lean#L814)

```math
S_\Gamma=aS+bS=(a+b)S,
```

where $S$ is the unit-coefficient form on either square. Reflection makes the two unscaled forms identical.

<p align="center">
  <a href="References/Interfaces/coarse.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/coarse-mobile.svg">
      <img src="References/Interfaces/coarse.svg" alt="Lower and upper minimum-energy vertex functions">
    </picture>
  </a>
</p>

**The two vertex functions.** Prescribing a unit value at one corner and zero at the other determines a unique [minimum-energy extension](References/Interfaces/DualPrimal.lean#L838). The square markers identify the unit values. The [coarse space](References/Interfaces/DualPrimal.lean#L564) has dimension two for every resolution. The [complementary space](References/Interfaces/DualPrimal.lean#L567) of traces vanishing at both corners has dimension $n-1$.

Write a trace as $u=c+d$ with coarse component $c$ and corner-free component $d$. Let $t$ denote the weight on the left trace and $1-t$ the weight on the right. The [constrained equations](References/Interfaces/Mesh.md#the-constrained-solve) determine the action of the preconditioned operator $K_t$.

```math
K_tu=c+\gamma d.
```

The factor multiplying the fine component is

```math
\gamma=(a+b)\left(\frac{t^2}{a}+\frac{(1-t)^2}{b}\right).
```

Both subspaces have positive dimension when $n\ge 2$. The [exact spectral condition number](References/Interfaces/DualPrimal.lean#L862) follows from the two attained eigenvalues.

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

**Refinement and coefficient contrast.** Panel (a) compares six meshes with 2 to 64 intervals per side. Each horizontal line illustrates the [refinement theorem](References/Interfaces/DualPrimal.lean#L868). At fixed coefficients and weight, the condition number is independent of $n$. Panel (b) fixes $n=16$ and $b/a=16$. The 41 circles represent matrix calculations at equally spaced weights. Across [101 comparisons](References/Interfaces/refinement.csv), the largest absolute eigenvalue discrepancy was $3.70\times10^{-13}$.

<p align="center">
  <a href="References/Interfaces/correction.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/correction-mobile.svg">
      <img src="References/Interfaces/correction.svg" alt="Separate coarse and fine trace components and the result of applying two averaging rules">
    </picture>
  </a>
</p>

**One application to a known trace.** With $a=1$ and $b=16$, equal weights preserve $c$ and multiply $d$ by $289/64=4.515625$. The [coefficient weight](References/Interfaces/DualPrimal.lean#L644) $t=1/17$ gives $K_tu=u$. Green circles coincide with the reference trace at all 17 nodes. This exact cancellation uses proportional local Schur forms. For general partitions the analysis depends on the energy of the averaging projection.

<p align="center">
  <a href="References/Interfaces/weight_detail.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/weight-detail-mobile.svg">
      <img src="References/Interfaces/weight_detail.svg" alt="The two sampled weights nearest the minimum and the signed error along the interface">
    </picture>
  </a>
</p>

**Sampled and exact weights.** Panel (a) shows the two samples nearest the minimum. The best of the 41 samples is $t=0.05$. The exact minimizer lies between that sample and the next.

| Left weight | Spectral condition number |
|---|---:|
| Equal, $1/2$ | 4.515625 |
| Best sample, $1/20$ | 1.00140625 |
| Coefficient, $1/17$ | 1 |

Panel (b) compares equal and coefficient weighting on the prescribed trace. Equal weighting gives a [maximum absolute error](References/Interfaces/Mesh.md#weight-resolution-and-nodal-error) of $495/256$ at heights $1/4$ and $3/4$, with opposite signs. The coefficient-weighted error vanishes at every node.

[Derivation and sources](References/Interfaces/Mesh.md) · [Matrix calculations](References/Interfaces/mesh.py) · [Nodal values](References/Interfaces/correction.csv) · [Five vector figures](References/Interfaces/mesh.pdf?raw=1)

## What determines the best BDDC weight?

The [proportional calculation](#vertex-bddc-under-mesh-refinement) needs only a coefficient ratio. For heterogeneous materials the answer depends on whether the local Schur operators are available. Let $t$ weight the left trace and $1-t$ the right trace. We minimize the spectral condition number $\kappa(t)$ of the preconditioned interface operator.

**A weight for a material class.** On the reflected triangular grids, allow each pair of corresponding triangles to have its own positive coefficients. If the left-to-right ratio lies in $[l,u]$ with $l>0$, the [unique minimax weight](References/Interfaces/DualPrimal.lean#L1542) and the two endpoint factors are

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

**A sharp bound at every resolution.** The larger of $g(l,t)$ and $g(u,t)$ gives the worst condition number over all admissible left materials for any fixed right material. At $l=1/4$ and $u=16$ the two curves meet at $t=2/3$ with value $85/36$. The [seven mixed grids](References/Interfaces/contrast.csv) compare the same three choices of averaging rule. Each grid has its own material pattern.

**A weight for one interface.** Let $A$ and $B$ be the full real symmetric positive definite trace forms. Write $A[d]=d^\top A d$. For each nonzero admissible jump $d$, minimize $A[x]+B[y]$ subject to $x-y=d$ and call this minimum $J_d$. The primal values in the pair must agree but may adjust during minimization. For any nonzero proper linear jump space $D$, the [single-jump theorem](References/Interfaces/DualPrimal.lean#L2283) gives

```math
\min_t\kappa(t)=
\max_{0\ne d\in D}
\frac{A[d]B[d]}{(A[d]+B[d])J_d}.
```

A maximizing jump $`d_*`$ gives the weight $`t_*=A[d_*]/(A[d_*]+B[d_*])`$. The [derivation](References/Interfaces/Contrast.md#the-spectral-problem) also bounds the loss from using another weight.

<p align="center">
  <a href="References/Interfaces/saddle.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/saddle-mobile.svg">
      <img src="References/Interfaces/saddle.svg" width="1080" alt="The even and odd jump quotients cross with opposite slopes. The stationary combination has its minimum at the crossing.">
    </picture>
  </a>
</p>

**Two coincident worst modes.** A [single inclusion](References/Interfaces/Contrast.md#two-active-modes-on-a-p1-grid) touches the interface of two triangular meshes with three intervals per side. The optimal weights are 0.88747 and 0.67067. The even and odd modes have opposite slopes at the crossing. Their stationary combination attains the same value. In the soft inclusion case the condition number falls from **2.08696** at the robust weight to **1.02998** at the optimum for that pair. The [rational energies](References/Interfaces/parity.csv) determine the crossing without a parameter sweep.

**What diagonal blocks omit.** Consider two grounded networks with four trace variables. They have the same dual and primal diagonal blocks on each side, but the [couplings between these blocks](References/Interfaces/Contrast.md#four-visible-blocks) differ. A rule that sees only the four blocks must select one common scalar. For conductance ratio $p\ge1$, the [sharp relative cost](References/Interfaces/Contrast.md#the-price-of-a-common-weight) of that restriction is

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

**The cost of missing coupling data.** For $p=4$ the two networks prefer weights 0.2 and 0.8. Equal averaging minimizes the worse relative cost. The circles in panel (b) show [nine independent matrix tests](References/Interfaces/penalty.csv). The [formal counterexample](References/Interfaces/DualPrimal.lean#L2934) rules out any contrast-independent factor for scalar choices based only on those blocks. The primal constraints remain fixed.

**What changes with a matrix weight?** Let $d=x-y$ be the jump and $A_D,B_D$ the two stiffness forms restricted to the jump space. Both rules return $x-w$. The [deluxe correction](References/Interfaces/Contrast.md#matrix-weights-on-the-same-data) solves a small system on that space.

```math
\begin{aligned}
w_{\mathrm{scalar}}&=(1-t)d,\\[7pt]
(A_D+B_D)w_{\mathrm{deluxe}}&=B_Dd.
\end{aligned}
```

If the energy ratio on that space lies between $1/p$ and $p$, equal averaging costs at most $(p+1)^2/(4p)$ times the best matrix condition number. This [upper bound](References/Interfaces/DualPrimal.lean#L3286) holds for any nonzero proper jump space in finite dimensions. The two networks [attain the bound](References/Interfaces/DualPrimal.lean#L3314) for the best scalar rule using the four diagonal blocks. A [single matrix](References/Interfaces/DualPrimal.lean#L3356) uses just the two dual blocks and attains **65** on both networks at $p=64$.

<p align="center">
  <a href="References/Interfaces/deluxe.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/deluxe-mobile.svg">
      <img src="References/Interfaces/deluxe.svg" width="1080" alt="Two traces yield a jump and a correction. As the hidden couplings change, the optimal scalar weight moves from 0.2 to 0.8 while the matrix correction remains fixed.">
    </picture>
  </a>
</p>

**Scalar and matrix corrections.** Panels (a) and (b) show which operator acts on the jump. In (c) and (d) the conductance ratio is four. Varying the [left coupling share](References/Interfaces/corrections.csv) changes only the off-diagonal entries. The optimal scalar and matrix condition numbers agree at both endpoints. At equal coupling they are **1.66015625** and **1.0625**. Panel (d) reports the ratio to the matrix value at the same share.

**Does full information remove the gap?** Let the two hidden coupling strengths $q,r$ vary independently between zero and four. They leave all four diagonal blocks unchanged. At $(4,0)$ and $(0,4)$ a scalar can match the matrix optimum, but the two systems require different weights. Along $q=r$, the [best scalar chosen from the full system](References/Interfaces/DualPrimal.lean#L3721) still gives a condition number $25/16$ times the matrix optimum.

<p align="center">
  <a href="References/Interfaces/links.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/links-mobile.svg">
      <img src="References/Interfaces/links.svg" width="1080" alt="Optimal weight and condition number ratio for independent left and right couplings. The white circle marks two equal strengths.">
    </picture>
  </a>
</p>

**Independent couplings.** Panel (a) gives the [unique optimal scalar](References/Interfaces/DualPrimal.lean#L3866). Panel (b) divides its condition number by the deluxe value. The dashed line $q+r=4$ follows the preceding experiment. The circle marks the [exact midpoint calculation](References/Interfaces/DualPrimal.lean#L3730). The [closed form](References/Interfaces/Contrast.md#independent-links) was checked against [1,681 assembled spectra](References/Interfaces/links.csv). Let $W_0$ map the jump to the deluxe correction. For $p\ge1$, fix the dual blocks to $\mathrm{diag}(p,1)$ and $\mathrm{diag}(1,p)$ on a trace space with two dual and two primal coordinates. Every positive definite completion gives the [same relative cost](References/Interfaces/DualPrimal.lean#L3529) for equal weighting.

```math
\frac{\kappa(1/2)}{\kappa(W_0)}
=\frac{(p+1)^2}{4p}.
```

<a id="two-diagonal-weights"></a>

**Can a single jump determine two weights?** For one scalar, a maximizing jump can certify the optimum. With two independently chosen diagonal entries, that argument can fail. Take the [three-coordinate example](References/Interfaces/Contrast.md#two-diagonal-weights). The first two coordinates may jump and the third is shared. Let $R$ denote the complementary energy divided by the minimum energy for a prescribed jump $d$. Write $w=(s,t)$ for the two real correction weights.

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

**Order of the choices.** Panel (a) shows the slice $s=t$. The two curves correspond to jumps $(1,1)$ and $(1,-1)$. Their intersection gives the [unique optimum over the entire plane](References/Interfaces/DualPrimal.lean#L3960), at $s=t=5/8$. Panel (b) lets the weights change with the jump direction. The angle is measured in degrees. Filled dots are the values on coordinate axes. Open circles mark the excluded limits. The [strict gap](References/Interfaces/DualPrimal.lean#L4005) shows why a test on just one real jump can underestimate the worst cost of a fixed diagonal rule.

## Bounded diagonal weights

For the [same two subdomains](References/Interfaces/Bounded.md#the-trace-problem), constrain each correction weight to $I_h=[1/2-h,1/2+h]$ with $h\ge0$. Half-width $h=0$ forces equal averaging and $h=1/2$ permits every convex combination. For a nonzero jump $d$ write $m_h(d)$ for the least quotient achievable after observing that jump.

```math
\begin{aligned}
 C(h)&=\min_{w\in I_h^2}\max_{d\ne0}R(w,d),\\[7pt]
 V(h)&=\max_{d\ne0}m_h(d).
\end{aligned}
```

The [smallest eigenvalue](References/Interfaces/DualPrimal.lean#L5085) of the fixed preconditioned operator is one. Its [best condition number](References/Interfaces/DualPrimal.lean#L5001) is $C(h)$, achieved only when both weights equal $1/2+\min(h,1/8)$. A different pair for each jump gives the lower bound $V(h)$. Such a fit need not define a single linear operator.

<p align="center">
  <a href="References/Interfaces/bounded.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/bounded-mobile.svg">
      <img src="References/Interfaces/bounded.svg" width="1080" alt="The two values separate above one eighth. An interval of maximizing ratios at the first switch gives way to a single ratio that falls to zero at four seventeenths.">
    </picture>
  </a>
</p>

**When can one jump certify the fixed optimum?** Panel (a) shows the [two thresholds](References/Interfaces/DualPrimal.lean#L4734). In (b), $r$ is the smaller absolute jump component divided by the larger. At $h=1/8$, [all ratios from one half to one](References/Interfaces/DualPrimal.lean#L4844) maximize the fitted quotient for components of the same sign. At and above $4/17$ [only the axes](References/Interfaces/DualPrimal.lean#L4850) maximize it. The vertical segment represents a tie.

| Half-width | Best fixed value | Worst fitted value | Maximizing ratio for the fit |
|---|---:|---:|---:|
| $0$ | $28/13$ | $28/13$ | $1$ |
| $1/8$ | $7/4$ | $7/4$ | $[1/2,1]$ |
| $3/16$ | $7/4$ | $1.68220702$ | $0.40404925$ |
| $4/17$ to $1/2$ | $7/4$ | $28/17$ | $0$ |

The decimals are rounded. The [interior formula](References/Interfaces/Bounded.md#two-thresholds) comes from a double root of a quadratic. The [1,089 half-widths](References/Interfaces/bounded.csv) include both transitions. The [largest gap](References/Interfaces/DualPrimal.lean#L4716) is $7/4-28/17=7/68$.

## Directions near a coordinate axis

Subtract the unrestricted minimum for each jump *before* taking a supremum. Let $m_\infty$ allow all real weights. Write $E_h=m_h-m_\infty$ and $S(h)=\sup_{d\ne0}E_h(d)$. For aligned jumps with positive component ratio $r\le1$, put $a=4h$ and $`v_+=\max(0,v)`$.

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

**The endpoint changes the answer.** The [open point](References/Interfaces/DualPrimal.lean#L5634) in (a) gives the right limit $7/17$. The filled point gives $E_h(1,0)=0$. In (b) the horizontal position is proportional to $\sqrt h$, with ticks labeled by $h$. The diamond marks $(17-\sqrt{273})/16$. From $h=1/17$ the [supremum](References/Interfaces/DualPrimal.lean#L5560) is exactly $7/17$ and no jump attains it. Each fixed positive ratio [reaches zero](References/Interfaces/DualPrimal.lean#L5272) at $h=1/(4r)$. [All three branches](References/Interfaces/Bounded.md#the-cost-of-restricting-a-fit) · [Data](References/Interfaces/excess.csv)

For $h\ge1/4$ only $0<r<1/(4h)$ can give positive excess. Magnify this interval by setting $t=4hr$. Let $G_h(t)=E_h(1,t/(4h))$ and $H_h(t)=h[G_h(t)-g(t)]$. On $0<t\le1$ the [limiting profile and first correction](References/Interfaces/DualPrimal.lean#L5830) are

```math
\begin{aligned}
 g(t)&=\frac{7(1-t)^2}{17},\\[6pt]
 c(t)&=\frac{14t(1-t)^2}{289}.
\end{aligned}
```

Set $g(0)=c(0)=0$. For $h\ge1$ the uniform estimate includes the axis.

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

**The error after magnification.** The inset in (a) resolves the differences between the finite profiles. Panel (b) plots $H_h$ and its limit $c$. The [limiting peak](References/Interfaces/DualPrimal.lean#L5859) is $56/7803$ at $t=1/3$. Width denotes the half-width $h$. Values above $1/2$ allow signed weights. [Derivation](References/Interfaces/Bounded.md#directions-near-an-axis) · [601 rescaled ratios](References/Interfaces/layer.csv)

<p align="center">
  <a href="References/Interfaces/finite.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/finite-mobile.svg">
      <img src="References/Interfaces/finite.svg" width="1080" alt="The unique maximizer at each finite half-width moves toward one third from below. Its displacement times the half-width approaches twenty-five over eight hundred sixteen.">
    </picture>
  </a>
</p>

**How far does the peak move?** At each $h\ge1$ the [unique maximizer](References/Interfaces/DualPrimal.lean#L6035) $t_h$ of $H_h$ lies strictly between zero and one third. It [increases with the half-width](References/Interfaces/DualPrimal.lean#L6138). At $h=1$ the peak occurs at $t_h\approx0.295386$. The [leading displacement](References/Interfaces/DualPrimal.lean#L6090) and [next term](References/Interfaces/DualPrimal.lean#L6207) give

```math
\begin{aligned}
 s_h&=h(1/3-t_h),\\[6pt]
 \lim_{h\to\infty}s_h&=\frac{25}{816},\\[7pt]
 \lim_{h\to\infty} h\left(s_h-\frac{25}{816}\right)
 &=\frac{49771}{5992704}.
\end{aligned}
```

The horizontal axes use logarithmic spacing. The plot shows the first 321 of [513 sampled half-widths](References/Interfaces/finite.csv), through $h=32$. At $h=256$, $s_h\approx0.03066969$, compared with a limit of $0.03063725$. The [finite scaled shift](References/Interfaces/DualPrimal.lean#L6183) always exceeds its limit. These constants describe the specified trace matrices.

[Derivation and numerical checks](References/Interfaces/Bounded.md#peak-location-at-finite-width) · [Interface figures](References/Interfaces/scaling.pdf?raw=1) · [Source comparisons](References/Interfaces/ScalingSources.md)

## Primal stiffness and diagonal averaging

Keep the two dual blocks fixed and change only the primal diagonal of each [local trace matrix](References/Interfaces/Phases.md#elimination-of-the-primal-coordinate) from $14$ to $\tau/2$. Both matrices are positive definite for $\tau>16$. Denote the optimal fixed condition number by $C_\tau$ and the worst energy quotient after fitting to a single jump by $V_\tau$. Both use the original energy scale. The [derivation](References/Interfaces/Phases.md) removes a common factor $(1+b)/3$.

The coupling $b$ and the two critical half-widths are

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

The [best fixed weights](References/Interfaces/DualPrimal.lean#L7347) on the right trace are both $1/2+\min(h,h_1)$. For $b<2/5$ a gap [opens](References/Interfaces/DualPrimal.lean#L6569) above $h_1$ and [stops growing](References/Interfaces/DualPrimal.lean#L8647) at $h_2$. For $b\ge2/5$ the two values agree at every width.

<p align="center">
  <a href="References/Interfaces/phase.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/phase-mobile.svg">
      <img src="References/Interfaces/phase.svg" width="1080" alt="Thresholds in the half-width of the weight interval and the saturated difference between fixed and fitted values">
    </picture>
  </a>
</p>

**A sharp comparison.** The black points in (a) recover $1/8$ and $4/17$ at the original stiffness $\tau=28$. Panel (b) plots the difference at saturation over [438 couplings](References/Interfaces/phase.csv). Over this entire matrix family the [sharp bounds](References/Interfaces/DualPrimal.lean#L8663) are

```math
\begin{aligned}
 \frac{C_\tau}{V_\tau}&\le 8-4\sqrt3,\\[9pt]
 C_\tau-V_\tau&\le
  \frac{5}{12}(4-2\sqrt3)^2 .
\end{aligned}
```

Equality in either holds exactly for $\tau=80/3$ and $h\ge1/4$. Thus the largest ratio is about $1.07180$ and the largest absolute difference is about $0.11966$.

<p align="center">
  <a href="References/Interfaces/primal.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/primal-mobile.svg">
      <img src="References/Interfaces/primal.svg" width="1080" alt="Assembled eigenvalues versus primal stiffness and relative fitted energy versus component ratio">
    </picture>
  </a>
</p>

**Which jump is worst?** Panel (a) compares the saturated values on a logarithmic stiffness scale. The dots give selected eigenvalues of the assembled operator. In (b) the component ratio $r$ is the smaller absolute component of the jump divided by the larger. Each [fitted curve](References/Interfaces/primal.csv) is divided by its value on an axis. At $b=h=1/4$ every aligned ratio [ties for the maximum](References/Interfaces/DualPrimal.lean#L6714). At $b=1/4$ and $h=1/2$, only the [two endpoints](References/Interfaces/DualPrimal.lean#L6719) maximize it.

### Direction selection near a tie

The worst direction can change abruptly. Choose any $0<r<1$, write $a=4h$ and increase $a$ toward one with $r<a<1$. Set

```math
 b_r(a)=
 \frac{a(1-r^2)+(1-a^2)r}
      {4-(3+a^2)r^2}.
```

This [choice of coupling](References/Interfaces/DualPrimal.lean#L7416) holds the unique maximizing ratio at $r$. All these paths approach the same parameter pair. Consequently [no continuous selection](References/Interfaces/DualPrimal.lean#L7476) of a maximizing ratio exists there.

<p align="center">
  <a href="References/Interfaces/fan.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/fan-mobile.svg">
      <img src="References/Interfaces/fan.svg" width="1080" alt="Parameter paths approach the same tie with four distinct prescribed worst ratios and a fifth limit along fixed coupling">
    </picture>
  </a>
</p>

**Four prescribed directions and a fixed coupling.** The dotted path keeps $b=1/4$ and has [limiting ratio](References/Interfaces/DualPrimal.lean#L7592) $\sqrt6-2\approx0.44949$. At the endpoint, the vertical segment represents all maximizing ratios. The [141 widths](References/Interfaces/fan.csv) include the limiting row. For approaches from $a<1$, the [rate formula](References/Interfaces/Phases.md#rate-of-approach) gives the limiting ratio whenever the rate has a finite or infinite limit.

### Two tests for a fixed operator

A single jump can underestimate the fixed optimum. Testing one common pair of weights on [a mixture](References/Interfaces/DualPrimal.lean#L8082) of [at most two jumps](References/Interfaces/DualPrimal.lean#L8141) recovers it. In the strict region [two independent real directions are necessary](References/Interfaces/DualPrimal.lean#L8047).

At $\tau=28$ and $h=1/4$, normalize the energy of each jump by its own minimum input energy. Assign probability $p$ to $(1,1)$ and $1-p$ to $(1,-1)$. After minimizing over both weights the [mean quotient](References/Interfaces/DualPrimal.lean#L8241) is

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

**The effect of sharing weights.** In (a) the horizontal coordinate is four times the deviation of either weight from $1/2$. At $p=13/20$, the optimal right-trace weights are both $5/8$. In (b) the two weights are fitted independently at each of [401 probabilities](References/Interfaces/mixed.csv). The maximum is $7/4$. The optimized mean $E(p)$ exceeds the worst single-jump value $28/17$ [exactly when](References/Interfaces/DualPrimal.lean#L8394) $13/34<p<143/150$.

### Sensitivity of the condition number

Let $d$ be four times the largest absolute error in either averaging weight. Put $z=4h_1$ and $\Delta=1+z^2-2bz$. For $0<b<2/5$ and $h>h_1$, the condition number $\kappa$ of any admissible pair satisfies

```math
\begin{aligned}
 \kappa-C_\tau&\ge S d+T d^2,\\[7pt]
 S&=\frac{1+b}{3}\,\frac{2z(1-z^2)}{\Delta},\\[7pt]
 T&=\frac{1+b}{3}\,\frac{z^2}{\Delta}.
\end{aligned}
```

The [linear coefficient](References/Interfaces/DualPrimal.lean#L8539) cannot be increased. A tolerance $\varepsilon$ on excess condition number therefore limits the error in each averaging weight to $\varepsilon/(4S)$.

<p align="center">
  <a href="References/Interfaces/sharp.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/sharp-mobile.svg">
      <img src="References/Interfaces/sharp.svg" width="1080" alt="Sharp growth coefficient and the slope of the excess along a perturbation of the reference weights">
    </picture>
  </a>
</p>

**Sharp linear growth.** Panel (a) places the [maximum slope](References/Interfaces/DualPrimal.lean#L8850) near [coupling](References/Interfaces/DualPrimal.lean#L8894) $0.271838$, distinct from the coupling $1/4$ that maximizes the gap. Panel (b) shows the excess divided by $d$ along the [specified perturbation](References/Interfaces/Phases.md#sensitivity-of-a-fixed-operator) at $\tau=28$. The [secant slopes](References/Interfaces/sharp.csv) approach $7/23$ as $d$ decreases to zero.

<p align="center">
  <a href="References/Interfaces/contact.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/contact-mobile.svg">
      <img src="References/Interfaces/contact.svg" width="1080" alt="The actual and predicted excess in condition number coincide at two distinct displacements">
    </picture>
  </a>
</p>

**Sharp quadratic growth at finite displacement.** Set $\tau=208/9$ and $h=1/4$. Decrease one offset from $2/3$ and keep the other fixed. The [quadratic coefficient](References/Interfaces/DualPrimal.lean#L9091) $26/141$ is optimal with $S$ fixed. At $d=7/24$, the increase in condition number is exactly $91/864$. Panel (b) magnifies the difference between the measured and predicted increases. The two contacts are included in the [481 displacements](References/Interfaces/contact.csv).

**Sharp quadratic growth at vanishing displacement.** The [reference problem](References/Interfaces/Phases.md#sharp-curvature-at-the-reference-stiffness) has $\tau=28$. Let $d$ be the larger absolute change in the offsets from $s=t=1/2$. For $h>1/8$, the [best quadratic coefficient](References/Interfaces/DualPrimal.lean#L9189) with linear coefficient $7/23$ fixed is

```math
\begin{aligned}
 \kappa(s,t)&\ge\frac74+\frac7{23}d+T_{\ast}d^2,\\[8pt]
 T_{\ast}&=\frac{5075}{36501}.
\end{aligned}
```

A [test direction that varies with the displacement](References/Interfaces/DualPrimal.lean#L9122) improves the earlier coefficient $7/69$ by 37.05%. This time [equality requires](References/Interfaces/DualPrimal.lean#L9179) $d=0$.

<p align="center">
  <a href="References/Interfaces/tilt.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/tilt-mobile.svg">
      <img src="References/Interfaces/tilt.svg" width="1080" alt="The curvature ratio tends to 5075/36501 from above. The gap on the tangent ray is bounded by a linear function of the displacement.">
    </picture>
  </a>
</p>

**Approach to the sharp coefficient.** Take $h=1/4$ and $(s,t)=(1/2-d,1/2+7d/23)$. Subtract $7/4+(7/23)d$ from the condition number and divide by $d^2$. The open circle in (a) marks the limit. Panel (b) shows the positive excess over this limit and its [upper bound](References/Interfaces/DualPrimal.lean#L9159) $7d/13$. The [numerical data](References/Interfaces/tilt.csv) resolve distances down to $2^{-40}$.

[Proofs and formulas](References/Interfaces/Phases.md) · [Source comparisons](References/Interfaces/ScalingSources.md#sharp-growth-of-the-fixed-quotient) · [Interface figures](References/Interfaces/scaling.pdf?raw=1)

## How many test vectors are necessary?

Two jumps suffice for the two-dimensional interface above. To see how the number depends on the space, consider a real symmetric approximation $X$ to the identity subject to $\mathrm{tr}(X)=0$. For $r$ inputs $w_j$ with total squared norm one, write

```math
 F_r(X,w)=\sum_{j=1}^r\|(I-X)w_j\|_2^2 .
```

The fitted test chooses one matrix for all $r$ inputs after seeing them. The fixed test uses the same matrix for every possible collection. In dimension $n$ the [two orders of optimization](References/Interfaces/BlockTests.md) give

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

For $r<n$, [choose a unit vector](References/Interfaces/DualPrimal.lean#L9432) $v$ perpendicular to all inputs. The residual $I-X=nvv^\top$ vanishes on each input. The [normalized coordinate frame](References/Interfaces/DualPrimal.lean#L9505) forces a squared loss of at least one. The zero approximation attains this bound. For $r>n$, append zero probes or use a [normalized tight frame](References/Interfaces/DualPrimal.lean#L9763).

<p align="center">
  <a href="References/Interfaces/blocktest.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/blocktest-mobile.svg">
      <img src="References/Interfaces/blocktest.svg" width="1080" alt="Separate fits follow a circle in the coefficient plane. For dimension n, the matrix of optimal losses first reaches one at n inputs.">
    </picture>
  </a>
</p>

**Exact fits and fixed operators.** In (a) the input is $(\cos\theta,\sin\theta)$ and the horizontal coordinate is $\theta/\pi$. The two entries $\cos(2\theta)$ and $\sin(2\theta)$ determine a matrix that fixes this input. In (b) the [36 cases](References/Interfaces/blocktest.csv) use normalized coordinate vectors. The highlighted row shows why two vectors can miss the entire fixed error in dimension three.

In [dimension two with one input](References/Interfaces/DualPrimal.lean#L9398), the approximation space has dimension two. The resulting values 0 and 1 contradict the general real-matrix equality proposed in [Conjecture 23](https://depositonce.tu-berlin.de/bitstreams/f1c1a6dd-068c-40e8-a7dd-19bf270155bd/download#page=23) of Faber, Liesen and Tichý (2026). The matrix pair appears in [Ambrozie, Kuzma and Müller, Example 3.1](https://www.imar.ro/~purice/Inst/2013/CAmbrozie/proc10184.pdf#page=7). In [dimension three with two inputs](References/Interfaces/DualPrimal.lean#L9524), the same gap contradicts the unrestricted two-copy equality in [Theorem 24, equation (4.3)](https://depositonce.tu-berlin.de/bitstreams/f1c1a6dd-068c-40e8-a7dd-19bf270155bd/download#page=24). Taking square roots preserves both values. These examples concern arbitrary matrix approximation spaces. The polynomial spaces used by GMRES have additional structure.

[Proof and assumptions](References/Interfaces/BlockTests.md) · [Comparison with the published statements](References/Interfaces/ScalingSources.md#two-real-tests-in-matrix-approximation)

## Displacement tests under partial loss

Suppose a reaction map is tested on $r$ prescribed displacements in $\mathbb R^n$. Normalize the probes by $\sum_i\lVert w_i\rVert_2^2=1$. In scenario $i$, probe $i$ loses a fraction $1/s_i$ of its energy, where $s_i\ge1$. The other probes keep their original amplitudes. Write $W_i$ for the resulting block and $Q_i=W_i W_i^\top$. Each scenario uses one fitted residual $R$ for the entire block.

```math
\begin{aligned}
Q_i&=\sum_j w_jw_j^\top-\frac{w_iw_i^\top}{s_i},\\[9pt]
G_i&=\min_{R=R^\top, \mathrm{tr}R=n}
       \lVert R W_i\rVert_F^2 .
\end{aligned}
```

A larger $G_i$ makes it harder to conceal an error of the prescribed trace. The [minimum](References/Interfaces/DualPrimal.lean#L9724) is $n^2/\mathrm{tr}(Q_i^{-1})$ for an invertible moment and [zero](References/Interfaces/DualPrimal.lean#L9645) otherwise. The A criterion maximizes $G=\min_i G_i$. The E criterion maximizes the weakest squared response $D=\min_i\lambda_{\min}(Q_i)$. This second quantity controls the action of **any fixed linear reaction error**, including a nonsymmetric map.

<p align="center">
  <a href="References/Interfaces/retention.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/retention-mobile.svg">
      <img src="References/Interfaces/retention.svg" width="1080" alt="In the plane all three curves coincide up to 16/7. The unrestricted score reaches 36/49 at x = 19/7. In four dimensions it reaches 400/529 at x = 23/12.">
    </picture>
  </a>
</p>

**Unequal losses.** The horizontal coordinate is $x=s_1$. The strengths are $(x,9/7,1)$ in (a) and $(x,11/6,22/15,1,1)$ in (b). The dashed line imposes $\sum_i w_iw_i^\top=I/n$. The unrestricted optima [in the plane](References/Interfaces/DualPrimal.lean#L12660) and [in four dimensions](References/Interfaces/DualPrimal.lean#L12676) eventually exceed these tight-frame scores by 2.04% and 1.39%. The upper bound is $(B-n)/(B-n+1)$ for $B=\sum_i s_i$.

<p align="center">
  <a href="References/Interfaces/allocation.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/allocation-mobile.svg">
      <img src="References/Interfaces/allocation.svg" width="1080" alt="The first probe takes half the energy at 16/7 in the plane, then its share falls to 3/7. In four dimensions the last two probes receive equal energy.">
    </picture>
  </a>
</p>

**Energy in each displacement.** Each curve gives the squared length of one optimal probe. In (a) the first share reaches $1/2$ at $x=16/7$ and falls to $3/7$ at $x=19/7$. In (b) the final two shares coincide. The [244 allocations](References/Interfaces/retention.csv) give 930 individual loss scenarios. The [derivation](References/Interfaces/ProbeDesign.md) gives both designs and the equality conditions.

### The cost of protecting the weakest direction

In the planar example with $x\ge16/7$, the first probe lies on one axis. The two others lie on the perpendicular axis and share their energy in the ratio $9:7$. The optimal first shares for the two criteria are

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

**Comparison at fixed strength.** For $x=3$, moving the first share from $3/7$ to $27/59$ raises $D$ from $2/7$ to $18/59$ and lowers $G$ from $36/49$ to $216/295$. Both criteria select the [same allocation](References/Interfaces/DualPrimal.lean#L13116) at $x=16/7$ and $x=4$. The [paired calculations](References/Interfaces/direction.csv) cover 481 planar and 435 four-dimensional cases.

For a required floor $D\ge d$, the [optimal first share](References/Interfaces/DualPrimal.lean#L13053) is the nearest point to $p_A$ in the following interval, provided it is nonempty.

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

**Planar tradeoff.** The vertical coordinate is $100(1-G/G_A)$, where $G_A=36/49$ for both panels. The [338 points](References/Interfaces/frontier.csv) run from the A optimum to the E optimum. With $x=3$, a 6.78% gain in the weakest response costs 0.339% in score. With $x=5$, the first share decreases and a 2.75% gain costs 0.102%.

### How many corners can the optimal score have?

Let $F(d)$ be the maximum of $G$ over all probe sets with $D\ge d$. An interior corner is a positive floor below the feasibility limit at which two distinct lines support the graph from above. A change in the set of active constraints can leave the slope continuous.

<p align="center">
  <a href="References/Interfaces/switches.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/switches-mobile.svg">
      <img src="References/Interfaces/switches.svg" width="1080" alt="The optimal score stays at 81/289 until the first threshold, then falls to about 0.25664. The second scenario's multiplier drops from 36/91 to zero while the third rises from 55/91 to one.">
    </picture>
  </a>
</p>

**Three probes in three dimensions.** For $s=(2,103/91,100/91)$ the [four rational formulas](References/Interfaces/DualPrimal.lean#L14527) meet at $72/1751$, $180/4223$ and $36/829$. At the middle transition, scenarios 2 and 3 tie and the weight of scenario 2 reaches zero. The [differences between adjacent formulas](References/Interfaces/DualPrimal.lean#L14552) vanish quadratically. The [193 samples](References/Interfaces/switches.csv) include all three transitions.

**Sharp bound.** In dimension $n$ there are [at most](References/Interfaces/DualPrimal.lean#L16972) $n-1$ interior corners for any number of probes. For every $r\ge n$ an [explicit construction](References/Interfaces/DualPrimal.lean#L17517) attains this bound. The underlying problem permits arbitrary real probe directions. Its [scalar reduction](References/Interfaces/DualPrimal.lean#L14116) uses the clipped leverage values $\ell_i=\min(1,s_i/q)$ with $q>1$ and $\sum_i\ell_i=n$ whenever a positive score is possible. Set $h_i=\ell_i/(s_i-\ell_i)$. Each corner occurs at a nonmaximal value $k$ among the $h_i$, at the floor

```math
\begin{aligned}
A_k&=1+1/k,\\[5pt]
d_k&=\frac{1}{\sum_i\ell_i\max(1+h_i,A_kh_i)}.
\end{aligned}
```

The [finite test](References/Interfaces/Corners.md#the-finite-test) distinguishes actual corners from candidates using two sums over the rows with $h_i>k$.

<p align="center">
  <a href="References/Interfaces/corners.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/corners-mobile.svg">
      <img src="References/Interfaces/corners.svg" width="1080" alt="The relative loss in trace score has five corners. The first slope jump is about 0.052 and the fifth is about 0.827 in percentage points per unit of normalized gain.">
    </picture>
  </a>
</p>

**Five corners in six dimensions.** For $h_i=24,\ldots,29$ and $s_i=1+1/h_i$, the interval from the first corner $d_1=8/1325$ to the ceiling $d_E=1/165$ has width $1/43725$. The horizontal coordinate is $\xi=(d-d_1)/(d_E-d_1)$. The loss $100(1-F(d)/F(d_1))$ reaches just 0.25004%. Panel (b) shows its derivative with respect to $\xi$ within each branch. Open circles and filled squares denote the left and right limits. The ticks give actual slopes on a square-root scale. The [exact table](References/Interfaces/corners.csv) includes both limits at each of the [five levels](References/Interfaces/DualPrimal.lean#L17042).

### Allocating energy to protect an interface iteration

Consider $n$ displacement probes in $n$ dimensions with unit total squared length. For the quarter-relaxed step, measure failure by the smallest squared response cost that allows either unit gain on some vector or an eigenvalue of modulus at least one. A larger threshold gives a stronger guarantee. These two criteria select [different probe energies](References/Interfaces/Allocation.md) under a single partial loss.

Let $k$ and $\ell$ be the two smallest divisors of the squared response, with $k<\ell$. Under the [stated size bounds](References/Interfaces/Allocation.md#measurements-and-failure-costs), every design maximizing the contraction margin has orthogonal probes. After attenuation the first probe retains energy $u$ when it is affected. Each other probe retains $v$ when affected. Write $f(g)$ for the [quarter-step failure cost](References/Interfaces/Allocation.md#optimal-allocation) of a pair with squared lengths $1$ and $g$. The ratio $\tau=u/v$ is the unique solution of

```math
 \tau f(\ell/\tau)=f(k\tau),
 \qquad \frac34<\tau<1.
```

Equal retained energies maximize the spectral margin. Moving the ratio from the crossing to one gives the optimal designs for successively stricter spectral constraints.

<p align="center">
  <a href="References/Interfaces/optimal-probes.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/optimal-probes-mobile.svg">
      <img src="References/Interfaces/optimal-probes.svg" width="1080" alt="With six probes the best contraction margin occurs at a ratio of 0.998776. The improvement and the spectral cost both decrease across the sampled dimensions.">
    </picture>
  </a>
</p>

**[Six probes](References/Interfaces/Allocation.md#optimal-allocation).** A single test loses energy at each trial. Its squared response is divided by the corresponding entry of $(25,26,27,28,29,30)$. Relative to equal retained energies, the optimum raises the contraction margin by **0.014895%** and lowers the spectral margin by **0.103895%**. Panel (b) uses a logarithmic vertical scale and the lists $4n+1,\ldots,5n$ for [ten dimensions](References/Interfaces/balance_examples.csv). Both changes are percentages.

<p align="center">
  <a href="References/Interfaces/probe-chord.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/probe-chord-mobile.svg">
      <img src="References/Interfaces/probe-chord.svg" width="1080" alt="The best contraction margin decreases as the required spectral margin rises. Subtracting the chord reveals a positive gap of about nine ten-billionths at the midpoint.">
    </picture>
  </a>
</p>

**[Trade-off between the margins](References/Interfaces/Allocation.md#the-spectral-endpoint-and-the-shape-of-the-frontier).** The optimal contraction margin is strictly concave in the required spectral margin. In (a) the curve nearly coincides with its chord. Panel (b) multiplies their difference by $10^9$. At the midpoint the gap is about $9.062\times10^{-10}$. [Rational bounds](References/Interfaces/probe-chord.csv) give a positive gap at all 99 interior samples.

## Spectra of BDDC and FETI-DP

Let $T$ map assembled traces into the energy space and let $L$ average local copies. Let $M$ measure jumps and $S$ lift them. Suppose $LT=I$, $MS=I$ and $TL+SM=I$. In the [finite-dimensional formulation](References/Interfaces/README.md#setting), adjoints use the energy inner product on the local space. The two preconditioned operators are

```math
\begin{aligned}
K_p &= LL^{\ast}T^{\ast}T,\\[6pt]
K_d &= S^{\ast}SMM^{\ast}.
\end{aligned}
```

Write $m_p(\lambda)$ and $m_d(\lambda)$ for the algebraic multiplicities of a real root. The [nonunit spectrum](References/Interfaces/DualPrimal.lean#L311) and the [exception at one](References/Interfaces/DualPrimal.lean#L318) obey

```math
m_p(\lambda)=m_d(\lambda)\qquad(\lambda\ne1).
```

```math
m_p(1)-m_d(1)=\dim U-\dim W,
```

where $U$ is the assembled space and $W$ the multiplier space. In particular, the ordering at one depends on the dimensions. With [three copies of one scalar](References/Interfaces/README.md#three-copies-of-a-shared-scalar) and two independent jumps, the unit multiplicities are one and two.

<p align="center">
  <a href="References/Interfaces/spectra.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/spectra-mobile.svg">
      <img src="References/Interfaces/spectra.svg" alt="Shared roots at matched projections and the effect of changing the dual weight">
    </picture>
  </a>
</p>

**Effect of the dual lift.** In (a), the two nonunit eigenvalues coincide for every one of the 32 stiffness ratios tested. The dashed line records the extra primal root at one. In (b), the stiffness ratio is eight. The dual lift varies while the primal averaging map stays fixed. Only the midpoint preserves complementarity. The [polynomial test](References/Interfaces/README.md#a-pair-of-local-interface-matrices) compares coefficients in exact arithmetic. For a family of general partitions, the projection estimate bounds the spectrum through the energy norm of the averaging map.

## Optimal reconstruction after two parallel updates

In a two-subdomain parallel restricted additive Schwarz (RAS) iteration, the error in a trace returns to the same interface after two exchanges. Let $T$ denote the error operator for one update and $P$ the product of the two interface map norms in the [block factorization](References/TwoPass.md). In finite dimensions,

```math
\rho(T^2)\le P,\qquad \rho(T)\le\sqrt{P}.
```

[Gander, Loisel and Szyld (2012), Theorem 3.2](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9) analyze powers of $T^2$ in the proof of their product bound. The [four-node Poisson example](References/PoissonFour.lean#L48) distinguishes the two iteration counts.

<p align="center">
  <a href="References/Figures/parallel.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/parallel-mobile.svg">
      <img src="References/Figures/parallel.svg" alt="The peak of a four-point error falls from one to one quarter to one sixteenth. The dashed curve predicts twice the actual number of error halvings.">
    </picture>
  </a>
</p>

**One update and one pair.** For the error vector $(1,2,2,1)$ the factor is $1/4$ per update and $1/16$ per pair.

The first pair can reduce the trace error faster than the error in the interior. This distinction matters when the two local fields overlap and either could supply a value at the same node.

<p align="center">
  <a href="References/Figures/retained.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/retained-mobile.svg">
      <img src="References/Figures/retained.svg" alt="The first pair scales both exchanged errors by one tenth. At site 5 it scales the error by one quarter. After the first reconstruction every site follows the one-tenth law.">
    </picture>
  </a>
</p>

**Trace and interior errors.** In (a) the initial error is one at every interior node. After two updates the error is 0.10 at nodes 2 and 8 and 0.25 at node 5. In (b) the comparison starts one update later. The [identity](References/TwoPass.md#a-check-using-the-discrete-residual) $T^3=T/10$ explains why the rescaled profiles then agree.

### Where to join two local solutions

Consider a uniform one-dimensional Poisson grid with $L$ intervals and integer endpoints $0<b<a<L$. Solve the Dirichlet problems on $[0,a]$ and $[b,L]$ in parallel.

For each integer cut $b\le m<a$, retain the left solution through node $m$ and the right solution from node $m+1$ onward. Let $T_m$ denote the error operator for one update. With $s=L-a$, the two-step gain $G(m)=\lVert T_m^2\rVert_\infty$ is

```math
G(m)=\frac{\max\{sm,b(L-m-1)\}}{a(L-b)}.
```

The left contribution increases with $m$ and the right contribution decreases.

Let $\mathcal M$ denote the set of admissible cuts that minimize $G$. Write $D=s+b$ and divide $bL$ by $D$ to obtain $bL=kD+r$ with $0\le r<D$. A [comparison of adjacent cuts](References/TwoPass.md#a-direct-integer-formula) gives

```math
\mathcal M
=\begin{cases}
\{k\}, & r>0,\\[0.55em]
\{k-1,k\}, & r=0.
\end{cases}
```

A nonzero remainder selects a single cut. When the division is exact, the minimum occurs at two consecutive cuts.

<p align="center">
  <a href="References/Figures/cuts.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/cuts-mobile.svg">
      <img src="References/Figures/cuts.svg" alt="The dashed line marks the crossing. Rings mark the optimal integer cuts at 3 and 4 in (a) and at 1 and 2 in (b).">
    </picture>
  </a>
</p>

**Optimal cuts on uniform grids.** Both examples have two minimizers. In (a), moving the cut from 5 to 4 reduces the maximum error from 0.25 to 0.20 while the trace factor remains 0.10. In (b), even the better of the two central cuts gives a maximum error 1.5 times the minimum. An [independent stencil calculation](References/check_stencil.py) evaluates [715 cuts](References/Figures/cuts.csv).

<details>
<summary>Discrete minimization and proof dependencies</summary>

The continuous crossing lies at $x=b(L-1)/D$. It suffices to compare the adjacent admissible integers. Rounding to the nearest one can fail. In the [counterexample](References/TwoPass.md#a-counterexample-to-rounding) with $(L,a,b)=(12,6,1)$, the crossing $11/7$ rounds to 2, but $G(1)=5/33$ and $G(2)=2/11$.

The [cubic identity](References/OptimalCut.lean#L306) shows that all cuts have the same two-step factor after the first reconstruction. The minimization concerns the initial pair of updates.

<p align="center">
  <a href="References/Figures/cut_proof.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/cut-proof-mobile.svg">
      <img src="References/Figures/cut_proof.svg" alt="The norm estimates and the integer comparison determine the optimal cuts. Arrows show direct proof references.">
    </picture>
  </a>
</p>

The diagram shows 16 of the 23 theorems in the OptimalCut module and 21 direct references. The [assembly proof](References/OptimalCut.lean#L287) also derives the operator from the two local residual equations.

[Derivation and assumptions](References/TwoPass.md#where-to-join-the-reconstructed-fields) · [Proof diagram PDF](References/Figures/cut_proof.pdf?raw=1) · [All proof inputs](References/cut_graph.csv)

</details>

### Unequal edge resistances

Consider a chain of $N$ edges with resistances $r_e>0$ and exchange nodes $0<b<a<N$. Let $X_i$ be the cumulative resistance from node 0 to node $i$.

```math
X_0=0,\qquad X_i=\sum_{e=0}^{i-1}r_e.
```

Write $D=X_N$ for the total resistance and $p=X_b$ and $r=D-X_a$ for the two exterior resistances.

For any cut $b\le m<a$, the [two-step gain](References/Columns/ColumnCut.lean#L650) is

```math
G(m)=\frac{\max\{rX_m,p(D-X_{m+1})\}}{X_a(D-p)}.
```

Moving the cut one node to the right changes only that node's contribution. The two possible contributions are equal when $rY=p(D-Y)$. Solving for the target resistance gives

```math
Y=\frac{pD}{p+r}=\frac{X_bX_N}{X_N-X_a+X_b}.
```

The [optimality criterion](References/Columns/ColumnCut.lean#L714) selects the interval containing this target.

```math
m\in\mathcal M
\quad\Longleftrightarrow\quad
X_m\le Y\le X_{m+1}.
```

A target strictly between consecutive nodes gives a unique cut. At a node, the two adjacent cuts tie.

<p align="center">
  <a href="References/Columns/graded.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/graded-mobile.svg">
      <img src="References/Columns/graded.svg" alt="A graded chain with the resistance target and the six exact gains">
    </picture>
  </a>
</p>

**A [graded chain](References/Columns/ColumnCut.md#a-chain-with-unequal-resistances).** The target $Y=19/2$ lies between $X_4=8$ and $X_5=10$, so cut 4 is the unique minimizer. Applying the uniform-grid rule would select cuts 5 and 6. Their errors exceed the minimum by 11.1% and 33.3%, respectively.

### Straight cuts on a finite grid

Let $c_i$ be the column of node $i$ on a finite nonempty grid. The left solution map $P$ reads only column $a$ and the right map $Q$ only column $b$, where $b<a$. Each cut $b\le m<a$ retains the left solution through column $m$ and the right solution thereafter.

Fix a reference field $z$ and a nonempty box of initial fields $\ell\le u\le h$, ordered componentwise. For either composition $F$, write $F_i(u)$ for its value at node $i$. Define the worst absolute error at that node by

```math
E_i(F)=\sup_{\ell\le u\le h}\bigl|F_i(u)-z_i\bigr|.
```

After two parallel updates, the worst errors for the left and right reconstructions are

```math
\begin{aligned}
L_i &= E_i(P\circ Q),\\[6pt]
R_i &= E_i(Q\circ P).
\end{aligned}
```

Assume both suprema are finite at every node. Let $A_i$ be the largest left error through column $c_i$, including that column.

```math
A_i=\max_{j:\,c_j\le c_i}L_j.
```

Mark column $c_i<a$ if $R_i>A_i$ for any node in it. At that node, keeping the right solution costs more than the largest left error up to and including that column. Write $\mathcal C$ for the set of marked columns.

A [straight cut](References/Columns/ColumnCut.lean#L532) that minimizes the worst nodal error is

```math
m^\star=\max\bigl(\{b\}\cup\mathcal C\bigr).
```

The rule always gives a legal cut. If no marked column lies to the right of $b$, the cut is $b$.

<p align="center">
  <a href="References/Columns/straight.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/straight-mobile.svg">
      <img src="References/Columns/straight.svg" alt="Same scale for the straight and row-dependent reconstructions, with exchange columns in blue">
    </picture>
  </a>
</p>

**Straight and row-dependent cuts.** On the heterogeneous $15\times9$ interior grid, the best straight cut lies after column 9. At unit input radius the peak error is 0.05520. Allowing [a different cut in each row](References/Columns/ColumnCut.lean#L555) reduces it to 0.04683, a decrease of 15.17%. The comparison assigns no cost to additional boundary length. An [independent matrix calculation](References/Columns/matrix.py) reproduces the row choices and the [ten straight-cut gains](References/Columns/limits.svg).

### How far must the cut move between rows?

On the same grid, a straight cut gives a worst two-step gain of 0.05520. Allowing one column of movement between adjacent rows reduces the minimum to 0.05322. Two columns suffice to attain the unrestricted minimum of 0.04683.

<p align="center">
  <a href="References/Columns/movement.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/movement-mobile.svg">
      <img src="References/Columns/movement.svg" alt="Minimum linear gain for three step allowances and smallest allowance attaining the independent-row optimum at eleven input radii">
    </picture>
  </a>
</p>

**Movement between rows.** In (a) the horizontal axis bounds the change in the cut between adjacent rows. In (b) the vertical axis gives the smallest such bound that preserves the unrestricted optimum for the cubic reaction described below. Only the sampled radii are classified. The [rational interval checks](References/Columns/movement.py) compare a direct formula with a separate path calculation at both ends of [120 gain intervals](References/Columns/movement.csv).

Let $t_p$ be the last column retained on the left in row $p$. For a step allowance $s$, require $b\le t_p<a$ and $|t_p-t_q|\le s|p-q|$. If choosing the right value at site $i$ would exceed a proposed error limit $v$, the cut in row $r_i$ must reach column $c_i$. In row $q$ the [least candidate cut](References/Columns/ColumnCut.lean#L827) is therefore

```math
t_q(v)=\max\bigl(\{b\}\cup B_q(v)\bigr),
```

where each site that rules out the right solution imposes a lower bound through

```math
B_q(v)=\{c_i-s|r_i-q|:R_i>v\}.
```

If this cut violates the upper boundary or the error limit, no admissible cut can meet the limit. The [exact optimum](References/Columns/Corridor.md) follows by checking incompatible pairs of sites. It applies at any fixed positive number of simultaneous updates when each local solve reads only its designated exchange column. Each schedule is fixed before choosing the initial field. For [inexact site scores](References/Columns/ColumnCut.lean#L1148) with absolute errors at most $\varepsilon$, the chosen cut costs at most $2\varepsilon$ more than the best exact cut. The factor two is [sharp for general score tables](References/Columns/ColumnCut.lean#L1189).

### Evaluating the error at the corners of the box

If $P$ and $Q$ preserve componentwise order, so does either composition $F$. Every admissible field therefore satisfies

```math
F_i(\ell)\le F_i(u)\le F_i(h).
```

Both endpoints are attainable. The larger of the two deviations gives the [maximum error](References/Columns/ColumnCut.lean#L177) at node $i$.

```math
E_i(F)=\max\!\{z_i-F_i(\ell),F_i(h)-z_i\}.
```

The [existence and comparison theorem](References/Columns/ColumnCut.lean#L443) specifies the sign, grounding, continuity and boundary-weight assumptions. [Signed transfer weights](References/Columns/ColumnCut.lean#L475) can invalidate this calculation.

In the nonlinear example, a cubic reaction acts on the first six columns. Increasing the input radius changes the error on each side of the cut.

<p align="center">
  <a href="References/Columns/reacting.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/reacting-mobile.svg">
      <img src="References/Columns/reacting.svg" alt="Normalized full-field errors and optimal cuts for three cubic-reaction cases">
    </picture>
  </a>
</p>

**Nonlinear reconstruction.** For input radii 1, 4 and 16, the minimizing columns are 9, 10 and 11, respectively. The color scale gives the absolute error divided by the input radius.

<p align="center">
  <a href="References/Columns/amplitude.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/amplitude-mobile.svg">
      <img src="References/Columns/amplitude.svg" alt="Gains for each candidate and the minimizing column for eleven sampled radii">
    </picture>
  </a>
</p>

**Dependence on the input radius.** The [numerical verification](References/Columns/verify.py) checks 10,368 rational residual inequalities and separates the optimum from the other cuts at each of eleven sampled radii. The transition radii between samples remain undetermined.

[Equations and derivation](References/Columns/ColumnCut.md) · [Proof map](References/Columns/proof.svg) · [Comparison with the literature](References/Columns/Sources.md)

<a id="when-a-neural-operator-predicts-the-reaction"></a>

## Inexact interface solves and learned reactions

Let $r_N(x)$ and $r_D(x)$ be the outward FE reactions at a shared displacement $x$, including the applied loads. The interface is in equilibrium when $r(x)=r_N(x)+r_D(x)=0$. Replacing $r_D$ by a prediction $\widehat r_D$ introduces a defect $\delta(x)=\widehat r_D(x)-r_D(x)$.

For a symmetric positive definite receiving stiffness $N$ and a nonzero relaxation weight $\omega$, the [interface update](DDM/Interface.lean#L43) is

```math
x^+=x-\omega N^{-1}\bigl(r(x)+\delta(x)\bigr).
```

Since $N$ is invertible, the [fixed-point condition](DDM/Interface.lean#L46) reduces to

```math
x^+=x \quad\Longleftrightarrow\quad r(x)=-\delta(x).
```

A prediction error can therefore cancel the true force imbalance. The [checked iteration](docs/Results.md#learned-reactions-on-the-poisson-mesh) evaluates the FE reaction at the same displacement. In the norm defined by $\lVert v\rVert_{N^{-1}}^2=v^\top N^{-1}v$, it accepts a prediction only if

```math
\lVert\delta(x)\rVert_{N^{-1}}
\le\eta\,\lVert r(x)+\delta(x)\rVert_{N^{-1}}.
```

If the prediction fails this test, the solver uses the FE reaction. Let $D\succeq0$ denote the stiffness of the subdomain whose reaction we approximate. Suppose $N+D\preceq\Lambda N$ with $\Lambda\ge1$. For $\eta\ge0$, the [iteration converges in energy](DDM/MatrixEnergy.lean#L199) to the unique equilibrium for any sequence of predictions provided that

```math
0<\omega\Lambda<2(1-\eta).
```

The acceptance test controls the error in a proposed reaction. To decide when to stop, we use a separate [bound on the nodal error](#learned-and-exact-reactions-on-the-same-mesh). Both tests require an FE evaluation in the Poisson experiment.

### A sharp bound for a linear interface step

In a linear Dirichlet–Neumann iteration, let $T$ be the exact error map and $M$ the relaxed exterior compliance. Replacing the interior reaction matrix $K$ by $N$ changes the error map to $T+M(K-N)$. Assume a common fixed point and Euclidean gains at most $\rho$ and $\eta$ for $T$ and $M$. On the observed block $W'$ the discrepancy satisfies $\lVert(K-N)W'\rVert_F\le\varepsilon$.

For $\rho\ge0$ and positive $\eta,\varepsilon,\tau$, the [uniform gain test](References/Interfaces/DualPrimal.lean#L17744) is exact. Allow $T$, $M$ and $A=K-N$ to vary independently under these bounds. The gain is at most $\rho+\tau$ for every admissible loss and every matrix triple passing that observation if and only if

```math
 D\ge\left(\frac{\eta\varepsilon}{\tau}\right)^2.
```

In the [six-mode example](References/Interfaces/LinearStep.md), both exact stiffness matrices are the identity and the relaxation factor is $1/4$. At the directional optimum, $D=1/165$. The least uniform gain bound is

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

**A discrepancy attaining the bound.** The first probe is attenuated. The gain reaches one at $\varepsilon=2/\sqrt{165}$. Starting in the first coordinate direction, the relative error after twelve updates is 0.0940 for $\varepsilon=0.10$ and 1.7139 for $\varepsilon=0.17$. Panel (b) uses a logarithmic vertical scale. Both nonzero examples use a prescribed [rank-one discrepancy](References/Interfaces/DualPrimal.lean#L17828) with an indefinite approximate reaction. The [260 rows](References/Interfaces/step.csv) evaluate the linear bound independently of the trained models below.

### Positive semidefinite reactions

In the same six-mode problem, require the approximate reaction matrix $N$ to be symmetric and positive semidefinite. With $c=\sqrt{165} \varepsilon$, the [sharp gain bound](References/Interfaces/LinearStep.md#positive-semidefinite-reactions) becomes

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

**Fixed relaxation.** At weight $1/4$, the [threshold](References/Interfaces/DualPrimal.lean#L18183) for the scaled error triples when the trial reaction is symmetric positive semidefinite. In (a) the horizontal coordinate and legend levels give $c$. The dashed line reaches unit gain at $c=2$. The solid curve reaches it at $c=6$. In (b) the signed first component starts at one. The four selected reactions give multipliers $3/4$, $-3/4$, $-1$ and $-17/16$, respectively. Only odd updates are shown because the first two trajectories coincide at even updates. The [exact table](References/Interfaces/passive.csv) records the initial state and all twelve updates.

For the same error budget, adjusting the relaxation gives a different guarantee. The [optimal common weight](References/Interfaces/DualPrimal.lean#L18445) is $2/(4+c-\min(c,1))$. At $c=6$ the fixed weight $1/4$ gives unit gain, while weight $2/9$ gives [gain](References/Interfaces/DualPrimal.lean#L18464) $7/9$. The [nonsymmetric example](References/Interfaces/LinearStep.md#the-role-of-reciprocity) shows why positive work alone is insufficient.

### Optimal trace score at the minimax gain

At the fixed relaxation $\omega=1/4$, among the six-probe designs that minimize the worst gain, which one gives the best trace score? Let $F(d)$ denote the [largest score](References/Interfaces/Corners.md#five-corners-in-six-dimensions) subject to the directional floor $d$. At the normalized squared allowance $z=165\varepsilon^2/25>0$, the [optimal score](References/Interfaces/LinearStep.md#optimal-trace-score-at-the-minimax-gain) is $F(d_{\mathrm{req}})$, where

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

**A [jump in the best trace score](References/Interfaces/DualPrimal.lean#L18283).** The minimum gain varies continuously. When its plateau begins at $z=1/25$, the weaker requirement in (a) admits the trace optimum. Panel (b) reports the percentage loss relative to $F(0)$. It drops from a left limit of 0.25004% to zero, stays zero through $z=264/265$ and rises continuously to 0.25004% at $z=1$. The [exact data](References/Interfaces/allowance.csv) distinguish the two sides of the jump.

### A sharp threshold without symmetry

For a real two-dimensional discrepancy $A$, suppose $x^\top(I-A)x\ge 0$ for every $x$. Give the second column weight $g\ge1$ in the squared measurement cost $c^2=\lVert Ae_1\rVert_2^2+g\lVert Ae_2\rVert_2^2$. The [least cost](References/Interfaces/Oblique.md) at which the Euclidean operator norm of $(2I+A)/4$ can reach one is determined by the unique nonnegative root $r$,

```math
\begin{aligned}
 g r(2+r)^3 &= 8(r+4),\\[7pt]
 a &= 2+\frac{4}{2+r},\\[7pt]
 c_{\min}(g)^2 &= a^2+g r^2.
\end{aligned}
```

The [attaining discrepancy](References/Interfaces/Oblique.md#unique-minimum-and-equality) has column lengths $a,r$. This is a one-step criterion. For equal weights, a [matrix at the threshold](References/Interfaces/Oblique.md#one-step-and-many-steps) reduces every error by a factor of four over four steps.

<p align="center">
  <a href="References/Interfaces/oblique.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/oblique-mobile.svg">
      <img src="References/Interfaces/oblique.svg" width="1080" alt="The critical cost rises from 3.46410 toward four as the second column weight increases. At weight 25 a second column of norm 0.13583 minimizes the squared cost at 15.45989.">
    </picture>
  </a>
</p>

**The second column lowers the cost even at high weight.** Panel (a) shows the critical cost against $g$ on a logarithmic horizontal scale. At $g=25$ the threshold is approximately $3.93191$. Panel (b) shows the squared cost at that weight along the family attaining unit norm. Its minimum occurs at $b\approx0.13583$ and equals $15.45989$ to five decimal places. Using the first column alone gives $b=0$ and squared cost $16$. The [table](References/Interfaces/oblique.csv) contains rational bounds for the minima and exact samples of the cost curve.

### One step and spectral stability

Keep the reaction fixed throughout the iteration. For the same planar work constraint, let $c_{\mathrm{spec}}$ be the least measurement cost for which the spectral radius of $T=(2I+A)/4$ reaches one. The [spectral threshold](References/Interfaces/Spectral.md) is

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

**Spectral failure requires a larger discrepancy.** Panel (a) plots costs against $g$ on a logarithmic horizontal scale. Below $g=7/2$ the spectral threshold is attained by a complex conjugate pair on the unit circle. Above that weight the least expensive case has eigenvalue $-1$. Panel (b) follows two fixed matrices at $g=1$. The vertical scale shows $\lVert T^k\rVert_2$ in successive halvings. At cost $\sqrt{12}$ the [norm example](References/Interfaces/Oblique.md#one-step-and-many-steps) satisfies $T^4=-I/4$. At cost $4$ a rotation preserves the Euclidean norm of every error. The [data](References/Interfaces/spectral.csv) cover 141 weights and powers zero through twelve.

**Choosing the relaxation.** For $0<\omega\le1/2$ set $T_\omega=(1-2\omega)I+\omega A$. For $c\ge0$, every fixed admissible discrepancy $A$ of cost at most $c$ gives $\rho(T_\omega)<1$ [exactly when](References/Interfaces/Spectral.md)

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

**Only the initial horizontal segment includes its upper limit.** Panel (a) shows the supremum of the stable relaxation parameters. At $c=4$ equal weights require $\omega<1/4$, while $g=25$ allows $\omega<1/3$. In (b) both axes are logarithmic. Each weight follows the solid curve up to the indicated cost and its own broken curve thereafter. The [data](References/Interfaces/spectral_cap.csv) record whether each limit is attained.

The [one-step threshold](References/Interfaces/Spectral.md#strict-separation) also varies with relaxation. Put $t=1/\omega-2$. The least squared cost for unit gain is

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

At every $\omega<1/2$ in this range there are budgets that allow unit gain but exclude spectral failure. At $\omega=1/2$ both thresholds are $c=2$.

<p align="center">
  <a href="References/Interfaces/gainwindow.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/gainwindow-mobile.svg">
      <img src="References/Interfaces/gainwindow.svg" width="1080" alt="The lower one-step and upper spectral thresholds coincide at cost two for half relaxation. For a quarter step the two costs are 3.46410 and 4 at equal weights, compared with 3.93191 and 6 at weight 25.">
    </picture>
  </a>
</p>

**[Separation of the thresholds](References/Interfaces/Spectral.md#strict-separation).** Both panels plot cost $c$ on the same logarithmic scale against relaxation $\omega$. The shaded interval includes the solid curve $c=\sqrt{m_t(g)}$ and excludes the dashed curve $c=\sqrt{s_t(g)}$. Throughout that interval every admissible fixed step has spectral radius below one, although some fail to contract in one step. At $\omega=1/4$ the two costs are $\sqrt{12}$ and $4$ for equal weights, and approximately $3.93191$ and exactly $6$ for $g=25$. The diamond marks the common value $2$ at $\omega=1/2$.

### Changing the reaction between exchanges

Suppose that all exchanges have the same fixed point. Let $I-A_j$ be the first subdomain reaction and $I$ the second. Each reaction has nonnegative work. In an orthonormal basis, the squared Frobenius cost of each $A_j$ is at most $B$. With a constant relaxation $0<\omega\le1/2$, write

```math
 t=\omega^{-1}-2,\qquad
 x_{j+1}=\frac{tI+A_j}{t+2}\,x_j.
```

At quarter relaxation, take $b=\sqrt5-1$ and alternate the following matrix with its transpose.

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

**[A two-step return](References/Interfaces/Exchange.md#a-two-step-return).** Start with the unit vector proportional to $(2+b,b)^\top$. The first update exchanges its components. The transpose reverses that exchange. Keeping the original matrix gives a factor of $1/4$ in norm every four steps. In (b), the shaded interval at quarter relaxation is $12\le B<16$. Each fixed step is spectrally stable throughout this interval.

For arbitrary changes in the reaction, the [largest attainable norm ratio](References/Interfaces/Exchange.md#the-sharp-gain-at-every-horizon) after $m$ exchanges is $L^m$. Put $R=\sqrt{4t(t+1)+B}$. In any real inner product space of finite dimension at least two,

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

**[Worst-case growth](References/Interfaces/exchange-envelope.csv).** Uniform exponential decay holds exactly when $B<4(t+1)$. With $\omega=1/4$ the worst norm ratios at step twelve are approximately $0.341$, $1$ and $2.550$ for budgets $8$, $12$ and $16$. Panel (b) uses a logarithmic vertical scale.

### Optimal relaxation for changing reactions

The same [constant relaxation](References/Interfaces/Exchange.md#optimal-constant-relaxation) uniquely minimizes the worst norm ratio for every positive number of exchanges. Put $B_0=6-2\sqrt5$ and, for $B>B_0$, let $s=\sqrt{(B-1)/(B+4)}$. The optimum is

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

**[Relaxation and gain](References/Interfaces/optimal-exchange.csv).** At $B=12$ the optimal choice is $(6-\sqrt{11})/20\approx0.13417$. The sharp one-step factor falls from $1$ to about $0.92665$, which gives $0.40086$ after twelve exchanges. All steps here are linear and share a fixed point. A systematic error at that point would introduce a forcing term.

### Completing a dissipative matrix

Prescribe the first column $(1,3)^\top$ of a matrix with nonnegative work. Among all such completions, the [smallest squared Frobenius norm](References/Interfaces/Completion.md) is $12$, even when complex entries are allowed. For this column, [equation (3.16) of the 2021 preprint](References/Interfaces/ScalingSources.md#minimum-norm-with-one-prescribed-column) gives $19$. The second columns $(-1,1)^\top$ and $(-3,0)^\top$ are both feasible and give squared norms $12$ and $19$, respectively.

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

**Fixing the last entry at zero increases the cost.** In (a) the feasible real columns satisfy $4v\ge(u+3)^2$. The level circle $u^2+v^2=2$ touches the boundary at $(-1,1)$. In (b) the [minimum at each fixed upper entry](References/Interfaces/completion.csv) is attained on that boundary. The square marks the feasible column $(-3,0)$ with squared norm $19$. The dot marks the unique minimizer with squared norm $12$.

For a real first column $(a,b)^\top$ with $a>0$, let $b=a(r^3+2r)$. The [unique minimizing column](References/Interfaces/Completion.md#an-arbitrary-real-first-column-with-positive-leading-entry) is $(-ar^3,ar^2)^\top$. The excess in the quoted squared norm is $a^2(3r^4+4r^2)$. The real minimum also follows from the later analysis of Gillis and Sicilia.

### Cancellation in nested iterations

For $F(x)=x/2$ and $S(y)=-y/2$, the unperturbed fixed point is zero. Adding one to the inner output and $\delta$ to the outer output gives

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

**Two persistent errors can cancel.** In (a) the three sequences start at $x_0=1$. The outer map turns the inner error into $-1/2$. For $\delta=1/2$ every iterate therefore agrees with the unperturbed one. In (b) the solid line gives the signed limit. The dashed line gives the upper bound $4(\delta+1/2)/3$ on its magnitude for $0\le\delta\le1$. The bound in (17) remains valid and equals $4/3$ at cancellation. The [counterexample](References/Interfaces/DualPrimal.lean#L18643) concerns the pointwise necessity of separate error decay in [Birken’s preprint, v2, Theorem 4](References/Interfaces/NestedErrors.md#the-pointwise-converse). The [rational data](References/Interfaces/nested.csv) cover 41 outer errors.

For a convergent sequence and a contractive composition, the [signed error of the full step](References/Interfaces/DualPrimal.lean#L18553) must tend to zero for the limit to be exact, and this suffices. Now consider [two convergent runs](References/Interfaces/NestedErrors.md#two-trajectories-with-opposite-outer-errors) with the same inner errors and opposite outer errors. If the outer map has a Lipschitz inverse on its range, both limits are exact if and only if both error sequences tend to zero.

### Newton steps on the full and reduced systems

Let $R$ be a bounded linear restriction to the interface. Suppose the differentiable full and reduced residuals $F$ and $G$ satisfy $R\circ F=G\circ R$ for every full state. The [chain rule](References/RestrictedNewton.lean#L39) gives $RF'(u)=G'(Ru)R$. If the initial traces agree, both Newton equations are solved exactly at each step and the reduced derivative is injective at each iterate, then the [traces agree at every step](References/RestrictedNewton.lean#L56).

For inexact Newton solves, start from $v=Ru$ and choose a relative tolerance $\eta\ge0$. Each linear residual must have norm at most $\eta$ times the norm of the corresponding nonlinear residual.

Assume $\lVert G'(v)w\rVert\ge\beta\lVert w\rVert$ for every $w$, with $`\beta>0`$. Then the [trace discrepancy after one step](References/NewtonBudget.lean#L17) satisfies

```math
\lVert v^+-Ru^+\rVert
\le \frac{2\eta\lVert R\rVert\lVert F(u)\rVert}{\beta}.
```

The [factor two is sharp](References/NewtonBudget.lean#L40). If a learned response changes the value or derivative of the reduced residual, [two additional terms](References/NewtonDefect.lean#L23) enter the comparison.

<p align="center">
  <a href="References/Figures/newton.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/newton-mobile.svg">
      <img src="References/Figures/newton.svg" alt="Two residuals equal one at zero but have distinct roots. Equal relative solver tolerances also permit different updates.">
    </picture>
  </a>
</p>

**Newton updates.** In (a), $F(x)=1+x$ and $G(x)=1+2x$ agree at zero but have different derivatives. One exact Newton step from zero gives $-1$ and $-1/2$, respectively. [Panel (b)](References/Figures/README.md#starting-at-the-same-trace) shows how the gap depends on the signs of the linear residuals. When both slopes equal one, residuals of opposite sign at the tolerance limit attain the bound. Equal signed residuals give zero gap.

### Robin transmission and directional sampling

Consider two uncoupled modes with impedances $t_1=1$ and $t_2=16$. On each pass, use the same positive parameter $p$ and allow an additive perturbation with Lipschitz constant at most $\varepsilon_i\ge0$ on mode $i$. The sharp worst-case Lipschitz constant for a round trip is

```math
Q(p)=\max_{i=1,2}
\left(\left|\frac{p-t_i}{p+t_i}\right|+\varepsilon_i\right)^2.
```

The larger of the two modal factors determines the worst case. A perturbation in one mode can therefore change the best common parameter.

<p align="center">
  <a href="References/Figures/transmission.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/transmission-mobile.svg">
      <img src="References/Figures/transmission.svg" alt="Exact reflection curves have their best common parameter at four. With a defect on impedance one the optimum is two and the original choice can amplify errors.">
    </picture>
  </a>
</p>

**Two Robin modes.** With exact reflections the minimum is $9/25$ at $p=4$. With $\varepsilon_1=4/9$ and $\varepsilon_2=0$, this parameter permits amplification by $(47/45)^2$. The minimum shifts to $49/81$ at $p=2$. The [finite-band calculation](References/RobinBand.md) and [admissible parameter intervals](References/ModeBudget.md) concern prescribed, uncoupled modes.

<p align="center">
  <a href="References/Figures/unpaired.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/unpaired-mobile.svg">
      <img src="References/Figures/unpaired.svg" alt="Aligned modes give the best parameter at four. Replacing the second pair by one and sixteen moves the minimum to 8.5 and makes four unstable.">
    </picture>
  </a>
</p>

**Separate impedance ranges.** For a [single Robin–Neumann exchange](References/UnpairedRobin.md) with separate impedance ranges $f\ge1$ and $1\le g\le16$, the largest value of $`|p-g|/(p+f)`$ is minimized at $p=8.5$, with factor $15/19$. At $p=4$, the pair $(f,g)=(1,16)$ gives a factor of 2.4.

For a fixed linear error map, [estimates based on repeated random probes](References/PowerTests.md) approach the asymptotic growth rate in a specified order of limits. A bound uniform over all bounded linear maps on a real Hilbert space requires [directional coverage](References/ProbeCoverage.md). If every unit vector has absolute inner product at least $c>0$ with some unit probe $x_j$, then

```math
\lVert A\rVert\le\frac{\max_j \lVert A x_j\rVert}{c}.
```

The example below compares the information obtained from long iterations with that obtained from a fixed pair of probes.

<p align="center">
  <a href="References/Figures/sampling.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/sampling-mobile.svg">
      <img src="References/Figures/sampling.svg" alt="The power estimates approach 0.6. Two coordinate probes underestimate the norm most strongly near 45 degrees.">
    </picture>
  </a>
</p>

**Power and directional tests.** Panel (a) shows transient amplification as the power horizon $K$ increases. The asymptotic factor is 0.6. In the [second panel](References/Figures/README.md#long-run-growth-and-a-finite-test) the angle is in degrees. At 45 degrees the larger of the two measured gains is 0.849 to three decimals. The coverage factor $c=1/\sqrt{2}$ recovers the norm 1.2 before rounding. The uniform inequality also implies the coverage condition.

[All 18 panels and data](References/Figures/README.md) · [Vector PDF](References/Figures/examples.pdf?raw=1) · [Source editions](References/EditionNotes.md) · [Proof register](References/Companions.md)

### Reconstruction from a limited number of reactions

Consider $Ax=f$ on a finite-dimensional real space $V$. The load $f$ and the symmetric positive definite matrix $B$ are known. The unknown matrix ranges over all symmetric $A$ with $B\preceq A\preceq q^2 B$, where $q>1$.

A deterministic algorithm may choose each displacement using all previous measurements. A query at $x$ returns the exact vector $Ax$. Set $t=(q-1)/(q+1)$ and define the initial compliance width by

```math
\Delta_0=(1-q^{-2})f^\top B^{-1}f.
```

The table gives the minimax values after $n$ queries. Each row specifies a sufficient lower bound on the dimension $d=\dim V$. For each quantity the proof supplies a strategy attaining the bound and a matching lower bound for all deterministic strategies.

| Quantity | Dimension | Bound |
|---|---:|---:|
| [Compliance width](Supplements/Probes/GameOptimal.lean#L59) for $f^\top A^{-1}f$ | $d\ge 2n+1$ | $t^{2n}\Delta_0$ |
| [Squared energy error](Supplements/Probes/GameEnergy.lean#L99) | $d\ge 2n+2$ | $t^{2n+1}\Delta_0$ |

For example, $q=2$ gives $t=1/3$. Under the dimension condition in the first row, one optimally chosen query reduces the worst-case compliance width to one ninth of its initial value.

The squared energy error of a reconstructed displacement $y$ is $(y-A^{-1}f)^\top A(y-A^{-1}f)$. The guarantee counts queries to the unknown operator. It assigns no cost to solves with known matrices. The [heavy-ball construction](Supplements/Probes/Momentum.md) uses a specific starting pair. A restricted family of physical coefficients can be easier to identify.

[Derivation and example](Supplements/Probes/Adaptive.md) · [Source comparisons](Supplements/Probes/Sources.md) · [Limits on priority claims](Supplements/Probes/Sources.md#source-status-and-priority)

## Numerical experiments

The first comparison uses a [Poisson problem](docs/Proofs.md#one-poisson-problem-on-a-common-mesh) on 4,096 linear triangles. Each method starts from zero interface data. We report the first sweep at which the maximum absolute nodal error relative to a global FE solution is at most $10^{-8}$.

<p align="center">
  <a href="docs/figures/poisson-figures.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/png" srcset="docs/figures/comparison-mobile.png">
      <img src="docs/figures/comparison.png" alt="Global FE solution, reconstructed solution and absolute error for overlapping Schwarz, Dirichlet–Neumann and Robin–Robin on the same mesh.">
    </picture>
  </a>
</p>

**Poisson solutions on a common mesh.** The global and reconstructed fields share a color scale. Panels (c), (f) and (i) show interpolated absolute nodal errors in units of $10^{-9}$. Schwarz, Dirichlet–Neumann and Robin–Robin require 24, 27 and 11 sweeps, respectively.

Adding [vertical mode 15](docs/Proofs.md#dependence-of-sweep-counts-on-the-test-problem) increases the Robin count to 61 at the same impedance. The other two counts remain unchanged. Work per sweep differs across methods.

[Eight figures with captions](docs/figures/poisson-figures.pdf?raw=1) · [Local fields and reconstruction](docs/figures/schwarz.png) · [Convergence histories](docs/figures/rates.png) · [Sweep records](docs/figures/poisson.csv)

<a id="learned-and-exact-reactions-on-the-same-mesh"></a>

### Learned and exact reactions

To isolate the effect of the reaction model, we fixed the mesh, load, relaxation weight and right subdomain solve. A DeepONet trained with seed 617 maps 31 interface displacements to the homogeneous part of the left reaction. We evaluated the load contribution exactly.

Panel (a) uses every prediction. Panel (b) applies the [reaction test](#inexact-interface-solves-and-learned-reactions) with $\eta=1/4$.

<p align="center">
  <a href="docs/figures/reaction-check.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/reaction-check-mobile.svg">
      <img src="docs/figures/reaction-check.svg" alt="Direct prediction leaves a 5.45% force imbalance at update 27 despite a tiny displacement change. With FE fallback from update 6 the relative force imbalance falls to 1.40 times ten to the minus eight.">
    </picture>
  </a>
</p>

**Displacement and force histories.** At step 27 the relative displacement increments were $6.51\times10^{-9}$ in (a) and $9.03\times10^{-9}$ in (b). Circles denote the Euclidean norm of the increment divided by the reference trace norm. Squares denote the norm of the FE force imbalance divided by the condensed load norm.

The table compares the exact left reaction, a direct prediction and a prediction with FE fallback at update 27. The columns report the maximum absolute nodal error and the relative FE force imbalance.

| Method | Error | Imbalance |
|---|---:|---:|
| Exact FE | $8.05\times10^{-9}$ | $7.45\times10^{-9}$ |
| Direct | $1.33\times10^{-2}$ | $5.45\times10^{-2}$ |
| Fallback | $1.04\times10^{-8}$ | $1.40\times10^{-8}$ |

On this mesh, let $S$ be the assembled interface stiffness, $g$ the condensed load and $r_k=Sx_k-g$. With exact interior recovery, the [discrete maximum principle](docs/Proofs.md#a-field-error-bound-without-a-reference-solve) identifies the maximum absolute nodal error $E_k$ with the maximum trace error.

```math
E_k=\lVert S^{-1}r_k\rVert_\infty.
```

A precomputed inverse norm gives a stopping test that requires only the current residual.

```math
E_k\le B_k=\lVert S^{-1}\rVert_\infty\,\lVert r_k\rVert_\infty.
```

The bound first fell below the tolerance $10^{-8}$ at **step 29**, after five accepted predictions and 24 FE corrections. At that step, $B_k=8.67\times10^{-9}$ and the measured error was $2.61\times10^{-9}$. We evaluated the bound in floating-point arithmetic.

The run that accepted every prediction still had a 5.45% force imbalance at step 64.

[Vector PDF](docs/figures/reaction-check.pdf?raw=1) · [Full fields](docs/figures/trace-fields.svg) · [Decision history](docs/figures/decisions.png) · [All updates](docs/figures/matched.csv) · [Training and linear control](docs/Results.md#learned-reactions-on-the-poisson-mesh)

<details>
<summary>Nonmatching trace grids and a change in diffusivity</summary>

We trained five DeepONets to predict the left subdomain’s nodal reactions from seven interface displacements. The right subdomain has ten free trace nodes. Linear interpolation sends displacements to that grid and the transpose returns the reactions.

Each nominal run reached an update below $10^{-11}$. After a material change, all five frozen traces exceeded the squared energy tolerance $10^{-3}$. One exact reaction at each trace certified the failure and supplied the data for a correction.

<p align="center">
  <a href="docs/figures/reaction-bounds.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/reaction-bounds-mobile.svg">
      <img src="docs/figures/reaction-bounds.svg" alt="For all five seeds the original error interval lies above tolerance and the corrected upper bound lies below it. A separate experiment tracks the compliance interval.">
    </picture>
  </a>
</p>

**Nonmatching grids.** The circles and squares in (a) mark the two sets of interface nodes, offset for visibility. Panel (b) shows the trial, corrected and target traces for seed 617. In (c) the orange intervals enclose the squared energy errors of the five trials. The dark dots come from independent FE solves. Every trial exceeds the tolerance. All five upper bounds after correction are below $7.2\times10^{-4}$.

**Compliance bounds.** Panel (d) concerns a separate experiment without a learned starting trace. Each query uses the current weighted center. The solid curve is the compliance interval width, with upper bound $\Delta_0/9^k$ after $k$ queries. Filled and open circles denote rational arithmetic and arithmetic at 90 decimal digits, respectively.

[Vector PDF](docs/figures/reaction-bounds.pdf?raw=1) · [Problem, training and checks](Experiments/ReactionBounds/README.md) · [Numerical values](Experiments/ReactionBounds/results.json)

The second test pairs 16 material configurations with seven initial traces. Both corrections use the same measured response and one additional reference solve after a shared load solve. The conditioned correction uses the measurement to tighten the stiffness bounds.

<p align="center">
  <a href="docs/figures/material-catalogue.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/material-catalogue-mobile.svg">
      <img src="docs/figures/material-catalogue.svg" alt="Seven starts on sixteen materials. The reference bound certifies three corrections. The conditioned bound certifies all 112.">
    </picture>
  </a>
</p>

**Material configurations.** Dark and white quadrants have diffusivities 2 and $1/2$, respectively. Columns 617–621 use learned traces. FE denotes the nominal FE solution and Ref. a scaled reference solve. Entries are upper bounds on the squared energy error, rounded up in units of $10^{-6}$. The tolerance is 1,000 in these units.

For material `0000` and seed 617, the bound fell from 1,614 to 5.

Independent FE solves confirmed that 84 of the 112 reference corrections met the tolerance. The bound certified three of those 84 cases. All 112 conditioned corrections met the tolerance, and the bound certified every case. The comparison includes both FE initializations and excludes the cost of prediction.

[Original target](Experiments/ReactionBounds/README.md) · [All 112 cases](Visualization/catalogue.csv) · [Exact arithmetic and controls](docs/ReactionReuse.md#finite-catalogue-check) · [Mesh refinement](docs/ReactionReuse.md#under-mesh-refinement)

</details>

<a id="a-three-dimensional-tube"></a>

### Three-dimensional tube

The three-dimensional test uses the [quarter-tube model of Wang, Gupta, Ruan and Goswami (2026), Section 3.4](https://arxiv.org/html/2606.08796v2#S3.SS4). The [published DeepONet checkpoint](Supplements/Refinement/README.md#network-and-finite-element-models-for-the-tube) predicts the inner displacement field. Differentiation gives the strain, and the elastic law gives the stress. The outer FE solver receives the opposite integrated traction.

<p align="center">
  <a href="docs/Results.md#a-three-dimensional-tube">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/tube-section-mobile.svg">
      <img src="docs/figures/tube-section.svg" alt="Tube cross sections, displacement differences and convergence histories for relaxation and IQN-ILS.">
    </picture>
  </a>
</p>

**Displacement and convergence.** At $z=2$, panels (a) and (b) show $10^3\lVert u\rVert_2$ on a common scale. Panel (c) shows $10^3\lVert u-u_{\mathrm{FE}}\rVert_2$. IQN-ILS reduces the iteration count from 118 to 24. Both runs retain a relative trace error of 2.094% and an FE force imbalance of 23.16% at termination.

The P2 comparison uses a fixed relaxation factor of $0.1$ and an IQN-ILS history of depth 8. The last two rows give the relative errors in trace displacement and force balance.

| P2 | Fixed | IQN-ILS |
|---|---:|---:|
| Updates | 118 | 24 |
| Residual | $9.46\times10^{-8}$ | $7.13\times10^{-8}$ |
| Trace | 2.094% | 2.094% |
| Force | 23.16% | 23.16% |

[Equation (27) of Wang et al.](https://arxiv.org/html/2606.08796v2#S2.E27) uses the sum of two subdomain displacement increments measured in $L^2$. In this static comparison, the fixed-point residual in the table uses the unaccelerated trace map $T$ and the tied FE reference trace $x_{\mathrm{FE}}$.

```math
\frac{\lVert T(x)-x\rVert_2}{\lVert x_{\mathrm{FE}}\rVert_2}.
```

To measure the force imbalance in the last row, we prescribed the final interface displacement on both FE subdomains. We divided the norm of the sum of their outward reactions by the norm of the inner reaction at the reference solution.

The [separate balance test](docs/TubeBalance.md) divides by the sum of the two reaction norms at the current iterate and thus requires no reference solution.

<details>
<summary>Additional tests with nonmatching meshes and nonlinear local solves</summary>

| Experiment | Observation under the stated protocol |
|---|---|
| [Seven-node interface](Supplements/Stopping/README.md) | At the increment threshold the force imbalance spans 1.34%–1.85% across ten fits. |
| [Nonmatching grids](docs/Results.md#three-strips-on-nonmatching-grids) | An inconsistent force transfer changes the trace by 2.402% under the forward load, even with exact subdomain solves. |
| [Plane strain](docs/Results.md#plane-strain-with-predicted-stresses) | The checked IQN-ILS run for seed 17 takes nine updates and three left FE calls. |

In [suite C](docs/Results.md#nonlinear-interior-prediction), each method runs on 96 cases per amplitude. The entries count **local Newton calls** summed over these cases. The hybrid methods require more calls at the lowest load. The totals exclude the cost of training and checking residuals.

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

The [coverage review](docs/Coverage.md) separates the statements checked in Lean from the geometric, material and discretization estimates still needed for specific applications.

The [classical theory](References/Classical.md) begins with [Schwarz's alternating construction (1870)](https://www.e-rara.ch/download/pdf/29398852.pdf#page=11). [Lions (1988)](https://www.ddm.org/DD01/On_the_Schwarz_Alternating_Method._I.pdf#page=5) relates boundary exchange to orthogonal projections. The subspace proofs draw on [Xu (1992)](https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Xu1992.pdf#page=7) and [Xu and Zikatanov (2002)](https://geodesic.mathdoc.fr/articles/10.1090/S0894-0347-02-00398-3/). The interface formulation follows the block elimination approach in [Toselli and Widlund (2005)](https://link.springer.com/book/10.1007/b137868).

The [literature survey](docs/LiteratureSurvey.md) and [passage comparisons](References/ClaimAudit.md) distinguish the hypotheses in each source from those used in Lean. The [interface source register](References/Interfaces/ScalingSources.md) compares 185 passages from 123 PDF editions. Topics include adaptive face eigenproblems, jump-dependent weights, spectral approximation, weak sharp minima, frame erasures and the sensitivity of optimal values.

The [joint graph](Visualization/README.md#reading-the-graph) contains 8,732 declarations in 218 modules, including [24 root modules](docs/Foundations.md#root-modules). Its 37,661 direct references between distinct declarations give 752 directed pairs of distinct modules. Of the [3,970 source locations](Visualization/README.md#counting-the-theorem-points), 3,956 are explicit theorem declarations, 13 are projections of proof fields and one is an instance.

The [full explorer](Visualization/explorer.html?raw=1) distinguishes references in types from references in proofs. The [88 step-by-step proofs](docs/Foundations.md) and [90 proof paths](Supplements/Atlas/Paths.md) give shorter routes through the graph.

The [companion index](References/ProofIndex.md#how-to-read-the-evidence) classifies 167 theorems by their relation to the literature. Together with [71 results on grounded patches and column cuts](References/Columns/Proofs.md) and [1,383 on interface and matrix spectra, probe design and linear iteration](References/Interfaces/Proofs.md), these give 1,621 entries in the companion search.

The [edition notes](docs/LiteratureSurvey.md#editions-and-online-access) document source versions and access limits. The [historical cross-check](References/Archive/README.md) records gaps in the bibliography. The [theory guide](docs/ROADMAP.md) identifies the geometric and algebraic assumptions for each application.

The [numerical records](docs/Results.md), [proof review](docs/ScientificReview.md) and [figure checks](docs/FigureAudit.md) describe how we tested the computations against the mathematical results. The scope of the Lean proofs excludes the Python implementations, floating-point arithmetic and trained networks.

## Reproduce the results

<a id="lean-and-the-proof-graph"></a>

To replay the interface module and check all 41 plates in a configured checkout, run `lake env python References/Interfaces/replay.py` and `python References/Interfaces/check_scaling.py --plates`. The first command compiles the interface module, audits its axioms and invokes `leanchecker`. The second checks the data, plotted coordinates and vector pages.

The repository pins [Lean 4.36.0](lean-toolchain) and [Mathlib fc4f59e](lake-manifest.json). With [elan](https://github.com/leanprover/elan) and Python 3.13 installed, run the following commands from the repository root.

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

The [kernel checks](Verification/README.md) cover the core and the supplementary modules. The parallel Schwarz check replays the [column-cut proofs](References/Columns/Proofs.md). The Schur check replays the [interface spectra](References/Interfaces/Proofs.md). The audited axiom sets are contained in `propext`, `Classical.choice` and `Quot.sound`. The [CI runs](https://github.com/cyhcyh070126-bot/Lean-DDM/actions) report verification and experiment checks separately.

<a id="numerical-checks"></a>

In a Python 3.13 virtual environment, the following commands check the exact matrix identities and reflected meshes, reproduce the reaction study and compare the catalogue with its table and SVG.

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

[Other numerical checks](docs/Results.md#numerical-checks) · [Graph and film reproduction](Visualization/README.md#reproduce-the-animations) · [Progress log](docs/PROGRESS.md)
