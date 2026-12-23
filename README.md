<h1 align="center">Lean-DDM</h1>

<p align="center"><strong>Domain decomposition in Lean 4</strong><br>Convergence, interface residuals and reconstruction error</p>

A small change in interface displacement can coincide with a large force imbalance. In a [Poisson problem](#learned-and-exact-reactions-on-the-same-mesh) with a learned subdomain reaction, two runs of the same Schwarz scheme gave relative displacement increments below $10^{-8}$ at step 27. Using every prediction left a relative force imbalance of 5.45%. Checking each prediction against a finite element (FE) reaction reduced the imbalance to $1.40\times10^{-8}$.

Lean-DDM studies when interface measurements control the error in a reconstructed solution. The [Lean proofs](Proofs.md) derive stopping criteria for alternating Schwarz iteration and error bounds for exact and inexact interface solves. For overlapping subdomains, we determine [which nodes to retain from each local solution](#optimal-reconstruction-after-two-parallel-updates) to minimize the maximum nodal error after two parallel updates. The [numerical experiments](#numerical-experiments) compare these reconstructions with a global FE solution and measure the effect of replacing a subdomain response by a neural operator.

[Proof index](docs/Foundations.md) · [Numerical results](docs/Results.md) · [Figures](docs/FIGURES.md) · [Literature](docs/LiteratureSurvey.md) · [Reproduction](#reproduce-the-results)

<p align="center">
  <a href="assets/readme/proof-graph.svg?raw=1" title="Open the rotating graph">
    <picture>
      <source media="(prefers-reduced-motion: reduce) and (max-width: 680px)" srcset="assets/readme/proof-graph-mobile.png">
      <source media="(prefers-reduced-motion: reduce)" srcset="assets/readme/proof-graph.png">
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="assets/readme/proof-graph-mobile.svg">
      <img src="assets/readme/proof-graph.svg" width="1080" alt="A single Lean dependency graph with 29 labels. The graph rotates from a front view with the Poisson equation and Schur complement at the base, Schwarz methods in the middle and hybrid solvers at the top.">
    </picture>
  </a>
</p>
<p align="center"><em>Dependencies among 217 Lean modules. The dark path runs from Schur elimination to acceleration with previous interface updates. The 2,554 small points mark declarations with known source locations.</em></p>

<p align="center">
  <a href="Visualization/proof-graph.html?raw=1"><strong>Interactive graph</strong></a> &nbsp;·&nbsp;
  <a href="assets/readme/proof-graph.pdf?raw=1">Vector PDF</a> &nbsp;·&nbsp;
  <a href="Visualization/media/proof-graph.mp4?raw=1">Film · 60 fps</a> &nbsp;·&nbsp;
  <a href="Visualization/README.md#theory-labels">29&nbsp;theory&nbsp;labels</a> &nbsp;·&nbsp;
  <a href="docs/FIGURES.md">All figures</a>
</p>

The [figure book](docs/FigureBook.pdf?raw=1) contains 63 plates with links to the underlying calculations. Plates 12–14 compare trace and field errors, plates 15–22 compare FE reconstructions, and plates 58–63 show the optimal cuts on graded chains and nonlinear grids.

<a id="the-model"></a>
<a id="what-is-proved"></a>
<a id="when-can-schwarz-iteration-stop"></a>

## Schwarz iteration and interface error estimates

On overlapping subdomains, each Dirichlet solve supplies the boundary values for the next solve. For nonoverlapping subdomains, the Dirichlet–Neumann method transfers a reaction force in one direction and a displacement in the other.

<p align="center">
  <a href="docs/Results.md#the-model">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="assets/readme/first-exchange-mobile.svg">
      <img src="Experiments/Figures/first_exchange.svg" alt="A unit trace error falls to four ninths after two overlapping solves. On a split rod the raw update reverses the sign and doubles the error.">
    </picture>
  </a>
</p>

In (a), the error for the one-dimensional Poisson equation is affine on each interval. The overlap is $[4/5,6/5]$ in a domain of length 2. Each transfer multiplies the trace error by $2/3$, giving $4/9$ per alternating sweep. In (b), a unit error at the junction of two rods with stiffnesses 2 and 1 gives a reaction of 2 and a returned displacement of $-2$. Relaxation with weight $1/3$ cancels the error in this scalar example.

The first calculation extends to an error estimate on rectangles. Let $U_n$ and $V_n$ be the exact alternating Dirichlet iterates for Laplace's equation on $[0,a]\times[0,H]$ and $[b,L]\times[0,H]$, with $0<b<a<L$ and $H>0$. Assume compatible boundary data and initial trace, and let $u$ be the global solution. Write $E_n$ for the larger of the two local uniform errors relative to $u$. Set

```math
D_n=\sup_{0\le y\le H}|U_{n+1}(a,y)-U_n(a,y)|,
\qquad
\rho=\frac{b(L-a)}{a(L-b)}.
```

The [a posteriori estimate](DDM/Stopping.lean#L34) gives, for every integer $k\ge 0$,

```math
E_{n+k}\le \frac{\rho^k}{1-\rho}\,D_n.
```

If $D_n\le(1-\rho)\tau$, then $E_n\le\tau$. This criterion uses the trace from sweep $n+1$ along the entire exchange boundary. Measurements at finitely many points also require a bound on the variation between sensors. The factor $\rho$ tends to one as the overlap shrinks to an interior point. For any fixed sweep $n$ and any $\varepsilon>0$, the [thin-overlap example](DDM/Thin.lean#L89) admits a positive overlap for which $D_n<\varepsilon$ while the pointwise error at the midpoint of the exchange boundary exceeds $1-\varepsilon$.

For a nonoverlapping partition, [Schur elimination](DDM/Schur.lean#L101) reduces the FE system to an equation for the trace. Let $N\succ 0$ and $D\succeq 0$ denote the two interface stiffness matrices on a nonempty finite interface. If $\beta$ is the largest generalized eigenvalue of $(N+D,N)$, the [relaxed Dirichlet–Neumann iteration](DDM/SharpDN.lean#L269) converges from every initial trace precisely for $0<\omega<2/\beta$. The [assembly proof](DDM/Interface.lean#L60) recovers the original block equations from the interface fixed point.

The [subspace correction framework](https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Xu1992.pdf#page=7) treats a local solve as a correction in a subspace. For a sweep of orthogonal projections, the [Xu–Zikatanov identity](Blueprint/XZ.md) relates the norm of the error operator to the cost of decomposing a vector into subspace components.

For a real H-matrix, a positive diagonal scaling gives a maximum weighted off-diagonal row ratio $\mu<1$. In the [inexact local solve](References/WeightedSchwarz.md), let $w_i$ be the positive weights and $R$ a bound on the incoming weighted maximum error. Require the local output error $y$ to satisfy $`|(Ay)_i|\le\varepsilon |a_{ii}|w_iR`$ on each selected row. Suppose the patches cover all rows, no row occurs more than $q$ times, and the additive damping satisfies $0<\theta q\le1$. If $\mu+\varepsilon<1$, the respective bounds on the outgoing error, in units of $R$, are

```math
q_{\mathrm{add}}\le 1-\theta(1-\mu-\varepsilon),
\qquad q_{\mathrm{succ}}\le\mu+\varepsilon.
```

At $\mu+\varepsilon=1$, the [two-site construction](References/SchwarzEndpoint.lean#L74) satisfies every local test and preserves a nonzero error. The three-site example below has $\mu=0.6$ and two patches overlapping at the middle site. Both curves reach one at $\varepsilon=0.4$.

![Both the additive and multiplicative three-site examples preserve a constant error when the relative row allowance reaches 0.4.](References/Figures/weighted.svg)

![The row and patch bounds lead to convergence for both sweep orders. The right branch shows a stationary error at the limiting residual.](References/Figures/weighted_proof.svg)

The [19 weighted Schwarz theorems](References/ProofIndex.md#weightedrows) have 21 direct proof dependencies. The branch on the right treats the endpoint.

![A shrinking element hides a fixed trace error. A penalty on a fixed spring chain improves the residual bound only up to a strict ceiling.](References/Figures/increments.svg)

Panel (a) compares two quantities as the reciprocal element length $1/h$ increases. The trace error remains one while the sum of the two $L^2$ norms of the displacement increments decreases as $2\sqrt{h/3}$. A [fixed volume tolerance](References/FieldStop.md) therefore loses control as the element size $h$ decreases. In (b), increasing the curvature penalty $k$ in a [four-piece spring chain](References/SchurAudit.md) improves the coefficient $s$ in $sE^2\le\lVert r\rVert_2^2$. For this fixed family the sharp coefficient stays strictly below $4-\sqrt{40/3}$.

## Optimal reconstruction after two parallel updates

In a two-subdomain parallel restricted additive Schwarz (RAS) iteration, the error in a trace returns to the same interface after two exchanges. Let $T$ denote the error operator for one update and $P$ the product of the two interface map norms in the [block factorization](References/TwoPass.md). In finite dimensions,

```math
\rho(T^2)\le P,\qquad \rho(T)\le\sqrt{P}.
```

[Gander, Loisel and Szyld (2012), Theorem 3.2](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9) analyze powers of $T^2$ in the proof of their product bound. The [four-node Poisson example](References/PoissonFour.lean#L48) distinguishes the two iteration counts. For the error vector $(1,2,2,1)$ the factor is $1/4$ per update and $1/16$ per pair.

![The peak of a four-point error falls from one to one quarter to one sixteenth. The dashed curve predicts twice the actual number of error halvings.](References/Figures/parallel.svg)

The first pair of updates need not reduce the whole field by the same factor as the exchanged traces. In (a) below, the error starts at one at each interior node. After two updates it is 0.10 at nodes 2 and 8 and 0.25 at node 5. In (b) the comparison starts one update later. The [identity](References/TwoPass.md#a-check-using-the-discrete-residual) $T^3=T/10$ then accounts for the agreement of the two rescaled profiles.

![The first pair scales both exchanged errors by one tenth. At site 5 it scales the error by one quarter. After the first reconstruction every site follows the one-tenth law.](References/Figures/retained.svg)

Consider a uniform one-dimensional Poisson grid with $L$ intervals and integer endpoints $0<b<a<L$. Solve the Dirichlet problems on $[0,a]$ and $[b,L]$ in parallel. For each integer cut $b\le m<a$, retain the left solution through node $m$ and the right solution from node $m+1$ onward. Let $T_m$ denote the resulting error operator for one update. Its induced maximum norm after two updates is

```math
G(m)=\lVert T_m^2\rVert_\infty
=\frac{\max\{(L-a)m,\ b(L-m-1)\}}{a(L-b)}.
```

The left contribution increases with $m$ and the right contribution decreases. Let $\mathcal M$ denote the set of admissible cuts that minimize $G$. Write $D=L-a+b$ and divide $bL$ by $D$ to obtain $bL=kD+r$ with $0\le r<D$. A [comparison of adjacent cuts](References/TwoPass.md#a-direct-integer-formula) gives

```math
\mathcal M
=\begin{cases}
\{k\}, & r>0,\\[3pt]
\{k-1,k\}, & r=0.
\end{cases}
```

![The dashed line marks the crossing. Rings mark the optimal integer cuts at 3 and 4 on the left and at 1 and 2 on the right.](References/Figures/cuts.svg)

Both examples have two minimizers. In (a), moving the cut from 5 to 4 reduces the maximum error from 0.25 to 0.20 while the trace factor remains 0.10. In (b), even the better of the two central cuts gives a maximum error 1.5 times the minimum. An [independent stencil calculation](References/check_stencil.py) evaluates [715 cuts](References/Figures/cuts.csv).

<details>
<summary>Discrete minimization and proof dependencies</summary>

The continuous crossing lies at $x=b(L-1)/D$. It suffices to compare the adjacent admissible integers. Rounding to the nearest one can fail. In the [counterexample](References/TwoPass.md#a-counterexample-to-rounding) with $(L,a,b)=(12,6,1)$, the crossing $11/7$ rounds to 2, but $G(1)=5/33$ and $G(2)=2/11$. The [cubic identity](References/OptimalCut.lean#L306) shows that all cuts have the same two-step factor after the first reconstruction. The minimization concerns the initial pair of updates.

![The norm estimates on the left meet the integer comparison on the right. Arrows show direct proof references.](References/Figures/cut_proof.svg)

The diagram shows 16 of the 23 theorems in the OptimalCut module and 21 direct references. The [assembly proof](References/OptimalCut.lean#L287) also derives the operator from the two local residual equations. [Derivation and assumptions](References/TwoPass.md#where-to-join-the-reconstructed-fields) · [Proof diagram PDF](References/Figures/cut_proof.pdf?raw=1) · [All proof inputs](References/cut_graph.csv)

</details>

For a chain of $N$ edges with resistances $r_e>0$, define $X_i=\sum_{e=0}^{i-1}r_e$ and $X_0=0$. Keep $0<b<a<N$ and $b\le m<a$. In resistance coordinates, the [two-step gain](References/Columns/ColumnCut.lean#L650) and the [optimality criterion](References/Columns/ColumnCut.lean#L714) are

```math
\begin{aligned}
G(m)&=\frac{\max\{(X_N-X_a)X_m,\ X_b(X_N-X_{m+1})\}}{X_a(X_N-X_b)},\\[5pt]
m\in\mathcal M
&\iff X_m\le\frac{X_bX_N}{X_N-X_a+X_b}\le X_{m+1}.
\end{aligned}
```

![A graded chain with the resistance target and the six exact gains](References/Columns/graded.svg)

In this [graded chain](References/Columns/ColumnCut.md#a-chain-with-unequal-resistances) the target resistance is $19/2$, between $X_4=8$ and $X_5=10$. The unique minimizer is cut 4. The uniform-grid rule would select 5 or 6, increasing the error by 11.1% or 33.3%, respectively.

On a finite nonempty grid, let the left solution map $P$ read only column $a$ and the right map $Q$ only column $b$, with $b<a$. Fix a reference field $z$ and a nonempty box of initial fields $\ell\le u\le h$, ordered componentwise. At node $i$ in column $c_i$, let $L_i$ and $R_i$ denote the suprema over this box of the absolute errors of $P\circ Q$ and $Q\circ P$, respectively. Assume both suprema are finite at every node. Among cuts $b\le m<a$, the following [straight cut](References/Columns/ColumnCut.lean#L532) minimizes the worst nodal error after two updates.

```math
m^\star=\max\left(\{b\}\cup
\left\{c_i:c_i<a,\ R_i>\max_{j:\,c_j\le c_i}L_j\right\}\right).
```

![Same scale for the straight and row-dependent reconstructions, with exchange columns in blue](References/Columns/straight.svg)

On the heterogeneous $15\times9$ interior grid, the best straight cut lies after column 9. At unit input radius the peak error is 0.05520. Allowing [a different cut in each row](References/Columns/ColumnCut.lean#L555) reduces it to 0.04683, a decrease of 15.17%. This comparison assigns no cost to additional boundary length. An [independent matrix calculation](References/Columns/matrix.py) reproduces the row choices and the [ten straight-cut gains](References/Columns/limits.svg).

If $P$ and $Q$ preserve the componentwise order, the [maximum error](References/Columns/ColumnCut.lean#L177) can be computed from the two opposite corners $\ell$ and $h$ of the box. For either composition $F$,

```math
\begin{aligned}
E_i(F)&=\sup_{\ell\le u\le h}|F(u)_i-z_i|\\[3pt]
      &=\max\{z_i-F(\ell)_i,\ F(h)_i-z_i\},\\[3pt]
L_i&=E_i(P\circ Q),\qquad R_i=E_i(Q\circ P).
\end{aligned}
```

The [existence and comparison theorem](References/Columns/ColumnCut.lean#L443) specifies the sign, grounding, continuity and boundary-weight assumptions. [Signed transfer weights](References/Columns/ColumnCut.lean#L475) can invalidate the endpoint calculation. In the example below, a cubic reaction acts on the first six columns. For input radii 1, 4 and 16, the minimizing columns are 9, 10 and 11, respectively.

![Normalized full-field errors and optimal cuts for three cubic-reaction cases](References/Columns/reacting.svg)

![Gains for each candidate and the minimizing column for eleven sampled radii](References/Columns/amplitude.svg)

The color scale gives the absolute error divided by the input radius. The [numerical verification](References/Columns/verify.py) checks 10,368 rational residual inequalities and separates the optimum from the other cuts at each sampled radius. The data leave the transition radii between samples undetermined. The [study](References/Columns/ColumnCut.md) gives the equations, [proof map](References/Columns/proof.svg) and [comparison with the literature](References/Columns/Sources.md).

<a id="when-a-neural-operator-predicts-the-reaction"></a>

## Inexact interface solves and learned reactions

Let $r_N(x)$ and $r_D(x)$ be the outward FE reactions at a shared displacement $x$, including the applied loads. Equilibrium requires $r(x)=r_N(x)+r_D(x)=0$. Replacing $r_D$ by a prediction $\widehat r_D$ introduces the defect $\delta(x)=\widehat r_D(x)-r_D(x)$. For a symmetric positive definite receiving stiffness $N$ and nonzero relaxation weight $\omega$, the [interface update](DDM/Interface.lean#L43) satisfies

```math
\begin{gathered}
x^+=x-\omega N^{-1}\bigl(r(x)+\delta(x)\bigr),\\[4pt]
x^+=x\iff r(x)=-\delta(x).
\end{gathered}
```

The [fixed-point identity](DDM/Interface.lean#L46) explains why a vanishing update can coexist with a substantial force imbalance. A prediction error can cancel the true residual. The [checked iteration](docs/Results.md#learned-reactions-on-the-poisson-mesh) evaluates the FE reaction at the same displacement and accepts a prediction only if

```math
\|\delta(x)\|_{N^{-1}}\le\eta\,\|r(x)+\delta(x)\|_{N^{-1}},
\qquad \|v\|_{N^{-1}}^2=v^\top N^{-1}v.
```

If the prediction fails the test, the solver uses the FE reaction. Let $D$ be the stiffness of the subdomain whose reaction we approximate. Assume $D\succeq0$, $N+D\preceq\Lambda N$, $\Lambda\ge1$, $\eta\ge0$ and $0<\omega\Lambda<2(1-\eta)$. Under these conditions the [iteration converges in energy](DDM/MatrixEnergy.lean#L199) to the unique equilibrium for any sequence of predictions. The acceptance test bounds the error in the proposed reaction. To decide when to stop, we use a separate [bound on the nodal error](#learned-and-exact-reactions-on-the-same-mesh). In the Poisson experiment both tests require an FE evaluation.

Let $R$ be a bounded linear restriction to the interface. Suppose the differentiable full and reduced residuals $F$ and $G$ satisfy $R\circ F=G\circ R$ for every full state. The [chain rule](References/RestrictedNewton.lean#L39) gives $RF'(u)=G'(Ru)R$. If the initial traces agree, both Newton equations are solved exactly at each step and the reduced derivative is injective at each iterate, then the [traces agree at every step](References/RestrictedNewton.lean#L56).

For inexact Newton solves, start from $v=Ru$ and choose a relative tolerance $\eta\ge0$. Each linear residual must have norm at most $\eta$ times the norm of the corresponding nonlinear residual. Assume $\lVert G'(v)w\rVert\ge\beta\lVert w\rVert$ for every $w$, with $`\beta>0`$. Then the [trace discrepancy after one step](References/NewtonBudget.lean#L17) satisfies

```math
\lVert v^+-Ru^+\rVert
\le \frac{2\eta\lVert R\rVert\lVert F(u)\rVert}{\beta}.
```

The [factor two is sharp](References/NewtonBudget.lean#L40). If a learned response changes the value or derivative of the reduced residual, [two additional terms](References/NewtonDefect.lean#L23) enter the comparison.

![Two residuals equal one at zero but have distinct roots. Equal relative solver tolerances also permit different updates.](References/Figures/newton.svg)

In panel (a), $F(x)=1+x$ and $G(x)=1+2x$ agree at zero but have different derivatives. One exact Newton step from zero gives $-1$ and $-1/2$, respectively. [Panel (b)](References/Figures/README.md#starting-at-the-same-trace) shows how the gap depends on the signs of the linear residuals. When both slopes equal one, residuals of opposite sign at the tolerance limit attain the bound. Equal signed residuals give zero gap.

For Robin transmission, consider two uncoupled modes with impedances $t_1=1$ and $t_2=16$. On each pass, use the same positive parameter $p$ and allow an additive perturbation with Lipschitz constant at most $\varepsilon_i\ge0$ on mode $i$. The sharp worst-case Lipschitz constant for a round trip is

```math
Q(p)=\max_{i=1,2}
\left(\left|\frac{p-t_i}{p+t_i}\right|+\varepsilon_i\right)^2,\qquad p>0.
```

![Exact reflection curves have their best common parameter at four. With a defect on impedance one the optimum is two and the original choice can amplify errors.](References/Figures/transmission.svg)

With exact reflections the minimum is $9/25$ at $p=4$. With $\varepsilon_1=4/9$ and $\varepsilon_2=0$, this parameter permits amplification by $(47/45)^2$. The minimum shifts to $49/81$ at $p=2$. The [finite-band calculation](References/RobinBand.md) and [admissible parameter intervals](References/ModeBudget.md) concern prescribed, uncoupled modes.

![Aligned modes give the best parameter at four. Replacing the second pair by one and sixteen moves the minimum to 8.5 and makes four unstable.](References/Figures/unpaired.svg)

For a [single Robin–Neumann exchange](References/UnpairedRobin.md) with separate impedance ranges $f\ge1$ and $1\le g\le16$, the largest value of $`|p-g|/(p+f)`$ is minimized at $p=8.5$, with factor $15/19$. At $p=4$, the pair $(f,g)=(1,16)$ gives a factor of 2.4.

For a fixed linear error map, [estimates based on repeated random probes](References/PowerTests.md) approach the asymptotic growth rate in a specified order of limits. A bound uniform over all bounded linear maps on a real Hilbert space requires [directional coverage](References/ProbeCoverage.md). If every unit vector has absolute inner product at least $c>0$ with some unit probe $x_j$, then

```math
\lVert A\rVert\le\frac{\max_j \lVert A x_j\rVert}{c}.
```

![The power estimates approach 0.6. Two coordinate probes underestimate the norm most strongly near 45 degrees.](References/Figures/sampling.svg)

Panel (a) shows transient amplification as the power horizon $K$ increases. The asymptotic factor is 0.6. In the [second panel](References/Figures/README.md#long-run-growth-and-a-finite-test) the angle is in degrees. At 45 degrees the larger of the two measured gains is 0.849 to three decimals. The coverage factor $c=1/\sqrt{2}$ recovers the norm 1.2 before rounding. The uniform inequality also implies the coverage condition.

[All 18 panels and data](References/Figures/README.md) · [Vector PDF](References/Figures/examples.pdf?raw=1) · [Source editions](References/EditionNotes.md) · [Proof register](References/Companions.md)

The number of exact reactions available also limits the accuracy of a reconstruction. Consider $Ax=f$ on a finite-dimensional real space $V$. The load $f$ and the symmetric positive definite matrix $B$ are known. The unknown matrix ranges over all symmetric $A$ with $B\preceq A\preceq q^2 B$, where $q>1$. A deterministic algorithm may choose each displacement using all previous measurements. A query at $x$ returns the exact vector $Ax$. Define

```math
t=\frac{q-1}{q+1},\qquad
\Delta_0=(1-q^{-2})f^\top B^{-1}f.
```

The table gives the minimax values after $n$ queries under the stated dimension assumptions. For each quantity the proof supplies a strategy attaining the bound and a matching lower bound for all deterministic strategies.

| Quantity | Dimension hypothesis | Optimal bound |
|---|---:|---:|
| [Compliance width](Supplements/Probes/GameOptimal.lean#L59) for $f^\top A^{-1}f$ | $\dim V\ge 2n+1$ | $t^{2n}\Delta_0$ |
| [Squared energy error](Supplements/Probes/GameEnergy.lean#L99) of a reconstructed displacement | $\dim V\ge 2n+2$ | $t^{2n+1}\Delta_0$ |

For example, $q=2$ gives $t=1/3$. Under the dimension condition in the first row, one optimally chosen query reduces the worst-case compliance width to one ninth of its initial value.

The squared energy error of $y$ is $(y-A^{-1}f)^\top A(y-A^{-1}f)$. The guarantee counts queries to the unknown operator. It assigns no cost to solves with known matrices. The [heavy-ball construction](Supplements/Probes/Momentum.md) uses a specific starting pair. A restricted family of physical coefficients can be easier to identify.

[Derivation and example](Supplements/Probes/Adaptive.md) · [Source comparisons](Supplements/Probes/Sources.md) · [Limits on priority claims](Supplements/Probes/Sources.md#source-status-and-priority)

## Numerical experiments

The first comparison uses a [Poisson problem](Proofs.md#one-poisson-problem-on-a-common-mesh) on 4,096 linear triangles. Each method starts from zero interface data. We report the first sweep at which the maximum absolute nodal error relative to a global FE solution is at most $10^{-8}$.

[![Global FE solution, reconstructed solution and absolute error for overlapping Schwarz, Dirichlet–Neumann and Robin–Robin on the same mesh.](assets/readme/comparison.png)](assets/readme/poisson-figures.pdf?raw=1)

The first two columns share a color scale. The last column interpolates absolute nodal errors in units of $10^{-9}$. Schwarz, Dirichlet–Neumann and Robin–Robin require 24, 27 and 11 sweeps, respectively. Adding [vertical mode 15](Proofs.md#dependence-of-sweep-counts-on-the-test-problem) increases the Robin count to 61 at the same impedance. The other two counts remain unchanged. Work per sweep differs across methods.

[Eight figures with captions](assets/readme/poisson-figures.pdf?raw=1) · [Local fields and reconstruction](assets/readme/schwarz.png) · [Convergence histories](assets/readme/rates.png) · [Sweep records](assets/readme/poisson.csv)

<a id="learned-and-exact-reactions-on-the-same-mesh"></a>

For the reaction comparison we fixed the mesh, load, relaxation weight and right subdomain solve. A DeepONet trained with seed 617 maps 31 interface displacements to the homogeneous part of the left reaction. We evaluated the load contribution exactly. Panel (a) uses every prediction. Panel (b) applies the [reaction test](#inexact-interface-solves-and-learned-reactions) with $\eta=1/4$.

<p align="center">
  <a href="assets/readme/reaction-check.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="assets/readme/reaction-check-mobile.svg">
      <img src="assets/readme/reaction-check.svg" alt="Direct prediction leaves a 5.45% force imbalance at update 27 despite a tiny displacement change. With FE fallback from update 6 the relative force imbalance falls to 1.40 times ten to the minus eight.">
    </picture>
  </a>
</p>

At step 27 the relative displacement increments were $6.51\times10^{-9}$ in (a) and $9.03\times10^{-9}$ in (b). Circles denote the Euclidean norm of the increment divided by the reference trace norm. Squares denote the norm of the FE force imbalance divided by the condensed load norm.

| Left reaction at update 27 | Maximum nodal error | Relative FE force imbalance |
|---|---:|---:|
| Exact FE | $8.05\times10^{-9}$ | $7.45\times10^{-9}$ |
| Direct prediction | $1.33\times10^{-2}$ | $5.45\times10^{-2}$ |
| Prediction with FE fallback | $1.04\times10^{-8}$ | $1.40\times10^{-8}$ |

For this mesh, let $S$ be the assembled interface stiffness, $g$ the condensed load and $r_k=Sx_k-g$. With exact interior recovery, the [discrete maximum principle](Proofs.md#a-field-error-bound-without-a-reference-solve) gives the following bound on the maximum absolute nodal error $E_k$.

```math
\begin{aligned}
E_k &= \lVert S^{-1}r_k\rVert_\infty \\[4pt]
    &\leq \lVert S^{-1}\rVert_\infty\,\lVert r_k\rVert_\infty
      = B_k .
\end{aligned}
```

The bound first met the tolerance $B_k\le10^{-8}$ at step 29, after five accepted predictions and 24 FE corrections. The bound was $8.67\times10^{-9}$ and the measured error was $2.61\times10^{-9}$. The run that accepted every prediction still had a 5.45% force imbalance at step 64. We evaluated the bound in floating-point arithmetic using a precomputed inverse norm.

[Vector PDF](assets/readme/reaction-check.pdf?raw=1) · [Full fields](assets/readme/trace-fields.svg) · [Decision history](assets/readme/decisions.png) · [All updates](assets/readme/matched.csv) · [Training and linear control](docs/Results.md#learned-reactions-on-the-poisson-mesh)

<details>
<summary>Nonmatching trace grids and a change in diffusivity</summary>

We trained five DeepONets to predict the left subdomain’s nodal reactions from seven interface displacements. The right subdomain has ten free trace nodes. Linear interpolation sends displacements to that grid and the transpose returns the reactions. Each nominal run reached an update below $10^{-11}$. After a material change, all five frozen traces exceeded the squared energy tolerance $10^{-3}$. One exact reaction at each trace certified the failure and supplied the data for a correction.

<p align="center">
  <a href="assets/readme/reaction-bounds.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="assets/readme/reaction-bounds-mobile.svg">
      <img src="assets/readme/reaction-bounds.svg" alt="For all five seeds the original error interval lies above tolerance and the corrected upper bound lies below it. A separate experiment tracks the compliance interval.">
    </picture>
  </a>
</p>

The circles and squares in (a) mark the two sets of interface nodes, offset for visibility. Panel (b) shows the trial, corrected and target traces for seed 617. In (c) the orange intervals enclose the squared energy errors of the five trials. The dark dots come from independent FE solves. Every trial exceeds the tolerance. All five upper bounds after correction are below $7.2\times10^{-4}$.

Panel (d) concerns a separate experiment without a learned starting trace. Each query uses the current weighted center. The solid curve is the compliance interval width, with upper bound $\Delta_0/9^k$ after $k$ queries. Filled and open circles denote rational arithmetic and arithmetic at 90 decimal digits, respectively.

[Vector PDF](assets/readme/reaction-bounds.pdf?raw=1) · [Problem, training and checks](Experiments/ReactionBounds/README.md) · [Numerical values](Experiments/ReactionBounds/results.json)

The second test pairs 16 material configurations with seven initial traces. Both corrections use the same measured response and one additional reference solve after a shared load solve. The conditioned correction uses the measurement to tighten the stiffness bounds.

<p align="center">
  <a href="assets/readme/material-catalogue.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="assets/readme/material-catalogue-mobile.svg">
      <img src="assets/readme/material-catalogue.svg" alt="Seven starts on sixteen materials. The reference bound certifies three corrections. The conditioned bound certifies all 112.">
    </picture>
  </a>
</p>

Dark and white quadrants have diffusivities 2 and $1/2$, respectively. Columns 617–621 use learned traces. FE denotes the nominal FE solution and Ref. a scaled reference solve. Entries are upper bounds on the squared energy error, rounded up in units of $10^{-6}$. The tolerance is 1,000 in these units.

For material `0000` and seed 617, the bound fell from 1,614 to 5. Independent FE solves confirmed that 84 of the 112 reference corrections met the tolerance. The bound certified three of those 84 cases. All 112 conditioned corrections met the tolerance, and the bound certified every case. The comparison includes both FE initializations and excludes the cost of prediction.

[Original target](Experiments/ReactionBounds/README.md) · [All 112 cases](Visualization/catalogue.csv) · [Exact arithmetic and controls](docs/ReactionReuse.md#finite-catalogue-check) · [Mesh refinement](docs/ReactionReuse.md#under-mesh-refinement)

</details>

<a id="a-three-dimensional-tube"></a>

The three-dimensional test uses the [quarter-tube model of Wang, Gupta, Ruan and Goswami (2026), Section 3.4](https://arxiv.org/html/2606.08796v2#S3.SS4). The [published DeepONet checkpoint](Supplements/Refinement/README.md#network-and-finite-element-models-for-the-tube) predicts the inner displacement field. Differentiation gives the strain, and the elastic law gives the stress. The outer FE solver receives the opposite integrated traction.

[![Tube cross sections, displacement differences and convergence histories for relaxation and IQN-ILS.](assets/readme/tube-section.svg)](docs/Results.md#a-three-dimensional-tube)

At $z=2$, panels (a) and (b) show $10^3\lVert u\rVert_2$ on a common scale. Panel (c) shows $10^3\lVert u-u_{\mathrm{FE}}\rVert_2$. IQN-ILS reduces the iteration count from 118 to 24. Both runs retain a relative trace error of 2.094% and an FE force imbalance of 23.16% at termination.

| P2 measurement | Relaxation 0.1 | IQN-ILS, depth 8 |
|---|---:|---:|
| Updates | 118 | 24 |
| Fixed-point residual | $9.46\times10^{-8}$ | $7.13\times10^{-8}$ |
| Trace error | 2.094% | 2.094% |
| FE force imbalance | 23.16% | 23.16% |

[Equation (27) of Wang et al.](https://arxiv.org/html/2606.08796v2#S2.E27) uses the sum of two subdomain displacement increments measured in $L^2$. In this static comparison we monitor the unaccelerated trace map $T$ relative to the tied FE reference trace $x_{\mathrm{FE}}$.

```math
\frac{\lVert T(x)-x\rVert_2}{\lVert x_{\mathrm{FE}}\rVert_2}.
```

To measure the force imbalance in the last row, we prescribed the final interface displacement on both FE subdomains. We divided the norm of the sum of their outward reactions by the norm of the inner reaction at the reference solution. The [separate balance test](docs/TubeBalance.md) divides by the sum of the two reaction norms at the current iterate and thus requires no reference solution.

<details>
<summary>Additional tests with nonmatching meshes and nonlinear local solves</summary>

| Experiment | Observation under the stated protocol |
|---|---|
| [Seven-node interface](Supplements/Stopping/README.md) | At the increment threshold the force imbalance spans 1.34%–1.85% across ten fits. |
| [Nonmatching grids](docs/Results.md#three-strips-on-nonmatching-grids) | An inconsistent force transfer changes the trace by 2.402% under the forward load, even with exact subdomain solves. |
| [Plane strain](docs/Results.md#plane-strain-with-predicted-stresses) | The checked IQN-ILS run for seed 17 takes nine updates and three left FE calls. |

In [suite C](docs/Results.md#nonlinear-interior-prediction), each method runs on 96 cases per amplitude. The entries count **local Newton calls** summed over these cases. The hybrid methods require more calls at the lowest load. The totals exclude the cost of training and checking residuals.

| Load amplitude | Two Picard steps | Network + Picard | Constrained network + Picard |
|---|---:|---:|---:|
| 0.03 | **28** | 96 | 88 |
| 0.65 | 484 | **234** | 236 |
| 3.5 | 440 | **237** | 238 |
| All 288 runs per method | 952 | 567 | **562** |

[Detailed results and figures](docs/Results.md#numerical-experiments) · [Numerical records](docs/FIGURES.md#numerical-records) · [Seven solver figures](assets/readme/solver-figures.pdf?raw=1)

</details>

<a id="scope-of-the-verification"></a>

## Proofs and sources

The [classical theory](References/Classical.md) begins with [Schwarz's alternating construction (1870)](https://www.e-rara.ch/download/pdf/29398852.pdf#page=11). [Lions (1988)](https://www.ddm.org/DD01/On_the_Schwarz_Alternating_Method._I.pdf#page=5) relates boundary exchange to orthogonal projections. The subspace proofs draw on [Xu (1992)](https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Xu1992.pdf#page=7) and [Xu and Zikatanov (2002)](https://geodesic.mathdoc.fr/articles/10.1090/S0894-0347-02-00398-3/). The interface formulation follows the block elimination approach in [Toselli and Widlund (2005)](https://link.springer.com/book/10.1007/b137868). The [literature survey](docs/LiteratureSurvey.md) and [passage comparisons](References/ClaimAudit.md) distinguish the hypotheses in each source from those used in Lean.

The [joint graph](Visualization/README.md#reading-the-graph) contains 5,729 declarations in 217 modules, including [23 root modules](docs/Foundations.md#root-modules). Its 23,664 direct references between distinct declarations give 752 directed pairs of distinct modules. Of the [2,554 source locations](Visualization/README.md#counting-the-theorem-points), 2,540 are explicit theorem declarations, 13 are projections of proof fields and one is an instance. The [full explorer](Visualization/explorer.html?raw=1) distinguishes references in types from references in proofs. The [18 step-by-step proofs](docs/Foundations.md) and [90 proof paths](Supplements/Atlas/Paths.md) give shorter routes through the graph.

The [companion index](References/ProofIndex.md#how-to-read-the-evidence) classifies 167 theorems by their relation to the literature. Together with the [38 theorems on column cuts](References/Columns/Proofs.md), these give 205 entries in the companion search. The [edition notes](docs/LiteratureSurvey.md#editions-and-online-access) document source versions and access limits. The [historical cross-check](References/Archive/README.md) records gaps in the bibliography. The [research plan](docs/ROADMAP.md) lists open problems. We make no claim of priority for the formalized results.

The [numerical records](docs/Results.md), [proof review](docs/ScientificReview.md) and [figure checks](docs/FigureAudit.md) describe how we tested the computations against the mathematical results. The scope of the Lean proofs excludes the Python implementations, floating-point arithmetic and trained networks.

## Reproduce the results

<a id="lean-and-the-proof-graph"></a>

The repository pins [Lean 4.36.0](lean-toolchain) and [Mathlib fc4f59e](lake-manifest.json). With [elan](https://github.com/leanprover/elan) and Python 3.13 installed, run the following commands from the repository root.

```sh
python Scripts/verify.py --cache
lake env python Scripts/recheck_atlas.py
python Scripts/foundations.py
python Scripts/check_readme.py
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

The [kernel checks](Verification/README.md) cover the core and the supplementary modules. The audited axiom sets are contained in `propext`, `Classical.choice` and `Quot.sound`. The [CI runs](https://github.com/cyhcyh070126-bot/Lean-DDM/actions) report verification and experiment checks separately.

<a id="numerical-checks"></a>

In a Python 3.13 virtual environment, the following commands reproduce the reaction study and check the catalogue against its table and SVG.

```sh
python -m pip install -r Experiments/Figures/requirements.txt
python -m pip install sympy==1.14.0 mpmath==1.3.0
python References/check_chain.py
python Experiments/ReactionBounds/study.py
python Experiments/ReactionBounds/stress.py
python Visualization/catalogue.py
python Visualization/check_points.py
```

[Other numerical checks](docs/Results.md#numerical-checks) · [Graph and film reproduction](Visualization/README.md#reproduce-the-animations) · [Progress log](docs/PROGRESS.md)
