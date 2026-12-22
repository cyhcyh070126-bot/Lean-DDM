<h1 align="center">Lean-DDM</h1>

<p align="center"><strong>Convergence and error bounds for domain decomposition in Lean 4</strong></p>

A domain decomposition solver splits a problem into smaller ones and exchanges data at their boundaries. **When the exchanged values barely change, how accurate is the solution on the whole domain?**

**What we proved.** Using Lean 4 and Mathlib, we derived a stopping rule for Schwarz iteration on overlapping rectangles and constructed a counterexample that explains why the overlap width matters. For subdomains sharing an interface, we proved when the forces on that interface can bound the error and how much information a fixed number of exact force measurements can provide. We proved [where to join two exact subdomain solutions](#where-should-two-overlapping-solutions-meet) to minimize the worst nodal error after two parallel updates. The results cover [graded chains](#how-does-the-cut-change-on-a-graded-grid), [two-dimensional grids](#where-should-the-boundary-run-in-two-dimensions) and [nonlinear equations](#what-changes-with-a-nonlinear-reaction) under the assumptions below.

**How to use the results.** A solver that couples finite elements (FE) to a neural operator has two decisions to make. It can [check a predicted reaction force](#when-a-neural-operator-predicts-the-reaction) against an FE evaluation before using it in the next update. If the check fails, it uses the FE reaction. A separate [error bound](#learned-and-exact-reactions-on-the-same-mesh) tells the solver when it can stop.

**What we observed.** In a [Poisson experiment](#learned-and-exact-reactions-on-the-same-mesh), two runs reached relative displacement changes below $10^{-8}$ at update 27. The relative FE force imbalance was **5.45%** with direct prediction and $1.40\times10^{-8}$ with the check. At update 29 the checked run also met the prescribed bound on the maximum nodal error.

[What we proved](#what-is-proved) · [Theorem index](References/ProofIndex.md) · [Numerical experiments](#numerical-experiments) · [Verification scope](#scope-of-the-verification) · [Reproduction](#reproduce-the-results) · [References](docs/LiteratureSurvey.md)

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
<p align="center"><em>The 2,554 small points mark source locations in 217 modules. Select <strong>Nonlinear cuts</strong> in the interactive graph to reach the new grid results. See the <a href="References/Columns/proof.svg">detailed proof map</a> for the individual steps. Follow the dark path from Schur elimination to the use of previous interface updates. The 29 labels move with the modules they identify.</em></p>

<p align="center">
  <a href="Visualization/proof-graph.html?raw=1"><strong>Interactive graph</strong></a> &nbsp;·&nbsp;
  <a href="assets/readme/proof-graph.pdf?raw=1">Vector PDF</a> &nbsp;·&nbsp;
  <a href="Visualization/media/proof-graph.mp4?raw=1">Film · 60 fps</a> &nbsp;·&nbsp;
  <a href="Visualization/README.md#theory-labels">29&nbsp;theory&nbsp;labels</a> &nbsp;·&nbsp;
  <a href="docs/FIGURES.md">All figures</a>
</p>

**[Download the complete figure book · 63 plates (PDF)](docs/FigureBook.pdf?raw=1)**

Choose a title on the first page to jump to a figure. Plates 12–14 show why the first pair of updates can behave differently in the interior and at the interface. Plates 15–22 compare the global FE solution with three decompositions. Plates 43–57 follow learned reactions, predicted fields and the tube experiment. Plates 58 to 63 cover optimal cuts on graded chains and nonlinear grids. Each plate links to its source and study notes.

**Explore the proofs.** In the [rotating viewer](Visualization/proof-graph.html?raw=1), select **Optimal cut** for the uniform chain or **Nonlinear cuts** for a finite grid. Choose **Browse companion theorems** to search all 205 entries, including the 38 results in `ColumnCut`. [Weighted Schwarz](References/WeightedSchwarz.md) asks how accurate a local solve must be. [Parallel RAS](References/TwoPass.md) distinguishes one update from two. [Probe coverage](References/ProbeCoverage.md) tests what finite samples can establish. [Robin mismatch](References/UnpairedRobin.md) shows how one parameter can amplify a mode. The [full explorer](Visualization/explorer.html?raw=1) offers [18 step-by-step proofs](docs/Foundations.md) and the underlying dependencies.

## The model

The value of the solution along an interface is its **trace**. Start with a unit trace error. On overlapping intervals each solver passes a value to the next. On a split rod the left solver returns a force, and the right solver converts that force back into a displacement.

<p align="center">
  <a href="docs/Results.md#the-model">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="assets/readme/first-exchange-mobile.svg">
      <img src="Experiments/Figures/first_exchange.svg" alt="A unit trace error falls to four ninths after two overlapping solves. On a split rod the raw update reverses the sign and doubles the error.">
    </picture>
  </a>
</p>

**(a) Overlapping Schwarz.** The shaded strip marks the overlap. On $[0,2]$, take the left interval to end at $6/5$ and the right interval to start at $4/5$. For the one-dimensional Poisson problem, the difference of two solutions with the same source is affine. Each transfer multiplies the trace error by $2/3$, so a complete sweep multiplies it by $4/9$.

**(b) Dirichlet–Neumann.** The diamond at $c$ marks the relaxed value. On a rod split into two unit lengths with stiffnesses 2 and 1, the left subdomain returns a reaction. The right subdomain receives its negative. A unit displacement error becomes $-2$. Weighting the returned displacement by $1/3$ and the previous one by $2/3$ cancels the error for this scalar problem.

[Schwarz’s original argument](References/Classical.md) · [Both derivations](docs/Results.md#the-model) · [Eighteen paths through the Lean proofs](docs/Foundations.md)

## What is proved

Each result below identifies what a solver can infer from a particular measurement or property of the problem. The links lead to the mathematical hypotheses and Lean proofs.

| What the solver knows | What the Lean proofs establish |
|---|---|
| **Overlap and boundary changes** | On two [overlapping rectangles](DDM/Rectangle.lean#L96), exact alternating solves converge. A bound on the change along the entire interface [controls both local fields](DDM/Stopping.lean#L34). As the overlap shrinks, a [counterexample](DDM/Thin.lean#L89) has arbitrarily small changes with pointwise error close to one. |
| **Energy removed by local corrections** | For successive orthogonal projections, the [Xu–Zikatanov identity](DDM/XZ.lean#L333) relates the contraction of a full sweep to the cost of splitting a vector among the subspaces. |
| **Stiffness at a shared interface** | [Schur elimination](DDM/Schur.lean#L101) reduces a positive definite block system to an interface equation and interior recovery. For $N\succ0$ and $D\succeq0$, [Dirichlet–Neumann iteration](DDM/SharpDN.lean#L269) converges from every starting trace exactly when $0\lt\omega\lt2/\beta$, with $\beta$ the largest generalized eigenvalue of $(N+D,N)$ on the nonempty finite interface. |
| **An approximate reaction** | The [fixed-point identity](DDM/Interface.lean#L46) identifies the force imbalance left by a prediction error. A [relative error test](DDM/MatrixEnergy.lean#L166), together with stiffness and relaxation bounds, guarantees convergence in energy. |
| **A limited number of exact reactions** | With a fixed load and known stiffness bounds, [one measurement](Supplements/Probes/StoppingBand.lean#L37) can certify a proposed displacement. For proportional bounds and sufficient dimension, we prove [optimal worst-case guarantees](Supplements/Probes/Adaptive.md) after a prescribed number of measurements. |

**Can a small change in the volume fields hide a large trace error?** Yes. In the [worked example](References/FieldStop.md), two linear elements share a trace. A step from 2 to 1 halves the error, yet the sum of the two volume increments is only $2\sqrt{h/3}$. It can pass any fixed tolerance as the element length $h$ shrinks. The [Lean check](References/FieldStop.lean) shows where the mesh size, contraction factor and reconstruction error enter a sufficient bound. The example concerns a prescribed update and affine fields.

**How much can a stiffness penalty improve a residual bound?** In a [four-piece spring chain](References/SchurAudit.md), increasing the penalty strictly improves the best coefficient $s$ in the inequality relating squared energy error to squared residual, $s E^2\le \lVert r\rVert_2^2$. The coefficient has a strict ceiling of $4-\sqrt{40/3}\approx 0.34852$. The proof fixes the mesh, units and stiffness family.

### How accurate must a subdomain solve be?

For a real H-matrix, a positive scaling gives a maximum weighted off-diagonal row ratio $\mu<1$. We [construct exact local solves](References/HSchwarz.lean#L42) and prove convergence of damped additive and successive Schwarz from every starting error. Symmetry is unnecessary.

For inexact solves, let $\epsilon$ bound the residual on each selected row in the [specified scaling](References/WeightedSchwarz.md). A complete cover and positive damping $\theta$ with $\theta$ times the largest overlap count at most one give the following bounds on the weighted maximum error per sweep when $\mu+\epsilon<1$.

```math
q_{\mathrm{add}}\le 1-\theta(1-\mu-\epsilon),\qquad
q_{\mathrm{succ}}\le\mu+\epsilon.
```

At equality, a [two-site example](References/SchwarzEndpoint.lean#L75) passes every local test while leaving the error unchanged. The allowance depends on an incoming error bound. A practical stopping test needs an independent estimate of that bound.

![Both the additive and multiplicative three-site examples preserve a constant error when the relative row allowance reaches 0.4.](References/Figures/weighted.svg)

In this [three-site calculation](References/Figures/README.md#local-inaccuracy-on-overlapping-patches), patches 1–2 and 2–3 overlap at one site. The row ratio is 0.6. The two curves meet at a residual allowance of 0.4, where both updates preserve a constant error. [Follow the proof dependencies](References/ProofIndex.md#weightedrows) · [Open the vector map](References/Figures/weighted_proof.pdf?raw=1)

<details>
<summary>Follow the weighted Schwarz argument through 19 Lean theorems</summary>

![The row and patch bounds lead to convergence for both sweep orders. The right branch shows a stationary error at the limiting residual.](References/Figures/weighted_proof.svg)

The arrows show 21 direct uses in proof bodies. The right branch tests equality in the residual condition. [Read the hypotheses](References/WeightedSchwarz.md) · [Open the vector diagram](References/Figures/weighted_proof.pdf?raw=1)

</details>

### One update or two?

In parallel restricted additive Schwarz (RAS), a subdomain sends boundary data to its neighbor. The information returns after the next update. Let $P$ be the product of the norms of the two interface maps in the [block factorization](References/TwoPass.md). For the finite-dimensional iteration matrix $T$ we prove

```math
\rho(T)\le\sqrt{P},\qquad \rho(T^2)\le P .
```

In the [one-dimensional Poisson problem](References/TwoPass.md#count-the-solves-before-comparing-rates), **two parallel updates** reduce both interface errors by the same factor as **one sequential sweep** reduces its input error. The distinction matters when comparing iteration counts across papers. The [continuous trace proof](DDM/Parallel.lean#L26) and an [independent rational calculation](References/check_stencil.py) for 715 discrete configurations use the same two boundary transfers.

On [four Poisson sites](References/PoissonFour.lean#L48) with two overlapping three-site solves, the error $(1,2,2,1)$ shrinks by **1/4 per parallel update**. The value **1/16** applies to a pair. Counting a pair as one update would double the predicted number of halvings.

![The peak of a four-point error falls from one to one quarter to one sixteenth. The dashed curve predicts twice the actual number of error halvings.](References/Figures/parallel.svg)

Five parallel updates reduce the peak by a factor of 1,024. The [four-point calculation](References/Figures/README.md#a-full-step-and-a-pair) checks the iteration unit in [Theorem 3.2 of Gander, Loisel and Szyld](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9).

**Does the same factor apply at every grid point?** On a second grid with 12 intervals, the two exchanged errors fall by a factor of ten every two updates. The orange curve multiplies the later field by ten. Where it meets the blue curve, the same rule holds for that site.

![The first pair scales both exchanged errors by one tenth. At site 5 it scales the error by one quarter. After the first reconstruction every site follows the one-tenth law.](References/Figures/retained.svg)

In **(a)** the incoming error is one at every interior site. After two updates the error is 0.10 at sites 2 and 8 but 0.25 at site 5. In **(b)** the comparison starts one update later. Both curves now agree everywhere because the reconstructed field is determined by the two traces. For this stencil $T^3=T/10$. [Derivation](References/TwoPass.md#a-check-using-the-discrete-residual) · [Grid data](References/Figures/retained.csv) · [Independent check](References/Figures/check.py)

### Where should two overlapping solutions meet?

**One integer division gives every optimal cut.** On a uniform one-dimensional Poisson grid with $L$ intervals, solve the two overlapping Dirichlet problems on $[0,a]$ and $[b,L]$ exactly in parallel, where $0<b<a<L$. Keep sites through $m$ from the left solution and sites from $m+1$ onward from the right, with $b\le m<a$. We minimize the worst full-field error after the first two updates, starting from a unit maximum error.

Divide $bL$ by $D=L-a+b$ to obtain quotient $k$ and remainder $r$. The [closed formula and its Lean proof](References/TwoPass.md#a-direct-integer-formula) give

```math
bL=kD+r,\quad 0\le r<D,\qquad
\operatorname*{arg\,min}_{b\le m<a} G(m)=
\begin{cases}
\{k\} & r>0,\\[4pt]
\{k-1,k\} & r=0.
\end{cases}
```

**Why this division works.** For the exact parallel RAS error operator $T_m$, the two peaks in the reconstructed field give

```math
G(m)=\lVert T_m^2\rVert_\infty
=\frac{b(L-a)}{a(L-b)}
\max\left\{\frac{m}{b},\frac{L-1-m}{L-a}\right\}.
```

The first peak increases with $m$ and the second decreases. The dashed lines in the figure mark their crossing $x$. This gives another way to find the minimum.

```math
x=\frac{b(L-1)}{L-a+b},\qquad
\min_{b\le m<a}G(m)=\min\{G(\lfloor x\rfloor),G(\lceil x\rceil)\}.
```

The smaller gain wins. Comparing each candidate with its neighbors gives the equivalent condition $m\le bL/D\le m+1$. The [Lean proof of the minimum](References/OptimalCut.lean#L212) and the [characterization of every minimizer](References/OptimalCut.lean#L230) hold for arbitrary admissible grid sizes.

![The dashed line marks the crossing. Rings mark the optimal integer cuts at 3 and 4 on the left and at 1 and 2 on the right.](References/Figures/cuts.svg)

Read the higher colored marker at each integer. In **(a)**, $24/6=4$ gives cuts 3 and 4. In **(b)**, $12/6=2$ gives cuts 1 and 2. Both panels show ties. In **(a)**, moving the cut from 5 to 4 reduces the worst error from 0.25 to 0.20. The trace factor stays at 0.10. In **(b)**, even the better central cut gives 1.5 times the optimal peak. The [independent residual calculation](References/check_stencil.py) checks [715 cuts](References/Figures/cuts.csv) on grids with 3 to 12 intervals.

**Can we just round the crossing?** [Lean verifies a counterexample](References/TwoPass.md#a-counterexample-to-rounding). For $(L,a,b)=(12,6,1)$, the crossing $11/7$ rounds to 2. Division gives $12=1\cdot 7+5$, so cut 1 is the unique minimizer. The two gains are $G(1)=5/33$ and $G(2)=2/11$. Rounding increases the worst two-step error by 20%.

**What changes after the first reconstruction?** The [cubic identity](References/OptimalCut.lean#L306) gives the same two-step factor for every cut once the field has been reconstructed. The choice above optimizes the initial pair in the maximum norm. It makes no prediction about run time or higher-dimensional problems.

![The norm estimates on the left meet the integer comparison on the right. Arrows show direct proof references.](References/Figures/cut_proof.svg)

The diagram shows 16 of the 23 theorems in the OptimalCut module and 21 direct references. The [assembly proof](References/OptimalCut.lean#L287) also derives the operator from the two local residual equations. [Derivation and assumptions](References/TwoPass.md#where-to-join-the-reconstructed-fields) · [Proof diagram PDF](References/Figures/cut_proof.pdf?raw=1) · [All proof inputs](References/cut_graph.csv)

### How does the cut change on a graded grid?

Replace the node number by cumulative resistance $X_i=\sum_{e<i}r_e$ with $r_e>0$ and $X_0=0$. On a chain of $N$ edges the [sharp gain](References/Columns/ColumnCut.lean#L650) and [all minimizing cuts](References/Columns/ColumnCut.lean#L714) satisfy

```math
\begin{gathered}
G(m)=\frac{\max\{(X_N-X_a)X_m,\ X_b(X_N-X_{m+1})\}}{X_a(X_N-X_b)},\\[6pt]
m\text{ optimal}\ \Longleftrightarrow\quad X_m\le\frac{X_b X_N}{X_N-X_a+X_b}\le X_{m+1}.
\end{gathered}
```

The target is 9.5 in the example below. It lies between nodes 4 and 5, so the unique optimum is cut 4. Reusing the uniform-grid predictions of 5 and 6 gives errors **11.1% and 33.3% higher**. [Flux derivation and exact example](References/Columns/ColumnCut.md#a-chain-with-unequal-resistances).

![A graded chain with the resistance target and the six exact gains](References/Columns/graded.svg)

### Where should the boundary run in two dimensions?

Hold the two exchange columns and local solves fixed. The black line separates the values kept from the two solves. In a heterogeneous **15 by 9** interior grid, the best straight cut after column 9 gives a worst error of 0.05520 for unit input radius. Allowing an independent cut in each row brings this down to 0.04683, a **15.17% reduction**. This example assigns no cost to extra boundary length.

![Same scale for the straight and row-dependent reconstructions, with exchange columns in blue](References/Columns/straight.svg)

**How to find the cut.** Assume each local solver reads only its prescribed exchange column and the input set is fixed and nonempty. At node $i$ in column $c_i$, let $L_i$ and $R_i$ be the finite suprema of the absolute errors from retaining the left and right outputs after two updates. Compare each right cost with the largest left cost through the same column. The last column that passes the strict test gives one optimal cut, with $b$ as the fallback.

```math
m^\star=\max\left(\{b\}\cup
\left\{c_i:c_i<a,\ R_i>\max_{c_j\le c_i} L_j\right\}\right).
```

This [rule](References/Columns/ColumnCut.lean#L532) also works when the spatial costs are nonmonotone. Apply it within each row for the [staircase solution](References/Columns/ColumnCut.lean#L555). The [two-peak plot](References/Columns/limits.svg) shows why tolerance 0.050 admits no straight cut here. An [independent full-matrix calculation](References/Columns/matrix.py) reproduces the ten straight-cut gains and the row choices.

### What changes with a nonlinear reaction?

For order-preserving local solves $P,Q$ that read one fixed exchange trace each, the lowest and highest admissible input fields determine the worst error. On an input box $\ell\le u\le h$, the [worst absolute nodal error](References/Columns/ColumnCut.lean#L177) relative to $z$ is

```math
E_i(F)=\max\{z_i-F(\ell)_i,\ F(h)_i-z_i\},
\qquad L_i=E_i(P\circ Q),\quad R_i=E_i(Q\circ P).
```

This simplification can fail for [signed transfer weights](References/Columns/ColumnCut.lean#L475).

The [network theorem](References/Columns/ColumnCut.lean#L443) constructs the local solutions under explicit sign, grounding, continuity and boundary-weight assumptions. We tested a cubic reaction on the first six columns of the same graph. Increasing the input radius from 1 to 4 to 16 moves the unique best straight cut from **9 to 10 to 11**. The color shows absolute error divided by radius.

![Normalized full-field errors and optimal cuts for three cubic-reaction cases](References/Columns/reacting.svg)

![Gains for each candidate and the minimizing column for eleven sampled radii](References/Columns/amplitude.svg)

Lean proves the optimization and comparison results. Python checks **10,368 rational residual inequalities** and separates the winning cut from every competitor in each example. The points in panel (b) leave the transition radii between samples open.

[All six plates (PDF)](References/Columns/columns.pdf?raw=1) · [Proof map](References/Columns/proof.svg) · [Equations and experiments](References/Columns/ColumnCut.md) · [Literature comparison](References/Columns/Sources.md) · [Exact bounds](References/Columns/gains.csv)

### When do two Newton solves agree?

Let $R$ restrict a full state to its interface. If a full residual $F$ and a reduced residual $G$ satisfy $RF=G\circ R$, then their derivatives commute with restriction. With compatible starting states, exact corrections and an injective reduced derivative at every step, [both Newton iterations give the same trace](References/RestrictedNewton.lean#L82).

An equal tolerance on both linear solves gives a weaker result. Starting from $v=Ru$, suppose each linear residual is at most $\eta$ times its own nonlinear residual in norm. If the reduced derivative has lower bound $`\beta>0`$, the [next traces](References/RestrictedNewton.md) obey

```math
\lVert v^+-Ru^+\rVert
\le \frac{2\eta\lVert R\rVert\lVert F(u)\rVert}{\beta}.
```

The [factor two is sharp](References/NewtonBudget.lean#L40). If a learned response changes the value or derivative of the reduced residual, [two additional terms](References/NewtonDefect.lean#L23) enter the comparison.

<details>
<summary>Newton example · residuals that agree at the starting point</summary>

![Two residuals equal one at zero but have distinct roots. Equal relative solver tolerances also permit different updates.](References/Figures/newton.svg)

For $F(x)=1+x$ and $G(x)=1+2x$, the exact next states from zero differ by 1/2. The [right panel](References/Figures/README.md#starting-at-the-same-trace) varies the linear solve tolerance with opposite signed residuals, then compares this with matching signed residuals.

</details>

### Choosing a transmission parameter

**A parameter that is optimal for the exact solver can amplify error after a local replacement.** Consider two uncoupled modes with impedances $t_1=1$ and $t_2=16$. A return crosses the interface twice. At each pass the deviation from scalar reflection has Lipschitz constant at most $\varepsilon_i$. The sharp worst-case return factor is

```math
Q(p)=\max_{i=1,2}
\left(\left|\frac{p-t_i}{p+t_i}\right|+\varepsilon_i\right)^2,\qquad p>0.
```

![Exact reflection curves have their best common parameter at four. With a defect on impedance one the optimum is two and the original choice can amplify errors.](References/Figures/transmission.svg)

Read the **higher curve** at each parameter. With exact reflections the minimum is $9/25$ at $p=4$. With budgets $4/9$ and zero, the old choice permits $(47/45)^2>1$. The new minimum is $49/81$ at $p=2$. The [finite-band derivation](References/RobinBand.md) starts from Gander's transmission symbol. The [common-parameter theorem](References/ModeBudget.md) gives the admissible intervals and an explicit expanding example. The two modes are prescribed. A coupled neural network would need a separate argument.

For a **single Robin–Neumann update**, the two sides can have different impedances. In the [mismatched one-mode test](References/UnpairedRobin.md), the geometric mean of 1 and 16 gives a factor of **2.4**. When the denominator impedance has a known positive lower bound and the other lies in a known interval, we prove that the midpoint of the latter interval minimizes the worst factor over all such pairs.

<details>
<summary>One exchange · why the two impedance ranges matter</summary>

![Aligned modes give the best parameter at four. Replacing the second pair by one and sixteen moves the minimum to 8.5 and makes four unstable.](References/Figures/unpaired.svg)

For separate ranges $f\ge1$ and $1\le g\le16$, the largest value of $`|p-g|/(p+f)`$ is smallest at $p=8.5$, with factor $15/19$. [Derivation and data](References/Figures/README.md#unequal-spectra-in-one-exchange)

</details>

### What a finite set of tests can certify

For a **fixed** linear error map, [two estimates based on the same random probes](References/PowerTests.md) approach the long-run growth rate in a specified order of limits. If the map is chosen after seeing the inputs, the [directional coverage criterion](References/ProbeCoverage.md) gives a different guarantee. Suppose every unit vector has absolute inner product at least $c>0$ with one of the unit probes $x_j$. Then every bounded linear map $A$ on that real Hilbert space satisfies

```math
\lVert A\rVert\le\frac{\max_j \lVert A x_j\rVert}{c}.
```

![The power estimates approach 0.6. Two coordinate probes underestimate the norm most strongly near 45 degrees.](References/Figures/sampling.svg)

**(a)** The norm of one update exceeds one although the asymptotic factor is 0.6. **(b)** The true norm stays at 1.2 while a change of direction alters the largest observed output.

This condition is also necessary for that bound to hold for **all** such maps. In the [two-coordinate example](References/Figures/README.md#long-run-growth-and-a-finite-test), the largest measured value is 0.849 to three decimals, yet the operator norm is 1.2. The coverage factor $c=1/\sqrt{2}$ recovers the correct upper bound before rounding. No finite set of values alone gives the same guarantee for an unrestricted nonlinear operator.

[All 18 panels and data](References/Figures/README.md) · [Vector PDF](References/Figures/examples.pdf?raw=1) · [Source editions](References/EditionNotes.md) · [Proof register](References/Companions.md)

### What changes with scale?

![A shrinking element hides a fixed trace error. A penalty on a fixed spring chain improves the residual bound only up to a strict ceiling.](References/Figures/increments.svg)

**(a)** A boundary error of one can coexist with two volume increments whose norms sum to $2\sqrt{h/3}$. Decreasing the element length $h$ makes the sum arbitrarily small. **(b)** On the fixed eight-spring chain, increasing the penalty improves the residual estimate, but the optimal coefficient stays below $4-\sqrt{40/3}$ at every finite penalty. [Element calculation](References/FieldStop.md) · [Spring model](References/SchurAudit.md) · [Figure data](References/Figures/README.md#changes-in-scale)

### How the interface proofs connect

At a shared cut, [force balance](DDM/Interface.lean#L26) and the [fixed-point identity](DDM/Interface.lean#L46) establish that an [exact fixed point](DDM/Interface.lean#L55) solves the interface equation. The [next proof](DDM/Interface.lean#L60) combines that result with Schur elimination to recover the original block equations. These links appear in the Lean proof terms.

[Eighteen paths through the proofs](docs/Foundations.md) · [Assumptions and derivations](docs/Results.md#what-is-proved) · [Proof paths for reaction measurements](Supplements/Probes/Paths.md)

## When can Schwarz iteration stop?

Consider the Laplace equation on $[0,L]\times[0,H]$. The left rectangle ends at $x=a$ and the right one begins at $x=b$, with $0\lt b\lt a\lt L$ and $H\gt0$. Assume compatible Dirichlet data, a compatible initial trace, an exact global solution and exact sequential subdomain solves.

Let $D_n$ bound the absolute change in the left trace at $x=a$ **at every height** between sweeps $n$ and $n+1$. Let $E_n$ be the larger of the two maximum absolute errors against the global solution. Define the geometric factor

```math
\rho=\frac{b}{a}\,\frac{L-a}{L-b}.
```

The [Lean theorem](DDM/Stopping.lean#L34) bounds the error after $k$ further sweeps for every integer $k\geq0$. Taking $k=0$ gives a test for a requested tolerance $\tau$.

```math
\begin{gathered}
E_{n+k}\leq \frac{\rho^k}{1-\rho}\,D_n,\\[5pt]
D_n\leq (1-\rho)\tau
\quad\Longrightarrow\quad E_n\leq\tau .
\end{gathered}
```

**Why the overlap matters.** In the [interval example](#the-model), $\rho=4/9$, so the sufficient threshold is $5\tau/9$. As the overlap shrinks around an interior cut, $\rho$ approaches one. The [counterexample](DDM/Thin.lean#L89) gives arbitrarily small updates while a pointwise error stays close to one. Applying the rule to finitely many sensors also requires control between sensors.

## When a neural operator predicts the reaction

For a shared displacement $x$, let $r_N(x)$ and $r_D(x)$ be the outward FE reactions, including the applied loads. Their sum $r(x)=r_N(x)+r_D(x)$ vanishes at equilibrium. Write $\delta=\widehat r_D(x)-r_D(x)$ for the prediction error.

**What does a stationary update imply?** Let $N$ be the positive definite receiving stiffness and $\omega$ a nonzero relaxation weight. The [update](DDM/Interface.lean#L43) and the [fixed-point identity](DDM/Interface.lean#L46) give

```math
\begin{gathered}
x^+=x-\omega N^{-1}\bigl(r(x)+\delta\bigr),\\[5pt]
x^+=x \quad\Longleftrightarrow\quad r(x)=-\delta .
\end{gathered}
```

The update can vanish because the prediction error cancels the true force imbalance.

**Can the solver use this prediction?** In the [checked iteration](docs/Results.md#what-changes-when-a-network-replaces-a-local-solve), evaluate the FE reaction and accept the prediction only if

```math
\begin{gathered}
\lVert\delta\rVert_{N^{-1}}
\leq \eta\,\lVert r(x)+\delta\rVert_{N^{-1}},\\[5pt]
\lVert v\rVert_{N^{-1}}^2=v^\top N^{-1}v .
\end{gathered}
```

Otherwise use the FE reaction, which sets the applied defect to zero. The [energy convergence theorem](DDM/MatrixEnergy.lean#L166) assumes this test holds at every step, $D\succeq0$, $N+D\preceq\Lambda N$, $\Lambda\geq1$, $\eta\geq0$ and $0\lt\omega\Lambda\lt2(1-\eta)$. Here $D$ is the stiffness of the side being approximated.

**Can the solver stop?** Acceptance controls one step. A stopping decision requires an error estimate for the current solution. The [mesh experiment](#learned-and-exact-reactions-on-the-same-mesh) uses the true FE residual for this second decision. Computing that residual costs an FE evaluation.

## What can exact reactions tell us?

If the interface stiffness is uncertain, which displacement should we test next? Consider a linear system $Ax=f$ on a finite-dimensional real vector space $V$ with fixed known load $f$. Assume a known symmetric positive definite reference $B$ and allow **every** symmetric stiffness satisfying $B\preceq A\preceq q^2B$. Here $q\gt 1$ measures stiffness uncertainty. Define

```math
\begin{gathered}
t=\frac{q-1}{q+1},\\[5pt]
\Delta_0=(1-q^{-2})\,f^\top B^{-1}f .
\end{gathered}
```

A deterministic algorithm may choose each displacement using all earlier measurements. One query returns the full, exact vector $Ax$. The following are the smallest uniform worst-case bounds after $n$ queries. The proof gives both an attaining strategy and a lower bound for every such strategy.

| Quantity | Dimension hypothesis | Optimal bound |
|---|---:|---:|
| [Compliance width](Supplements/Probes/GameOptimal.lean#L59) for $f^\top A^{-1}f$ | $\dim V\ge 2n+1$ | $t^{2n}\Delta_0$ |
| [Squared energy error](Supplements/Probes/GameEnergy.lean#L99) of a reconstructed displacement | $\dim V\ge 2n+2$ | $t^{2n+1}\Delta_0$ |

For example, $q=2$ gives $t=1/3$. Under the dimension condition in the first row, one optimally chosen query reduces the worst-case compliance width to one ninth of its initial value.

The squared energy error of $y$ is $(y-A^{-1}f)^\top A(y-A^{-1}f)$. The guarantee counts queries to the unknown operator. It assigns no cost to solves with known matrices. The [heavy-ball construction](Supplements/Probes/Momentum.md) uses a specific starting pair. A restricted family of physical coefficients can be easier to identify.

[Derivation and example](Supplements/Probes/Adaptive.md) · [Source comparisons](Supplements/Probes/Sources.md) · [Limits on priority claims](Supplements/Probes/Sources.md#source-status-and-priority)

## Numerical experiments

These experiments compare particular discretizations, loads and solver settings. The numerical checks cover assembly, training and error measurement. The Lean proofs concern mathematical models of these operations.

### Three solvers on the same mesh

We solve the [Poisson problem](Proofs.md#one-poisson-problem-on-a-common-mesh) on 4,096 linear triangles. Each row starts from zero interface data. We stop at the first sweep for which the largest absolute nodal difference from the full FE solution is at most $10^{-8}$. This comparison requires the global reference solution.

[![Global FE solution, reconstructed solution and absolute error for overlapping Schwarz, Dirichlet–Neumann and Robin–Robin on the same mesh.](assets/readme/comparison.png)](assets/readme/poisson-figures.pdf?raw=1)

Read each row from left to right. The global solution and the reconstruction share a color scale. The last column interpolates the absolute nodal errors. A value of 2 on its color bar means an error of $2\times10^{-9}$. With the original load, Schwarz takes **24** sweeps, Dirichlet–Neumann **27** and Robin–Robin **11**. Adding [vertical mode 15](Proofs.md#when-the-sweep-counts-change) raises the Robin count to **61** at fixed impedance. The other two counts stay the same. Work per sweep differs across methods.

[Eight figures with captions](assets/readme/poisson-figures.pdf?raw=1) · [Local fields and reconstruction](assets/readme/schwarz.png) · [Convergence histories](assets/readme/rates.png) · [Sweep records](assets/readme/poisson.csv)

### Learned and exact reactions on the same mesh

We kept the Poisson mesh, load, relaxation weight and right FE solve fixed. A DeepONet trained with seed 617 took 31 interface displacements and predicted the homogeneous part of the left reaction. The load contribution stayed exact. In panel (a) the solver used every prediction. In panel (b) it applied the [reaction test](#when-a-neural-operator-predicts-the-reaction) with $\eta=1/4$ and used the FE reaction whenever the test failed.

<p align="center">
  <a href="assets/readme/reaction-check.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="assets/readme/reaction-check-mobile.svg">
      <img src="assets/readme/reaction-check.svg" alt="Direct prediction leaves a 5.45% force imbalance at update 27 despite a tiny displacement change. With FE fallback from update 6 the relative force imbalance falls to 1.40 times ten to the minus eight.">
    </picture>
  </a>
</p>

**Similar displacement changes, different errors.** At update 27 the relative displacement changes were $6.51\times10^{-9}$ in (a) and $9.03\times10^{-9}$ in (b). The circles show the change in displacement divided by the reference trace norm. The squares show the imbalance of the two FE reactions divided by the condensed load norm. Both ratios use Euclidean norms.

| Left reaction at update 27 | Maximum nodal error | Relative FE force imbalance |
|---|---:|---:|
| Exact FE | $8.05\times10^{-9}$ | $7.45\times10^{-9}$ |
| Direct prediction | $1.33\times10^{-2}$ | $5.45\times10^{-2}$ |
| Prediction with FE fallback | $1.04\times10^{-8}$ | $1.40\times10^{-8}$ |

**Stopping without the reference field.** For this mesh let $S$ be the assembled interface stiffness, $g$ the condensed load and $r_k=Sx_k-g$ the true force imbalance. Exact interior recovery and the [discrete maximum principle for this stencil](Proofs.md#how-to-check-the-field-without-the-reference-solution) give the following bound on the maximum absolute nodal error $E_k$.

```math
\begin{aligned}
E_k &= \lVert S^{-1}r_k\rVert_\infty \\[4pt]
    &\leq \lVert S^{-1}\rVert_\infty\,\lVert r_k\rVert_\infty
      = B_k .
\end{aligned}
```

The checked run first met $B_k\leq10^{-8}$ at **update 29**, after five accepted predictions and 24 FE corrections. The computed bound was $8.67\times10^{-9}$ and the reference solve gave an actual error of $2.61\times10^{-9}$. In the direct run the relative FE imbalance was still **5.45%** at update 64. The bound uses a precomputed inverse norm and floating-point arithmetic. This comparison measures accuracy and does not establish a speedup.

[Vector PDF](assets/readme/reaction-check.pdf?raw=1) · [Full fields](assets/readme/trace-fields.svg) · [Decision history](assets/readme/decisions.png) · [All updates](assets/readme/matched.csv) · [Training and linear control](docs/Results.md#what-changes-when-a-network-replaces-a-local-solve)

### Checking a learned trace after a material change

We trained five DeepONets to predict the left subdomain’s nodal reactions from seven interface displacements. The right subdomain has ten free trace nodes. Linear interpolation sends displacements to that grid and the transpose returns the reactions. Each nominal run reached an update below $10^{-11}$. After a material change, all five frozen traces exceeded the squared energy tolerance $10^{-3}$. One exact reaction at each trace certified the failure and supplied the data for a correction.

<p align="center">
  <a href="assets/readme/reaction-bounds.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="assets/readme/reaction-bounds-mobile.svg">
      <img src="assets/readme/reaction-bounds.svg" alt="For all five seeds the original error interval lies above tolerance and the corrected upper bound lies below it. A separate experiment tracks the compliance interval.">
    </picture>
  </a>
</p>

**How to read the test.** In (a) the circles and squares mark nodes on the same interface, offset slightly for visibility. Panel (b) compares the trial and corrected traces for training seed 617 with the target FE solution.

In **(c)** each orange interval bounds the squared energy error of the original trial. A separate FE solve gives the dark dot. Every interval lies to the right of the tolerance line. The triangles bound the **corrected** errors from above. Even the largest of these bounds is below $7.2\times10^{-4}$.

**Panel (d) starts a separate experiment.** Each query uses the current weighted center, starting without a learned trace. The solid curve shows the width of the interval of possible compliance values. After $k$ queries the dashed bound is the initial width divided by $9^k$. Filled circles mark rational calculations and open circles mark calculations at 90 decimal digits.

[Vector PDF](assets/readme/reaction-bounds.pdf?raw=1) · [Problem, training and checks](Experiments/ReactionBounds/README.md) · [Numerical values](Experiments/ReactionBounds/results.json)

**How often can the bound certify success?** A second test pairs 16 materials with seven starting traces. For each pair, both corrections use the same measured response and one additional reference solve after a shared load solve. The conditioned correction uses the measurement to tighten the stiffness bounds.

<p align="center">
  <a href="assets/readme/material-catalogue.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="assets/readme/material-catalogue-mobile.svg">
      <img src="assets/readme/material-catalogue.svg" alt="Seven starts on sixteen materials. The reference bound certifies three corrections. The conditioned bound certifies all 112.">
    </picture>
  </a>
</p>

**Reading one cell.** Dark quadrants have diffusivity 2 and white quadrants have diffusivity $1/2$. Columns 617–621 use learned traces, FE uses the nominal FE solution and Ref. uses a scaled reference solve. Each number is an **upper bound** on the squared energy error, rounded up in units of $10^{-6}$. The tolerance is 1,000 in these units.

For material `0000` and seed 617 the bound falls from **1,614** in (a) to **5** in (b). A separate solve gives the actual error. Teal marks a certified success, yellow a successful correction with an inconclusive bound and purple an error above tolerance.

Of 84 successful reference corrections, 81 had inconclusive bounds. All 112 conditioned corrections met the tolerance and were certified, including both non-neural starting choices. These tests establish no speed advantage for a neural predictor.

[Original target](Experiments/ReactionBounds/README.md) · [All 112 cases](Visualization/catalogue.csv) · [Exact arithmetic and controls](docs/ReactionReuse.md#finite-catalogue-check) · [Mesh refinement](docs/ReactionReuse.md#under-mesh-refinement)

### A three-dimensional tube

The [published DeepONet checkpoint](Supplements/Refinement/README.md#which-model-and-which-solve) predicts inner displacements. Differentiating the field gives strain, from which the elastic law gives stress. The outer FE solver receives the opposite integrated traction. This static experiment uses a different stopping rule from the [coupling paper](https://arxiv.org/html/2606.08796#S2.SS3).

[![Tube cross sections, displacement differences and convergence histories for relaxation and IQN-ILS.](assets/readme/tube-section.svg)](docs/Results.md#a-three-dimensional-tube)

**What changed with acceleration?** At $z=2$, (a) and (b) share a displacement scale. The dashed arc marks the interface. Panel (c) shows the norm of the vector difference at each sampled point. IQN-ILS reaches the dotted threshold in (d) in 24 updates. Both runs finish with the same trace error to the precision shown in (e). The final FE force imbalance is **23.16%** in both runs.

| P2 measurement | Relaxation 0.1 | IQN-ILS, depth 8 |
|---|---:|---:|
| Updates | 118 | 24 |
| Fixed-point residual | $9.46\times10^{-8}$ | $7.13\times10^{-8}$ |
| Trace error | 2.094% | 2.094% |
| FE force imbalance | 23.16% | 23.16% |

Let $T$ denote the unaccelerated trace map and $x_{\mathrm{FE}}$ the reference FE trace. The fixed-point residual in the table is

```math
\frac{\lVert T(x)-x\rVert_2}{\lVert x_{\mathrm{FE}}\rVert_2}.
```

The last row imposes the final displacement on **both FE subdomains** and divides the norm of the summed reactions by the inner reaction norm at the reference solution. The [separate balance test](docs/TubeBalance.md) uses a different denominator and requires no reference solution.

### Other solver comparisons

| Experiment | Observation under the stated protocol |
|---|---|
| [Seven-node interface](Supplements/Stopping/README.md) | At the increment threshold the force imbalance spans 1.34%–1.85% across ten fits. |
| [Nonmatching grids](docs/Results.md#three-strips-on-nonmatching-grids) | An inconsistent force transfer changes the trace by 2.402% under the forward load, even with exact subdomain solves. |
| [Plane strain](docs/Results.md#plane-strain-with-predicted-stresses) | The checked IQN-ILS run for seed 17 takes nine updates and three left FE calls. |

### Nonlinear interior prediction

In [suite C](docs/Results.md#nonlinear-interior-prediction), each method runs on 96 cases per amplitude. The entries count **local Newton calls** summed over these cases. The hybrid methods require more calls at the lowest load. The totals exclude the cost of training and checking residuals.

| Load amplitude | Two Picard steps | Network + Picard | Constrained network + Picard |
|---|---:|---:|---:|
| 0.03 | **28** | 96 | 88 |
| 0.65 | 484 | **234** | 236 |
| 3.5 | 440 | **237** | 238 |
| All 288 runs per method | 952 | 567 | **562** |

[Detailed results and figures](docs/Results.md#numerical-experiments) · [Numerical records](docs/FIGURES.md#numerical-records) · [Seven solver figures](assets/readme/solver-figures.pdf?raw=1)

## Scope of the verification

Lean checks the mathematical implications under their stated assumptions. The [experiment scripts](docs/Results.md#numerical-checks) test particular meshes, loads and trained models. The Python solvers and trained networks have no end-to-end Lean verification. The [literature review](docs/LiteratureSurvey.md) records the origins of the results and the [research audit](docs/ScientificReview.md) discusses their limits.

The [source audit](References/ClaimAudit.md) follows two routes from classical Schwarz theory to coupled solvers and compares the stopping tests in successive FE–NO preprints. Its [declaration index](References/coverage.csv) distinguishes derivations, comparisons and gaps.

The [companion register](References/Companions.md) tracks **167 further theorems in 23 files**. Our [comparison with the sources](References/ProofIndex.md#how-to-read-the-evidence) identifies 7 results or steps from the cited texts, 59 deductions under revised questions or hypotheses, 78 auxiliary results and 23 tests of sharpness or limitations. These classifications describe the role of each proof. They establish no claim of originality.

The [theorem index](References/ProofIndex.md#modules) links all 195 direct proof references between these theorems in both directions. The opening graphic includes these theorems. Their [separate dependency table](References/companion_edges.csv) supplies 1,020 direct references between distinct declarations in the combined graph.

The [column-cut study](References/Columns/ColumnCut.md) adds a separate [inventory of 38 named theorems](References/Columns/Proofs.md) with 52 direct theorem references. Its [128 declarations](References/Columns/column_graph.csv) contribute 467 direct references to the rotating graph. This module has no cross-module proof edge. Its inventory remains separate from the 23-file register. [Review the assumptions and literature](References/Columns/Sources.md).

The [historical cross-check](References/Archive/README.md) compares two bibliography editions. Of 1,811 later records, 503 carried usable DOIs. The comparison exposed a misassigned article, two exchanged keys and 481 further identifiers outside the project index. The [eight follow-up readings](References/Archive/Reading.md) include two papers found among these leads. These leads and the [open comparisons](References/coverage.csv) show where the literature review remains incomplete.

The [joint graph](Visualization/README.md#reading-the-graph) groups **5,729 declarations** in **217 modules**. Of **23,664 direct references** between distinct declarations, those crossing module boundaries form **752 directed module pairs**. Types and proof bodies are tracked separately. The [**2,554 source locations**](Visualization/README.md#counting-the-theorem-points) marked by small dots comprise 2,540 explicit theorem declarations, 13 projections of proof fields and one instance. These counts describe the export and do not measure originality.

- [23 root modules](docs/Foundations.md#root-modules) · [90 proof paths](Supplements/Atlas/Paths.md) · [Reaction proof paths](Supplements/Probes/Paths.md)
- [Earlier statement register](Verification/Proofs.csv) · [Reaction statements](Supplements/Probes/claims.csv) · [Proof and citation review](docs/ScientificReview.md) · [Figure checks](docs/FigureAudit.md)
- [Scope and open questions](docs/ROADMAP.md) · [Documentation](docs/README.md)

Download the [interactive graph](Visualization/proof-graph.html?raw=1) and open the HTML file locally. Choose a label to read a Lean excerpt. The [full explorer](Visualization/explorer.html?raw=1) also lists dependencies. The older comparison films are identified in the [figure index](docs/FIGURES.md#proof-graphs).

## Reproduce the results

### Lean and the proof graph

The project pins [Lean 4.36.0](lean-toolchain) and [Mathlib fc4f59e](lake-manifest.json). With Python 3.13 and [elan](https://github.com/leanprover/elan) available, run from the repository root.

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

### Numerical checks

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
