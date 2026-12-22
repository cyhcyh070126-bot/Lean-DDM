<h1 align="center">Lean-DDM</h1>

<p align="center"><strong>When can a domain decomposition solver stop?</strong></p>

Domain decomposition splits a large problem into smaller ones. The local solvers exchange values along their boundaries. **If those values barely change, can we trust the solution on the whole domain?**

Lean-DDM is a library of mathematical proofs checked by Lean 4 with Mathlib. For Schwarz iteration on overlapping rectangles, we prove how the overlap width enters a stopping rule and give a counterexample to using a small update alone. For subdomains sharing an interface, we prove when a force measurement can certify a candidate solution, including one proposed by a neural operator.

In a [finite element (FE) experiment](#learned-and-exact-reactions-on-the-same-mesh), the relative displacement update fell below $10^{-8}$ while the force imbalance remained at **5.45%**. Checking the predicted reaction and switching to the FE reaction when needed brought the maximum nodal error below $10^{-8}$ on the same mesh.

[What we proved](#what-is-proved) · [Numerical experiments](#numerical-experiments) · [Verification scope](#scope-of-the-verification) · [Reproduction](#reproduce-the-results) · [References](docs/LiteratureSurvey.md)

<p align="center">
  <a href="assets/readme/proof-graph.svg?raw=1" title="Open the rotating graph">
    <picture>
      <source media="(prefers-reduced-motion: reduce) and (max-width: 680px)" srcset="assets/readme/proof-graph-mobile.png">
      <source media="(prefers-reduced-motion: reduce)" srcset="assets/readme/proof-graph.png">
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="assets/readme/proof-graph-mobile.svg">
      <img src="assets/readme/proof-graph.svg" width="1080" alt="A single Lean dependency graph with 22 labels. The graph rotates from a front view with the Poisson equation and Schur complement at the base, Schwarz methods in the middle and hybrid solvers at the top.">
    </picture>
  </a>
</p>
<p align="center"><em>The proof graph connects each prerequisite module to the modules that use it. The dark path follows 17 such connections from Schur elimination to an iteration that uses previous interface updates. Small dots mark theorem records.</em></p>

<p align="center">
  <a href="Visualization/proof-graph.html?raw=1"><strong>Interactive graph</strong></a> &nbsp;·&nbsp;
  <a href="assets/readme/proof-graph.pdf?raw=1">Vector PDF</a> &nbsp;·&nbsp;
  <a href="Visualization/media/proof-graph.mp4?raw=1">Film · 60 fps</a> &nbsp;·&nbsp;
  <a href="Visualization/README.md#theory-labels">22&nbsp;theory&nbsp;labels</a> &nbsp;·&nbsp;
  <a href="docs/FIGURES.md">All figures</a>
</p>

## The model

Partition a domain into two parts. Each local solver takes boundary data and returns a quantity that the other solver needs. The choice of that quantity changes the error equation.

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

[Schwarz’s original argument](References/Classical.md) · [Both derivations](docs/Results.md#the-model) · [Eight paths through the Lean proofs](docs/Foundations.md)

## What is proved

The two examples lead to different mathematical questions. Overlapping subdomains exchange boundary values. At a shared cut, a displacement must also produce forces that balance. The table groups the results by the information available to the solver.

| What the solver knows | What the Lean proofs establish |
|---|---|
| **Overlap and boundary changes** | On two [overlapping rectangles](DDM/Rectangle.lean#L96), exact alternating solves converge. A bound on the change along the entire interface [controls both local fields](DDM/Stopping.lean#L34). As the overlap shrinks, a [counterexample](DDM/Thin.lean#L89) has arbitrarily small changes with pointwise error close to one. |
| **Energy removed by local corrections** | For successive orthogonal projections, the [Xu–Zikatanov identity](DDM/XZ.lean#L276) relates the contraction of a full sweep to the cost of splitting a vector among the subspaces. |
| **Stiffness at a shared interface** | [Schur elimination](DDM/Schur.lean#L101) reduces a positive definite block system to an interface equation and interior recovery. The [Dirichlet–Neumann theorem](DDM/SharpDN.lean#L269) gives the exact range of constant relaxation weights that converge from every starting trace under its spectral hypotheses. |
| **An approximate reaction** | The [fixed-point identity](DDM/Interface.lean#L46) identifies the force imbalance left by a prediction error. A [relative error test](DDM/MatrixEnergy.lean#L166), together with stiffness and relaxation bounds, guarantees convergence in energy. |
| **A limited number of exact reactions** | With a fixed load and known stiffness bounds, [one measurement](Supplements/Probes/StoppingBand.lean#L37) can certify a proposed displacement. For proportional bounds and sufficient dimension, we prove [optimal worst-case guarantees](Supplements/Probes/Adaptive.md) after a prescribed number of measurements. |

**How the proofs connect.** At a shared cut, [force balance](DDM/Interface.lean#L26) and the [fixed-point identity](DDM/Interface.lean#L46) establish that an [exact fixed point](DDM/Interface.lean#L55) solves the interface equation. The [next proof](DDM/Interface.lean#L60) combines that result with Schur elimination to recover the original block equations. These links appear in the Lean proof terms.

[Eight paths through the proofs](docs/Foundations.md) · [Assumptions and derivations](docs/Results.md#what-is-proved) · [Proof paths for reaction measurements](Supplements/Probes/Paths.md)

## When can Schwarz iteration stop?

For the Laplace equation on $[0,L]\times[0,H]$, split the horizontal interval into $[0,a]$ and $[b,L]$, where $0\lt b\lt a\lt L$ and $H\gt 0$. Assume compatible Dirichlet data, an exact global solution and exact sequential local solves with a compatible initial trace.

Let $D_n$ bound the change of the left trace at $x=a$ between sweeps $n$ and $n+1$ **at every height**. Write $E_n$ for the larger of the two maximum absolute field errors against the global solution. For each integer $k\geq0$, the [Lean certificate](DDM/Stopping.lean#L34) gives

```math
\begin{gathered}q=\frac{b(L-a)}{a(L-b)}, \\[2pt]
E_{n+k}\leq\frac{q^k}{1-q}D_n .\end{gathered}
```

Thus $D_n\leq(1-q)\tau$ is sufficient for $E_n\leq\tau$. When the overlap shrinks to zero around a fixed interior cut, $q$ approaches one. A [formal counterexample](DDM/Thin.lean#L89) shows that the trace change can be arbitrarily small while a pointwise error remains close to one. A finite set of sensors also requires a bound between sample points.

## When a neural operator predicts the reaction

Suppose the two FE subdomains share a displacement $x$. Let $r_N(x)$ and $r_D(x)$ be their outward reactions, including the applied loads. Equilibrium requires their sum to vanish. If a neural operator returns $r_D(x)+\delta$ instead of $r_D(x)$, what does a stationary update mean?

Let $N$ be the positive definite stiffness on the receiving side and $\omega$ a nonzero relaxation weight. The [linear interface update](DDM/Interface.lean#L43) and its [fixed-point theorem](DDM/Interface.lean#L46) give

```math
\begin{gathered}
x^+=x-\omega N^{-1}\bigl(r_N(x)+r_D(x)+\delta\bigr),\\[3pt]
x^+=x \quad\Longleftrightarrow\quad r_N(x)+r_D(x)=-\delta .
\end{gathered}
```

The prediction error can exactly cancel the true force imbalance in the update. To check a candidate, we can evaluate the missing FE reaction, compare the defect with the proposed imbalance and use the FE reaction if the prediction fails the [acceptance test](docs/Results.md#what-changes-when-a-network-replaces-a-local-solve). This check costs an FE evaluation. The [convergence proof](DDM/MatrixEnergy.lean#L166) requires the applied reaction to pass the test at every step, along with bounds on the stiffness and relaxation weight.

## What can exact reactions tell us?

Consider a linear system $Ax=f$ on a finite-dimensional real vector space $V$ with fixed known load $f$. Assume a known symmetric positive definite reference $B$ and allow **every** symmetric stiffness satisfying $B\preceq A\preceq q^2B$. Here $q\gt 1$ measures stiffness uncertainty. Define

```math
\begin{gathered}t=\frac{q-1}{q+1},\\[2pt]
\Delta_0=(1-q^{-2})\,f^\top B^{-1}f .\end{gathered}
```

A deterministic algorithm may choose each displacement using all earlier measurements. One query returns the full, exact vector $Ax$. The following are the smallest uniform worst-case bounds after $n$ queries. The proof gives both an attaining strategy and a lower bound for every such strategy.

| Quantity | Dimension hypothesis | Optimal bound |
|---|---:|---:|
| [Compliance width](Supplements/Probes/GameOptimal.lean#L59) for $f^\top A^{-1}f$ | $\dim V\ge 2n+1$ | $t^{2n}\Delta_0$ |
| [Squared energy error](Supplements/Probes/GameEnergy.lean#L99) of a reconstructed displacement | $\dim V\ge 2n+2$ | $t^{2n+1}\Delta_0$ |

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

We kept the mesh, load, relaxation and right FE solve fixed. A DeepONet predicted the homogeneous part of the left reaction from 31 interface displacements. The load contribution stayed exact. The table compares three runs at **update 27** against the same global FE solution, using seed 617 for the network.

| Left reaction | Maximum nodal error | Relative FE force imbalance |
|---|---:|---:|
| Exact FE | $8.05\times10^{-9}$ | $7.45\times10^{-9}$ |
| Direct prediction | $1.33\times10^{-2}$ | $5.45\times10^{-2}$ |
| Prediction checked against FE, with fallback | $1.04\times10^{-8}$ | $1.40\times10^{-8}$ |

At update 27 the direct run had a relative displacement update of $6.51\times10^{-9}$. By update 64 its force imbalance was still **5.45%**. The checked run reached a maximum nodal error bound of $8.67\times10^{-9}$ at **update 29**, after five accepted predictions and 24 FE corrections. The relative update uses the norm of the reference interface displacement. The relative imbalance uses the norm of the interface load.

[Field comparison](assets/readme/trace-fields.svg) · [Decision history](assets/readme/decisions.png) · [All updates](assets/readme/matched.csv) · [Training and linear control](docs/Results.md#what-changes-when-a-network-replaces-a-local-solve)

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
| Fixed-point residual | 9.46e−8 | 7.13e−8 |
| Trace error | 2.094% | 2.094% |
| FE force imbalance | 23.16% | 23.16% |

Let $T$ denote the unaccelerated trace map and $x_{\mathrm{FE}}$ the reference FE trace. The fixed-point residual is $\lVert T(x)-x\rVert_2/\lVert x_{\mathrm{FE}}\rVert_2$. The last row imposes the final displacement on **both FE subdomains** and divides the norm of the summed reactions by the inner reaction norm at the reference solution. The [separate balance test](docs/TubeBalance.md) uses a different denominator and requires no reference solution.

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

The [joint graph](Visualization/README.md#reading-the-graph) groups **5,264 declarations** in **193 modules**. Of **22,177 direct references** between distinct declarations, those crossing module boundaries form **722 directed module pairs**. Types and proof bodies are tracked separately. The [**2,349 source locations**](Visualization/README.md#counting-the-theorem-points) marked by small dots comprise 2,335 explicit theorem declarations, 13 projections of proof fields and one instance. These counts describe the export and do not measure originality.

- [15 root modules](docs/Foundations.md#root-modules) · [90 proof paths](Supplements/Atlas/Paths.md) · [Reaction proof paths](Supplements/Probes/Paths.md)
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
```

The [kernel checks](Verification/README.md) cover the core and the supplementary modules. The audited axiom sets are contained in `propext`, `Classical.choice` and `Quot.sound`. The [CI runs](https://github.com/cyhcyh070126-bot/Lean-DDM/actions) report verification and experiment checks separately.

### Numerical checks

In a Python 3.13 virtual environment, the following commands reproduce the reaction study and check the catalogue against its table and SVG.

```sh
python -m pip install -r Experiments/Figures/requirements.txt
python -m pip install sympy==1.14.0 mpmath==1.3.0
python Experiments/ReactionBounds/study.py
python Experiments/ReactionBounds/stress.py
python Visualization/catalogue.py
python Visualization/check_points.py
```

[Other numerical checks](docs/Results.md#numerical-checks) · [Graph and film reproduction](Visualization/README.md#reproduce-the-animations) · [Progress log](docs/PROGRESS.md)
