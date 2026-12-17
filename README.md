<h1 align="center">Lean-DDM</h1>

<p align="center"><strong>Domain decomposition in Lean 4 and Mathlib</strong><br>
Convergence and stopping criteria for Schwarz methods and coupled solvers</p>

<p align="center">
  <a href="Animations/README.md#the-same-proofs-in-three-dimensions"><img src="Animations/orbit.gif" width="760" alt="The same Lean dependency graph rotates as a branching tree on the left and as eight folded strands on the right."></a>
</p>

<p align="center">
  <a href="Animations/orbit.mp4">HD video</a> &nbsp;·&nbsp;
  <a href="Animations/explorer.html?raw=1">Download the 3D explorer</a> &nbsp;·&nbsp;
  <a href="Animations/schwarz.svg">Labeled graph</a> &nbsp;·&nbsp;
  <a href="FIGURES.md">All figures</a>
</p>

The tree and the folded graph show the same **154 Lean modules**. Each large point represents a module. Each of the 530 curves joins a prerequisite module to one that uses it. The 2,104 tips mark theorems with source locations. The dark path runs from Schur elimination to a solver that uses previous interface updates.

[90 proof paths](Supplements/Atlas/Paths.md) · [Mathematical guide](Supplements/Atlas/README.md) · [Derivations and code](Proofs.md) · [Literature](LiteratureSurvey.md) · [Reproduction](#reproduce-the-results)

## When can Schwarz iteration stop?

Suppose two subdomains exchange boundary values and the change is less than a prescribed tolerance. How far can the fields still be from the global solution?

For the Laplace equation on $[0,L]\times[0,H]$, split the rectangle into two strips with horizontal intervals $[0,a]$ and $[b,L]$, where $0<b<a<L$ and $H>0$. Assume compatible continuous boundary data, a compatible continuous initial trace and exact sequential Dirichlet solves. Let $D_n$ be the largest change in the incoming trace at $x=a$ from sweep $n$ to $n+1$. Let $E_n$ be the larger of the two maximum field errors. The [stopping theorem](DDM/Stopping.lean#L34) gives

```math
q=\frac{b(L-a)}{a(L-b)},\qquad
E_{n+k}\leq\frac{q^k}{1-q}D_n,\quad k\geq 0.
```

To guarantee $E_n\leq\tau$, it suffices to check $D_n\leq(1-q)\tau$. With thin enough overlap, [a harmonic counterexample](DDM/Thin.lean#L89) makes the update arbitrarily small while the error remains close to one.

[Proof and assumptions](Proofs.md#a-stopping-rule-that-accounts-for-overlap) · [Lean dependencies](Supplements/Atlas/Paths.md#harmonic-functions-and-overlap) · [Two overlap widths in motion](Animations/README.md#two-overlap-widths)

## Three methods on one mesh

For a separate Poisson problem we solve the global finite element system on 4,096 triangles. Each row compares that solution with a reconstruction on the same mesh. The right column uses one error scale across all three methods.

[![Global finite element solution, reconstruction and absolute error for overlapping Schwarz, Dirichlet–Neumann and Robin–Robin.](assets/readme/comparison.png)](Proofs.md#three-reconstructions-against-one-global-solve)

To reach a maximum nodal error below $10^{-8}$, overlapping Schwarz takes **24 sweeps**, Dirichlet–Neumann **27** and Robin–Robin **11**. Adding a high-frequency component of amplitude 0.001 raises the Robin count to 61. The other two counts stay the same. These measurements use a known reference solution.

[Mesh and load](Proofs.md#one-poisson-problem-on-a-common-mesh) · [Exchange equations](Proofs.md#overlapping-schwarz-transfers-two-dirichlet-traces) · [Why the ranking changes](Proofs.md#a-small-change-in-the-solution-reverses-the-ranking)

## What changes when a network replaces a local solve?

A learned reaction can produce a small displacement update while the forces remain out of balance. In a [fixed-grid test with ten fits](Supplements/Stopping/README.md), the first relative update below $10^{-6}$ left a relative force imbalance of **1.34% to 1.85%**.

A second experiment uses a network to predict an interior field. The solver checks its residual and recomputes the interior when the test fails. For a [specified nonlinear material and projected update](Supplements/Atlas/NonlinearLift.md#problem-and-hypotheses), Lean proves [convergence and an error bound at the first accepted stopping index](Supplements/Atlas/NonlinearLift.lean#L261).

[![Global and hybrid fields with their nodal error, cumulative local solves and the comparison across three loads.](Supplements/Atlas/nonlinear.svg)](Supplements/Atlas/NonlinearLift.md)

**Local solves on a fixed grid.** Across 288 paired runs in suite C, the constrained network with one Picard correction required **562** local solves, compared with **952** for two Picard steps. At the smallest amplitude, two Picard steps needed only **28**, against **88** for the hybrid. The counts exclude training and residual evaluations.

[Derivation](Supplements/Atlas/NonlinearLift.md#derivation) · [9,072 trajectories](Supplements/Atlas/nonlinear.csv) · [Training and timing](Supplements/Atlas/NonlinearLift.md#timing) · [Three-dimensional tube test](Supplements/Refinement/README.md#a-three-dimensional-checkpoint-test)

## Explore the proofs

| Question | Derivation | Lean source |
|---|---|---|
| How does a sweep reduce the trace error? | [Schwarz exchange](Supplements/Atlas/README.md#1-a-solution-on-the-union) | [Geometric rate](DDM/Schwarz.lean#L51) |
| What determines the norm of a subspace correction? | [Projection geometry](Proofs.md#subspace-geometry-determines-the-schwarz-rate) | [Xu–Zikatanov identity](DDM/XZ.lean#L333) |
| How do interior solves enter the interface equation? | [Schur system](Proofs.md#when-local-stiffness-matrices-are-singular) | [Condensation](DDM/Schur.lean#L101) |
| Which relaxation minimizes the worst-case bound? | [Dirichlet–Neumann](Proofs.md#dirichletneumann-relaxation-across-a-material-interface) | [Optimal parameter](DDM/SharpDN.lean#L160) |
| How do two trace gaps determine a field error? | [Field reconstruction](Supplements/Atlas/Reconstruction.md) | [Trace recovery](Supplements/Atlas/TraceRecovery.lean#L113) |
| When can a solver reuse previous updates? | [Stored reactions](Supplements/Atlas/HistoryGuard.md) | [Changing search spaces](Supplements/SolverBridge/WindowDN.lean#L41) |

The [combined export](Supplements/Atlas/README.md#how-to-audit-a-claim) contains **4,606 declarations** and **18,654 distinct direct dependencies** between different declarations. The [edge table](Supplements/Atlas/dependencies.csv) distinguishes references in types from references in bodies. The [core inventory](TheoremInventory.json) covers the original 51 modules. [Historical citations](References/Classical.md) have a separate record.

## Reproduce the results

From the repository root, use Python 3.13 to verify the module hashes, source positions and selected paths. The second command prints a chain of proof dependencies.

```sh
python Supplements/Atlas/paths.py
python Supplements/Atlas/paths.py DDM.NonlinearLift.nonlinear_solve DDM.Projection.energy
```

For kernel verification, install [elan](https://github.com/leanprover/elan). The project pins [Lean 4.36.0](lean-toolchain) and [Mathlib fc4f59e](lake-manifest.json). These commands build and audit the core, then replay twelve additional modules.

```sh
python Scripts/verify.py --cache
lake env python Supplements/Atlas/check_transfer.py
```

Follow the [combined replay instructions](Supplements/Atlas/README.md#rebuild-the-combined-environment) for the full export. The [audit](Supplements/Atlas/verification.txt) found only `propext`, `Classical.choice` and `Quot.sound` among the transitive axioms. The numerical experiments run separately from Lean.

[Verification logs](Verification/README.md) · [CI](https://github.com/cyhcyh070126-bot/Lean-DDM/actions) · [Figure scripts](Figures/README.md) · [Animation scripts](Animations/README.md#reproduce-the-animations) · [Open problems](ROADMAP.md)

The [MIT LAMM visualization](ThirdParty/LAMM/NOTICE) inspired the graph layouts. [Lean-PF](https://github.com/dazhizhao/Lean-PF) inspired the presentation of formulas alongside figures. The proof data and numerical comparisons come from Lean-DDM.
