<h1 align="center">Lean-DDM</h1>

<p align="center"><strong>Domain decomposition in Lean 4 and Mathlib</strong><br>
From the Dirichlet problem to Schwarz iteration and coupled finite element solvers</p>

<p align="center">
  <a href="Animations/README.md#the-same-proofs-in-three-dimensions"><picture><source media="(max-width: 680px)" type="image/webp" srcset="Animations/orbit-mobile.webp"><source type="image/webp" srcset="Animations/orbit.webp"><img src="Animations/orbit.gif" width="900" alt="Two rotating proof graphs with 18 English labels, from Poisson, Galerkin and Schur to Schwarz, Dirichlet–Neumann and hybrid solvers."></picture></a>
</p>

<p align="center">
  <a href="Animations/orbit.mp4">3D film · 60 fps</a> &nbsp;·&nbsp;
  <a href="Animations/explorer.html?raw=1">Download the 3D explorer</a> &nbsp;·&nbsp;
  <a href="Animations/README.md#theory-labels">18&nbsp;theory&nbsp;labels</a> &nbsp;·&nbsp;
  <a href="FIGURES.md">All figures</a>
</p>

**How can solutions on two smaller domains determine a solution on their union?** In [Schwarz’s 1870 paper, pp. 275–280](https://www.e-rara.ch/download/pdf/29398852.pdf#page=6), the starting point is a pair of local Dirichlet problems. The argument bounds the effect of a boundary perturbation, alternates between the domains and proves that the limits agree in the overlap.

Lean-DDM follows that argument for specific geometries. It also studies two other ways to decompose a problem. Orthogonal projections describe the energy removed by each correction. Block elimination describes the reaction returned by a subdomain. Both viewpoints help decide when an approximate local solve is accurate enough.

The two views above show **154 modules**, 530 directed connections between modules and 2,104 theorem records with source locations. Follow the colored lines from the English labels to the corresponding modules. The dark branch highlights a path through Schur elimination. The project has [14 root modules](Foundations.md#root-modules) in its own dependency graph. In the explorer, **Follow a proof** starts with the fundamental theorem of calculus.

[The model](#the-model) · [What is proved](#what-is-proved) · [90 proof paths](Supplements/Atlas/Paths.md) · [Derivations and code](Proofs.md) · [Literature](LiteratureSurvey.md) · [Reproduction](#reproduce-the-results)

## The model

On an interval $[\ell,r]$ with $\ell<r$, prescribe a continuous source $f$ and endpoint values $g_\ell,g_r$. The [local solver](DDM/Poisson.lean#L16) uses the convention $u''=f$. Write

```math
G(x)=\int_0^x\int_0^s f(t)\,dt\,ds,\qquad
u(x)=G(x)+g_\ell-G(\ell)
+\frac{x-\ell}{r-\ell}\big[g_r-G(r)-g_\ell+G(\ell)\big].
```

Subtract two solutions with the same source. Their difference is affine. If only the right endpoint changes by $e$, the error at $x$ is $(x-\ell)e/(r-\ell)$. This one calculation explains both panels below.

[![Two exact error profiles. Overlapping Schwarz returns four ninths. A Dirichlet–Neumann step returns minus two and relaxation gives zero.](Figures/first_exchange.svg)](Figures/first_exchange.svg)

**(a) Overlapping Schwarz.** Split $[0,L]$ into $[0,a]$ and $[b,L]$, with $0<b<a<L$. Begin with a trace error $e_n$ at $a$. The left solution passes $(b/a)e_n$ at $b$. The right solution returns the fraction $(L-a)/(L-b)$ of that value at $a$. For $L=2$, $b=4/5$, $a=6/5$, the two transfers take $1$ to $2/3$ and then to $4/9$.

```math
e_{n+1}=q e_n,\qquad q=\frac{b(L-a)}{a(L-b)},\qquad e_n=q^n e_0.
```

**(b) Nonoverlapping Dirichlet–Neumann.** Cut at $c\in(0,L)$. With positive material coefficients $k,j$, the two stiffnesses are $K_L=k/c$ and $K_R=j/(L-c)$. The left field produces a reaction error $K_L e_n$. The right field takes the opposite reaction, so its raw trace error is $-\rho e_n$ with $\rho=K_L/K_R$. Relaxing the new trace with weight $\omega$ gives

```math
e_{n+1}=[1-\omega(1+\rho)]e_n,\qquad
\text{convergence for every initial trace}\iff 0<\omega<\frac{2}{1+\rho}.
```

For $L=2$, $c=1$, $k=2$ and $j=1$, the raw error is $-2$ from a unit input. The weight $1/3$ cancels it in one step. A general interface has several modes and usually requires more than one step.

[Reproduce both panels](Figures/first_exchange.py) · [Interval proof](Foundations.md#1-interval--poisson-to-schwarz) · [Two-material proof](Foundations.md#5-two-materials--dirichletneumann)

## What is proved

The tables give selected statements with their source lines. The [historical account](References/Classical.md) tracks papers and printed pages. The [eight guided paths](Foundations.md) follow references that actually occur in Lean proof bodies.

### Local solvability and the alternating method

| Lean file | Theorems | Statement |
|---|---|---|
| [Poisson](DDM/Poisson.lean) | [`primitive`](DDM/Poisson.lean#L30), [`dirichlet`](DDM/Poisson.lean#L115) | Two integrations and an affine correction solve the interval problem. Any two solutions agree on the closed interval. |
| [Poisson](DDM/Poisson.lean) | [`affine_gap`](DDM/Poisson.lean#L85), [`interpolation`](DDM/Poisson.lean#L99) | For equal forcing, the endpoint errors determine the entire difference. |
| [Schwarz](DDM/Schwarz.lean) | [`transfer`](DDM/Schwarz.lean#L43), [`geometric`](DDM/Schwarz.lean#L51) | The exact signed interval trace error is multiplied by $q$ in one sequential sweep. |
| [Maximum](DDM/Maximum.lean) and [Strips](DDM/Strips.lean) | [`compare_abs`](DDM/Maximum.lean#L120), [`from_right`](DDM/Strips.lean#L22) | A linear barrier on the boundary bounds the absolute harmonic error inside a rectangle. |
| [Alternating](DDM/Alternating.lean) | [`increments`](DDM/Alternating.lean#L49), [`series`](DDM/Alternating.lean#L75), [`glue`](DDM/Alternating.lean#L117) | For a rectangular alternating run, the increments are summable and the two uniform limits agree throughout the overlap. |
| [Dirichlet](DDM/Dirichlet.lean) and [Rectangle](DDM/Rectangle.lean) | [`well_posed`](DDM/Dirichlet.lean#L85), [`end_to_end`](DDM/Rectangle.lean#L96) | Compatible continuous boundary data and a valid initial trace give a run and a unique global harmonic solution. Both local fields converge uniformly to its restrictions. |
| [Disk and square](Proofs.md#schwarz-on-a-disk-and-a-square) | [`DiskSquare.contraction`](Proofs.md?plain=1#L3770), [`classical`](Proofs.md?plain=1#L4411) | In the specified centered geometry, reflection yields an upper bound of $1/2$ for a complete exchange. |

### Weak equations, projections and subspace correction

For a bounded coercive bilinear form $a$, the Galerkin error is orthogonal to the test space in the sense of $a$. For the projection results we choose a real energy inner product. An exact local solve removes the orthogonal component $P_i e$ of the current error.

```math
\|e\|^2=\|P_i e\|^2+\|(I-P_i)e\|^2,\qquad
S=(I-P_m)\cdots(I-P_1).
```

| Lean file | Theorems | Statement |
|---|---|---|
| [Projection](DDM/Projection.lean) | [`weak_solution`](DDM/Projection.lean#L20) | Mathlib’s Lax–Milgram theorem gives a unique solution of $a(u,v)=\langle f,v\rangle$ on a real Hilbert space. |
| [Projection](DDM/Projection.lean) | [`galerkin`](DDM/Projection.lean#L30), [`cea`](DDM/Projection.lean#L36) | The Galerkin error is at most M/α times the error of any trial vector. Here M bounds the form and α > 0 is its coercivity constant. |
| [Stable](DDM/Stable.lean) | [`additive_contract`](DDM/Stable.lean#L39), [`additive_converge`](DDM/Stable.lean#L46) | For two spaces with stable splitting constant C ≥ 1, the half-weighted additive step has squared error factor at most 1 − 1/(2C). |
| [Cyclic](DDM/Cyclic.lean) | [`halperin`](DDM/Cyclic.lean#L203) | Repetition of a fixed finite projection product gives strong convergence to the limiting projection. |
| [XZ](DDM/XZ.lean) | [`norm_iff`](DDM/XZ.lean#L276), [`identity`](DDM/XZ.lean#L333) | For a full algebraic sum in a nontrivial Hilbert space, the ordered splitting cost c∗ gives the exact squared product norm 1 − 1/(1 + c∗). |
| [InexactXZ](Proofs.md#when-approximate-local-solves-still-contract) and [VariableSweep](Supplements/Atlas/VariableSweep.md) | [`norm_iff`](Proofs.md?plain=1#L7926), [`limit_iff`](Supplements/Atlas/VariableSweep.lean#L54) | Under the common inexact cost bound, convergence to zero is equivalent to decay of the transported defect of each sweep. |

[Halperin, 1962](Supplements/Recovery/Sources.md#h) · [Céa, 1964](Supplements/Recovery/Sources.md#ce) · [Lions, 1988](Supplements/Recovery/Sources.md#l1) · [Xu, 1992](Supplements/Recovery/Sources.md#xu) · [Xu and Zikatanov, 2002](Supplements/Recovery/Sources.md#xz)

### Interface equations and nonoverlapping methods

Let $K$ be a real symmetric positive definite stiffness matrix. Write $u$ for the interior unknowns and $\lambda$ for the trace. Eliminating $u$ yields the interface equation

```math
\begin{pmatrix}A&B\\ B^\top&D\end{pmatrix}
\binom{u}{\lambda}=\binom{f}{g}
\quad\Longleftrightarrow\quad
\begin{cases}
u=A^{-1}(f-B\lambda),\\
(D-B^\top A^{-1}B)\lambda=g-B^\top A^{-1}f.
\end{cases}
```

| Lean file | Theorems | Statement |
|---|---|---|
| [Schur](DDM/Schur.lean) | [`interior_pos`](DDM/Schur.lean#L31), [`energy_split`](DDM/Schur.lean#L38), [`positive`](DDM/Schur.lean#L73) | The interior block and Schur complement are positive definite. At a fixed trace the harmonic extension minimizes the quadratic energy. |
| [Schur](DDM/Schur.lean) and [Interface](DDM/Interface.lean) | [`condensation`](DDM/Schur.lean#L101), [`recovered_reaction`](DDM/Interface.lean#L16), [`balance_iff`](DDM/Interface.lean#L26) | Interior recovery gives the condensed reaction. Cancellation of the two outward reactions is equivalent to the assembled trace equation. |
| [Layers](DDM/Layers.lean) | [`one_round`](DDM/Layers.lean#L95), [`uniform_iff`](DDM/Layers.lean#L123) | The two-material relaxation interval in panel (b) is necessary and sufficient for uniform convergence of both fields for every starting trace. |
| [Transmission](DDM/Transmission.lean) | [`nn_range`](DDM/Transmission.lean#L189) | For the unit-coefficient interval, the Neumann–Neumann weight must satisfy $0<\theta<2c(L-c)/L^2$, and this suffices. |
| [Robin](DDM/Robin.lean) | [`round_error`](DDM/Robin.lean#L105), [`transparent`](DDM/Robin.lean#L137) | For $p>0$ the two reflection factors multiply. Taking $p$ equal to the reciprocal length of either interval zeros that product. |
| [SharpDN](DDM/SharpDN.lean) | [`optimal`](DDM/SharpDN.lean#L160), [`dirichlet_neumann`](DDM/SharpDN.lean#L269) | With a positive definite Neumann-side matrix $N$ and a positive semidefinite Dirichlet-side matrix $D$, let $\alpha,\beta$ bound the generalized spectrum of $(N+D,N)$ sharply. On a nonempty finite trace space, convergence for every initial trace holds exactly for $0<\omega<2/\beta$. The optimal fixed weight in the $N$-energy norm is $2/(\alpha+\beta)$. |

[Singular local matrices](Proofs.md#when-local-stiffness-matrices-are-singular) · [FETI projection](Proofs.md#floating-subdomains-and-the-feti-projection) · [BDDC and FETI-DP](Proofs.md#bddc-and-feti-dp-at-eigenvalue-one) · [Restricted GMRES](Supplements/Atlas/Transfer.md) · [Nonmatching meshes](Proofs.md#nonlinear-coupling-on-nonmatching-meshes)

## When can Schwarz iteration stop?

Suppose two subdomains exchange boundary values and the change is less than a prescribed tolerance. How far can the fields still be from the global solution?

For the Laplace equation on $[0,L]\times[0,H]$, split the rectangle into two strips with horizontal intervals $[0,a]$ and $[b,L]$, where $0<b<a<L$ and $H>0$. Assume compatible continuous boundary data, a compatible continuous initial trace and exact sequential Dirichlet solves. Let $D_n$ be the largest change in the incoming trace at $x=a$ from sweep $n$ to $n+1$. Let $E_n$ be the larger of the two maximum field errors. The [stopping theorem](DDM/Stopping.lean#L34) gives

```math
q=\frac{b(L-a)}{a(L-b)},\qquad
E_{n+k}\leq\frac{q^k}{1-q}D_n,\quad k\geq 0.
```

The test $D_n\leq(1-q)\tau$ guarantees $E_n\leq\tau$. With thin enough overlap, [a harmonic counterexample](DDM/Thin.lean#L89) makes the update arbitrarily small while the error remains close to one.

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

## Scope of the verification

The [mathematical guide](Supplements/Atlas/README.md) connects classical results with [field recovery](Supplements/Atlas/Reconstruction.md), [reuse of stored reactions](Supplements/Atlas/HistoryGuard.md) and [nonlinear field predictions](Supplements/Atlas/NonlinearLift.md). The projection and interface estimates require the stated coercivity, stability or residual assumptions. The discretization and training experiments test particular meshes and loads.

The [combined export](Supplements/Atlas/README.md#how-to-audit-a-claim) contains **4,606 declarations** and **18,654 distinct direct dependencies** between different declarations. The [edge table](Supplements/Atlas/dependencies.csv) distinguishes references in types from references in bodies. The [core inventory](TheoremInventory.json) covers the original 51 modules. [Historical citations](References/Classical.md) have a separate record.

## Reproduce the results

From the repository root, use Python 3.13 to verify the module hashes, source positions and selected paths. The first two commands check the reading paths and source positions. The third prints a chain of proof dependencies.

```sh
python Scripts/foundations.py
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

The [MIT LAMM project](https://github.com/lamm-mit/multiscale-fracture-lean) inspired the graph layouts and the organization by model and theorem. See the [visualization notice](ThirdParty/LAMM/NOTICE). [Lean-PF](https://github.com/dazhizhao/Lean-PF) inspired the presentation of formulas alongside figures. The proof data and numerical comparisons come from Lean-DDM.
