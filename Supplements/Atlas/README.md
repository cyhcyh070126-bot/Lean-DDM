# From Schwarz's boundary exchange to learned subdomain solvers

[Project](../../README.md) · [Nonlinear field lifts](NonlinearLift.md) · [Stopping with stored reactions](HistoryGuard.md) · [Full-field recovery](Reconstruction.md) · [Proof paths](Paths.md) · [Residual transfer and changing overlap](Transfer.md) · [Variable sweeps](VariableSweep.md) · [Krylov example](KrylovTrace.md) · [Verification](verification.txt)

Local equilibrium leaves three issues unresolved. The subdomain fields must agree across the cuts, the exchange iteration must converge to the assembled solution, and the stopping test must control the error in the requested output.

Read the diagram as a map of questions. For an actual chain of Lean dependencies, follow the [proof terms](Paths.md). For citations between papers see the [historical register](../../References/history.json) and [passages with direct citations](../Recovery/CitationPaths.md).

<p id="chapter-route-04" align="center"><a href="../../Visualization/routes/chapter-route-04.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-04-mobile.svg"><img src="../../Visualization/routes/chapter-route-04.svg" width="1080" alt="Boundary exchange and learned local maps"></picture></a></p><p><strong>Fig. A1.</strong> Boundary exchange and learned local maps. In the narrow layout, identical labels across panels refer to the same node.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    PDE["Local boundary value problems"] --> O["Overlap: transfer traces"]
    PDE --> V["Weak problem and energy"]
    O --> H["Harmonic comparison and stopping"]
    V --> P["Subspace projections"]
    V --> S["Block elimination and reactions"]
    P --> X["Exact and inexact sweep costs"]
    S --> T["D–N, N–N and Robin transmission"]
    S --> M["Different trace meshes"]
    X --> D["Errors after a full sweep"]
    H --> D
    T --> K["Preconditioning and residual searches"]
    M --> B["What does the transferred residual measure?"]
    K --> B
    D --> N["Learned local maps"]
    B --> N
```</pre></details>

## 1. A solution on the union

[Schwarz's 1870 paper](../Recovery/Sources.md#schwarz) starts from local Dirichlet problems. On two overlapping patches, solve the first problem using the old trace from its neighbor. Transfer the new trace to the second patch. A fixed point is useful only after proving that the two solutions agree in the overlap and that their union solves the boundary problem.

For rectangles, follow [`Dirichlet.well_posed`](../../DDM/Dirichlet.lean#L85), [`Maximum.compare_abs`](../../DDM/Maximum.lean#L120) and [`Rectangle.end_to_end`](../../DDM/Rectangle.lean#L96). For a curved example, [`DiskSquare.classical`](../../docs/Proofs.md?plain=1#L4411) reaches both [`Disk.analytic`](../../docs/Proofs.md?plain=1#L3442) and [`DiskSquare.contraction`](../../docs/Proofs.md?plain=1#L3770). In the latter model, an input discrepancy bounded by $M$ on the square gives an output discrepancy at most $M/2$ after one complete exchange.

There is a separate numerical question. When the factor $q$ approaches one, an update of size $M$ can permit an error as large as the geometric bound $M/(1-q)$. Read [`Stopping.certificate`](../../DDM/Stopping.lean#L34) alongside [`Thin.false_stop`](../../DDM/Thin.lean#L89). The latter constructs a thin-overlap obstruction to using a raw increment as a geometry-independent test.

## 2. What the local solve removes

The [historical notes](../../References/Classical.md) distinguish primary passages from reports about Sobolev, Mikhlin and Morgenstern. The projection viewpoint turns the analytic comparison into a question about the energy removed by a correction. [Halperin, 1962](../Recovery/Sources.md#h), [Céa, 1964](../Recovery/Sources.md#ce) and [Lions, 1988](../Recovery/Sources.md#l1) address different parts of that question.

In a real energy space let $P_i$ be the orthogonal projector onto the correction space. Then

```math
\|e\|^2=\|(I-P_i)e\|^2+\|P_i e\|^2.
```

See [`Projection.energy`](../../DDM/Projection.lean#L64), [`Projection.cea`](../../DDM/Projection.lean#L36) and [`Cyclic.halperin`](../../DDM/Cyclic.lean#L203). The latter concerns convergence of a fixed cyclic product. A uniform geometric bound requires more information. For two spaces [`Sharp.schwarz`](../../docs/Proofs.md?plain=1#L1825) gives the norm distance to the limiting projection after $n+1$ cycles as $c^{2n+1}$ with a least angle bound $c$. The case $c=1$ explains why a strong limit and an operator-norm rate must be distinguished.

## 3. Overlap, coarse spaces and order

[Xu, 1992](../Recovery/Sources.md#xu) organizes parallel and successive corrections. [Xu and Zikatanov, 2002](../Recovery/Sources.md#xz) relate a product norm to the cost of an ordered decomposition. For the exact product with full algebraic sum, [`XZ.identity`](../../DDM/XZ.lean#L333) gives

```math
\|S\|^2=1-\frac{1}{1+c_*}.
```

The general local-map convention in [`InexactXZ.identity`](../../docs/Proofs.md?plain=1#L8045) absorbs the first $1$ into its cost. [`InexactXZ.exact_budget`](../../docs/Proofs.md?plain=1#L8142) proves the translation. See [`Projection.additive_converge`](../../DDM/Stable.lean#L46) for a parallel correction and [`Many.sequential_bound`](../../DDM/Many.lean#L140) for a successive sweep. In the finite chain model [`Chain.worst_orbit`](../../docs/Proofs.md?plain=1#L7459) exhibits an initial error attaining the decay law. The two-level form in [`Chain.two_bound`](../../docs/Proofs.md?plain=1#L6991) lies between one and two times the energy on the specified mean-zero space. General multilevel estimates still need their own stable decomposition and overlap constants.

**A direct connection to changing solvers.** [The variable-sweep theorem](VariableSweep.md) allows different visit lists, linear reference propagators and realized local errors on successive sweeps. With one common inexact cost bound $C$, the errors satisfy

```math
\begin{gathered} x_{n+1}=S_nx_n+D_n,\\[7pt] \|S_n\|^2\leq1-1/C,\\[7pt]
x_n\to0\ \Longleftrightarrow\ D_n\to0. \end{gathered}
```

Here $D_n$ sums local errors after transport by the remaining corrections. Run the query below to trace [`VariableSweep.limit_iff`](../../Supplements/Atlas/VariableSweep.lean#L54) through the inexact cost proof to the original energy identity. This proof uses [`InexactXZ.norm_iff`](../../docs/Proofs.md?plain=1#L7926) directly. The exact XZ norm formula is a related result.

## 4. Disjoint interiors and a shared interface

With nonoverlapping interiors, eliminate interior variables first. For a symmetric block matrix with invertible interior block, the interface form is

$$
S=K_{\Gamma\Gamma}-K_{\Gamma I}K_{II}^{-1}K_{I\Gamma}.
$$

[Substructuring](https://doi.org/10.1137/0723075) provides the context. Follow [`Schur.condensation`](../../DDM/Schur.lean#L101), [`Interface.recovered_reaction`](../../DDM/Interface.lean#L16), [`Interface.balance_iff`](../../DDM/Interface.lean#L26) and [`FieldsDN.full_error`](../../Supplements/SolverBridge/FieldsDN.lean#L49). The trace determines a full field after local recovery. A discrepancy in a local solve must be accounted for independently.

For Dirichlet–Neumann iteration let $N$ be positive definite and $D$ positive semidefinite. Let $a,b$ be the attained extreme quotients of $N+D$ relative to $N$. In this orientation, [`SharpDN.convergence_iff`](../../DDM/SharpDN.lean#L198) and [`SharpDN.optimal`](../../DDM/SharpDN.lean#L160) give

```math
\begin{gathered} 0<\omega<\frac{2}{b},\\[7pt]
\omega_*=\frac{2}{a+b},\\[7pt]
q_*=\frac{b-a}{b+a}. \end{gathered}
```

For a different exchange law, compare [`Transmission.nn_range`](../../DDM/Transmission.lean#L189) and [`Modes.robin_optimum`](../../DDM/Modes.lean#L83). The model hypotheses change with the transmission conditions. [FETI](https://doi.org/10.1002/nme.1620320604) and [BDDC](https://doi.org/10.1137/S1064827502412887) motivate different constraints and coarse solves. [`Averaging.schur_transfer`](../../docs/Proofs.md?plain=1#L8979) and [`Scaling.certified`](../../Supplements/Schur/README.md?plain=1#L1827) treat particular component estimates. For [two reflected P1 grids](../../References/Interfaces/Mesh.md), the vertex-constrained solve has a condition number independent of the number of intervals at fixed coefficients and weights.

## 5. Schwarz inside an outer solver

- **From a trial trace to the field.** For [distributed physical loads](Reconstruction.md) an affine reconstruction converts the two residual components into the exact squared nodal error. A separate prediction needs an interior check. [Example](../../Experiments/Figures/fields.svg) · [Formal proof](TraceRecovery.lean#L113) · [Counterexample](TraceRecovery.lean#L165)
- **Krylov minimization.** [GMRES](../SolverBridge/Sources.md#gm58) takes a residual minimum over an affine space. In the [four-node restricted Schwarz example](KrylovTrace.md), restriction carries the full Krylov space onto the reduced one at every order. The first full and reduced minimizers still choose $12/13$ and $4/3$. The second step length solves the interface exactly. A zero extension leaves squared full preconditioned residual $8/9$. With two shared nodes, the full-to-reduced step ratio [tends to zero for the symmetric patch family](KrylovTrace.md#persistence-of-the-discrepancy-on-larger-grids).
- [A necessary and sufficient test](Transfer.md#2-an-exact-test-for-agreement) uses the omitted rows. With two transfer nodes, [the worst first-step ratio tends to zero](Transfer.md#uniformity-under-mesh-refinement) for every sequence of admissible overlaps and nonzero trace-supported loads, even though [three full steps suffice](Transfer.md#4-why-the-first-step-does-not-determine-termination).
- **Variable search histories.** [`SearchSpace.minimum_exists`](../../Supplements/SolverBridge/SearchSpace.lean#L32) treats an arbitrary residual subspace. [`LineFit.sharp`](../../Supplements/SolverBridge/LineFit.lean#L33) identifies the relative direction threshold $2\sqrt{ab}/(a+b)$ in the stated metric. [`WindowDN.converges`](../../Supplements/SolverBridge/WindowDN.lean#L41) applies to the guarded construction that retains an admissible direction. It does not certify every acceleration using history.
- **Nonlinear problems.** Compare [RASPEN](../Recovery/Sources.md#ra), [SRASPEN](../Recovery/Sources.md#sr) and [nonlinear D–N preconditioning](../SolverBridge/Sources.md#dn58). Applying Newton to $G(u)-u$ uses a different residual from applying Schwarz inside a linear Newton solve. [`NonlinearPorts.solve_interior`](../../Supplements/Interfaces/README.md?plain=1#L1178) addresses local solvability. [`HybridNewton.dn_inner`](../../Supplements/SolverBridge/HybridNewton.lean#L41) concerns the effect of constant relaxation on a tangent solve and relative forcing. These statements do not prove global convergence for arbitrary constitutive laws.

## 6. Changing the mesh or replacing a solver

For different meshes first ask what a transfer preserves. A pairing that preserves work can lose trace information. Follow [mortar methods](../Recovery/Sources.md#b3), [`TraceReturn.repeated`](../../Supplements/Recovery/TraceReturn.lean#L90), [`NoisyTrace.localized_minimax`](../../Supplements/Recovery/NoisyTrace.lean#L110) and [`CoupledSearch.via_transfer`](../../Supplements/SolverBridge/CoupledSearch.lean#L99). A small error after transfer requires a lower gain estimate to control error in the original coordinates. Any mesh-uniform claim must track that gain across the family.

For a learned solver, specify its role before asking for a convergence proof.

| What the learned model supplies | Quantity to check | Result to inspect |
| --- | --- | --- |
| Local solution in overlapping patches | Signed error left after exchange | [`OverlapMany.exact_iff`](../../Supplements/SolverBridge/OverlapMany.lean#L53) and [`LearnedCycle.witness`](../../Supplements/SolverBridge/LearnedCycle.lean#L100) |
| Stress or reaction on a shared interface | True assembled force imbalance and local recovery error | [`FieldStop.closed_loop`](../../Supplements/Reactions/README.md?plain=1#L1011) and [Wang et al.](../Recovery/Sources.md#p2) |
| A search direction for a trusted outer solve | Relative direction error and the true residual after the search | [`LineFit.sharp`](../../Supplements/SolverBridge/LineFit.lean#L33) and [`WindowDN.converges`](../../Supplements/SolverBridge/WindowDN.lean#L41) |

The [three-node cycle](../SolverBridge/README.md#a-period-two-orbit-on-two-overlapping-patches) tests a specific convergence implication under discrete bounded-error hypotheses. The [full-field comparisons](../SolverBridge/comparison.csv) use manufactured search directions. Experiments with a trained model and these mathematical tests have different evidentiary scope. None of the proofs alone certifies a particular trained network across meshes.

## Reading the evidence

[52 source passages](../Recovery/Sources.md) · [17 solver passages](../SolverBridge/Sources.md) · [40 direct citations](../Recovery/CitationPaths.md) · [Classical theorem groups](../../References/ClassicIndex.md)

The source registers include overlapping coverage with earlier reading notes. Publication dates and citation links do not establish logical dependence. No claim of priority or exhaustive coverage is made.

## How to audit a claim

The joint environment contains **154 source modules, 2,104 theorem records with a source position and 4,606 kernel declarations**. The latter include 3,527 theorem constants, generated lemmas among them. There are 18,654 distinct non-self prerequisite–user pairs. Of these, 17,277 occur in a body and 8,278 in a type, with 6,901 in both. The export also preserves 29 self-references. Removing only self-references yields an acyclic graph.

- [Declarations](declarations.csv) record the name, source module, kind, line when available and transitive axiom set.
- [Dependencies](dependencies.csv) mark body and type uses independently. Only project declarations are graph vertices. The axiom audit traverses external dependencies as well.
- [Source locations](locations.csv) map modules to Lean or Markdown sources. Add the offset to the module line. SHA-256 uses UTF-8 with LF line endings.
- [Replayed sources](modules.csv) and the [verification log](verification.txt) distinguish six previously separate modules with 590 explicit theorem statements from the 42 statements of the original two extensions and 99 further public theorem statements. The private scalar lemma in the new extension also has a source position.
- The [core inventory](../../Verification/TheoremInventory.json) and earlier chapter graphs retain their original revision boundaries. The tables in this directory cover the combined environment.

Use Python 3.11 or later at the repository root. The first command verifies the source hashes, source positions and all 90 selected paths. The second prints a body path with file positions, and the third lists immediate uses and users.

```sh
python Supplements/Atlas/paths.py
python Supplements/Atlas/paths.py DDM.VariableSweep.limit_iff DDM.Projection.energy
python Supplements/Atlas/paths.py DDM.KrylovTrace.different
```

The [proof companion](../../docs/Proofs.md) and the acceleration chapter both called unrelated results `DDM.Patches.local_energy`. In the extracted grid source we change only the six namespace openings and their matching ends from `DDM.Patches` to `DDM.GridPatches`. The grid proof concerns a projected chain energy. The acceleration proof concerns a local solve and a full residual. Both are checked in the same environment. Their original source blocks remain intact.

### Rebuild the combined environment

Use the repository pins, including Lean 4.36.0. Do not disable Python assertions. First complete the [Localization and Recovery replay](../Recovery/README.md#formal-verification-and-reproduction). Substitute the actual artifact directories reported by each step in the following commands. The second command below prints `BRIDGE_DIR`. If using earlier incremental checks, append their artifact directories to the search path arguments as in the [solver chapter](../SolverBridge/README.md#reproduction-and-scope).

```sh
lake build Mathlib.Topology.TietzeExtension Mathlib.Analysis.Complex.Harmonic.Poisson Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff Mathlib.Algebra.Polynomial.Roots Mathlib.Tactic.FinCases Mathlib.Algebra.Order.Star.Real
lake env python Supplements/SolverBridge/check_bridge.py "RECOVERY_DIR" "LOCALIZATION_DIR"
lake env python Supplements/Atlas/rebuild.py "BRIDGE_DIR" "RECOVERY_DIR" "LOCALIZATION_DIR"
python Supplements/Atlas/paths.py
```

The [rebuild script](rebuild.py) compiles nineteen modules in a fresh directory, runs `leanchecker -v` on each and imports all chapters together. It uses the repository's [Lean audit](../../Verification/Scripts/Audit.lean) to check the transitive axiom sets, recover constant references and emit `whole.json` with pretty-printed statements. It compares the four CSV files byte for byte after newline normalization. The joint audit used the checked core and preceding chapter objects. All nineteen modules were recompiled and independently replayed. The twelve-module transfer and reaction check also ran in isolation on the pinned core. All 4,571 earlier records agree on names, types, modules, kinds, positions, references and axiom sets. The extraction of the earlier grid module uses the namespace adjustment above.

For a short replay of the [transfer chapter](Transfer.md), [reaction tests](HistoryGuard.md) and [nonlinear field bounds](NonlinearLift.md), the only Lean prerequisite is the pinned core. The GitHub workflow runs these checks on the core job.

~~~sh
lake build
lake env python Supplements/Atlas/check_transfer.py
python Supplements/Atlas/paths.py
python Supplements/Atlas/overlap.py
python Supplements/Atlas/reconstruction.py
~~~

Remaining questions include first-step limits for distributed loads, finite precision and restarted iterations, nonconstant material coefficients, and bounds for approximate stored actions on changing grids.
