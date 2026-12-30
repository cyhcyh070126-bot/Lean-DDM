# Theorem index

[Results](Companions.md) · [Full list of direct project references](companion_edges.csv) · [Export with Mathlib inputs](companion_theorems.csv)

Follow **353 direct proof references** among **287 explicit theorems** in 39 companion files. Each name opens the declaration in Lean. A dash means no direct neighbor in this selection. A theorem may still use definitions, generated equations, Mathlib or the main atlas. Depth counts the longest chain of selected references ending at the theorem, starting at zero.

<p align="center"><a href="Figures/weighted_proof.svg"><picture><source media="(max-width: 680px)" srcset="../docs/figures/weighted-proof-mobile.svg"><img src="Figures/weighted_proof.svg" width="1080" alt="Selected direct dependencies for the two weighted Schwarz limits and the endpoint example."></picture></a></p><p><strong>Fig. 1.</strong> The 19 theorems share 21 direct references. Each arrow points from a prerequisite to a proof that uses it.</p>

[Derivation](WeightedSchwarz.md) · [Vector map](Figures/weighted_proof.pdf?raw=1)

## How to read the evidence

The **Role** column points to a note above each table. Codes restart in each module. The [comparisons](roles.csv) are editorial judgments. A link gives the passage to compare, including cases in which our hypotheses differ. Only the last two columns of the module tables track direct uses in Lean proofs.

| Role | Theorems | Interpretation |
|---|---:|---|
| Source | 12 | a specific conclusion or step in a source, with the stated restrictions |
| Extension | 108 | a deduction here with a changed question, hypothesis or conclusion |
| Auxiliary | 132 | a step supporting the derivation, such as a norm estimate or construction |
| Test | 35 | a witness, obstruction or sharpness check, sometimes for our own bound |

The [mechanics passages](mechanics_sources.csv) give the editions used for the shear problem. The linked transpose rule is identified by equation number in Gatzhammer’s dissertation. No category implies an originality claim or a check of an entire paper. Page numbers count from the first PDF page. The Schur calculation refers to a local model. For the exact files see the [algorithm and theory passages](passages.csv), [design and sampling texts](editions.csv) and [archive readings](Archive/reading.csv).

## Modules

**Overlapping Schwarz**  [WeightedRows](#weightedrows) · [SchwarzPatch](#schwarzpatch) · [WeightedSweep](#weightedsweep) · [SchwarzRate](#schwarzrate) · [HSchwarz](#hschwarz) · [SchwarzEndpoint](#schwarzendpoint)

**Parallel rates**  [TwoPass](#twopass) · [PoissonFour](#poissonfour) · [OptimalCut](#optimalcut)

**Newton methods**  [RestrictedNewton](#restrictednewton) · [NewtonDefect](#newtondefect) · [NewtonBudget](#newtonbudget)

**Stopping and stiffness**  [FieldStop](#fieldstop) · [SchurCeiling](#schurceiling)

**Transmission**  [RobinBand](#robinband) · [ModeBudget](#modebudget) · [UnpairedRobin](#unpairedrobin)

**Sampling**  [PowerMean](#powermean) · [DenseDraws](#densedraws) · [PowerProbe](#powerprobe) · [PowerTest](#powertest) · [ProbeCaps](#probecaps) · [ProbeSets](#probesets)

**Mechanics and assembly**  [Elasticity](#elasticity) · [Antiplane](#antiplane) · [AxialShear](#axialshear) · [ReducedWork](#reducedwork) · [ConsistentLoad](#consistentload) · [Triangle](#triangle) · [LegMesh](#legmesh) · [RigidPatch](#rigidpatch)

**Layered strips**  [Triangulation](#triangulation) · [Strip](#strip) · [StripModes](#stripmodes) · [ModeRange](#moderange) · [StripTest](#striptest) · [Receiver](#receiver) · [LayerOrder](#layerorder) · [GlobalStrip](#globalstrip)

## WeightedRows

[Mathematical statement and assumptions](WeightedSchwarz.md) · [Source](WeightedRows.lean)

- **A1 · Auxiliary.** Recover a positive weight using a nonnegative inverse of the comparison matrix. The maximum argument is the scaling technique of Lemma 2.1. [Bru, Pedroche and Szyld, PDF p. 2](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=2) · [Frommer, Schwandt and Szyld, PDF p. 4](https://etna.ricam.oeaw.ac.at/vol.5.1997/pp48-61.dir/pp48-61.pdf#page=4)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`maximum`](WeightedRows.lean#L61) | — | [`SchwarzPatch.shrink`](SchwarzPatch.lean#L25) · [`SchwarzRate.limit`](SchwarzRate.lean#L26) |
| A1 | 0 | [`row`](WeightedRows.lean#L68) | — | [`SchwarzPatch.estimate`](SchwarzPatch.lean#L18) |
| A1 | 0 | [`split`](WeightedRows.lean#L27) | — | [`scaling`](WeightedRows.lean#L38) |
| A1 | 1 | [`scaling`](WeightedRows.lean#L38) | [`split`](WeightedRows.lean#L27) | [`HSchwarz.full`](HSchwarz.lean#L42) |

## SchwarzPatch

[Mathematical statement and assumptions](WeightedSchwarz.md) · [Source](SchwarzPatch.lean)

- **A1 · Auxiliary.** Work in error coordinates. Keep exterior rows fixed and solve the principal block. Prove bijectivity using a zero-envelope test. [Bru, Pedroche and Szyld, PDF p. 3](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=3)
- **E2 · Extension.** Allow a componentwise defect in the updated equations. The residual test differs from the matrix conditions (32)–(33). [Bru, Pedroche and Szyld, PDF p. 8](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=8)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`rows`](SchwarzPatch.lean#L49) | — | [`HSchwarz.update`](HSchwarz.lean#L25) · [`SchwarzEndpoint.stationary`](SchwarzEndpoint.lean#L13) · [`exact_patch`](SchwarzPatch.lean#L82) · [`unique`](SchwarzPatch.lean#L61) |
| E2 | 1 | [`estimate`](SchwarzPatch.lean#L18) | [`WeightedRows.row`](WeightedRows.lean#L68) | [`shrink`](SchwarzPatch.lean#L25) |
| E2 | 2 | [`shrink`](SchwarzPatch.lean#L25) | [`estimate`](SchwarzPatch.lean#L18) · [`WeightedRows.maximum`](WeightedRows.lean#L61) | [`unique`](SchwarzPatch.lean#L61) · [`WeightedSweep.additive`](WeightedSweep.lean#L46) · [`WeightedSweep.visits`](WeightedSweep.lean#L14) |
| A1 | 3 | [`unique`](SchwarzPatch.lean#L61) | [`rows`](SchwarzPatch.lean#L49) · [`shrink`](SchwarzPatch.lean#L25) | [`HSchwarz.full`](HSchwarz.lean#L42) · [`HSchwarz.global_system`](HSchwarz.lean#L13) · [`SchwarzEndpoint.stationary`](SchwarzEndpoint.lean#L13) · [`exact_patch`](SchwarzPatch.lean#L82) |
| A1 | 4 | [`exact_patch`](SchwarzPatch.lean#L82) | [`rows`](SchwarzPatch.lean#L49) · [`unique`](SchwarzPatch.lean#L61) | [`HSchwarz.full`](HSchwarz.lean#L42) |

## WeightedSweep

[Mathematical statement and assumptions](WeightedSchwarz.md) · [Source](WeightedSweep.lean)

- **E1 · Extension.** Each selected row is controlled in the same incoming envelope. Apply the estimates to simultaneous corrections or a list of visits. [Bru, Pedroche and Szyld, PDF p. 4](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=4)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| E1 | 3 | [`additive`](WeightedSweep.lean#L46) | [`SchwarzPatch.shrink`](SchwarzPatch.lean#L25) | [`SchwarzRate.parallel_limit`](SchwarzRate.lean#L49) |
| E1 | 3 | [`visits`](WeightedSweep.lean#L14) | [`SchwarzPatch.shrink`](SchwarzPatch.lean#L25) | [`multiplicative`](WeightedSweep.lean#L36) |
| E1 | 4 | [`multiplicative`](WeightedSweep.lean#L36) | [`visits`](WeightedSweep.lean#L14) | [`SchwarzRate.successive_limit`](SchwarzRate.lean#L64) |

## SchwarzRate

[Mathematical statement and assumptions](WeightedSchwarz.md) · [Source](SchwarzRate.lean)

- **A1 · Auxiliary.** Iterate a one-sweep majorant and pass to the limit component by component. [Bru, Pedroche and Szyld, PDF p. 2](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=2)
- **E2 · Extension.** The contraction uses a fixed family of local maps satisfying a scaled residual test for all incoming errors. This is a separate sufficient condition. [Bru, Pedroche and Szyld, PDF p. 9](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=9) · [Bru, Pedroche and Szyld, PDF p. 11](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=11)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`powers`](SchwarzRate.lean#L15) | — | [`limit`](SchwarzRate.lean#L26) |
| A1 | 1 | [`limit`](SchwarzRate.lean#L26) | [`powers`](SchwarzRate.lean#L15) · [`WeightedRows.maximum`](WeightedRows.lean#L61) | [`parallel_limit`](SchwarzRate.lean#L49) · [`successive_limit`](SchwarzRate.lean#L64) |
| E2 | 4 | [`parallel_limit`](SchwarzRate.lean#L49) | [`limit`](SchwarzRate.lean#L26) · [`WeightedSweep.additive`](WeightedSweep.lean#L46) | [`HSchwarz.full`](HSchwarz.lean#L42) |
| E2 | 5 | [`successive_limit`](SchwarzRate.lean#L64) | [`limit`](SchwarzRate.lean#L26) · [`WeightedSweep.multiplicative`](WeightedSweep.lean#L36) | [`HSchwarz.full`](HSchwarz.lean#L42) |

## HSchwarz

[Mathematical statement and assumptions](WeightedSchwarz.md) · [Source](HSchwarz.lean)

- **A1 · Auxiliary.** Identify the error equation and the physical residual equation for prescribed exterior data. [Bru, Pedroche and Szyld, PDF p. 3](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=3)
- **S2 · Source.** Convergence in Theorems 2 and 6 for exact coordinate subproblems. The proof uses a finite cover and strictly positive damping for the additive part. [Bru, Pedroche and Szyld, PDF p. 7](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=7) · [Bru, Pedroche and Szyld, PDF p. 10](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=10)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`translation`](HSchwarz.lean#L19) | — | — |
| A1 | 1 | [`update`](HSchwarz.lean#L25) | [`SchwarzPatch.rows`](SchwarzPatch.lean#L49) | [`full`](HSchwarz.lean#L42) |
| A1 | 4 | [`global_system`](HSchwarz.lean#L13) | [`SchwarzPatch.unique`](SchwarzPatch.lean#L61) | [`full`](HSchwarz.lean#L42) |
| S2 | 6 | [`full`](HSchwarz.lean#L42) | [`global_system`](HSchwarz.lean#L13) · [`update`](HSchwarz.lean#L25) · [`SchwarzPatch.exact_patch`](SchwarzPatch.lean#L82) · [`SchwarzPatch.unique`](SchwarzPatch.lean#L61) · [`SchwarzRate.parallel_limit`](SchwarzRate.lean#L49) · [`SchwarzRate.successive_limit`](SchwarzRate.lean#L64) · [`WeightedRows.scaling`](WeightedRows.lean#L38) | — |

## SchwarzEndpoint

[Mathematical statement and assumptions](WeightedSchwarz.md) · [Source](SchwarzEndpoint.lean)

- **T1 · Test.** At equality in the repository residual condition a nonzero stationary mode can survive every patch. No refutation of Theorem 5 is implied. [Bru, Pedroche and Szyld, PDF p. 8](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=8) · [Bru, Pedroche and Szyld, PDF p. 9](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=9)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| T1 | 0 | [`fixed`](SchwarzEndpoint.lean#L40) | — | [`obstruction`](SchwarzEndpoint.lean#L62) |
| T1 | 0 | [`stall`](SchwarzEndpoint.lean#L53) | — | [`obstruction`](SchwarzEndpoint.lean#L62) |
| T1 | 4 | [`stationary`](SchwarzEndpoint.lean#L13) | [`SchwarzPatch.rows`](SchwarzPatch.lean#L49) · [`SchwarzPatch.unique`](SchwarzPatch.lean#L61) | [`obstruction`](SchwarzEndpoint.lean#L62) |
| T1 | 5 | [`obstruction`](SchwarzEndpoint.lean#L62) | [`fixed`](SchwarzEndpoint.lean#L40) · [`stall`](SchwarzEndpoint.lean#L53) · [`stationary`](SchwarzEndpoint.lean#L13) | [`sharp`](SchwarzEndpoint.lean#L74) |
| T1 | 6 | [`sharp`](SchwarzEndpoint.lean#L74) | [`obstruction`](SchwarzEndpoint.lean#L62) | — |

## TwoPass

[Mathematical statement and assumptions](TwoPass.md) · [Source](TwoPass.lean)

- **A1 · Auxiliary.** Start with the rectangular factors. Compress the eigenvector equations and bound each interface product by two induced norms. [Gander, Loisel and Szyld, PDF p. 7](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=7)
- **S2 · Source.** Under (3.7)–(3.8), the product controls the radius of the squared iteration in finite dimension. This follows the proof of (3.16) with a pair of updates as the unit. [Gander, Loisel and Szyld, PDF p. 9](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9)
- **E3 · Extension.** Bound the radius per single parallel update by the square root of that product. Compare the even iterates in (2.7) of Gander (2006). [Gander, Loisel and Szyld, PDF p. 5](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=5) · [Gander, Loisel and Szyld, PDF p. 9](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9) · [Gander (2006), PDF p. 5](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=5)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`compressed`](TwoPass.lean#L76) | — | [`squared_eigen`](TwoPass.lean#L84) |
| A1 | 0 | [`interface`](TwoPass.lean#L25) | — | [`eigen_bound`](TwoPass.lean#L32) |
| A1 | 0 | [`lower`](TwoPass.lean#L66) | — | [`PoissonFour.exact_radius`](PoissonFour.lean#L73) |
| A1 | 0 | [`pair_lower`](TwoPass.lean#L113) | — | [`PoissonFour.two_steps`](PoissonFour.lean#L92) |
| A1 | 1 | [`eigen_bound`](TwoPass.lean#L32) | [`interface`](TwoPass.lean#L25) | [`radius`](TwoPass.lean#L56) |
| A1 | 1 | [`squared_eigen`](TwoPass.lean#L84) | [`compressed`](TwoPass.lean#L76) | [`paired`](TwoPass.lean#L104) |
| S2 | 2 | [`paired`](TwoPass.lean#L104) | [`squared_eigen`](TwoPass.lean#L84) | [`PoissonFour.two_steps`](PoissonFour.lean#L92) |
| E3 | 2 | [`radius`](TwoPass.lean#L56) | [`eigen_bound`](TwoPass.lean#L32) | [`PoissonFour.exact_radius`](PoissonFour.lean#L73) |

## PoissonFour

[Mathematical statement and assumptions](TwoPass.md) · [Source](PoissonFour.lean)

- **A1 · Auxiliary.** Assemble the simultaneous update with two three-site solves, no transmission modification and disjoint retained rows. [Gander, Loisel and Szyld, PDF p. 6](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=6)
- **T2 · Test.** A four-site mode separates a single parallel update from a pair. The same matrix attains both upper bounds. [Gander, Loisel and Szyld, PDF p. 9](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`explicit`](PoissonFour.lean#L42) | — | [`assemble`](PoissonFour.lean#L48) · [`eigen`](PoissonFour.lean#L61) |
| A1 | 0 | [`factors`](PoissonFour.lean#L53) | — | [`value`](PoissonFour.lean#L56) |
| A1 | 0 | [`inverse`](PoissonFour.lean#L20) | — | — |
| A1 | 1 | [`assemble`](PoissonFour.lean#L48) | [`explicit`](PoissonFour.lean#L42) | [`power`](PoissonFour.lean#L67) |
| T2 | 1 | [`eigen`](PoissonFour.lean#L61) | [`explicit`](PoissonFour.lean#L42) | [`exact_radius`](PoissonFour.lean#L73) · [`power`](PoissonFour.lean#L67) · [`two_steps`](PoissonFour.lean#L92) |
| A1 | 1 | [`value`](PoissonFour.lean#L56) | [`factors`](PoissonFour.lean#L53) | [`exact_radius`](PoissonFour.lean#L73) · [`one_step`](PoissonFour.lean#L88) · [`two_steps`](PoissonFour.lean#L92) |
| T2 | 2 | [`power`](PoissonFour.lean#L67) | [`assemble`](PoissonFour.lean#L48) · [`eigen`](PoissonFour.lean#L61) | — |
| T2 | 3 | [`exact_radius`](PoissonFour.lean#L73) | [`eigen`](PoissonFour.lean#L61) · [`value`](PoissonFour.lean#L56) · [`TwoPass.lower`](TwoPass.lean#L66) · [`TwoPass.radius`](TwoPass.lean#L56) | [`one_step`](PoissonFour.lean#L88) |
| T2 | 3 | [`two_steps`](PoissonFour.lean#L92) | [`eigen`](PoissonFour.lean#L61) · [`value`](PoissonFour.lean#L56) · [`TwoPass.pair_lower`](TwoPass.lean#L113) · [`TwoPass.paired`](TwoPass.lean#L104) | — |
| T2 | 4 | [`one_step`](PoissonFour.lean#L88) | [`exact_radius`](PoissonFour.lean#L73) · [`value`](PoissonFour.lean#L56) | — |

## OptimalCut

[Mathematical statement and assumptions](TwoPass.md) · [Source](OptimalCut.lean)

- **A1 · Auxiliary.** Recover the affine updates from exact local Dirichlet residual equations on the uniform grid. Index the right correction from the right endpoint. [Gander, Loisel and Szyld, PDF p. 6](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=6)
- **A2 · Auxiliary.** Compute the two rows after a pair of simultaneous exchanges and identify the subsequent scaling law. [Gander, Loisel and Szyld, PDF p. 6](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=6) · [Gander (2006), PDF p. 5](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=5)
- **E3 · Extension.** Compute the sharp induced maximum norm on arbitrary initial fields for the first two updates. The cited comparison addresses spectral radii. [Gander, Loisel and Szyld, PDF p. 9](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9)
- **A4 · Auxiliary.** Locate the crossing of the two extreme rows and prove strict monotonicity on each side. [Gander, Loisel and Szyld, PDF p. 6](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=6)
- **E5 · Extension.** Optimize the first two updates over all legal choices of retained rows. The general cut formula and the ties are separate deductions here. [Gander, Loisel and Szyld, PDF p. 6](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=6) · [Gander, Loisel and Szyld, PDF p. 9](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`exists_solve`](OptimalCut.lean#L271) | — | — |
| A1 | 0 | [`extend_at`](OptimalCut.lean#L284) | — | [`assemble`](OptimalCut.lean#L287) |
| A1 | 0 | [`local_formula`](OptimalCut.lean#L252) | — | [`assemble`](OptimalCut.lean#L287) |
| A2 | 0 | [`positive`](OptimalCut.lean#L35) | — | [`admissible`](OptimalCut.lean#L44) · [`after`](OptimalCut.lean#L90) · [`before`](OptimalCut.lean#L82) · [`cubic`](OptimalCut.lean#L306) · [`factor_pos`](OptimalCut.lean#L39) · [`gain_upper`](OptimalCut.lean#L141) · [`left_dominates`](OptimalCut.lean#L76) · [`pair_left`](OptimalCut.lean#L116) · [`pair_right`](OptimalCut.lean#L128) · [`right_dominates`](OptimalCut.lean#L70) |
| A1 | 0 | [`step_left`](OptimalCut.lean#L106) | — | [`assemble`](OptimalCut.lean#L287) · [`cubic`](OptimalCut.lean#L306) · [`pair_left`](OptimalCut.lean#L116) · [`pair_right`](OptimalCut.lean#L128) |
| A1 | 0 | [`step_right`](OptimalCut.lean#L111) | — | [`assemble`](OptimalCut.lean#L287) · [`cubic`](OptimalCut.lean#L306) · [`pair_left`](OptimalCut.lean#L116) · [`pair_right`](OptimalCut.lean#L128) |
| A4 | 1 | [`admissible`](OptimalCut.lean#L44) | [`positive`](OptimalCut.lean#L35) | [`neighbors`](OptimalCut.lean#L56) · [`strict_outside`](OptimalCut.lean#L202) |
| A1 | 1 | [`assemble`](OptimalCut.lean#L287) | [`extend_at`](OptimalCut.lean#L284) · [`local_formula`](OptimalCut.lean#L252) · [`step_left`](OptimalCut.lean#L106) · [`step_right`](OptimalCut.lean#L111) | — |
| A2 | 1 | [`factor_pos`](OptimalCut.lean#L39) | [`positive`](OptimalCut.lean#L35) | [`after`](OptimalCut.lean#L90) · [`before`](OptimalCut.lean#L82) · [`gain_lower`](OptimalCut.lean#L168) · [`gain_upper`](OptimalCut.lean#L141) |
| A4 | 1 | [`left_dominates`](OptimalCut.lean#L76) | [`positive`](OptimalCut.lean#L35) | [`after`](OptimalCut.lean#L90) |
| A2 | 1 | [`pair_left`](OptimalCut.lean#L116) | [`positive`](OptimalCut.lean#L35) · [`step_left`](OptimalCut.lean#L106) · [`step_right`](OptimalCut.lean#L111) | [`cubic`](OptimalCut.lean#L306) · [`gain_lower`](OptimalCut.lean#L168) · [`gain_upper`](OptimalCut.lean#L141) |
| A2 | 1 | [`pair_right`](OptimalCut.lean#L128) | [`positive`](OptimalCut.lean#L35) · [`step_left`](OptimalCut.lean#L106) · [`step_right`](OptimalCut.lean#L111) | [`cubic`](OptimalCut.lean#L306) · [`gain_lower`](OptimalCut.lean#L168) · [`gain_upper`](OptimalCut.lean#L141) |
| A4 | 1 | [`right_dominates`](OptimalCut.lean#L70) | [`positive`](OptimalCut.lean#L35) | [`before`](OptimalCut.lean#L82) |
| A4 | 2 | [`after`](OptimalCut.lean#L90) | [`factor_pos`](OptimalCut.lean#L39) · [`left_dominates`](OptimalCut.lean#L76) · [`positive`](OptimalCut.lean#L35) | [`strict_outside`](OptimalCut.lean#L202) |
| A4 | 2 | [`before`](OptimalCut.lean#L82) | [`factor_pos`](OptimalCut.lean#L39) · [`positive`](OptimalCut.lean#L35) · [`right_dominates`](OptimalCut.lean#L70) | [`strict_outside`](OptimalCut.lean#L202) |
| A2 | 2 | [`cubic`](OptimalCut.lean#L306) | [`pair_left`](OptimalCut.lean#L116) · [`pair_right`](OptimalCut.lean#L128) · [`positive`](OptimalCut.lean#L35) · [`step_left`](OptimalCut.lean#L106) · [`step_right`](OptimalCut.lean#L111) | — |
| E3 | 2 | [`gain_lower`](OptimalCut.lean#L168) | [`factor_pos`](OptimalCut.lean#L39) · [`pair_left`](OptimalCut.lean#L116) · [`pair_right`](OptimalCut.lean#L128) | [`exact_gain`](OptimalCut.lean#L195) |
| E3 | 2 | [`gain_upper`](OptimalCut.lean#L141) | [`factor_pos`](OptimalCut.lean#L39) · [`pair_left`](OptimalCut.lean#L116) · [`pair_right`](OptimalCut.lean#L128) · [`positive`](OptimalCut.lean#L35) | [`exact_gain`](OptimalCut.lean#L195) |
| A4 | 2 | [`neighbors`](OptimalCut.lean#L56) | [`admissible`](OptimalCut.lean#L44) | [`optimal`](OptimalCut.lean#L212) |
| E3 | 3 | [`exact_gain`](OptimalCut.lean#L195) | [`gain_lower`](OptimalCut.lean#L168) · [`gain_upper`](OptimalCut.lean#L141) | [`minimizers`](OptimalCut.lean#L230) · [`optimal`](OptimalCut.lean#L212) |
| E5 | 3 | [`strict_outside`](OptimalCut.lean#L202) | [`admissible`](OptimalCut.lean#L44) · [`after`](OptimalCut.lean#L90) · [`before`](OptimalCut.lean#L82) | [`minimizers`](OptimalCut.lean#L230) · [`optimal`](OptimalCut.lean#L212) |
| E5 | 4 | [`minimizers`](OptimalCut.lean#L230) | [`exact_gain`](OptimalCut.lean#L195) · [`strict_outside`](OptimalCut.lean#L202) | — |
| E5 | 4 | [`optimal`](OptimalCut.lean#L212) | [`exact_gain`](OptimalCut.lean#L195) · [`neighbors`](OptimalCut.lean#L56) · [`strict_outside`](OptimalCut.lean#L202) | — |

## RestrictedNewton

[Mathematical statement and assumptions](RestrictedNewton.md) · [Source](RestrictedNewton.lean)

- **A1 · Auxiliary.** Under differentiability, derive the Jacobian relation from equality of functions. Restriction can be rectangular. [Chaouqui et al. 2103.16999v1, PDF p. 12](https://arxiv.org/pdf/2103.16999v1#page=12) · [Chaouqui et al. 2103.16999v1, PDF p. 13](https://arxiv.org/pdf/2103.16999v1#page=13)
- **S2 · Source.** Theorem 4.2, with compatible initialization and the full and reduced derivatives as continuous linear equivalences. [Chaouqui et al. 2103.16999v1, PDF p. 12](https://arxiv.org/pdf/2103.16999v1#page=12)
- **E3 · Extension.** If corrections exist, injectivity of the reduced derivative suffices. Invertibility of the full derivative is unnecessary in this implication. [Chaouqui et al. 2103.16999v1, PDF p. 12](https://arxiv.org/pdf/2103.16999v1#page=12)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`commute`](RestrictedNewton.lean#L39) | — | [`NewtonDefect.restricted_residual`](NewtonDefect.lean#L48) · [`correction`](RestrictedNewton.lean#L47) · [`inverse_commutes`](RestrictedNewton.lean#L73) |
| A1 | 0 | [`fiber_iff`](RestrictedNewton.lean#L27) | — | — |
| A1 | 0 | [`reduced_derivative`](RestrictedNewton.lean#L35) | — | — |
| E3 | 1 | [`correction`](RestrictedNewton.lean#L47) | [`commute`](RestrictedNewton.lean#L39) | [`iterates`](RestrictedNewton.lean#L56) |
| A1 | 1 | [`inverse_commutes`](RestrictedNewton.lean#L73) | [`commute`](RestrictedNewton.lean#L39) | — |
| E3 | 2 | [`iterates`](RestrictedNewton.lean#L56) | [`correction`](RestrictedNewton.lean#L47) | [`newton_steps`](RestrictedNewton.lean#L82) |
| S2 | 3 | [`newton_steps`](RestrictedNewton.lean#L82) | [`iterates`](RestrictedNewton.lean#L56) | — |

## NewtonDefect

[Mathematical statement and assumptions](RestrictedNewton.md) · [Source](NewtonDefect.lean)

- **E1 · Extension.** Retain both model discrepancies and both signed solve residuals before applying the norm bound. [Chaouqui et al. 2103.16999v1, PDF p. 13](https://arxiv.org/pdf/2103.16999v1#page=13)
- **T2 · Test.** Two affine maps agree at the initial state and produce different exact Newton updates. [Chaouqui et al. 2103.16999v1, PDF p. 12](https://arxiv.org/pdf/2103.16999v1#page=12)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| E1 | 0 | [`identity`](NewtonDefect.lean#L23) | — | [`norm_budget`](NewtonDefect.lean#L30) · [`restricted_residual`](NewtonDefect.lean#L48) |
| T2 | 0 | [`point_agreement_insufficient`](NewtonDefect.lean#L70) | — | — |
| E1 | 1 | [`norm_budget`](NewtonDefect.lean#L30) | [`identity`](NewtonDefect.lean#L23) | [`bound`](NewtonDefect.lean#L40) |
| E1 | 1 | [`restricted_residual`](NewtonDefect.lean#L48) | [`identity`](NewtonDefect.lean#L23) · [`RestrictedNewton.commute`](RestrictedNewton.lean#L39) | [`NewtonBudget.forcing`](NewtonBudget.lean#L17) · [`matched_bound`](NewtonDefect.lean#L62) · [`matching_iff`](NewtonDefect.lean#L54) |
| E1 | 2 | [`bound`](NewtonDefect.lean#L40) | [`norm_budget`](NewtonDefect.lean#L30) | — |
| E1 | 2 | [`matched_bound`](NewtonDefect.lean#L62) | [`restricted_residual`](NewtonDefect.lean#L48) | — |
| E1 | 2 | [`matching_iff`](NewtonDefect.lean#L54) | [`restricted_residual`](NewtonDefect.lean#L48) | — |

## NewtonBudget

[Mathematical statement and assumptions](RestrictedNewton.md) · [Source](NewtonBudget.lean)

- **E1 · Extension.** A common relative forcing term controls a one-step discrepancy. A propagation bound is also required along distinct trajectories. [Chaouqui et al. 2103.16999v1, PDF p. 13](https://arxiv.org/pdf/2103.16999v1#page=13)
- **T2 · Test.** Opposite signs of the allowable residuals attain the factor two in the scalar normalization. [Chaouqui et al. 2103.16999v1, PDF p. 13](https://arxiv.org/pdf/2103.16999v1#page=13)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| T2 | 0 | [`attain`](NewtonBudget.lean#L30) | — | [`sharp`](NewtonBudget.lean#L40) |
| E1 | 0 | [`transport`](NewtonBudget.lean#L47) | — | [`trajectory`](NewtonBudget.lean#L54) |
| T2 | 1 | [`sharp`](NewtonBudget.lean#L40) | [`attain`](NewtonBudget.lean#L30) | — |
| E1 | 1 | [`trajectory`](NewtonBudget.lean#L54) | [`transport`](NewtonBudget.lean#L47) | [`invariant`](NewtonBudget.lean#L69) |
| E1 | 2 | [`forcing`](NewtonBudget.lean#L17) | [`NewtonDefect.restricted_residual`](NewtonDefect.lean#L48) | [`invariant`](NewtonBudget.lean#L69) |
| E1 | 3 | [`invariant`](NewtonBudget.lean#L69) | [`forcing`](NewtonBudget.lean#L17) · [`trajectory`](NewtonBudget.lean#L54) | — |

## FieldStop

[Mathematical statement and assumptions](FieldStop.md) · [Source](FieldStop.lean)

- **A1 · Auxiliary.** Algorithm 1 measures volume increments. Complete a square in the given linear-element mass polynomial to obtain a sharp trace factor. [Wang et al. 2504.11383v4, PDF p. 11](https://arxiv.org/pdf/2504.11383v4#page=11)
- **E2 · Extension.** Add contraction, reconstruction and approximation hypotheses before bounding the error. The algorithms alone do not supply them. [Wang et al. 2504.11383v4, PDF p. 11](https://arxiv.org/pdf/2504.11383v4#page=11) · [Wang et al. 2606.08796v2, PDF p. 10](https://arxiv.org/pdf/2606.08796v2#page=10)
- **T3 · Test.** Compare Algorithm 1, line 17. In an affine model two volume increments can have arbitrarily small norm while the new trace error stays at one. [Wang et al. 2606.08796v2, PDF p. 10](https://arxiv.org/pdf/2606.08796v2#page=10)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| T3 | 0 | [`small_mass`](FieldStop.lean#L59) | — | — |
| A1 | 0 | [`split`](FieldStop.lean#L14) | — | [`observe`](FieldStop.lean#L23) · [`sharp`](FieldStop.lean#L19) |
| A1 | 1 | [`observe`](FieldStop.lean#L23) | [`split`](FieldStop.lean#L14) | [`current`](FieldStop.lean#L33) |
| A1 | 1 | [`sharp`](FieldStop.lean#L19) | [`split`](FieldStop.lean#L14) | — |
| E2 | 2 | [`current`](FieldStop.lean#L33) | [`observe`](FieldStop.lean#L23) | [`total`](FieldStop.lean#L44) |
| E2 | 3 | [`total`](FieldStop.lean#L44) | [`current`](FieldStop.lean#L33) | — |

## SchurCeiling

[Mathematical statement and assumptions](SchurAudit.md) · [Source](SchurCeiling.lean)

- **A1 · Auxiliary.** Expand the exact gap for the four-piece chain with the stated penalty and equilibrium normalization. [Four-piece model, line 1746](../Supplements/Schur/README.md?plain=1#L1746)
- **E2 · Extension.** Quantify over the penalty to obtain strict improvement and an unattained ceiling. The mesh and all eight spring stiffnesses stay fixed. [Four-piece model, line 1746](../Supplements/Schur/README.md?plain=1#L1746)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`gap_formula`](SchurCeiling.lean#L19) | — | [`better`](SchurCeiling.lean#L85) · [`construct`](SchurCeiling.lean#L55) · [`necessary`](SchurCeiling.lean#L45) |
| A1 | 0 | [`margin_iff`](SchurCeiling.lean#L34) | — | [`feasible_iff`](SchurCeiling.lean#L69) |
| A1 | 0 | [`signs`](SchurCeiling.lean#L26) | — | [`better`](SchurCeiling.lean#L85) · [`construct`](SchurCeiling.lean#L55) · [`necessary`](SchurCeiling.lean#L45) |
| E2 | 1 | [`construct`](SchurCeiling.lean#L55) | [`gap_formula`](SchurCeiling.lean#L19) · [`signs`](SchurCeiling.lean#L26) | [`feasible_iff`](SchurCeiling.lean#L69) |
| E2 | 1 | [`necessary`](SchurCeiling.lean#L45) | [`gap_formula`](SchurCeiling.lean#L19) · [`signs`](SchurCeiling.lean#L26) | [`better`](SchurCeiling.lean#L85) · [`feasible_iff`](SchurCeiling.lean#L69) |
| E2 | 2 | [`better`](SchurCeiling.lean#L85) | [`gap_formula`](SchurCeiling.lean#L19) · [`necessary`](SchurCeiling.lean#L45) · [`signs`](SchurCeiling.lean#L26) | [`optimal_strict`](SchurCeiling.lean#L100) |
| E2 | 2 | [`feasible_iff`](SchurCeiling.lean#L69) | [`construct`](SchurCeiling.lean#L55) · [`margin_iff`](SchurCeiling.lean#L34) · [`necessary`](SchurCeiling.lean#L45) | — |
| E2 | 3 | [`optimal_strict`](SchurCeiling.lean#L100) | [`better`](SchurCeiling.lean#L85) | — |

## RobinBand

[Mathematical statement and assumptions](RobinBand.md) · [Source](RobinBand.lean)

- **A1 · Auxiliary.** Order the decay constants and reduce the equal-parameter minimax calculation to the endpoints of the frequency band. [Gander (2006), PDF p. 11](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=11)
- **S2 · Source.** The zero-overlap equal-parameter result of Theorem 4.4, from the transformed reflection coefficient to the unique optimum on a finite band. [Gander (2006), PDF p. 10](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=10) · [Gander (2006), PDF p. 11](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=11)
- **E3 · Extension.** Distinguish an overlap estimate from feasibility of a target factor as the zero-overlap band expands. [Gander (2006), PDF p. 11](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=11)
- **E4 · Extension.** Add a Lipschitz budget to each scalar pass and test a common target. No interaction between modes is assumed. [Gander (2006), PDF p. 11](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=11)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`balance`](RobinBand.lean#L59) | — | [`minimizer_unique`](RobinBand.lean#L65) · [`optimal_factor`](RobinBand.lean#L78) |
| E3 | 0 | [`interval_test`](RobinBand.lean#L109) | — | [`band_possible`](RobinBand.lean#L116) |
| A1 | 0 | [`nonneg`](RobinBand.lean#L35) | — | [`minimizer_unique`](RobinBand.lean#L65) · [`robust_possible`](RobinBand.lean#L190) |
| E4 | 0 | [`one_mode`](RobinBand.lean#L147) | — | [`ModeBudget.amplitude`](ModeBudget.lean#L21) · [`robust_band`](RobinBand.lean#L172) |
| A1 | 0 | [`ordered`](RobinBand.lean#L23) | — | [`return_max`](RobinBand.lean#L38) · [`robust_band`](RobinBand.lean#L172) · [`robust_possible`](RobinBand.lean#L190) · [`uniform_overlap`](RobinBand.lean#L91) |
| A1 | 0 | [`positive`](RobinBand.lean#L19) | — | [`fourth_power`](RobinBand.lean#L86) · [`return_max`](RobinBand.lean#L38) · [`robust_band`](RobinBand.lean#L172) · [`robust_possible`](RobinBand.lean#L190) · [`uniform_overlap`](RobinBand.lean#L91) |
| A1 | 0 | [`strictly_increasing`](RobinBand.lean#L53) | — | [`minimizer_unique`](RobinBand.lean#L65) |
| A1 | 0 | [`worst_endpoint`](RobinBand.lean#L26) | — | [`return_max`](RobinBand.lean#L38) · [`robust_band`](RobinBand.lean#L172) |
| E3 | 1 | [`band_possible`](RobinBand.lean#L116) | [`interval_test`](RobinBand.lean#L109) | [`no_uniform_band`](RobinBand.lean#L129) |
| S2 | 1 | [`fourth_power`](RobinBand.lean#L86) | [`positive`](RobinBand.lean#L19) | — |
| S2 | 1 | [`minimizer_unique`](RobinBand.lean#L65) | [`balance`](RobinBand.lean#L59) · [`nonneg`](RobinBand.lean#L35) · [`strictly_increasing`](RobinBand.lean#L53) | — |
| S2 | 1 | [`optimal_factor`](RobinBand.lean#L78) | [`balance`](RobinBand.lean#L59) | — |
| A1 | 1 | [`return_max`](RobinBand.lean#L38) | [`ordered`](RobinBand.lean#L23) · [`positive`](RobinBand.lean#L19) · [`worst_endpoint`](RobinBand.lean#L26) | — |
| E4 | 1 | [`robust_band`](RobinBand.lean#L172) | [`one_mode`](RobinBand.lean#L147) · [`ordered`](RobinBand.lean#L23) · [`positive`](RobinBand.lean#L19) · [`worst_endpoint`](RobinBand.lean#L26) | [`robust_possible`](RobinBand.lean#L190) |
| E3 | 1 | [`uniform_overlap`](RobinBand.lean#L91) | [`ordered`](RobinBand.lean#L23) · [`positive`](RobinBand.lean#L19) | — |
| E3 | 2 | [`no_uniform_band`](RobinBand.lean#L129) | [`band_possible`](RobinBand.lean#L116) | — |
| E4 | 2 | [`robust_possible`](RobinBand.lean#L190) | [`nonneg`](RobinBand.lean#L35) · [`ordered`](RobinBand.lean#L23) · [`positive`](RobinBand.lean#L19) · [`robust_band`](RobinBand.lean#L172) | — |

## ModeBudget

[Mathematical statement and assumptions](ModeBudget.md) · [Source](ModeBudget.lean)

- **E1 · Extension.** Intersect closed parameter intervals for a nonempty family. A finite endpoint supplies boundedness for the infinite intersection argument. [Gander (2006), PDF p. 11](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=11) · [Convexity, Chapter 1 excerpt, PDF p. 2](https://homepages.math.uic.edu/~suk/helly.pdf#page=2)
- **T2 · Test.** Use prescribed impedances and unequal perturbation budgets to show that the exact minimizer can amplify an admissible error. [Gander (2006), PDF p. 11](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=11)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| T2 | 0 | [`budget_pos`](ModeBudget.lean#L73) | — | [`attainable`](ModeBudget.lean#L76) · [`exact_design_unsafe`](ModeBudget.lean#L95) · [`least`](ModeBudget.lean#L81) · [`unique`](ModeBudget.lean#L104) |
| T2 | 0 | [`expansion`](ModeBudget.lean#L114) | — | — |
| E1 | 0 | [`interval`](ModeBudget.lean#L28) | — | [`valid_iff`](ModeBudget.lean#L34) |
| E1 | 1 | [`amplitude`](ModeBudget.lean#L21) | [`RobinBand.one_mode`](RobinBand.lean#L147) | [`attainable`](ModeBudget.lean#L76) · [`exact_design_unsafe`](ModeBudget.lean#L95) · [`least`](ModeBudget.lean#L81) · [`valid_iff`](ModeBudget.lean#L34) |
| T2 | 2 | [`attainable`](ModeBudget.lean#L76) | [`amplitude`](ModeBudget.lean#L21) · [`budget_pos`](ModeBudget.lean#L73) | — |
| T2 | 2 | [`exact_design_unsafe`](ModeBudget.lean#L95) | [`amplitude`](ModeBudget.lean#L21) · [`budget_pos`](ModeBudget.lean#L73) | — |
| T2 | 2 | [`least`](ModeBudget.lean#L81) | [`amplitude`](ModeBudget.lean#L21) · [`budget_pos`](ModeBudget.lean#L73) | — |
| E1 | 2 | [`valid_iff`](ModeBudget.lean#L34) | [`amplitude`](ModeBudget.lean#L21) · [`interval`](ModeBudget.lean#L28) | [`shared`](ModeBudget.lean#L48) · [`unique`](ModeBudget.lean#L104) |
| E1 | 3 | [`shared`](ModeBudget.lean#L48) | [`valid_iff`](ModeBudget.lean#L34) | — |
| T2 | 3 | [`unique`](ModeBudget.lean#L104) | [`budget_pos`](ModeBudget.lean#L73) · [`valid_iff`](ModeBudget.lean#L34) | — |

## UnpairedRobin

[Mathematical statement and assumptions](UnpairedRobin.md) · [Source](UnpairedRobin.lean)

- **S1 · Source.** The single-mode inequality in the contractive band of Theorem 2 for an unrelaxed step. [Landajuela, PDF p. 5](https://arxiv.org/pdf/2606.14181v1#page=5) · [Landajuela, PDF p. 20](https://arxiv.org/pdf/2606.14181v1#page=20)
- **T2 · Test.** One mismatched pair refutes an claim that the geometric-mean default always contracts. It leaves the aligned minimax result intact. [Landajuela, PDF p. 5](https://arxiv.org/pdf/2606.14181v1#page=5) · [Landajuela, PDF p. 21](https://arxiv.org/pdf/2606.14181v1#page=21)
- **E3 · Extension.** Choose the least worst factor over all scalar pairs satisfying separate bounds. No commutation theorem is asserted. [Landajuela, PDF p. 20](https://arxiv.org/pdf/2606.14181v1#page=20)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| E3 | 0 | [`attained`](UnpairedRobin.lean#L46) | — | [`uniform`](UnpairedRobin.lean#L54) |
| S1 | 0 | [`band`](UnpairedRobin.lean#L19) | — | [`exceeds`](UnpairedRobin.lean#L28) · [`uniform`](UnpairedRobin.lean#L54) |
| E3 | 0 | [`bound`](UnpairedRobin.lean#L37) | — | [`uniform`](UnpairedRobin.lean#L54) |
| E3 | 0 | [`midpoint_value`](UnpairedRobin.lean#L65) | — | [`optimal`](UnpairedRobin.lean#L73) |
| T2 | 1 | [`exceeds`](UnpairedRobin.lean#L28) | [`band`](UnpairedRobin.lean#L19) | — |
| E3 | 1 | [`optimal`](UnpairedRobin.lean#L73) | [`midpoint_value`](UnpairedRobin.lean#L65) | — |
| E3 | 1 | [`uniform`](UnpairedRobin.lean#L54) | [`attained`](UnpairedRobin.lean#L46) · [`band`](UnpairedRobin.lean#L19) · [`bound`](UnpairedRobin.lean#L37) | — |

## PowerMean

[Mathematical statement and assumptions](PowerTests.md) · [Source](PowerMean.lean)

- **A1 · Auxiliary.** Handle the exponential weights with a ratio of Cesàro means. Use the spectral radius formula from Mathlib. The spectral-radius identification here assumes a complex Banach algebra. [Taghibakhshi et al. (NeurIPS 2022), PDF p. 5](https://proceedings.neurips.cc/paper_files/paper/2022/file/2f8928efe957139e9c0efc98f173f4be-Paper-Conference.pdf#page=5) · [Taghibakhshi et al. (ICML 2023), PDF p. 6](https://proceedings.mlr.press/v202/taghibakhshi23a/taghibakhshi23a.pdf#page=6)
- **T2 · Test.** A probability cannot strictly exceed one. The boundary value of zero failure probability must be excluded. [Taghibakhshi et al. (NeurIPS 2022), PDF p. 5](https://proceedings.neurips.cc/paper_files/paper/2022/file/2f8928efe957139e9c0efc98f173f4be-Paper-Conference.pdf#page=5) · [Taghibakhshi et al. (ICML 2023), PDF p. 6](https://proceedings.mlr.press/v202/taghibakhshi23a/taghibakhshi23a.pdf#page=6)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`asymptotic`](PowerMean.lean#L30) | — | [`softmax`](PowerMean.lean#L45) |
| A1 | 0 | [`complex`](PowerMean.lean#L49) | — | — |
| A1 | 0 | [`denominator`](PowerMean.lean#L18) | — | [`finite`](PowerMean.lean#L22) · [`PowerTest.open_good`](PowerTest.lean#L29) |
| A1 | 0 | [`power`](PowerMean.lean#L41) | — | [`softmax`](PowerMean.lean#L45) · [`PowerTest.horizon`](PowerTest.lean#L42) |
| T2 | 0 | [`zero_risk_impossible`](PowerMean.lean#L53) | — | — |
| A1 | 1 | [`finite`](PowerMean.lean#L22) | [`denominator`](PowerMean.lean#L18) | [`PowerProbe.weighted`](PowerProbe.lean#L82) |
| A1 | 1 | [`softmax`](PowerMean.lean#L45) | [`asymptotic`](PowerMean.lean#L30) · [`power`](PowerMean.lean#L41) | [`PowerTest.horizon`](PowerTest.lean#L42) |

## DenseDraws

[Mathematical statement and assumptions](PowerTests.md) · [Source](DenseDraws.lean)

- **A1 · Auxiliary.** Use independence and a positive lower probability for each nonempty open set, uniform in the draw index. A countable base gives density. [Taghibakhshi et al. (NeurIPS 2022), PDF p. 5](https://proceedings.neurips.cc/paper_files/paper/2022/file/2f8928efe957139e9c0efc98f173f4be-Paper-Conference.pdf#page=5)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`hit`](DenseDraws.lean#L17) | — | [`dense`](DenseDraws.lean#L39) |
| A1 | 1 | [`dense`](DenseDraws.lean#L39) | [`hit`](DenseDraws.lean#L17) | [`PowerTest.reliability`](PowerTest.lean#L61) |

## PowerProbe

[Mathematical statement and assumptions](PowerTests.md) · [Source](PowerProbe.lean)

- **A1 · Auxiliary.** Bound the operator norm from a metric net and use density to recover the supremum. Uniform coverage is stronger than a finite random draw. [Vershynin (first edition), PDF p. 97](https://www.math.uci.edu/~rvershyn/papers/HDP-book/HDP-1.pdf#page=97)
- **A2 · Auxiliary.** Hold the power horizon fixed while increasing the number of probes. Reuse one stream of samples for all powers. [Taghibakhshi et al. (NeurIPS 2022), PDF p. 5](https://proceedings.neurips.cc/paper_files/paper/2022/file/2f8928efe957139e9c0efc98f173f4be-Paper-Conference.pdf#page=5) · [Taghibakhshi et al. (ICML 2023), PDF p. 6](https://proceedings.mlr.press/v202/taghibakhshi23a/taghibakhshi23a.pdf#page=6)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`bounded`](PowerProbe.lean#L28) | — | [`exact_limit`](PowerProbe.lean#L63) |
| A1 | 0 | [`mono`](PowerProbe.lean#L25) | — | [`exact_limit`](PowerProbe.lean#L63) · [`net_bound`](PowerProbe.lean#L44) · [`ProbeCaps.sufficient`](ProbeCaps.lean#L71) |
| A1 | 0 | [`sampled`](PowerProbe.lean#L35) | — | [`exact_limit`](PowerProbe.lean#L63) · [`net_bound`](PowerProbe.lean#L44) · [`ProbeCaps.sufficient`](ProbeCaps.lean#L71) |
| A1 | 1 | [`exact_limit`](PowerProbe.lean#L63) | [`bounded`](PowerProbe.lean#L28) · [`mono`](PowerProbe.lean#L25) · [`sampled`](PowerProbe.lean#L35) | [`observed`](PowerProbe.lean#L78) |
| A1 | 1 | [`net_bound`](PowerProbe.lean#L44) | [`mono`](PowerProbe.lean#L25) · [`sampled`](PowerProbe.lean#L35) | — |
| A2 | 2 | [`observed`](PowerProbe.lean#L78) | [`exact_limit`](PowerProbe.lean#L63) | [`weighted`](PowerProbe.lean#L82) · [`PowerTest.horizon`](PowerTest.lean#L42) |
| A2 | 3 | [`weighted`](PowerProbe.lean#L82) | [`PowerMean.finite`](PowerMean.lean#L22) · [`observed`](PowerProbe.lean#L78) | [`PowerTest.horizon`](PowerTest.lean#L42) |

## PowerTest

[Mathematical statement and assumptions](PowerTests.md) · [Source](PowerTest.lean)

- **A1 · Auxiliary.** Build the event and identify the order of the limits before passing to probabilities. [Taghibakhshi et al. (NeurIPS 2022), PDF p. 5](https://proceedings.neurips.cc/paper_files/paper/2022/file/2f8928efe957139e9c0efc98f173f4be-Paper-Conference.pdf#page=5) · [Taghibakhshi et al. (ICML 2023), PDF p. 6](https://proceedings.mlr.press/v202/taghibakhshi23a/taghibakhshi23a.pdf#page=6)
- **E2 · Extension.** For a fixed map, control both objectives on one event with positive failure allowance. The number of probes may depend on the chosen horizon. [Taghibakhshi et al. (NeurIPS 2022), PDF p. 5](https://proceedings.neurips.cc/paper_files/paper/2022/file/2f8928efe957139e9c0efc98f173f4be-Paper-Conference.pdf#page=5) · [Taghibakhshi et al. (ICML 2023), PDF p. 6](https://proceedings.mlr.press/v202/taghibakhshi23a/taghibakhshi23a.pdf#page=6)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`cont_peak`](PowerTest.lean#L22) | — | [`open_good`](PowerTest.lean#L29) |
| A1 | 1 | [`open_good`](PowerTest.lean#L29) | [`PowerMean.denominator`](PowerMean.lean#L18) · [`cont_peak`](PowerTest.lean#L22) | [`reliability`](PowerTest.lean#L61) |
| A1 | 4 | [`horizon`](PowerTest.lean#L42) | [`PowerMean.power`](PowerMean.lean#L41) · [`PowerMean.softmax`](PowerMean.lean#L45) · [`PowerProbe.observed`](PowerProbe.lean#L78) · [`PowerProbe.weighted`](PowerProbe.lean#L82) | [`reliability`](PowerTest.lean#L61) |
| E2 | 5 | [`reliability`](PowerTest.lean#L61) | [`DenseDraws.dense`](DenseDraws.lean#L39) · [`horizon`](PowerTest.lean#L42) · [`open_good`](PowerTest.lean#L29) | [`confidence`](PowerTest.lean#L76) |
| E2 | 6 | [`confidence`](PowerTest.lean#L76) | [`reliability`](PowerTest.lean#L61) | — |

## ProbeCaps

[Mathematical statement and assumptions](ProbeCoverage.md) · [Source](ProbeCaps.lean)

- **A1 · Auxiliary.** Relate unit-vector distance and absolute inner products. Full-space coverage is required for the universal operator estimate. [Hare and Jarry-Bolduc (v1), PDF p. 3](https://arxiv.org/pdf/2004.03507v1#page=3) · [Audet, Hare and Jarry-Bolduc (v2), PDF p. 4](https://arxiv.org/pdf/2401.09609v2#page=4)
- **E2 · Extension.** Use a rank-one test for necessity and the adjoint and Cauchy–Schwarz for sufficiency. Include bounded measurement errors in the upper estimate. [Hare and Jarry-Bolduc (v1), PDF p. 3](https://arxiv.org/pdf/2004.03507v1#page=3) · [Wang, Berger and Jungers (v2), PDF p. 4](https://arxiv.org/pdf/2103.10823v2#page=4)
- **T3 · Test.** An orthogonal direction permits an arbitrary invisible rank-one response. [Audet, Hare and Jarry-Bolduc (v2), PDF p. 4](https://arxiv.org/pdf/2401.09609v2#page=4)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`ball`](ProbeCaps.lean#L20) | — | — |
| A1 | 0 | [`direction`](ProbeCaps.lean#L39) | — | [`sufficient`](ProbeCaps.lean#L71) |
| A1 | 0 | [`peak_location`](ProbeCaps.lean#L28) | — | [`invisible`](ProbeCaps.lean#L60) · [`necessary`](ProbeCaps.lean#L51) · [`noisy`](ProbeCaps.lean#L88) |
| T3 | 1 | [`invisible`](ProbeCaps.lean#L60) | [`peak_location`](ProbeCaps.lean#L28) | — |
| E2 | 1 | [`necessary`](ProbeCaps.lean#L51) | [`peak_location`](ProbeCaps.lean#L28) | [`exact_iff`](ProbeCaps.lean#L84) |
| E2 | 1 | [`sufficient`](ProbeCaps.lean#L71) | [`PowerProbe.mono`](PowerProbe.lean#L25) · [`PowerProbe.sampled`](PowerProbe.lean#L35) · [`direction`](ProbeCaps.lean#L39) | [`exact_iff`](ProbeCaps.lean#L84) · [`noisy`](ProbeCaps.lean#L88) |
| E2 | 2 | [`exact_iff`](ProbeCaps.lean#L84) | [`necessary`](ProbeCaps.lean#L51) · [`sufficient`](ProbeCaps.lean#L71) | [`ProbeSets.simultaneous`](ProbeSets.lean#L80) |
| E2 | 2 | [`noisy`](ProbeCaps.lean#L88) | [`peak_location`](ProbeCaps.lean#L28) · [`sufficient`](ProbeCaps.lean#L71) | — |

## ProbeSets

[Mathematical statement and assumptions](ProbeCoverage.md) · [Source](ProbeSets.lean)

- **E1 · Extension.** Bound the probability of missing any prescribed cell. The resulting event permits a bounded linear map to be selected after sampling. [Wang, Berger and Jungers (v2), PDF p. 4](https://arxiv.org/pdf/2103.10823v2#page=4) · [Bürgisser, Cucker and Lotz (2010, v3), PDF p. 1](https://arxiv.org/pdf/0712.2816v3#page=1)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| E1 | 0 | [`cells`](ProbeSets.lean#L63) | — | — |
| E1 | 0 | [`missed`](ProbeSets.lean#L20) | — | [`all_hit`](ProbeSets.lean#L35) |
| E1 | 1 | [`all_hit`](ProbeSets.lean#L35) | [`missed`](ProbeSets.lean#L20) | [`simultaneous`](ProbeSets.lean#L80) |
| E1 | 3 | [`simultaneous`](ProbeSets.lean#L80) | [`ProbeCaps.exact_iff`](ProbeCaps.lean#L84) · [`all_hit`](ProbeSets.lean#L35) | — |

## Elasticity

[Mathematical statement and assumptions](Elasticity.md) · [Source](Elasticity.lean)

- **S1 · Source.** Split the stiffness and load into interior and interface blocks. Assemble the two equations with a prescribed interface force. [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132)
- **A2 · Auxiliary.** Derive internal work and test every free variation. The stiffness hypothesis reduces to injectivity of the sampled strain map. [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132) · [Klawonn, Rheinbach and Widlund, PDF p. 2](https://cs.nyu.edu/media/publications/TR2007-889.pdf#page=2)
- **E3 · Extension.** Keep a nonzero load in the fixed-trace minimum. Perturb the trace at fixed interior displacement. The linear term gives the reaction at the equilibrated interior state. [Bastian, PDF p. 139](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=139) · [Bastian, PDF p. 140](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=140) · [Gander and Santugini, PDF p. 6](https://arxiv.org/pdf/1404.4698v1#page=6)
- **E4 · Extension.** Uniqueness of the transpose rule uses all algebraic variations. Both residuals have the internal-minus-external sign. [Gatzhammer, (2.211)–(2.217)](https://www5.in.tum.de/pub/Gatzhammer2014_preCICE.pdf#page=81) · [Gander and Santugini, PDF p. 6](https://arxiv.org/pdf/1404.4698v1#page=6)
- **E5 · Extension.** Pass from the condensed pair with a linear trace transfer and prescribed interface load to the two-sided spectral criterion. [Bastian, PDF p. 38](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=38) · [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132) · [Kim, PDF p. 316](https://skim.math.msstate.edu/LectureNotes/NumerPDEs_Lecture.pdf#page=316)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| S1 | 0 | [`block_stiffness`](Elasticity.lean#L70) | — | [`discrete_condensation`](Elasticity.lean#L78) |
| A2 | 0 | [`galerkin_iff`](Elasticity.lean#L43) | — | [`discrete_condensation`](Elasticity.lean#L78) · [`LegMesh.lifting`](LegMesh.lean#L90) |
| E4 | 0 | [`residual_form`](Elasticity.lean#L170) | — | [`balance_system`](Elasticity.lean#L177) · [`sweep_formula`](Elasticity.lean#L188) |
| A2 | 0 | [`stiffness_pos_iff`](Elasticity.lean#L54) | — | [`discrete_condensation`](Elasticity.lean#L78) · [`LegMesh.positive_iff`](LegMesh.lean#L83) · [`RigidPatch.constrained`](RigidPatch.lean#L99) · [`Triangulation.grounded`](Triangulation.lean#L41) |
| E4 | 0 | [`transpose_work`](Elasticity.lean#L24) | — | [`internal_work`](Elasticity.lean#L39) · [`potential_blocks`](Elasticity.lean#L104) · [`residual_work`](Elasticity.lean#L164) · [`trace_variation`](Elasticity.lean#L137) · [`transfer_iff`](Elasticity.lean#L28) · [`LegMesh.lifting`](LegMesh.lean#L90) · [`ReducedWork.loss`](ReducedWork.lean#L26) · [`Strip.bilinear`](Strip.lean#L67) |
| E5 | 1 | [`balance_system`](Elasticity.lean#L177) | [`residual_form`](Elasticity.lean#L170) | [`nonmatching_dn`](Elasticity.lean#L196) |
| S1 | 1 | [`discrete_condensation`](Elasticity.lean#L78) | [`block_stiffness`](Elasticity.lean#L70) · [`galerkin_iff`](Elasticity.lean#L43) · [`stiffness_pos_iff`](Elasticity.lean#L54) | — |
| A2 | 1 | [`internal_work`](Elasticity.lean#L39) | [`transpose_work`](Elasticity.lean#L24) | [`Triangle.element_work`](Triangle.lean#L38) · [`Triangulation.assembly`](Triangulation.lean#L25) |
| E3 | 1 | [`potential_blocks`](Elasticity.lean#L104) | [`transpose_work`](Elasticity.lean#L24) | [`loaded_gap`](Elasticity.lean#L114) · [`trace_variation`](Elasticity.lean#L137) |
| E4 | 1 | [`residual_work`](Elasticity.lean#L164) | [`transpose_work`](Elasticity.lean#L24) | — |
| E5 | 1 | [`sweep_formula`](Elasticity.lean#L188) | [`residual_form`](Elasticity.lean#L170) | [`nonmatching_dn`](Elasticity.lean#L196) |
| E4 | 1 | [`transfer_iff`](Elasticity.lean#L28) | [`transpose_work`](Elasticity.lean#L24) | [`ConsistentLoad.density_iff`](ConsistentLoad.lean#L68) |
| E3 | 2 | [`loaded_gap`](Elasticity.lean#L114) | [`potential_blocks`](Elasticity.lean#L104) | [`loaded_minimum`](Elasticity.lean#L124) · [`ReducedWork.increment`](ReducedWork.lean#L51) |
| E5 | 2 | [`nonmatching_dn`](Elasticity.lean#L196) | [`balance_system`](Elasticity.lean#L177) · [`sweep_formula`](Elasticity.lean#L188) | — |
| E3 | 2 | [`trace_variation`](Elasticity.lean#L137) | [`potential_blocks`](Elasticity.lean#L104) · [`transpose_work`](Elasticity.lean#L24) | [`ReducedWork.increment`](ReducedWork.lean#L51) |
| E3 | 3 | [`loaded_minimum`](Elasticity.lean#L124) | [`loaded_gap`](Elasticity.lean#L114) | — |

## Antiplane

[Mathematical statement and assumptions](Elasticity.md) · [Source](Antiplane.lean)

- **A1 · Auxiliary.** Apply the product rule to the virtual displacement times each component of the shear field on a closed rectangle. [Dal Corso, Shahzad and Bigoni, PDF p. 2](https://arxiv.org/pdf/1604.06275v1#page=2)
- **E2 · Extension.** Keep a body force and signed boundary terms. Use pointwise equilibrium and a common trace on the interface. [Dal Corso, Shahzad and Bigoni, PDF p. 2](https://arxiv.org/pdf/1604.06275v1#page=2) · [Gander and Santugini, PDF p. 6](https://arxiv.org/pdf/1404.4698v1#page=6)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| E2 | 0 | [`cancel_face`](Antiplane.lean#L115) | — | — |
| E2 | 0 | [`mixed_boundary`](Antiplane.lean#L78) | — | — |
| A1 | 0 | [`smooth`](Antiplane.lean#L28) | — | [`stress_work`](Antiplane.lean#L32) |
| A1 | 1 | [`stress_work`](Antiplane.lean#L32) | [`smooth`](Antiplane.lean#L28) | [`weak_form`](Antiplane.lean#L61) |
| E2 | 2 | [`weak_form`](Antiplane.lean#L61) | [`stress_work`](Antiplane.lean#L32) | [`AxialShear.equilibrium`](AxialShear.lean#L63) |

## AxialShear

[Mathematical statement and assumptions](Elasticity.md) · [Source](AxialShear.lean)

- **S1 · Source.** Reduce the infinitesimal isotropic stress tensor to two shear stresses. Both symmetric copies enter the work. [Dal Corso, Shahzad and Bigoni, PDF p. 2](https://arxiv.org/pdf/1604.06275v1#page=2)
- **A2 · Auxiliary.** Compute the shear modulus, the traction on a lateral face and the work contraction. [Dal Corso, Shahzad and Bigoni, PDF p. 2](https://arxiv.org/pdf/1604.06275v1#page=2) · [Gander and Santugini, PDF p. 6](https://arxiv.org/pdf/1404.4698v1#page=6)
- **E3 · Extension.** Combine the tensor contraction with the signed rectangle formula under regularity of both shear components. [Dal Corso, Shahzad and Bigoni, PDF p. 2](https://arxiv.org/pdf/1604.06275v1#page=2) · [Gander and Santugini, PDF p. 6](https://arxiv.org/pdf/1404.4698v1#page=6)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A2 | 0 | [`modulus`](AxialShear.lean#L23) | — | — |
| S1 | 0 | [`strain`](AxialShear.lean#L31) | — | [`contraction`](AxialShear.lean#L52) · [`isochoric`](AxialShear.lean#L36) · [`stress`](AxialShear.lean#L40) |
| S1 | 1 | [`isochoric`](AxialShear.lean#L36) | [`strain`](AxialShear.lean#L31) | [`stress`](AxialShear.lean#L40) |
| S1 | 2 | [`stress`](AxialShear.lean#L40) | [`isochoric`](AxialShear.lean#L36) · [`strain`](AxialShear.lean#L31) | [`contraction`](AxialShear.lean#L52) · [`equilibrium`](AxialShear.lean#L63) · [`traction`](AxialShear.lean#L46) |
| A2 | 3 | [`contraction`](AxialShear.lean#L52) | [`strain`](AxialShear.lean#L31) · [`stress`](AxialShear.lean#L40) | [`equilibrium`](AxialShear.lean#L63) |
| A2 | 3 | [`traction`](AxialShear.lean#L46) | [`stress`](AxialShear.lean#L40) | — |
| E3 | 4 | [`equilibrium`](AxialShear.lean#L63) | [`Antiplane.weak_form`](Antiplane.lean#L61) · [`contraction`](AxialShear.lean#L52) · [`stress`](AxialShear.lean#L40) | — |

## ReducedWork

[Mathematical statement and assumptions](Elasticity.md) · [Source](ReducedWork.lean)

- **A1 · Auxiliary.** Compute the interior response to a trace perturbation and the stiffness lost by allowing this response. [Bastian, PDF p. 140](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=140)
- **E2 · Extension.** At each perturbation re-equilibrate the interior. Differentiate the reduced potential along the trace line with the given load. [Bastian, PDF p. 140](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=140) · [Gander and Santugini, PDF p. 6](https://arxiv.org/pdf/1404.4698v1#page=6)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`shift`](ReducedWork.lean#L20) | — | [`increment`](ReducedWork.lean#L51) |
| A1 | 1 | [`loss`](ReducedWork.lean#L26) | [`Elasticity.transpose_work`](Elasticity.lean#L24) | [`increment`](ReducedWork.lean#L51) · [`relaxes`](ReducedWork.lean#L33) |
| A1 | 2 | [`relaxes`](ReducedWork.lean#L33) | [`loss`](ReducedWork.lean#L26) | — |
| E2 | 3 | [`increment`](ReducedWork.lean#L51) | [`Elasticity.loaded_gap`](Elasticity.lean#L114) · [`Elasticity.trace_variation`](Elasticity.lean#L137) · [`loss`](ReducedWork.lean#L26) · [`shift`](ReducedWork.lean#L20) | [`derivative`](ReducedWork.lean#L61) |
| E2 | 4 | [`derivative`](ReducedWork.lean#L61) | [`increment`](ReducedWork.lean#L51) | — |

## ConsistentLoad

[Mathematical statement and assumptions](Elasticity.md) · [Source](ConsistentLoad.lean)

- **A1 · Auxiliary.** Integrate affine virtual displacements against linear traction or homogeneous body loading in reference coordinates. [Gander and Santugini, PDF p. 6](https://arxiv.org/pdf/1404.4698v1#page=6)
- **E2 · Extension.** Put the two discrete pairings on the correct sides of the transpose when storing densities. [Gatzhammer, (2.211)–(2.217)](https://www5.in.tum.de/pub/Gatzhammer2014_preCICE.pdf#page=81)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`quadratic`](ConsistentLoad.lean#L14) | — | [`body`](ConsistentLoad.lean#L51) · [`edge`](ConsistentLoad.lean#L31) |
| A1 | 1 | [`body`](ConsistentLoad.lean#L51) | [`quadratic`](ConsistentLoad.lean#L14) | — |
| A1 | 1 | [`edge`](ConsistentLoad.lean#L31) | [`quadratic`](ConsistentLoad.lean#L14) | [`constant_edge`](ConsistentLoad.lean#L41) · [`StripTest.right_hand_side`](StripTest.lean#L33) |
| A1 | 2 | [`constant_edge`](ConsistentLoad.lean#L41) | [`edge`](ConsistentLoad.lean#L31) | — |
| E2 | 2 | [`density_iff`](ConsistentLoad.lean#L68) | [`Elasticity.transfer_iff`](Elasticity.lean#L28) | — |

## Triangle

[Mathematical statement and assumptions](Elasticity.md) · [Source](Triangle.lean)

- **A1 · Auxiliary.** Recover a scalar affine field and its two derivatives on an axis-aligned triangle with signed nonzero legs. [Liu, PDF p. 94](https://www3.eng.cam.ac.uk/~hemh1/theses/papers/FEM_Lecture_Notes_Liu_UC.pdf#page=94)
- **E2 · Extension.** Take scalar antiplane work. The explicit three-force formula and the constant null mode refer to one unrestrained cell. [Liu, PDF p. 94](https://www3.eng.cam.ac.uk/~hemh1/theses/papers/FEM_Lecture_Notes_Liu_UC.pdf#page=94) · [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`components`](Triangle.lean#L33) | — | [`element_work`](Triangle.lean#L38) |
| A1 | 0 | [`interpolate`](Triangle.lean#L25) | — | — |
| A1 | 0 | [`reproduce`](Triangle.lean#L29) | — | — |
| E2 | 2 | [`element_work`](Triangle.lean#L38) | [`Elasticity.internal_work`](Elasticity.lean#L39) · [`components`](Triangle.lean#L33) | [`Strip.bilinear`](Strip.lean#L67) · [`internal_force`](Triangle.lean#L45) · [`Triangulation.assembly`](Triangulation.lean#L25) |
| E2 | 3 | [`internal_force`](Triangle.lean#L45) | [`element_work`](Triangle.lean#L38) | [`floating`](Triangle.lean#L73) · [`rigid`](Triangle.lean#L56) |
| E2 | 4 | [`floating`](Triangle.lean#L73) | [`internal_force`](Triangle.lean#L45) | — |
| E2 | 4 | [`rigid`](Triangle.lean#L56) | [`internal_force`](Triangle.lean#L45) | — |

## LegMesh

[Mathematical statement and assumptions](Elasticity.md) · [Source](LegMesh.lean)

- **A1 · Auxiliary.** Use paths in an undirected graph of sampled differences. Essential variations take value zero at the common ground node. [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132)
- **E2 · Extension.** Characterize strict positivity on the free nodes of this weighted graph. Inhomogeneous essential data contribute to the load. [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`follow`](LegMesh.lean#L29) | — | [`kernel_iff`](LegMesh.lean#L38) |
| A1 | 0 | [`restricted`](LegMesh.lean#L62) | — | [`difference`](LegMesh.lean#L67) |
| A1 | 1 | [`difference`](LegMesh.lean#L67) | [`restricted`](LegMesh.lean#L62) | [`free_iff`](LegMesh.lean#L72) · [`Triangulation.assembly`](Triangulation.lean#L25) |
| A1 | 1 | [`kernel_iff`](LegMesh.lean#L38) | [`follow`](LegMesh.lean#L29) | [`positive_iff`](LegMesh.lean#L83) · [`Triangulation.grounded`](Triangulation.lean#L41) |
| E2 | 1 | [`lifting`](LegMesh.lean#L90) | [`Elasticity.galerkin_iff`](Elasticity.lean#L43) · [`Elasticity.transpose_work`](Elasticity.lean#L24) | — |
| A1 | 2 | [`free_iff`](LegMesh.lean#L72) | [`difference`](LegMesh.lean#L67) | [`positive_iff`](LegMesh.lean#L83) · [`Triangulation.grounded`](Triangulation.lean#L41) |
| E2 | 3 | [`positive_iff`](LegMesh.lean#L83) | [`Elasticity.stiffness_pos_iff`](Elasticity.lean#L54) · [`free_iff`](LegMesh.lean#L72) · [`kernel_iff`](LegMesh.lean#L38) | — |

## RigidPatch

[Mathematical statement and assumptions](Elasticity.md) · [Source](RigidPatch.lean)

- **A1 · Auxiliary.** On an affine vector field the shear term uses both cross derivatives. A rigid motion is determined by its values at two distinct points. [Liu, PDF p. 94](https://www3.eng.cam.ac.uk/~hemh1/theses/papers/FEM_Lecture_Notes_Liu_UC.pdf#page=94) · [Hong, Lee and Xu, PDF p. 3](https://arxiv.org/pdf/2207.02060#page=3)
- **E2 · Extension.** Propagate one rigid motion across a patch of affine elements. Eliminate it by fixing two distinct points. The conclusion is qualitative. [Klawonn, Rheinbach and Widlund, PDF p. 2](https://cs.nyu.edu/media/publications/TR2007-889.pdf#page=2) · [Hong, Lee and Xu, PDF p. 3](https://arxiv.org/pdf/2207.02060#page=3)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`rotation`](RigidPatch.lean#L32) | — | — |
| A1 | 0 | [`shear_kernel`](RigidPatch.lean#L23) | — | [`rigid`](RigidPatch.lean#L75) |
| A1 | 0 | [`unisolvent`](RigidPatch.lean#L40) | — | [`joint`](RigidPatch.lean#L66) · [`supported`](RigidPatch.lean#L86) |
| A1 | 1 | [`joint`](RigidPatch.lean#L66) | [`unisolvent`](RigidPatch.lean#L40) | [`rigid`](RigidPatch.lean#L75) |
| E2 | 2 | [`rigid`](RigidPatch.lean#L75) | [`joint`](RigidPatch.lean#L66) · [`shear_kernel`](RigidPatch.lean#L23) | [`supported`](RigidPatch.lean#L86) |
| E2 | 3 | [`supported`](RigidPatch.lean#L86) | [`rigid`](RigidPatch.lean#L75) · [`unisolvent`](RigidPatch.lean#L40) | [`constrained`](RigidPatch.lean#L99) |
| E2 | 4 | [`constrained`](RigidPatch.lean#L99) | [`Elasticity.stiffness_pos_iff`](Elasticity.lean#L54) · [`supported`](RigidPatch.lean#L86) | — |

## Triangulation

[Mathematical statement and assumptions](Elasticity.md) · [Source](Triangulation.lean)

- **A1 · Auxiliary.** Assemble two scalar rows per right triangle. Use the area and a positive shear modulus as weights. [Liu, PDF p. 94](https://www3.eng.cam.ac.uk/~hemh1/theses/papers/FEM_Lecture_Notes_Liu_UC.pdf#page=94) · [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132)
- **E2 · Extension.** The SPD criterion here is equivalent to a grounding condition on the graph of legs. [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`area_pos`](Triangulation.lean#L53) | — | — |
| A1 | 0 | [`metric_pos`](Triangulation.lean#L38) | — | [`grounded`](Triangulation.lean#L41) |
| A1 | 3 | [`assembly`](Triangulation.lean#L25) | [`Elasticity.internal_work`](Elasticity.lean#L39) · [`LegMesh.difference`](LegMesh.lean#L67) · [`Triangle.element_work`](Triangle.lean#L38) | [`GlobalStrip.interior_work`](GlobalStrip.lean#L28) · [`Strip.bilinear`](Strip.lean#L67) · [`Strip.equilibrium`](Strip.lean#L98) |
| E2 | 3 | [`grounded`](Triangulation.lean#L41) | [`Elasticity.stiffness_pos_iff`](Elasticity.lean#L54) · [`LegMesh.free_iff`](LegMesh.lean#L72) · [`LegMesh.kernel_iff`](LegMesh.lean#L38) · [`metric_pos`](Triangulation.lean#L38) | [`Strip.positive`](Strip.lean#L51) |

## Strip

[Mathematical statement and assumptions](Elasticity.md) · [Source](Strip.lean)

- **A1 · Auxiliary.** Fix one end of an explicit two-layer grid. Exhibit the paths to the clamped nodes and check nonzero lengths and positive weights. [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132)
- **E2 · Extension.** Compute all four bilinear contributions on the strip and identify the condensed equation used by the trace iteration. [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132) · [Bastian, PDF p. 140](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=140)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`nonzero`](Strip.lean#L41) | — | [`positive`](Strip.lean#L51) |
| A1 | 0 | [`support`](Strip.lean#L26) | — | [`positive`](Strip.lean#L51) |
| E2 | 0 | [`work`](Strip.lean#L61) | — | [`bilinear`](Strip.lean#L67) |
| A1 | 0 | [`wt_pos`](Strip.lean#L45) | — | [`positive`](Strip.lean#L51) |
| E2 | 4 | [`bilinear`](Strip.lean#L67) | [`Elasticity.transpose_work`](Elasticity.lean#L24) · [`work`](Strip.lean#L61) · [`Triangle.element_work`](Triangle.lean#L38) · [`Triangulation.assembly`](Triangulation.lean#L25) | [`GlobalStrip.interior_work`](GlobalStrip.lean#L28) · [`blocks`](Strip.lean#L76) |
| A1 | 4 | [`positive`](Strip.lean#L51) | [`nonzero`](Strip.lean#L41) · [`support`](Strip.lean#L26) · [`wt_pos`](Strip.lean#L45) · [`Triangulation.grounded`](Triangulation.lean#L41) | [`GlobalStrip.exact_field`](GlobalStrip.lean#L75) · [`GlobalStrip.recover_iff`](GlobalStrip.lean#L34) · [`equilibrium`](Strip.lean#L98) · [`interface_pos`](Strip.lean#L92) · [`StripModes.pair`](StripModes.lean#L48) |
| E2 | 5 | [`blocks`](Strip.lean#L76) | [`bilinear`](Strip.lean#L67) | [`GlobalStrip.exact_field`](GlobalStrip.lean#L75) · [`GlobalStrip.recover_iff`](GlobalStrip.lean#L34) · [`equilibrium`](Strip.lean#L98) · [`interface_pos`](Strip.lean#L92) · [`StripModes.pair`](StripModes.lean#L48) |
| E2 | 6 | [`equilibrium`](Strip.lean#L98) | [`blocks`](Strip.lean#L76) · [`positive`](Strip.lean#L51) · [`Triangulation.assembly`](Triangulation.lean#L25) | [`GlobalStrip.fixed_work`](GlobalStrip.lean#L19) |
| E2 | 6 | [`interface_pos`](Strip.lean#L92) | [`blocks`](Strip.lean#L76) · [`positive`](Strip.lean#L51) | [`StripModes.physical`](StripModes.lean#L68) |

## StripModes

[Mathematical statement and assumptions](Elasticity.md) · [Source](StripModes.lean)

- **A1 · Auxiliary.** The mean and alternating vectors are common eigenvectors of the three blocks. Eliminate the interior amplitude on each. [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132)
- **E2 · Extension.** Derive both trace stiffnesses from the mesh dimensions and the two shear moduli, then resolve the energy by mode. [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132) · [Bastian, PDF p. 140](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=140)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`block_even`](StripModes.lean#L15) | — | [`pair`](StripModes.lean#L48) |
| A1 | 0 | [`block_odd`](StripModes.lean#L19) | — | [`pair`](StripModes.lean#L48) |
| A1 | 0 | [`block_self`](StripModes.lean#L23) | — | [`pair`](StripModes.lean#L48) |
| A1 | 0 | [`eigen_response`](StripModes.lean#L27) | — | [`pair`](StripModes.lean#L48) |
| E2 | 0 | [`ends`](StripModes.lean#L97) | — | [`ModeRange.eigenvalues`](ModeRange.lean#L20) · [`ModeRange.sharp`](ModeRange.lean#L37) |
| E2 | 0 | [`expand`](StripModes.lean#L83) | — | [`spectrum`](StripModes.lean#L88) |
| E2 | 1 | [`spectrum`](StripModes.lean#L88) | [`expand`](StripModes.lean#L83) | [`ModeRange.modal_work`](ModeRange.lean#L27) · [`ModeRange.sharp`](ModeRange.lean#L37) |
| E2 | 6 | [`pair`](StripModes.lean#L48) | [`Strip.blocks`](Strip.lean#L76) · [`Strip.positive`](Strip.lean#L51) · [`block_even`](StripModes.lean#L15) · [`block_odd`](StripModes.lean#L19) · [`block_self`](StripModes.lean#L23) · [`eigen_response`](StripModes.lean#L27) | [`physical`](StripModes.lean#L68) |
| E2 | 7 | [`physical`](StripModes.lean#L68) | [`Strip.interface_pos`](Strip.lean#L92) · [`pair`](StripModes.lean#L48) | [`LayerOrder.layer_pair`](LayerOrder.lean#L52) · [`ModeRange.two_strips`](ModeRange.lean#L90) · [`StripTest.receiver_modes`](StripTest.lean#L37) · [`StripTest.sender_modes`](StripTest.lean#L43) |

## ModeRange

[Mathematical statement and assumptions](Elasticity.md) · [Source](ModeRange.lean)

- **A1 · Auxiliary.** The two trial traces witness both ends of the generalized Rayleigh interval regardless of their ordering. [Bastian, PDF p. 140](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=140)
- **E2 · Extension.** Determine the full interval for convergence from every initial trace and the best uniform factor for the two matching strips. [Kim, PDF p. 316](https://skim.math.msstate.edu/LectureNotes/NumerPDEs_Lecture.pdf#page=316) · [Bastian, PDF p. 38](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=38)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`even_ne`](ModeRange.lean#L12) | — | [`eigenvalues`](ModeRange.lean#L20) · [`sharp`](ModeRange.lean#L37) |
| A1 | 0 | [`odd_ne`](ModeRange.lean#L16) | — | [`eigenvalues`](ModeRange.lean#L20) · [`sharp`](ModeRange.lean#L37) |
| A1 | 1 | [`eigenvalues`](ModeRange.lean#L20) | [`even_ne`](ModeRange.lean#L12) · [`odd_ne`](ModeRange.lean#L16) · [`StripModes.ends`](StripModes.lean#L97) | [`LayerOrder.layer_pair`](LayerOrder.lean#L52) · [`modal_work`](ModeRange.lean#L27) · [`sharp`](ModeRange.lean#L37) |
| A1 | 2 | [`modal_work`](ModeRange.lean#L27) | [`eigenvalues`](ModeRange.lean#L20) · [`StripModes.spectrum`](StripModes.lean#L88) | [`sharp`](ModeRange.lean#L37) |
| A1 | 3 | [`sharp`](ModeRange.lean#L37) | [`eigenvalues`](ModeRange.lean#L20) · [`even_ne`](ModeRange.lean#L12) · [`modal_work`](ModeRange.lean#L27) · [`odd_ne`](ModeRange.lean#L16) · [`StripModes.ends`](StripModes.lean#L97) · [`StripModes.spectrum`](StripModes.lean#L88) | [`LayerOrder.layer_pair`](LayerOrder.lean#L52) · [`exact`](ModeRange.lean#L76) |
| E2 | 4 | [`exact`](ModeRange.lean#L76) | [`sharp`](ModeRange.lean#L37) | [`two_strips`](ModeRange.lean#L90) |
| E2 | 8 | [`two_strips`](ModeRange.lean#L90) | [`exact`](ModeRange.lean#L76) · [`StripModes.physical`](StripModes.lean#L68) | [`StripTest.interval`](StripTest.lean#L57) |

## StripTest

[Mathematical statement and assumptions](Elasticity.md) · [Source](StripTest.lean)

- **A1 · Auxiliary.** Iterate exactly on a combination of two generalized eigenvectors of the interface problem. [Bastian, PDF p. 38](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=38)
- **T2 · Test.** Reverse the layer order and apply a line force. Check the trace, sharp step, endpoint cycle and the unstable alternating mode at half relaxation. [Gander and Santugini, PDF p. 6](https://arxiv.org/pdf/1404.4698v1#page=6) · [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132) · [Kim, PDF p. 316](https://skim.math.msstate.edu/LectureNotes/NumerPDEs_Lecture.pdf#page=316)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`two_modes`](StripTest.lean#L13) | — | [`errors`](StripTest.lean#L76) |
| T2 | 2 | [`right_hand_side`](StripTest.lean#L33) | [`ConsistentLoad.edge`](ConsistentLoad.lean#L31) | — |
| T2 | 8 | [`receiver_modes`](StripTest.lean#L37) | [`StripModes.physical`](StripModes.lean#L68) | [`GlobalStrip.exact_field`](GlobalStrip.lean#L75) · [`balance`](StripTest.lean#L49) · [`errors`](StripTest.lean#L76) |
| T2 | 8 | [`sender_modes`](StripTest.lean#L43) | [`StripModes.physical`](StripModes.lean#L68) | [`GlobalStrip.exact_field`](GlobalStrip.lean#L75) · [`balance`](StripTest.lean#L49) · [`errors`](StripTest.lean#L76) |
| T2 | 9 | [`balance`](StripTest.lean#L49) | [`receiver_modes`](StripTest.lean#L37) · [`sender_modes`](StripTest.lean#L43) | [`GlobalStrip.exact_field`](GlobalStrip.lean#L75) · [`LayerOrder.switch_test`](LayerOrder.lean#L102) · [`best_step`](StripTest.lean#L64) · [`errors`](StripTest.lean#L76) |
| T2 | 9 | [`interval`](StripTest.lean#L57) | [`ModeRange.two_strips`](ModeRange.lean#L90) | [`best_step`](StripTest.lean#L64) |
| T2 | 10 | [`best_step`](StripTest.lean#L64) | [`balance`](StripTest.lean#L49) · [`interval`](StripTest.lean#L57) | — |
| T2 | 10 | [`errors`](StripTest.lean#L76) | [`balance`](StripTest.lean#L49) · [`receiver_modes`](StripTest.lean#L37) · [`sender_modes`](StripTest.lean#L43) · [`two_modes`](StripTest.lean#L13) | [`edge_cycle`](StripTest.lean#L85) · [`half_step`](StripTest.lean#L92) |
| T2 | 11 | [`edge_cycle`](StripTest.lean#L85) | [`errors`](StripTest.lean#L76) | — |
| T2 | 11 | [`half_step`](StripTest.lean#L92) | [`errors`](StripTest.lean#L76) | — |

## Receiver

[Mathematical statement and assumptions](Elasticity.md) · [Source](Receiver.lean)

- **A1 · Auxiliary.** Relate the energy quotients and establish the signs for two positive definite sides. [Na and Xu, PDF p. 10](https://arxiv.org/pdf/2212.12216#page=10)
- **E2 · Extension.** Reverse the two subdomains. Compare both optimal factors and characterize half relaxation in the corresponding energy metrics. [Na and Xu, PDF p. 10](https://arxiv.org/pdf/2212.12216#page=10) · [Kim, PDF p. 316](https://skim.math.msstate.edu/LectureNotes/NumerPDEs_Lecture.pdf#page=316)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| E2 | 0 | [`half_iff`](Receiver.lean#L96) | — | [`LayerOrder.role_effect`](LayerOrder.lean#L73) · [`reverse_half`](Receiver.lean#L108) |
| E2 | 0 | [`improvement`](Receiver.lean#L83) | — | — |
| A1 | 0 | [`work_sum`](Receiver.lean#L13) | — | [`positive_ratio`](Receiver.lean#L18) · [`switch`](Receiver.lean#L26) |
| A1 | 1 | [`positive_ratio`](Receiver.lean#L18) | [`work_sum`](Receiver.lean#L13) | [`both`](Receiver.lean#L49) · [`choices`](Receiver.lean#L62) · [`reverse_half`](Receiver.lean#L108) · [`switch`](Receiver.lean#L26) |
| E2 | 2 | [`switch`](Receiver.lean#L26) | [`positive_ratio`](Receiver.lean#L18) · [`work_sum`](Receiver.lean#L13) | [`LayerOrder.role_effect`](LayerOrder.lean#L73) · [`both`](Receiver.lean#L49) · [`choices`](Receiver.lean#L62) · [`reverse_half`](Receiver.lean#L108) |
| E2 | 3 | [`both`](Receiver.lean#L49) | [`positive_ratio`](Receiver.lean#L18) · [`switch`](Receiver.lean#L26) | — |
| E2 | 3 | [`choices`](Receiver.lean#L62) | [`positive_ratio`](Receiver.lean#L18) · [`switch`](Receiver.lean#L26) | — |
| E2 | 3 | [`reverse_half`](Receiver.lean#L108) | [`half_iff`](Receiver.lean#L96) · [`positive_ratio`](Receiver.lean#L18) · [`switch`](Receiver.lean#L26) | [`LayerOrder.role_effect`](LayerOrder.lean#L73) |

## LayerOrder

[Mathematical statement and assumptions](Elasticity.md) · [Source](LayerOrder.lean)

- **A1 · Auxiliary.** Evaluate the two modal energies for a strip and for the same strip with reversed layers. [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132) · [Na and Xu, PDF p. 10](https://arxiv.org/pdf/2212.12216#page=10)
- **E2 · Extension.** Compute the generalized endpoints for every positive aspect ratio and contrast at least one. Give the two half-step criteria. [Na and Xu, PDF p. 10](https://arxiv.org/pdf/2212.12216#page=10)
- **T3 · Test.** Use square cells with contrast five. Exchanging Neumann and Dirichlet data changes convergence at the same step. [Na and Xu, PDF p. 10](https://arxiv.org/pdf/2212.12216#page=10)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 0 | [`even_stiffness`](LayerOrder.lean#L30) | — | [`layer_pair`](LayerOrder.lean#L52) |
| A1 | 0 | [`excess_nonneg`](LayerOrder.lean#L24) | — | [`layer_pair`](LayerOrder.lean#L52) · [`role_effect`](LayerOrder.lean#L73) |
| A1 | 0 | [`ratio`](LayerOrder.lean#L43) | — | [`layer_pair`](LayerOrder.lean#L52) |
| A1 | 0 | [`shape_pos`](LayerOrder.lean#L20) | — | [`layer_pair`](LayerOrder.lean#L52) · [`odd_stiffness`](LayerOrder.lean#L34) · [`role_effect`](LayerOrder.lean#L73) |
| T3 | 0 | [`square`](LayerOrder.lean#L98) | — | [`switch_test`](LayerOrder.lean#L102) |
| A1 | 1 | [`odd_stiffness`](LayerOrder.lean#L34) | [`shape_pos`](LayerOrder.lean#L20) | [`layer_pair`](LayerOrder.lean#L52) |
| E2 | 8 | [`layer_pair`](LayerOrder.lean#L52) | [`even_stiffness`](LayerOrder.lean#L30) · [`excess_nonneg`](LayerOrder.lean#L24) · [`odd_stiffness`](LayerOrder.lean#L34) · [`ratio`](LayerOrder.lean#L43) · [`shape_pos`](LayerOrder.lean#L20) · [`ModeRange.eigenvalues`](ModeRange.lean#L20) · [`ModeRange.sharp`](ModeRange.lean#L37) · [`StripModes.physical`](StripModes.lean#L68) | [`role_effect`](LayerOrder.lean#L73) |
| E2 | 9 | [`role_effect`](LayerOrder.lean#L73) | [`excess_nonneg`](LayerOrder.lean#L24) · [`layer_pair`](LayerOrder.lean#L52) · [`shape_pos`](LayerOrder.lean#L20) · [`Receiver.half_iff`](Receiver.lean#L96) · [`Receiver.reverse_half`](Receiver.lean#L108) · [`Receiver.switch`](Receiver.lean#L26) | [`switch_test`](LayerOrder.lean#L102) |
| T3 | 10 | [`switch_test`](LayerOrder.lean#L102) | [`role_effect`](LayerOrder.lean#L73) · [`square`](LayerOrder.lean#L98) · [`StripTest.balance`](StripTest.lean#L49) | — |

## GlobalStrip

[Mathematical statement and assumptions](Elasticity.md) · [Source](GlobalStrip.lean)

- **A1 · Auxiliary.** Separate interior tests from trace tests in the four-element weak form. [Gander and Santugini, PDF p. 6](https://arxiv.org/pdf/1404.4698v1#page=6) · [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132)
- **E2 · Extension.** Combine the two sets of four element contributions under one trace load and recover both interiors. [Gander and Santugini, PDF p. 6](https://arxiv.org/pdf/1404.4698v1#page=6) · [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132)
- **T3 · Test.** Determine all six unconstrained nodal displacements from the eight element contributions. [Gander and Santugini, PDF p. 6](https://arxiv.org/pdf/1404.4698v1#page=6) · [Bastian, PDF p. 132](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132)

| Role | Depth | Theorem | Directly uses | Used directly by |
|---|---:|---|---|---|
| A1 | 5 | [`interior_work`](GlobalStrip.lean#L28) | [`Strip.bilinear`](Strip.lean#L67) · [`Triangulation.assembly`](Triangulation.lean#L25) | [`assembled`](GlobalStrip.lean#L49) · [`recover_iff`](GlobalStrip.lean#L34) |
| A1 | 6 | [`recover_iff`](GlobalStrip.lean#L34) | [`interior_work`](GlobalStrip.lean#L28) · [`Strip.blocks`](Strip.lean#L76) · [`Strip.positive`](Strip.lean#L51) | [`assembled`](GlobalStrip.lean#L49) |
| A1 | 7 | [`fixed_work`](GlobalStrip.lean#L19) | [`Strip.equilibrium`](Strip.lean#L98) | [`assembled`](GlobalStrip.lean#L49) |
| E2 | 8 | [`assembled`](GlobalStrip.lean#L49) | [`fixed_work`](GlobalStrip.lean#L19) · [`interior_work`](GlobalStrip.lean#L28) · [`recover_iff`](GlobalStrip.lean#L34) | [`exact_field`](GlobalStrip.lean#L75) |
| T3 | 10 | [`exact_field`](GlobalStrip.lean#L75) | [`assembled`](GlobalStrip.lean#L49) · [`Strip.blocks`](Strip.lean#L76) · [`Strip.positive`](Strip.lean#L51) · [`StripTest.balance`](StripTest.lean#L49) · [`StripTest.receiver_modes`](StripTest.lean#L37) · [`StripTest.sender_modes`](StripTest.lean#L43) | — |
