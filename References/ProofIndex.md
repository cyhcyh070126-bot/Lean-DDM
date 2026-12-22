# Theorem index

[Results](Companions.md) · [Full list of direct project references](companion_edges.csv) · [Export with Mathlib inputs](companion_theorems.csv)

Follow **152 direct proof references** among **144 explicit theorems** in 22 companion files. Each name opens the declaration in Lean. An empty cell means no direct neighbor in this selection. A theorem may still use definitions, generated equations, Mathlib or the main atlas. Depth counts the longest chain of selected references ending at the theorem, starting at zero.

![Selected direct dependencies for the two weighted Schwarz limits and the endpoint example.](Figures/weighted_proof.svg)

[Derivation](WeightedSchwarz.md) · [Vector map](Figures/weighted_proof.pdf?raw=1)

**Overlapping Schwarz**  [WeightedRows](#weightedrows) · [SchwarzPatch](#schwarzpatch) · [WeightedSweep](#weightedsweep) · [SchwarzRate](#schwarzrate) · [HSchwarz](#hschwarz) · [SchwarzEndpoint](#schwarzendpoint)

**Parallel rates**  [TwoPass](#twopass) · [PoissonFour](#poissonfour)

**Newton methods**  [RestrictedNewton](#restrictednewton) · [NewtonDefect](#newtondefect) · [NewtonBudget](#newtonbudget)

**Stopping and stiffness**  [FieldStop](#fieldstop) · [SchurCeiling](#schurceiling)

**Transmission**  [RobinBand](#robinband) · [ModeBudget](#modebudget) · [UnpairedRobin](#unpairedrobin)

**Sampling**  [PowerMean](#powermean) · [DenseDraws](#densedraws) · [PowerProbe](#powerprobe) · [PowerTest](#powertest) · [ProbeCaps](#probecaps) · [ProbeSets](#probesets)

## WeightedRows

[Mathematical statement and assumptions](WeightedSchwarz.md) · [Source](WeightedRows.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`maximum`](WeightedRows.lean#L61) | — | [`SchwarzPatch.shrink`](SchwarzPatch.lean#L25) · [`SchwarzRate.limit`](SchwarzRate.lean#L26) |
| 0 | [`row`](WeightedRows.lean#L68) | — | [`SchwarzPatch.estimate`](SchwarzPatch.lean#L18) |
| 0 | [`split`](WeightedRows.lean#L27) | — | [`scaling`](WeightedRows.lean#L38) |
| 1 | [`scaling`](WeightedRows.lean#L38) | [`split`](WeightedRows.lean#L27) | [`HSchwarz.full`](HSchwarz.lean#L42) |

## SchwarzPatch

[Mathematical statement and assumptions](WeightedSchwarz.md) · [Source](SchwarzPatch.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`rows`](SchwarzPatch.lean#L49) | — | [`HSchwarz.update`](HSchwarz.lean#L25) · [`SchwarzEndpoint.stationary`](SchwarzEndpoint.lean#L13) · [`exact_patch`](SchwarzPatch.lean#L82) · [`unique`](SchwarzPatch.lean#L61) |
| 1 | [`estimate`](SchwarzPatch.lean#L18) | [`WeightedRows.row`](WeightedRows.lean#L68) | [`shrink`](SchwarzPatch.lean#L25) |
| 2 | [`shrink`](SchwarzPatch.lean#L25) | [`estimate`](SchwarzPatch.lean#L18) · [`WeightedRows.maximum`](WeightedRows.lean#L61) | [`unique`](SchwarzPatch.lean#L61) · [`WeightedSweep.additive`](WeightedSweep.lean#L46) · [`WeightedSweep.visits`](WeightedSweep.lean#L14) |
| 3 | [`unique`](SchwarzPatch.lean#L61) | [`rows`](SchwarzPatch.lean#L49) · [`shrink`](SchwarzPatch.lean#L25) | [`HSchwarz.full`](HSchwarz.lean#L42) · [`HSchwarz.global_system`](HSchwarz.lean#L13) · [`SchwarzEndpoint.stationary`](SchwarzEndpoint.lean#L13) · [`exact_patch`](SchwarzPatch.lean#L82) |
| 4 | [`exact_patch`](SchwarzPatch.lean#L82) | [`rows`](SchwarzPatch.lean#L49) · [`unique`](SchwarzPatch.lean#L61) | [`HSchwarz.full`](HSchwarz.lean#L42) |

## WeightedSweep

[Mathematical statement and assumptions](WeightedSchwarz.md) · [Source](WeightedSweep.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 3 | [`additive`](WeightedSweep.lean#L46) | [`SchwarzPatch.shrink`](SchwarzPatch.lean#L25) | [`SchwarzRate.parallel_limit`](SchwarzRate.lean#L49) |
| 3 | [`visits`](WeightedSweep.lean#L14) | [`SchwarzPatch.shrink`](SchwarzPatch.lean#L25) | [`multiplicative`](WeightedSweep.lean#L36) |
| 4 | [`multiplicative`](WeightedSweep.lean#L36) | [`visits`](WeightedSweep.lean#L14) | [`SchwarzRate.successive_limit`](SchwarzRate.lean#L64) |

## SchwarzRate

[Mathematical statement and assumptions](WeightedSchwarz.md) · [Source](SchwarzRate.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`powers`](SchwarzRate.lean#L15) | — | [`limit`](SchwarzRate.lean#L26) |
| 1 | [`limit`](SchwarzRate.lean#L26) | [`powers`](SchwarzRate.lean#L15) · [`WeightedRows.maximum`](WeightedRows.lean#L61) | [`parallel_limit`](SchwarzRate.lean#L49) · [`successive_limit`](SchwarzRate.lean#L64) |
| 4 | [`parallel_limit`](SchwarzRate.lean#L49) | [`limit`](SchwarzRate.lean#L26) · [`WeightedSweep.additive`](WeightedSweep.lean#L46) | [`HSchwarz.full`](HSchwarz.lean#L42) |
| 5 | [`successive_limit`](SchwarzRate.lean#L64) | [`limit`](SchwarzRate.lean#L26) · [`WeightedSweep.multiplicative`](WeightedSweep.lean#L36) | [`HSchwarz.full`](HSchwarz.lean#L42) |

## HSchwarz

[Mathematical statement and assumptions](WeightedSchwarz.md) · [Source](HSchwarz.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`translation`](HSchwarz.lean#L19) | — | — |
| 1 | [`update`](HSchwarz.lean#L25) | [`SchwarzPatch.rows`](SchwarzPatch.lean#L49) | [`full`](HSchwarz.lean#L42) |
| 4 | [`global_system`](HSchwarz.lean#L13) | [`SchwarzPatch.unique`](SchwarzPatch.lean#L61) | [`full`](HSchwarz.lean#L42) |
| 6 | [`full`](HSchwarz.lean#L42) | [`global_system`](HSchwarz.lean#L13) · [`update`](HSchwarz.lean#L25) · [`SchwarzPatch.exact_patch`](SchwarzPatch.lean#L82) · [`SchwarzPatch.unique`](SchwarzPatch.lean#L61) · [`SchwarzRate.parallel_limit`](SchwarzRate.lean#L49) · [`SchwarzRate.successive_limit`](SchwarzRate.lean#L64) · [`WeightedRows.scaling`](WeightedRows.lean#L38) | — |

## SchwarzEndpoint

[Mathematical statement and assumptions](WeightedSchwarz.md) · [Source](SchwarzEndpoint.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`fixed`](SchwarzEndpoint.lean#L40) | — | [`obstruction`](SchwarzEndpoint.lean#L62) |
| 0 | [`stall`](SchwarzEndpoint.lean#L53) | — | [`obstruction`](SchwarzEndpoint.lean#L62) |
| 4 | [`stationary`](SchwarzEndpoint.lean#L13) | [`SchwarzPatch.rows`](SchwarzPatch.lean#L49) · [`SchwarzPatch.unique`](SchwarzPatch.lean#L61) | [`obstruction`](SchwarzEndpoint.lean#L62) |
| 5 | [`obstruction`](SchwarzEndpoint.lean#L62) | [`fixed`](SchwarzEndpoint.lean#L40) · [`stall`](SchwarzEndpoint.lean#L53) · [`stationary`](SchwarzEndpoint.lean#L13) | [`sharp`](SchwarzEndpoint.lean#L74) |
| 6 | [`sharp`](SchwarzEndpoint.lean#L74) | [`obstruction`](SchwarzEndpoint.lean#L62) | — |

## TwoPass

[Mathematical statement and assumptions](TwoPass.md) · [Source](TwoPass.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`compressed`](TwoPass.lean#L76) | — | [`squared_eigen`](TwoPass.lean#L84) |
| 0 | [`interface`](TwoPass.lean#L25) | — | [`eigen_bound`](TwoPass.lean#L32) |
| 0 | [`lower`](TwoPass.lean#L66) | — | [`PoissonFour.exact_radius`](PoissonFour.lean#L73) |
| 0 | [`pair_lower`](TwoPass.lean#L113) | — | [`PoissonFour.two_steps`](PoissonFour.lean#L92) |
| 1 | [`eigen_bound`](TwoPass.lean#L32) | [`interface`](TwoPass.lean#L25) | [`radius`](TwoPass.lean#L56) |
| 1 | [`squared_eigen`](TwoPass.lean#L84) | [`compressed`](TwoPass.lean#L76) | [`paired`](TwoPass.lean#L104) |
| 2 | [`paired`](TwoPass.lean#L104) | [`squared_eigen`](TwoPass.lean#L84) | [`PoissonFour.two_steps`](PoissonFour.lean#L92) |
| 2 | [`radius`](TwoPass.lean#L56) | [`eigen_bound`](TwoPass.lean#L32) | [`PoissonFour.exact_radius`](PoissonFour.lean#L73) |

## PoissonFour

[Mathematical statement and assumptions](TwoPass.md) · [Source](PoissonFour.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`explicit`](PoissonFour.lean#L42) | — | [`assemble`](PoissonFour.lean#L48) · [`eigen`](PoissonFour.lean#L61) |
| 0 | [`factors`](PoissonFour.lean#L53) | — | [`value`](PoissonFour.lean#L56) |
| 0 | [`inverse`](PoissonFour.lean#L20) | — | — |
| 1 | [`assemble`](PoissonFour.lean#L48) | [`explicit`](PoissonFour.lean#L42) | [`power`](PoissonFour.lean#L67) |
| 1 | [`eigen`](PoissonFour.lean#L61) | [`explicit`](PoissonFour.lean#L42) | [`exact_radius`](PoissonFour.lean#L73) · [`power`](PoissonFour.lean#L67) · [`two_steps`](PoissonFour.lean#L92) |
| 1 | [`value`](PoissonFour.lean#L56) | [`factors`](PoissonFour.lean#L53) | [`exact_radius`](PoissonFour.lean#L73) · [`one_step`](PoissonFour.lean#L88) · [`two_steps`](PoissonFour.lean#L92) |
| 2 | [`power`](PoissonFour.lean#L67) | [`assemble`](PoissonFour.lean#L48) · [`eigen`](PoissonFour.lean#L61) | — |
| 3 | [`exact_radius`](PoissonFour.lean#L73) | [`eigen`](PoissonFour.lean#L61) · [`value`](PoissonFour.lean#L56) · [`TwoPass.lower`](TwoPass.lean#L66) · [`TwoPass.radius`](TwoPass.lean#L56) | [`one_step`](PoissonFour.lean#L88) |
| 3 | [`two_steps`](PoissonFour.lean#L92) | [`eigen`](PoissonFour.lean#L61) · [`value`](PoissonFour.lean#L56) · [`TwoPass.pair_lower`](TwoPass.lean#L113) · [`TwoPass.paired`](TwoPass.lean#L104) | — |
| 4 | [`one_step`](PoissonFour.lean#L88) | [`exact_radius`](PoissonFour.lean#L73) · [`value`](PoissonFour.lean#L56) | — |

## RestrictedNewton

[Mathematical statement and assumptions](RestrictedNewton.md) · [Source](RestrictedNewton.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`commute`](RestrictedNewton.lean#L39) | — | [`NewtonDefect.restricted_residual`](NewtonDefect.lean#L48) · [`correction`](RestrictedNewton.lean#L47) · [`inverse_commutes`](RestrictedNewton.lean#L73) |
| 0 | [`fiber_iff`](RestrictedNewton.lean#L27) | — | — |
| 0 | [`reduced_derivative`](RestrictedNewton.lean#L35) | — | — |
| 1 | [`correction`](RestrictedNewton.lean#L47) | [`commute`](RestrictedNewton.lean#L39) | [`iterates`](RestrictedNewton.lean#L56) |
| 1 | [`inverse_commutes`](RestrictedNewton.lean#L73) | [`commute`](RestrictedNewton.lean#L39) | — |
| 2 | [`iterates`](RestrictedNewton.lean#L56) | [`correction`](RestrictedNewton.lean#L47) | [`newton_steps`](RestrictedNewton.lean#L82) |
| 3 | [`newton_steps`](RestrictedNewton.lean#L82) | [`iterates`](RestrictedNewton.lean#L56) | — |

## NewtonDefect

[Mathematical statement and assumptions](RestrictedNewton.md) · [Source](NewtonDefect.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`identity`](NewtonDefect.lean#L23) | — | [`norm_budget`](NewtonDefect.lean#L30) · [`restricted_residual`](NewtonDefect.lean#L48) |
| 0 | [`point_agreement_insufficient`](NewtonDefect.lean#L70) | — | — |
| 1 | [`norm_budget`](NewtonDefect.lean#L30) | [`identity`](NewtonDefect.lean#L23) | [`bound`](NewtonDefect.lean#L40) |
| 1 | [`restricted_residual`](NewtonDefect.lean#L48) | [`identity`](NewtonDefect.lean#L23) · [`RestrictedNewton.commute`](RestrictedNewton.lean#L39) | [`NewtonBudget.forcing`](NewtonBudget.lean#L17) · [`matched_bound`](NewtonDefect.lean#L62) · [`matching_iff`](NewtonDefect.lean#L54) |
| 2 | [`bound`](NewtonDefect.lean#L40) | [`norm_budget`](NewtonDefect.lean#L30) | — |
| 2 | [`matched_bound`](NewtonDefect.lean#L62) | [`restricted_residual`](NewtonDefect.lean#L48) | — |
| 2 | [`matching_iff`](NewtonDefect.lean#L54) | [`restricted_residual`](NewtonDefect.lean#L48) | — |

## NewtonBudget

[Mathematical statement and assumptions](RestrictedNewton.md) · [Source](NewtonBudget.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`attain`](NewtonBudget.lean#L30) | — | [`sharp`](NewtonBudget.lean#L40) |
| 0 | [`transport`](NewtonBudget.lean#L47) | — | [`trajectory`](NewtonBudget.lean#L54) |
| 1 | [`sharp`](NewtonBudget.lean#L40) | [`attain`](NewtonBudget.lean#L30) | — |
| 1 | [`trajectory`](NewtonBudget.lean#L54) | [`transport`](NewtonBudget.lean#L47) | [`invariant`](NewtonBudget.lean#L69) |
| 2 | [`forcing`](NewtonBudget.lean#L17) | [`NewtonDefect.restricted_residual`](NewtonDefect.lean#L48) | [`invariant`](NewtonBudget.lean#L69) |
| 3 | [`invariant`](NewtonBudget.lean#L69) | [`forcing`](NewtonBudget.lean#L17) · [`trajectory`](NewtonBudget.lean#L54) | — |

## FieldStop

[Mathematical statement and assumptions](FieldStop.md) · [Source](FieldStop.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`small_mass`](FieldStop.lean#L59) | — | — |
| 0 | [`split`](FieldStop.lean#L14) | — | [`observe`](FieldStop.lean#L23) · [`sharp`](FieldStop.lean#L19) |
| 1 | [`observe`](FieldStop.lean#L23) | [`split`](FieldStop.lean#L14) | [`current`](FieldStop.lean#L33) |
| 1 | [`sharp`](FieldStop.lean#L19) | [`split`](FieldStop.lean#L14) | — |
| 2 | [`current`](FieldStop.lean#L33) | [`observe`](FieldStop.lean#L23) | [`total`](FieldStop.lean#L44) |
| 3 | [`total`](FieldStop.lean#L44) | [`current`](FieldStop.lean#L33) | — |

## SchurCeiling

[Mathematical statement and assumptions](SchurAudit.md) · [Source](SchurCeiling.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`gap_formula`](SchurCeiling.lean#L19) | — | [`better`](SchurCeiling.lean#L85) · [`construct`](SchurCeiling.lean#L55) · [`necessary`](SchurCeiling.lean#L45) |
| 0 | [`margin_iff`](SchurCeiling.lean#L34) | — | [`feasible_iff`](SchurCeiling.lean#L69) |
| 0 | [`signs`](SchurCeiling.lean#L26) | — | [`better`](SchurCeiling.lean#L85) · [`construct`](SchurCeiling.lean#L55) · [`necessary`](SchurCeiling.lean#L45) |
| 1 | [`construct`](SchurCeiling.lean#L55) | [`gap_formula`](SchurCeiling.lean#L19) · [`signs`](SchurCeiling.lean#L26) | [`feasible_iff`](SchurCeiling.lean#L69) |
| 1 | [`necessary`](SchurCeiling.lean#L45) | [`gap_formula`](SchurCeiling.lean#L19) · [`signs`](SchurCeiling.lean#L26) | [`better`](SchurCeiling.lean#L85) · [`feasible_iff`](SchurCeiling.lean#L69) |
| 2 | [`better`](SchurCeiling.lean#L85) | [`gap_formula`](SchurCeiling.lean#L19) · [`necessary`](SchurCeiling.lean#L45) · [`signs`](SchurCeiling.lean#L26) | [`optimal_strict`](SchurCeiling.lean#L100) |
| 2 | [`feasible_iff`](SchurCeiling.lean#L69) | [`construct`](SchurCeiling.lean#L55) · [`margin_iff`](SchurCeiling.lean#L34) · [`necessary`](SchurCeiling.lean#L45) | — |
| 3 | [`optimal_strict`](SchurCeiling.lean#L100) | [`better`](SchurCeiling.lean#L85) | — |

## RobinBand

[Mathematical statement and assumptions](RobinBand.md) · [Source](RobinBand.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`balance`](RobinBand.lean#L59) | — | [`minimizer_unique`](RobinBand.lean#L65) · [`optimal_factor`](RobinBand.lean#L78) |
| 0 | [`interval_test`](RobinBand.lean#L109) | — | [`band_possible`](RobinBand.lean#L116) |
| 0 | [`nonneg`](RobinBand.lean#L35) | — | [`minimizer_unique`](RobinBand.lean#L65) · [`robust_possible`](RobinBand.lean#L190) |
| 0 | [`one_mode`](RobinBand.lean#L147) | — | [`ModeBudget.amplitude`](ModeBudget.lean#L21) · [`robust_band`](RobinBand.lean#L172) |
| 0 | [`ordered`](RobinBand.lean#L23) | — | [`return_max`](RobinBand.lean#L38) · [`robust_band`](RobinBand.lean#L172) · [`robust_possible`](RobinBand.lean#L190) · [`uniform_overlap`](RobinBand.lean#L91) |
| 0 | [`positive`](RobinBand.lean#L19) | — | [`fourth_power`](RobinBand.lean#L86) · [`return_max`](RobinBand.lean#L38) · [`robust_band`](RobinBand.lean#L172) · [`robust_possible`](RobinBand.lean#L190) · [`uniform_overlap`](RobinBand.lean#L91) |
| 0 | [`strictly_increasing`](RobinBand.lean#L53) | — | [`minimizer_unique`](RobinBand.lean#L65) |
| 0 | [`worst_endpoint`](RobinBand.lean#L26) | — | [`return_max`](RobinBand.lean#L38) · [`robust_band`](RobinBand.lean#L172) |
| 1 | [`band_possible`](RobinBand.lean#L116) | [`interval_test`](RobinBand.lean#L109) | [`no_uniform_band`](RobinBand.lean#L129) |
| 1 | [`fourth_power`](RobinBand.lean#L86) | [`positive`](RobinBand.lean#L19) | — |
| 1 | [`minimizer_unique`](RobinBand.lean#L65) | [`balance`](RobinBand.lean#L59) · [`nonneg`](RobinBand.lean#L35) · [`strictly_increasing`](RobinBand.lean#L53) | — |
| 1 | [`optimal_factor`](RobinBand.lean#L78) | [`balance`](RobinBand.lean#L59) | — |
| 1 | [`return_max`](RobinBand.lean#L38) | [`ordered`](RobinBand.lean#L23) · [`positive`](RobinBand.lean#L19) · [`worst_endpoint`](RobinBand.lean#L26) | — |
| 1 | [`robust_band`](RobinBand.lean#L172) | [`one_mode`](RobinBand.lean#L147) · [`ordered`](RobinBand.lean#L23) · [`positive`](RobinBand.lean#L19) · [`worst_endpoint`](RobinBand.lean#L26) | [`robust_possible`](RobinBand.lean#L190) |
| 1 | [`uniform_overlap`](RobinBand.lean#L91) | [`ordered`](RobinBand.lean#L23) · [`positive`](RobinBand.lean#L19) | — |
| 2 | [`no_uniform_band`](RobinBand.lean#L129) | [`band_possible`](RobinBand.lean#L116) | — |
| 2 | [`robust_possible`](RobinBand.lean#L190) | [`nonneg`](RobinBand.lean#L35) · [`ordered`](RobinBand.lean#L23) · [`positive`](RobinBand.lean#L19) · [`robust_band`](RobinBand.lean#L172) | — |

## ModeBudget

[Mathematical statement and assumptions](ModeBudget.md) · [Source](ModeBudget.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`budget_pos`](ModeBudget.lean#L73) | — | [`attainable`](ModeBudget.lean#L76) · [`exact_design_unsafe`](ModeBudget.lean#L95) · [`least`](ModeBudget.lean#L81) · [`unique`](ModeBudget.lean#L104) |
| 0 | [`expansion`](ModeBudget.lean#L114) | — | — |
| 0 | [`interval`](ModeBudget.lean#L28) | — | [`valid_iff`](ModeBudget.lean#L34) |
| 1 | [`amplitude`](ModeBudget.lean#L21) | [`RobinBand.one_mode`](RobinBand.lean#L147) | [`attainable`](ModeBudget.lean#L76) · [`exact_design_unsafe`](ModeBudget.lean#L95) · [`least`](ModeBudget.lean#L81) · [`valid_iff`](ModeBudget.lean#L34) |
| 2 | [`attainable`](ModeBudget.lean#L76) | [`amplitude`](ModeBudget.lean#L21) · [`budget_pos`](ModeBudget.lean#L73) | — |
| 2 | [`exact_design_unsafe`](ModeBudget.lean#L95) | [`amplitude`](ModeBudget.lean#L21) · [`budget_pos`](ModeBudget.lean#L73) | — |
| 2 | [`least`](ModeBudget.lean#L81) | [`amplitude`](ModeBudget.lean#L21) · [`budget_pos`](ModeBudget.lean#L73) | — |
| 2 | [`valid_iff`](ModeBudget.lean#L34) | [`amplitude`](ModeBudget.lean#L21) · [`interval`](ModeBudget.lean#L28) | [`shared`](ModeBudget.lean#L48) · [`unique`](ModeBudget.lean#L104) |
| 3 | [`shared`](ModeBudget.lean#L48) | [`valid_iff`](ModeBudget.lean#L34) | — |
| 3 | [`unique`](ModeBudget.lean#L104) | [`budget_pos`](ModeBudget.lean#L73) · [`valid_iff`](ModeBudget.lean#L34) | — |

## UnpairedRobin

[Mathematical statement and assumptions](UnpairedRobin.md) · [Source](UnpairedRobin.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`attained`](UnpairedRobin.lean#L46) | — | [`uniform`](UnpairedRobin.lean#L54) |
| 0 | [`band`](UnpairedRobin.lean#L19) | — | [`exceeds`](UnpairedRobin.lean#L28) · [`uniform`](UnpairedRobin.lean#L54) |
| 0 | [`bound`](UnpairedRobin.lean#L37) | — | [`uniform`](UnpairedRobin.lean#L54) |
| 0 | [`midpoint_value`](UnpairedRobin.lean#L65) | — | [`optimal`](UnpairedRobin.lean#L73) |
| 1 | [`exceeds`](UnpairedRobin.lean#L28) | [`band`](UnpairedRobin.lean#L19) | — |
| 1 | [`optimal`](UnpairedRobin.lean#L73) | [`midpoint_value`](UnpairedRobin.lean#L65) | — |
| 1 | [`uniform`](UnpairedRobin.lean#L54) | [`attained`](UnpairedRobin.lean#L46) · [`band`](UnpairedRobin.lean#L19) · [`bound`](UnpairedRobin.lean#L37) | — |

## PowerMean

[Mathematical statement and assumptions](PowerTests.md) · [Source](PowerMean.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`asymptotic`](PowerMean.lean#L30) | — | [`softmax`](PowerMean.lean#L45) |
| 0 | [`complex`](PowerMean.lean#L49) | — | — |
| 0 | [`denominator`](PowerMean.lean#L18) | — | [`finite`](PowerMean.lean#L22) · [`PowerTest.open_good`](PowerTest.lean#L29) |
| 0 | [`power`](PowerMean.lean#L41) | — | [`softmax`](PowerMean.lean#L45) · [`PowerTest.horizon`](PowerTest.lean#L42) |
| 0 | [`zero_risk_impossible`](PowerMean.lean#L53) | — | — |
| 1 | [`finite`](PowerMean.lean#L22) | [`denominator`](PowerMean.lean#L18) | [`PowerProbe.weighted`](PowerProbe.lean#L82) |
| 1 | [`softmax`](PowerMean.lean#L45) | [`asymptotic`](PowerMean.lean#L30) · [`power`](PowerMean.lean#L41) | [`PowerTest.horizon`](PowerTest.lean#L42) |

## DenseDraws

[Mathematical statement and assumptions](PowerTests.md) · [Source](DenseDraws.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`hit`](DenseDraws.lean#L17) | — | [`dense`](DenseDraws.lean#L39) |
| 1 | [`dense`](DenseDraws.lean#L39) | [`hit`](DenseDraws.lean#L17) | [`PowerTest.reliability`](PowerTest.lean#L61) |

## PowerProbe

[Mathematical statement and assumptions](PowerTests.md) · [Source](PowerProbe.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`bounded`](PowerProbe.lean#L28) | — | [`exact_limit`](PowerProbe.lean#L63) |
| 0 | [`mono`](PowerProbe.lean#L25) | — | [`exact_limit`](PowerProbe.lean#L63) · [`net_bound`](PowerProbe.lean#L44) · [`ProbeCaps.sufficient`](ProbeCaps.lean#L71) |
| 0 | [`sampled`](PowerProbe.lean#L35) | — | [`exact_limit`](PowerProbe.lean#L63) · [`net_bound`](PowerProbe.lean#L44) · [`ProbeCaps.sufficient`](ProbeCaps.lean#L71) |
| 1 | [`exact_limit`](PowerProbe.lean#L63) | [`bounded`](PowerProbe.lean#L28) · [`mono`](PowerProbe.lean#L25) · [`sampled`](PowerProbe.lean#L35) | [`observed`](PowerProbe.lean#L78) |
| 1 | [`net_bound`](PowerProbe.lean#L44) | [`mono`](PowerProbe.lean#L25) · [`sampled`](PowerProbe.lean#L35) | — |
| 2 | [`observed`](PowerProbe.lean#L78) | [`exact_limit`](PowerProbe.lean#L63) | [`weighted`](PowerProbe.lean#L82) · [`PowerTest.horizon`](PowerTest.lean#L42) |
| 3 | [`weighted`](PowerProbe.lean#L82) | [`PowerMean.finite`](PowerMean.lean#L22) · [`observed`](PowerProbe.lean#L78) | [`PowerTest.horizon`](PowerTest.lean#L42) |

## PowerTest

[Mathematical statement and assumptions](PowerTests.md) · [Source](PowerTest.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`cont_peak`](PowerTest.lean#L22) | — | [`open_good`](PowerTest.lean#L29) |
| 1 | [`open_good`](PowerTest.lean#L29) | [`PowerMean.denominator`](PowerMean.lean#L18) · [`cont_peak`](PowerTest.lean#L22) | [`reliability`](PowerTest.lean#L61) |
| 4 | [`horizon`](PowerTest.lean#L42) | [`PowerMean.power`](PowerMean.lean#L41) · [`PowerMean.softmax`](PowerMean.lean#L45) · [`PowerProbe.observed`](PowerProbe.lean#L78) · [`PowerProbe.weighted`](PowerProbe.lean#L82) | [`reliability`](PowerTest.lean#L61) |
| 5 | [`reliability`](PowerTest.lean#L61) | [`DenseDraws.dense`](DenseDraws.lean#L39) · [`horizon`](PowerTest.lean#L42) · [`open_good`](PowerTest.lean#L29) | [`confidence`](PowerTest.lean#L76) |
| 6 | [`confidence`](PowerTest.lean#L76) | [`reliability`](PowerTest.lean#L61) | — |

## ProbeCaps

[Mathematical statement and assumptions](ProbeCoverage.md) · [Source](ProbeCaps.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`ball`](ProbeCaps.lean#L20) | — | — |
| 0 | [`direction`](ProbeCaps.lean#L39) | — | [`sufficient`](ProbeCaps.lean#L71) |
| 0 | [`peak_location`](ProbeCaps.lean#L28) | — | [`invisible`](ProbeCaps.lean#L60) · [`necessary`](ProbeCaps.lean#L51) · [`noisy`](ProbeCaps.lean#L88) |
| 1 | [`invisible`](ProbeCaps.lean#L60) | [`peak_location`](ProbeCaps.lean#L28) | — |
| 1 | [`necessary`](ProbeCaps.lean#L51) | [`peak_location`](ProbeCaps.lean#L28) | [`exact_iff`](ProbeCaps.lean#L84) |
| 1 | [`sufficient`](ProbeCaps.lean#L71) | [`PowerProbe.mono`](PowerProbe.lean#L25) · [`PowerProbe.sampled`](PowerProbe.lean#L35) · [`direction`](ProbeCaps.lean#L39) | [`exact_iff`](ProbeCaps.lean#L84) · [`noisy`](ProbeCaps.lean#L88) |
| 2 | [`exact_iff`](ProbeCaps.lean#L84) | [`necessary`](ProbeCaps.lean#L51) · [`sufficient`](ProbeCaps.lean#L71) | [`ProbeSets.simultaneous`](ProbeSets.lean#L80) |
| 2 | [`noisy`](ProbeCaps.lean#L88) | [`peak_location`](ProbeCaps.lean#L28) · [`sufficient`](ProbeCaps.lean#L71) | — |

## ProbeSets

[Mathematical statement and assumptions](ProbeCoverage.md) · [Source](ProbeSets.lean)

| Depth | Theorem | Directly uses | Used directly by |
|---:|---|---|---|
| 0 | [`cells`](ProbeSets.lean#L63) | — | — |
| 0 | [`missed`](ProbeSets.lean#L20) | — | [`all_hit`](ProbeSets.lean#L35) |
| 1 | [`all_hit`](ProbeSets.lean#L35) | [`missed`](ProbeSets.lean#L20) | [`simultaneous`](ProbeSets.lean#L80) |
| 3 | [`simultaneous`](ProbeSets.lean#L80) | [`ProbeCaps.exact_iff`](ProbeCaps.lean#L84) · [`all_hit`](ProbeSets.lean#L35) | — |
