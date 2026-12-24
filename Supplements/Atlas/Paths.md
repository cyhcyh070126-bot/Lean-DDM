# Paths through Lean proof terms

[Mathematical guide](README.md) · [Variable sweeps](VariableSweep.md) · [Krylov transfer](Transfer.md) · [Dependency table](dependencies.csv)

Read left to right, from prerequisite to result. Each arrow records a constant used in the next declaration's body. Breadth-first search selects one shortest path per query. For generated constants without a source range, the link in parentheses opens the enclosing declaration when identifiable or the module start. The `GridPatches` links open the original `Patches` block in [the proof companion](../../docs/Proofs.md).

## Departure from the reference field at small loads

- [`SmallLoad.excess_bound`](../../Supplements/Atlas/SmallLoad.lean#L14) → [`SmallLoad.cubic`](../../Supplements/Atlas/SmallLoad.lean#L27) → [`SmallLoad.interior_cubic`](../../Supplements/Atlas/SmallLoad.lean#L71)
- [`SmallLoad.local_bound`](../../Supplements/Atlas/SmallLoad.lean#L55) → [`SmallLoad.interior_cubic`](../../Supplements/Atlas/SmallLoad.lean#L71)
- [`NonlinearLift.residual_bounds`](../../Supplements/Atlas/NonlinearLift.lean#L78) → [`SmallLoad.load_cubic`](../../Supplements/Atlas/SmallLoad.lean#L85)
- [`NonlinearLift.sector`](../../Supplements/Atlas/NonlinearLift.lean#L14) → [`NonlinearLift.component`](../../Supplements/Atlas/NonlinearLift.lean#L27) → [`NonlinearLift.material_control`](../../Supplements/Atlas/NonlinearLift.lean#L46) → [`SmallLoad.load_cubic`](../../Supplements/Atlas/SmallLoad.lean#L85)

## Nonlinear material, interior solves and first stopping index

- [`NonlinearLift.sector`](../../Supplements/Atlas/NonlinearLift.lean#L14) → [`NonlinearLift.component`](../../Supplements/Atlas/NonlinearLift.lean#L27) → [`NonlinearLift.material_control`](../../Supplements/Atlas/NonlinearLift.lean#L46) → [`NonlinearLift.nonlinear_solve`](../../Supplements/Atlas/NonlinearLift.lean#L261)
- [`NonlinearLift.material_control`](../../Supplements/Atlas/NonlinearLift.lean#L46) → [`NonlinearLift.nonlinear_solve`](../../Supplements/Atlas/NonlinearLift.lean#L261)
- [`NonlinearLift.equilibrium`](../../Supplements/Atlas/NonlinearLift.lean#L162) → [`NonlinearLift.nonlinear_solve`](../../Supplements/Atlas/NonlinearLift.lean#L261)
- [`NonlinearLift.fallback`](../../Supplements/Atlas/NonlinearLift.lean#L175) → [`NonlinearLift.nonlinear_solve`](../../Supplements/Atlas/NonlinearLift.lean#L261)
- [`NonlinearLift.first_stop`](../../Supplements/Atlas/NonlinearLift.lean#L243) → [`NonlinearLift.nonlinear_solve`](../../Supplements/Atlas/NonlinearLift.lean#L261)
- [`NonlinearLift.residual_bounds`](../../Supplements/Atlas/NonlinearLift.lean#L78) → [`NonlinearLift.first_stop`](../../Supplements/Atlas/NonlinearLift.lean#L243)
- [`Projection.energy`](../../DDM/Projection.lean#L64) → [`NonlinearLift.decrease`](../../Supplements/Atlas/NonlinearLift.lean#L111) → [`NonlinearLift.convergence`](../../Supplements/Atlas/NonlinearLift.lean#L208) → [`NonlinearLift.first_stop`](../../Supplements/Atlas/NonlinearLift.lean#L243)
- [`Error.exact_limit`](../../DDM/Error.lean#L30) → [`NonlinearLift.convergence`](../../Supplements/Atlas/NonlinearLift.lean#L208) → [`NonlinearLift.first_stop`](../../Supplements/Atlas/NonlinearLift.lean#L243)

## Admissible increments

- [`IncrementTest.implies_linear`](../../Supplements/Atlas/IncrementTest.lean#L83) → [`IncrementTest.Example.more_calls`](../../Supplements/Atlas/IncrementTest.lean#L190)
- [`IncrementTest.Example.conditions`](../../Supplements/Atlas/IncrementTest.lean#L160) → [`IncrementTest.Example.more_calls`](../../Supplements/Atlas/IncrementTest.lean#L190)
- [`IncrementTest.square`](../../Supplements/Atlas/IncrementTest.lean#L17) → [`IncrementTest.attained`](../../Supplements/Atlas/IncrementTest.lean#L33) → [`IncrementTest.feasible_iff`](../../Supplements/Atlas/IncrementTest.lean#L62)
- [`IncrementTest.attained`](../../Supplements/Atlas/IncrementTest.lean#L33) → [`IncrementTest.feasible_iff`](../../Supplements/Atlas/IncrementTest.lean#L62) → [`IncrementTest.implies_linear`](../../Supplements/Atlas/IncrementTest.lean#L83)
- [`IncrementTest.linear_safe`](../../Supplements/Atlas/IncrementTest.lean#L90) → [`IncrementTest.guarded_spec`](../../Supplements/Atlas/IncrementTest.lean#L112) → [`IncrementTest.linear_stopping`](../../Supplements/Atlas/IncrementTest.lean#L121)
- [`HistoryGuard.decrease`](../../Supplements/Atlas/HistoryGuard.lean#L65) → [`HistoryGuard.score_limit`](../../Supplements/Atlas/HistoryGuard.lean#L78) → [`IncrementTest.linear_stopping`](../../Supplements/Atlas/IncrementTest.lean#L121)
- [`MatrixEnergy.energy_step`](../../DDM/MatrixEnergy.lean#L83) → [`MatrixEnergy.accepted_step`](../../DDM/MatrixEnergy.lean#L156) → [`MatrixEnergy.converge`](../../DDM/MatrixEnergy.lean#L166) → [`IncrementTest.linear_stopping`](../../Supplements/Atlas/IncrementTest.lean#L121)

## Exact samples and a computed stopping score

- [`HistoryGuard.sample_valid`](../../Supplements/Atlas/HistoryGuard.lean#L22) → [`HistoryGuard.converges_and_stops`](../../Supplements/Atlas/HistoryGuard.lean#L101)
- [`Refresh.dominates`](../../DDM/Refresh.lean#L35) → [`Refresh.transition`](../../DDM/Refresh.lean#L76) → [`HistoryGuard.converges_and_stops`](../../Supplements/Atlas/HistoryGuard.lean#L101)
- [`MatrixEnergy.energy_step`](../../DDM/MatrixEnergy.lean#L83) → [`MatrixEnergy.accepted_step`](../../DDM/MatrixEnergy.lean#L156) → [`MatrixEnergy.converge`](../../DDM/MatrixEnergy.lean#L166) → [`HistoryGuard.converges_and_stops`](../../Supplements/Atlas/HistoryGuard.lean#L101)
- [`HistoryGuard.decrease`](../../Supplements/Atlas/HistoryGuard.lean#L65) → [`HistoryGuard.score_limit`](../../Supplements/Atlas/HistoryGuard.lean#L78) → [`HistoryGuard.converges_and_stops`](../../Supplements/Atlas/HistoryGuard.lean#L101)
- [`MatrixEnergy.reference_bound`](../../DDM/MatrixEnergy.lean#L53) → [`MatrixEnergy.compare`](../../DDM/MatrixEnergy.lean#L64) → [`HistoryGuard.error_bound`](../../Supplements/Atlas/HistoryGuard.lean#L57) → [`HistoryGuard.converges_and_stops`](../../Supplements/Atlas/HistoryGuard.lean#L101)

## Harmonic functions and overlap

- [`Dirichlet.well_posed`](../../DDM/Dirichlet.lean#L85) → [`Rectangle.end_to_end`](../../DDM/Rectangle.lean#L96)
- [`Maximum.compare_abs`](../../DDM/Maximum.lean#L120) → [`Strips.from_right`](../../DDM/Strips.lean#L22) → [`Strips.both`](../../DDM/Strips.lean#L83) → [`Rectangle.end_to_end`](../../DDM/Rectangle.lean#L96)
- [`Disk.analytic`](../../docs/Proofs.md?plain=1#L3442) → [`DiskSquare.representation`](../../docs/Proofs.md?plain=1#L4327) → [`DiskSquare.regularity`](../../docs/Proofs.md?plain=1#L4382) → [`DiskSquare.classical`](../../docs/Proofs.md?plain=1#L4411)
- [`DiskSquare.contraction`](../../docs/Proofs.md?plain=1#L3770) → [`DiskSquare.exists_fixed`](../../docs/Proofs.md?plain=1#L3825) → [`DiskSquare.build`](../../docs/Proofs.md?plain=1#L4217) → [`DiskSquare.dirichlet`](../../docs/Proofs.md?plain=1#L4234) → [`DiskSquare.classical`](../../docs/Proofs.md?plain=1#L4411)
- [`Error.tube`](../../DDM/Error.lean#L19) → [`DiskSquare.radius_tail`](../../docs/Proofs.md?plain=1#L4640) → [`DiskSquare.radius_limit`](../../docs/Proofs.md?plain=1#L4650) → [`DiskSquare.inexact_uniform`](../../docs/Proofs.md?plain=1#L4691)
- [`Chain.decompose`](../../docs/Proofs.md?plain=1#L6840) → [`Chain.sums`](../../docs/Proofs.md?plain=1#L6865) → [`Chain.first_trace`](../../docs/Proofs.md?plain=1#L7359) → [`Chain.sweep_values`](../../docs/Proofs.md?plain=1#L7371) → [`Chain.sweep_energy`](../../docs/Proofs.md?plain=1#L7387) → [`Chain.worst_orbit`](../../docs/Proofs.md?plain=1#L7459)
- [`Chain.positive`](../../docs/Proofs.md?plain=1#L6738) → [`GridPatches.limit`](../../docs/Proofs.md?plain=1#L6301)

## Products of projections and variable local solvers

- [`Projection.energy`](../../DDM/Projection.lean#L64) → [`Many.split_drop`](../../DDM/Many.lean#L78) → [`Many.one_projection`](../../DDM/Many.lean#L97) → [`Cyclic.complement`](../../DDM/Cyclic.lean#L78) → [`Cyclic.halperin`](../../DDM/Cyclic.lean#L203)
- [`Projection.energy`](../../DDM/Projection.lean#L64) → [`Many.split_drop`](../../DDM/Many.lean#L78) → [`XZ.attain`](../../DDM/XZ.lean#L89) → [`XZ.threshold`](../../DDM/XZ.lean#L160) → [`XZ.norm_iff`](../../DDM/XZ.lean#L276) → [`XZ.identity`](../../DDM/XZ.lean#L333)
- [`Projection.weak_solution`](../../DDM/Projection.lean#L20) → [`InexactXZ.onto`](../../docs/Proofs.md?plain=1#L7703) → [`InexactXZ.solve`](../../docs/Proofs.md?plain=1#L7906) → [`InexactXZ.threshold`](../../docs/Proofs.md?plain=1#L7914) → [`InexactXZ.norm_iff`](../../docs/Proofs.md?plain=1#L7926) → [`InexactXZ.identity`](../../docs/Proofs.md?plain=1#L8045)
- [`InexactXZ.exact_budget`](../../docs/Proofs.md?plain=1#L8142) → [`VariableSweep.projection_iff`](../../Supplements/Atlas/VariableSweep.lean#L81)
- [`Projection.energy`](../../DDM/Projection.lean#L64) → [`InexactXZ.loss_formula`](../../docs/Proofs.md?plain=1#L7616) → [`InexactXZ.dissipation`](../../docs/Proofs.md?plain=1#L7627) → [`InexactXZ.change_nonneg`](../../docs/Proofs.md?plain=1#L7634) → [`InexactXZ.bound`](../../docs/Proofs.md?plain=1#L7814) → [`InexactXZ.necessary`](../../docs/Proofs.md?plain=1#L7896) → [`InexactXZ.threshold`](../../docs/Proofs.md?plain=1#L7914) → [`InexactXZ.norm_iff`](../../docs/Proofs.md?plain=1#L7926) → [`VariableSweep.common_bound`](../../Supplements/Atlas/VariableSweep.lean#L34) → [`VariableSweep.limit_iff`](../../Supplements/Atlas/VariableSweep.lean#L54)
- [`Error.tube`](../../DDM/Error.lean#L19) → [`VanishingDefect.tail_zero`](../../Supplements/SolverBridge/VanishingDefect.lean#L11) → [`VariableSweep.limit_iff`](../../Supplements/Atlas/VariableSweep.lean#L54)
- [`InexactXZ.norm_iff`](../../docs/Proofs.md?plain=1#L7926) → [`VariableSweep.common_bound`](../../Supplements/Atlas/VariableSweep.lean#L34) → [`VariableSweep.limit_iff`](../../Supplements/Atlas/VariableSweep.lean#L54) → [`VariableSweep.no_common_cost`](../../Supplements/Atlas/VariableSweep.lean#L120)
- [`VariableSweep.scalar_balance`](../../Supplements/Atlas/VariableSweep.lean#L128) → [`VariableSweep.scalar_test`](../../Supplements/Atlas/VariableSweep.lean#L142) → [`VariableSweep.same_size`](../../Supplements/Atlas/VariableSweep.lean#L173)

## Condensation, coupling and residual search

- [`Schur.minimum`](../../DDM/Schur.lean#L52) → [`Averaging.schur_transfer`](../../docs/Proofs.md?plain=1#L8979)
- [`Interface.balance_iff`](../../DDM/Interface.lean#L26) → [`SharpDN.dirichlet_neumann`](../../DDM/SharpDN.lean#L269)
- [`Poisson.equation`](../../DDM/Poisson.lean#L52) → [`Transmission.left_flux`](../../DDM/Transmission.lean#L40) → [`Transmission.jump_error`](../../DDM/Transmission.lean#L144) → [`Transmission.nn_error`](../../DDM/Transmission.lean#L181) → [`Transmission.nn_range`](../../DDM/Transmission.lean#L189)
- [`Schur.energy_split`](../../DDM/Schur.lean#L38) → [`Schur.harmonic_value`](../../DDM/Schur.lean#L46) → [`FieldsDN.field_energy`](../../Supplements/SolverBridge/FieldsDN.lean#L18) → [`FieldsDN.full_error`](../../Supplements/SolverBridge/FieldsDN.lean#L49)
- [`Interface.recovered_reaction`](../../DDM/Interface.lean#L16) → [`FieldsDN.mechanical`](../../Supplements/SolverBridge/FieldsDN.lean#L33) → [`FieldsDN.two_blocks`](../../Supplements/SolverBridge/FieldsDN.lean#L69)
- [`SecantLaw.law_solve`](../../Supplements/Interfaces/README.md?plain=1#L1058) → [`NonlinearPorts.solve_interior`](../../Supplements/Interfaces/README.md?plain=1#L1178)
- [`LineBarrier.perpendicular`](../../Supplements/SolverBridge/LineBarrier.lean#L59) → [`LineBarrier.obstruction`](../../Supplements/SolverBridge/LineBarrier.lean#L68) → [`LineFit.sharp`](../../Supplements/SolverBridge/LineFit.lean#L33)
- [`SharpDN.step_bound`](../../DDM/SharpDN.lean#L101) → [`SchurLine.comparison`](../../Supplements/SolverBridge/SchurLine.lean#L28) → [`SchurLine.alignment`](../../Supplements/SolverBridge/SchurLine.lean#L81) → [`SchurLine.decrease`](../../Supplements/SolverBridge/SchurLine.lean#L88) → [`LineFit.sharp`](../../Supplements/SolverBridge/LineFit.lean#L33)
- [`SearchSpace.minimum_exists`](../../Supplements/SolverBridge/SearchSpace.lean#L32) → [`SearchSpace.attained`](../../Supplements/SolverBridge/SearchSpace.lean#L66) → [`WindowDN.admissible`](../../Supplements/SolverBridge/WindowDN.lean#L24) → [`WindowDN.converges`](../../Supplements/SolverBridge/WindowDN.lean#L41)
- [`SchurLine.decrease`](../../Supplements/SolverBridge/SchurLine.lean#L88) → [`LineFit.progress`](../../Supplements/SolverBridge/LineFit.lean#L92) → [`CoupledSearch.rate`](../../Supplements/SolverBridge/CoupledSearch.lean#L28) → [`CoupledSearch.limit`](../../Supplements/SolverBridge/CoupledSearch.lean#L40) → [`WindowDN.converges`](../../Supplements/SolverBridge/WindowDN.lean#L41)
- [`HybridNewton.tangent`](../../Supplements/SolverBridge/HybridNewton.lean#L24) → [`HybridNewton.dn_inner`](../../Supplements/SolverBridge/HybridNewton.lean#L41)

## Full and reduced Krylov spaces

- [`KrylovTrace.powers`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L78) → [`KrylovTrace.restriction`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L84) → [`KrylovTrace.matched`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L167)
- [`KrylovTrace.restriction`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L84) → [`KrylovTrace.agreement`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L92)
- [`KrylovTrace.objectives`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L187) → [`KrylovTrace.different`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L194)
- [`KrylovTrace.action`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L135) → [`KrylovTrace.objectives`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L187) → [`KrylovTrace.different`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L194)
- [`KrylovTrace.Family.squares`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L220) → [`KrylovTrace.Family.cubic`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L228) → [`KrylovTrace.Family.separation`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L269) → [`KrylovTrace.Family.vanishes`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L279)
- [`KrylovTrace.objectives`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L187) → [`KrylovTrace.Family.four_nodes`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L290)
- [`KrylovTrace.Family.affine`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L324) → [`KrylovTrace.Family.unique_patch`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L340) → [`KrylovTrace.Family.solved_objectives`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L436)
- [`KrylovTrace.Family.symmetry`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L367) → [`KrylovTrace.Family.solved_objectives`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L436)
- [`KrylovTrace.Family.row_value`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L388) → [`KrylovTrace.Family.reduction`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L406) → [`KrylovTrace.Family.solved_objectives`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L436)
- [`KrylovTrace.Family.right_hand_side`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L376) → [`KrylovTrace.Family.row_value`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L388) → [`KrylovTrace.Family.reduction`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L406) → [`KrylovTrace.Family.optimal_steps`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L426) → [`KrylovTrace.Family.step_limit`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L453)

## When the full and reduced objectives differ

- [`KrylovTrace.powers`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L78) → [`KrylovTrace.restriction`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L84) → [`RestrictedBasis.image`](../../Supplements/Atlas/RestrictedBasis.lean#L23) → [`RestrictedBasis.restricted_column`](../../Supplements/Atlas/RestrictedBasis.lean#L43)
- [`RestrictedBasis.load_solved`](../../Supplements/Atlas/RestrictedBasis.lean#L14) → [`RestrictedBasis.no_breakdown`](../../Supplements/Atlas/RestrictedBasis.lean#L32) → [`RestrictedBasis.restricted_column`](../../Supplements/Atlas/RestrictedBasis.lean#L43)
- [`KrylovTrace.restriction`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L84) → [`RestrictedBasis.parametric_iff`](../../Supplements/Atlas/RestrictedBasis.lean#L55)
- [`KrylovTrace.powers`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L78) → [`KrylovTrace.restriction`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L84) → [`TraceMetric.transfer`](../../Supplements/Atlas/TraceMetric.lean#L99)
- [`TraceMetric.gap_iff`](../../Supplements/Atlas/TraceMetric.lean#L26) → [`TraceMetric.omitted`](../../Supplements/Atlas/TraceMetric.lean#L67) → [`TraceMetric.transfer`](../../Supplements/Atlas/TraceMetric.lean#L99)
- [`TraceMetric.orthogonal_iff`](../../Supplements/Atlas/TraceMetric.lean#L42) → `_private.TraceMetric.0.DDM.TraceMetric.all_errors._simp_1_1` (generated in [`TraceMetric.all_errors`](../../Supplements/Atlas/TraceMetric.lean#L47)) → [`TraceMetric.all_errors`](../../Supplements/Atlas/TraceMetric.lean#L47)
- [`TraceRank.third`](../../Supplements/Atlas/TraceRank.lean#L29) → [`TraceRank.two_traces`](../../Supplements/Atlas/TraceRank.lean#L48) → [`TraceRank.four_nodes`](../../Supplements/Atlas/TraceRank.lean#L64) → [`TraceRank.sharp`](../../Supplements/Atlas/TraceRank.lean#L134)
- [`TraceRank.needs_three`](../../Supplements/Atlas/TraceRank.lean#L99) → [`TraceRank.sharp`](../../Supplements/Atlas/TraceRank.lean#L134)
- [`KrylovTrace.Family.affine`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L324) → [`KrylovTrace.Family.unique_patch`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L340) → [`OverlapMap.side`](../../Supplements/Atlas/OverlapMap.lean#L47) → [`OverlapMap.assemble`](../../Supplements/Atlas/OverlapMap.lean#L62)
- [`TraceRank.two_traces`](../../Supplements/Atlas/TraceRank.lean#L48) → [`OverlapMap.reach`](../../Supplements/Atlas/OverlapMap.lean#L76) → [`OverlapMap.lifting`](../../Supplements/Atlas/OverlapMap.lean#L96)
- [`KrylovTrace.Family.squares`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L220) → [`OverlapFit.H_bounds`](../../Supplements/Atlas/OverlapFit.lean#L66) → [`OverlapFit.positive`](../../Supplements/Atlas/OverlapFit.lean#L89) → [`OverlapFit.minimizers`](../../Supplements/Atlas/OverlapFit.lean#L115)
- [`OverlapFit.rows`](../../Supplements/Atlas/OverlapFit.lean#L38) → [`OverlapFit.bulk_split`](../../Supplements/Atlas/OverlapFit.lean#L53) → [`OverlapFit.bulk_poly`](../../Supplements/Atlas/OverlapFit.lean#L61) → [`OverlapBounds.improvement`](../../Supplements/Atlas/OverlapBounds.lean#L63) → [`OverlapBounds.any_schedule`](../../Supplements/Atlas/OverlapBounds.lean#L77)
- [`OverlapMap.geometry`](../../Supplements/Atlas/OverlapMap.lean#L34) → [`OverlapBounds.uniform`](../../Supplements/Atlas/OverlapBounds.lean#L49) → [`OverlapBounds.any_schedule`](../../Supplements/Atlas/OverlapBounds.lean#L77)
- [`OverlapFit.spectrum`](../../Supplements/Atlas/OverlapFit.lean#L78) → [`OverlapBounds.improvement`](../../Supplements/Atlas/OverlapBounds.lean#L63) → [`OverlapBounds.any_schedule`](../../Supplements/Atlas/OverlapBounds.lean#L77)
- [`OverlapFit.H_bounds`](../../Supplements/Atlas/OverlapFit.lean#L66) → [`OverlapFit.positive`](../../Supplements/Atlas/OverlapFit.lean#L89) → [`OverlapBounds.attained`](../../Supplements/Atlas/OverlapBounds.lean#L27)
- [`OverlapFit.spectrum`](../../Supplements/Atlas/OverlapFit.lean#L78) → [`OverlapBounds.endpoints`](../../Supplements/Atlas/OverlapBounds.lean#L14)

## Full fields from two residual components

- [`KrylovTrace.Family.squares`](../../Supplements/Atlas/KrylovTrace.md?plain=1#L220) → [`TraceRecovery.norm_ext`](../../Supplements/Atlas/TraceRecovery.lean#L29) → [`TraceRecovery.residual_norm`](../../Supplements/Atlas/TraceRecovery.lean#L42) → [`TraceRecovery.comparison`](../../Supplements/Atlas/TraceRecovery.lean#L48)
- [`TraceRecovery.residual`](../../Supplements/Atlas/TraceRecovery.lean#L23) → [`TraceRecovery.residual_norm`](../../Supplements/Atlas/TraceRecovery.lean#L42) → [`TraceRecovery.comparison`](../../Supplements/Atlas/TraceRecovery.lean#L48)
- [`TraceRecovery.modes`](../../Supplements/Atlas/TraceRecovery.lean#L97) → [`TraceRecovery.exact_error`](../../Supplements/Atlas/TraceRecovery.lean#L113) → [`TraceRecovery.inexact`](../../Supplements/Atlas/TraceRecovery.lean#L137) → [`TraceRecovery.field_bound`](../../Supplements/Atlas/TraceRecovery.lean#L152)
- [`OverlapMap.intertwine`](../../Supplements/Atlas/OverlapMap.lean#L69) → [`TraceRecovery.field_bound`](../../Supplements/Atlas/TraceRecovery.lean#L152)
- [`OverlapFit.spectrum`](../../Supplements/Atlas/OverlapFit.lean#L78) → [`TraceRecovery.enclosure`](../../Supplements/Atlas/TraceRecovery.lean#L71) → [`TraceRecovery.bound`](../../Supplements/Atlas/TraceRecovery.lean#L86)
- [`TraceRank.two_traces`](../../Supplements/Atlas/TraceRank.lean#L48) → [`OverlapMap.reach`](../../Supplements/Atlas/OverlapMap.lean#L76) → [`TraceRecovery.realizable`](../../Supplements/Atlas/TraceRecovery.lean#L145)

## Nonmatching traces and learned corrections

- [`PatchSupport.reduction_exists`](../../Supplements/Localization/README.md?plain=1#L1079) → [`NoisyTrace.localized_minimax`](../../Supplements/Recovery/NoisyTrace.lean#L110)
- [`TraceRatio.exact_threshold`](../../Supplements/Localization/README.md?plain=1#L355) → [`TraceReturn.minimum`](../../Supplements/Recovery/TraceReturn.lean#L42) → [`TraceReturn.repeated`](../../Supplements/Recovery/TraceReturn.lean#L90)
- [`MixedBound.quadratic_decay`](../../Supplements/Refinement/README.md?plain=1#L3647) → [`Anchored.optimal_order`](../../Supplements/Refinement/README.md?plain=1#L3791) → [`RunOrder.optimal_order`](../../Supplements/Localization/README.md?plain=1#L1915)
- [`NoisyTrace.invertible`](../../Supplements/Recovery/NoisyTrace.lean#L77) → [`CoupledSearch.observation`](../../Supplements/SolverBridge/CoupledSearch.lean#L90) → [`CoupledSearch.via_transfer`](../../Supplements/SolverBridge/CoupledSearch.lean#L99)
- [`Interface.balance_iff`](../../DDM/Interface.lean#L26) → [`FieldStop.closed_loop`](../../Supplements/Reactions/README.md?plain=1#L1011)
- [`Error.tube`](../../DDM/Error.lean#L19) → [`VanishingDefect.tail_zero`](../../Supplements/SolverBridge/VanishingDefect.lean#L11) → [`VanishingDefect.at_point`](../../Supplements/SolverBridge/VanishingDefect.lean#L41) → [`OverlapMany.exact_iff`](../../Supplements/SolverBridge/OverlapMany.lean#L53)
- [`LearnedCycle.alternating`](../../Supplements/SolverBridge/LearnedCycle.lean#L66) → [`LearnedCycle.bounded`](../../Supplements/SolverBridge/LearnedCycle.lean#L81) → [`LearnedCycle.witness`](../../Supplements/SolverBridge/LearnedCycle.lean#L100)
- [`OverlapStencil.stiffness`](../../Supplements/SolverBridge/OverlapStencil.lean#L15) → [`LearnedCycle.witness`](../../Supplements/SolverBridge/LearnedCycle.lean#L100)
