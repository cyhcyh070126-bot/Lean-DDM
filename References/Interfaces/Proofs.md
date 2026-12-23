# Direct proof references for complementary projections and vertex constraints

Each row links to its Lean statement. Inputs are direct uses of other named theorems in the same file, extracted from proof terms. The [declaration table](spectral_graph.csv) also lists type references, definitions and imported names.

| Lean theorem | Direct inputs |
|---|---|
| [`lift`](DualPrimal.lean#L30) | — |
| [`projection`](DualPrimal.lean#L35) | — |
| [`fixed_on_mode`](DualPrimal.lean#L40) | — |
| [`excess`](DualPrimal.lean#L46) | — |
| [`interval`](DualPrimal.lean#L55) | [`excess`](DualPrimal.lean#L46) |
| [`reduced_bounds`](DualPrimal.lean#L76) | [`lift`](DualPrimal.lean#L30) · [`interval`](DualPrimal.lean#L55) |
| [`lift_iff`](DualPrimal.lean#L81) | [`lift`](DualPrimal.lean#L30) |
| [`cross_mode`](DualPrimal.lean#L100) | [`fixed_on_mode`](DualPrimal.lean#L40) |
| [`nonzero_multiplicity`](DualPrimal.lean#L148) | — |
| [`eigen_bounds`](DualPrimal.lean#L154) | [`reduced_bounds`](DualPrimal.lean#L76) |
| [`zero_space`](DualPrimal.lean#L160) | [`eigen_bounds`](DualPrimal.lean#L154) |
| [`equal_multiplicity`](DualPrimal.lean#L165) | [`nonzero_multiplicity`](DualPrimal.lean#L148) · [`zero_space`](DualPrimal.lean#L160) |
| [`eigen_transfer`](DualPrimal.lean#L175) | [`eigen_bounds`](DualPrimal.lean#L154) |
| [`shared_spectrum`](DualPrimal.lean#L188) | [`eigen_transfer`](DualPrimal.lean#L175) |
| [`unit_iff`](DualPrimal.lean#L193) | [`lift`](DualPrimal.lean#L30) · [`excess`](DualPrimal.lean#L46) |
| [`shifted_symmetry`](DualPrimal.lean#L207) | — |
| [`no_chain`](DualPrimal.lean#L217) | [`shifted_symmetry`](DualPrimal.lean#L207) |
| [`semisimple`](DualPrimal.lean#L236) | [`no_chain`](DualPrimal.lean#L217) |
| [`algebraic_multiplicity`](DualPrimal.lean#L244) | [`equal_multiplicity`](DualPrimal.lean#L165) · [`semisimple`](DualPrimal.lean#L236) |
| [`adjoint_left`](DualPrimal.lean#L252) | — |
| [`unit_kernel`](DualPrimal.lean#L258) | [`unit_iff`](DualPrimal.lean#L193) · [`adjoint_left`](DualPrimal.lean#L252) |
| [`unit_balance`](DualPrimal.lean#L276) | [`unit_kernel`](DualPrimal.lean#L258) |
| [`dual_reduced`](DualPrimal.lean#L291) | — |
| [`dual_adjoint`](DualPrimal.lean#L295) | — |
| [`adjoint_dimension`](DualPrimal.lean#L300) | — |
| [`primal_dual`](DualPrimal.lean#L311) | [`semisimple`](DualPrimal.lean#L236) · [`algebraic_multiplicity`](DualPrimal.lean#L244) · [`adjoint_left`](DualPrimal.lean#L252) · [`dual_reduced`](DualPrimal.lean#L291) · [`dual_adjoint`](DualPrimal.lean#L295) · [`adjoint_dimension`](DualPrimal.lean#L300) |
| [`unit_exception`](DualPrimal.lean#L318) | [`semisimple`](DualPrimal.lean#L236) · [`adjoint_left`](DualPrimal.lean#L252) · [`unit_balance`](DualPrimal.lean#L276) · [`dual_reduced`](DualPrimal.lean#L291) · [`dual_adjoint`](DualPrimal.lean#L295) · [`adjoint_dimension`](DualPrimal.lean#L300) |
| [`dual_bounds`](DualPrimal.lean#L327) | [`eigen_bounds`](DualPrimal.lean#L154) · [`adjoint_left`](DualPrimal.lean#L252) · [`dual_reduced`](DualPrimal.lean#L291) |
| [`rescaled`](DualPrimal.lean#L336) | — |
| [`swap_bound`](DualPrimal.lean#L343) | [`rescaled`](DualPrimal.lean#L336) |
| [`complementary_bound`](DualPrimal.lean#L360) | [`swap_bound`](DualPrimal.lean#L343) |
| [`equal_norms`](DualPrimal.lean#L390) | [`projection`](DualPrimal.lean#L35) · [`complementary_bound`](DualPrimal.lean#L360) |
| [`leg_sum`](DualPrimal.lean#L440) | — |
| [`right_triangle`](DualPrimal.lean#L444) | — |
| [`legs_injective`](DualPrimal.lean#L448) | — |
| [`side_onto`](DualPrimal.lean#L477) | — |
| [`lifting_energy`](DualPrimal.lean#L506) | — |
| [`harmonic_dimension`](DualPrimal.lean#L526) | — |
| [`corners_onto`](DualPrimal.lean#L534) | — |
| [`splits_dim`](DualPrimal.lean#L551) | — |
| [`coarse_dimension`](DualPrimal.lean#L564) | — |
| [`fine_dimension`](DualPrimal.lean#L567) | [`harmonic_dimension`](DualPrimal.lean#L526) · [`splits_dim`](DualPrimal.lean#L551) · [`coarse_dimension`](DualPrimal.lean#L564) |
| [`star_mem`](DualPrimal.lean#L590) | — |
| [`partial_solve`](DualPrimal.lean#L593) | [`star_mem`](DualPrimal.lean#L590) |
| [`partial_unique`](DualPrimal.lean#L611) | — |
| [`gain_excess`](DualPrimal.lean#L634) | — |
| [`gain_ge`](DualPrimal.lean#L640) | [`gain_excess`](DualPrimal.lean#L634) |
| [`exact_weight`](DualPrimal.lean#L644) | [`gain_excess`](DualPrimal.lean#L634) |
| [`average_solution`](DualPrimal.lean#L653) | [`partial_solve`](DualPrimal.lean#L593) · [`partial_unique`](DualPrimal.lean#L611) |
| [`exact_correction`](DualPrimal.lean#L668) | [`exact_weight`](DualPrimal.lean#L644) |
| [`corner_mode`](DualPrimal.lean#L672) | — |
| [`edge_mode`](DualPrimal.lean#L677) | — |
| [`ratio_unique`](DualPrimal.lean#L695) | — |
| [`project_pair`](DualPrimal.lean#L701) | [`star_mem`](DualPrimal.lean#L590) |
| [`correction_symmetric`](DualPrimal.lean#L707) | [`project_pair`](DualPrimal.lean#L701) |
| [`correction_positive`](DualPrimal.lean#L714) | [`gain_ge`](DualPrimal.lean#L640) · [`project_pair`](DualPrimal.lean#L701) |
| [`two_modes`](DualPrimal.lean#L721) | [`star_mem`](DualPrimal.lean#L590) |
| [`attained`](DualPrimal.lean#L736) | [`gain_ge`](DualPrimal.lean#L640) · [`corner_mode`](DualPrimal.lean#L672) · [`edge_mode`](DualPrimal.lean#L677) · [`two_modes`](DualPrimal.lean#L721) |
| [`mesh_ratio`](DualPrimal.lean#L769) | [`coarse_dimension`](DualPrimal.lean#L564) · [`fine_dimension`](DualPrimal.lean#L567) · [`gain_excess`](DualPrimal.lean#L634) · [`attained`](DualPrimal.lean#L736) |
| [`stiffness_eq`](DualPrimal.lean#L791) | [`leg_sum`](DualPrimal.lean#L440) · [`right_triangle`](DualPrimal.lean#L444) |
| [`trace_grid`](DualPrimal.lean#L803) | — |
| [`harmonic_form`](DualPrimal.lean#L806) | [`stiffness_eq`](DualPrimal.lean#L791) |
| [`assembled_form`](DualPrimal.lean#L814) | [`harmonic_form`](DualPrimal.lean#L806) |
| [`endpoint_match`](DualPrimal.lean#L821) | — |
| [`coarse_values`](DualPrimal.lean#L826) | — |
| [`minimum_trace`](DualPrimal.lean#L830) | [`side_onto`](DualPrimal.lean#L477) · [`lifting_energy`](DualPrimal.lean#L506) |
| [`minimum_corners`](DualPrimal.lean#L838) | [`lifting_energy`](DualPrimal.lean#L506) |
| [`solve_and_average`](DualPrimal.lean#L855) | [`partial_solve`](DualPrimal.lean#L593) · [`partial_unique`](DualPrimal.lean#L611) · [`average_solution`](DualPrimal.lean#L653) |
| [`mirror_bddc`](DualPrimal.lean#L862) | [`mesh_ratio`](DualPrimal.lean#L769) · [`solve_and_average`](DualPrimal.lean#L855) |
| [`refinement_invariant`](DualPrimal.lean#L868) | [`ratio_unique`](DualPrimal.lean#L695) · [`mirror_bddc`](DualPrimal.lean#L862) |
