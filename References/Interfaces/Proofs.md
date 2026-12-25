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
| [`form_nonneg`](DualPrimal.lean#L891) | — |
| [`form_zero`](DualPrimal.lean#L896) | — |
| [`form_regular`](DualPrimal.lean#L900) | [`form_zero`](DualPrimal.lean#L896) |
| [`form_unique`](DualPrimal.lean#L903) | [`form_regular`](DualPrimal.lean#L900) |
| [`solve_test`](DualPrimal.lean#L919) | [`form_regular`](DualPrimal.lean#L900) |
| [`harmonic_trace`](DualPrimal.lean#L930) | — |
| [`harmonic_stationary`](DualPrimal.lean#L937) | [`solve_test`](DualPrimal.lean#L919) |
| [`schur_min`](DualPrimal.lean#L952) | [`form_nonneg`](DualPrimal.lean#L891) · [`harmonic_trace`](DualPrimal.lean#L930) · [`harmonic_stationary`](DualPrimal.lean#L937) |
| [`schur_order`](DualPrimal.lean#L965) | [`harmonic_trace`](DualPrimal.lean#L930) · [`schur_min`](DualPrimal.lean#L952) |
| [`schur_upper`](DualPrimal.lean#L972) | [`harmonic_trace`](DualPrimal.lean#L930) · [`schur_min`](DualPrimal.lean#L952) |
| [`blend_diag`](DualPrimal.lean#L986) | — |
| [`weighted_square`](DualPrimal.lean#L990) | — |
| [`envelope_ge`](DualPrimal.lean#L1012) | [`gain_ge`](DualPrimal.lean#L640) |
| [`comparison_average`](DualPrimal.lean#L1015) | [`form_nonneg`](DualPrimal.lean#L891) · [`weighted_square`](DualPrimal.lean#L990) |
| [`balance_values`](DualPrimal.lean#L1036) | — |
| [`gain_rise`](DualPrimal.lean#L1044) | [`gain_excess`](DualPrimal.lean#L634) |
| [`gain_fall`](DualPrimal.lean#L1052) | [`gain_excess`](DualPrimal.lean#L634) |
| [`minimax_weight`](DualPrimal.lean#L1061) | [`balance_values`](DualPrimal.lean#L1036) · [`gain_rise`](DualPrimal.lean#L1044) · [`gain_fall`](DualPrimal.lean#L1052) |
| [`energy_difference`](DualPrimal.lean#L1099) | — |
| [`mode_of_eq`](DualPrimal.lean#L1106) | — |
| [`aux_test`](DualPrimal.lean#L1122) | [`solve_test`](DualPrimal.lean#L919) |
| [`action_sym`](DualPrimal.lean#L1126) | [`aux_test`](DualPrimal.lean#L1122) |
| [`action_lower`](DualPrimal.lean#L1131) | [`form_nonneg`](DualPrimal.lean#L891) · [`energy_difference`](DualPrimal.lean#L1099) · [`aux_test`](DualPrimal.lean#L1122) |
| [`stable_iff`](DualPrimal.lean#L1140) | [`form_nonneg`](DualPrimal.lean#L891) · [`energy_difference`](DualPrimal.lean#L1099) · [`aux_test`](DualPrimal.lean#L1122) |
| [`sharp_mode`](DualPrimal.lean#L1163) | [`form_zero`](DualPrimal.lean#L896) · [`energy_difference`](DualPrimal.lean#L1099) · [`mode_of_eq`](DualPrimal.lean#L1106) · [`aux_test`](DualPrimal.lean#L1122) · [`stable_iff`](DualPrimal.lean#L1140) |
| [`mode_bounds`](DualPrimal.lean#L1181) | [`action_lower`](DualPrimal.lean#L1131) · [`stable_iff`](DualPrimal.lean#L1140) |
| [`joint_mean`](DualPrimal.lean#L1220) | [`blend_diag`](DualPrimal.lean#L986) |
| [`jump_in`](DualPrimal.lean#L1223) | — |
| [`joint_of_no_jump`](DualPrimal.lean#L1225) | — |
| [`joint_energy`](DualPrimal.lean#L1248) | — |
| [`mean_stable`](DualPrimal.lean#L1251) | [`comparison_average`](DualPrimal.lean#L1015) |
| [`bddc_interval`](DualPrimal.lean#L1261) | [`envelope_ge`](DualPrimal.lean#L1012) · [`mode_bounds`](DualPrimal.lean#L1181) · [`joint_mean`](DualPrimal.lean#L1220) · [`joint_energy`](DualPrimal.lean#L1248) · [`mean_stable`](DualPrimal.lean#L1251) |
| [`jump_kernel`](DualPrimal.lean#L1267) | [`jump_in`](DualPrimal.lean#L1223) |
| [`bddc_unit`](DualPrimal.lean#L1280) | [`form_unique`](DualPrimal.lean#L903) · [`mode_of_eq`](DualPrimal.lean#L1106) · [`aux_test`](DualPrimal.lean#L1122) · [`joint_mean`](DualPrimal.lean#L1220) · [`joint_of_no_jump`](DualPrimal.lean#L1225) · [`joint_energy`](DualPrimal.lean#L1248) · [`jump_kernel`](DualPrimal.lean#L1267) |
| [`extremal_pair`](DualPrimal.lean#L1301) | [`gain_ge`](DualPrimal.lean#L640) |
| [`proportional_mode`](DualPrimal.lean#L1329) | [`gain_ge`](DualPrimal.lean#L640) · [`sharp_mode`](DualPrimal.lean#L1163) · [`mean_stable`](DualPrimal.lean#L1251) · [`extremal_pair`](DualPrimal.lean#L1301) |
| [`sharp_endpoints`](DualPrimal.lean#L1337) | [`bddc_interval`](DualPrimal.lean#L1261) · [`bddc_unit`](DualPrimal.lean#L1280) · [`proportional_mode`](DualPrimal.lean#L1329) |
| [`weighted_sym`](DualPrimal.lean#L1376) | — |
| [`weighted_pos`](DualPrimal.lean#L1384) | [`legs_injective`](DualPrimal.lean#L448) |
| [`weighted_assembly`](DualPrimal.lean#L1401) | — |
| [`grid_compare`](DualPrimal.lean#L1413) | — |
| [`trace_right`](DualPrimal.lean#L1442) | — |
| [`trace_compare`](DualPrimal.lean#L1448) | [`schur_order`](DualPrimal.lean#L965) · [`schur_upper`](DualPrimal.lean#L972) · [`grid_compare`](DualPrimal.lean#L1413) · [`trace_right`](DualPrimal.lean#L1442) |
| [`endpoint_pair`](DualPrimal.lean#L1473) | — |
| [`proper_edge`](DualPrimal.lean#L1477) | — |
| [`active_edge`](DualPrimal.lean#L1482) | — |
| [`scaled_between`](DualPrimal.lean#L1503) | — |
| [`weighted_bounds`](DualPrimal.lean#L1513) | [`bddc_interval`](DualPrimal.lean#L1261) · [`bddc_unit`](DualPrimal.lean#L1280) · [`trace_compare`](DualPrimal.lean#L1448) · [`proper_edge`](DualPrimal.lean#L1477) |
| [`endpoint_witness`](DualPrimal.lean#L1520) | [`proportional_mode`](DualPrimal.lean#L1329) · [`trace_compare`](DualPrimal.lean#L1448) · [`active_edge`](DualPrimal.lean#L1482) · [`scaled_between`](DualPrimal.lean#L1503) |
| [`sharp_ceiling`](DualPrimal.lean#L1530) | [`scaled_between`](DualPrimal.lean#L1503) · [`weighted_bounds`](DualPrimal.lean#L1513) · [`endpoint_witness`](DualPrimal.lean#L1520) |
| [`minimax_grid`](DualPrimal.lean#L1542) | [`minimax_weight`](DualPrimal.lean#L1061) · [`sharp_ceiling`](DualPrimal.lean#L1530) |
| [`swap_energy`](DualPrimal.lean#L1555) | — |
| [`swap_projection`](DualPrimal.lean#L1561) | [`form_nonneg`](DualPrimal.lean#L891) · [`swap_energy`](DualPrimal.lean#L1555) |
| [`complementary_energy`](DualPrimal.lean#L1586) | [`swap_projection`](DualPrimal.lean#L1561) |
| [`jump_energy`](DualPrimal.lean#L1602) | — |
| [`jump_criterion`](DualPrimal.lean#L1621) | [`joint_mean`](DualPrimal.lean#L1220) · [`complementary_energy`](DualPrimal.lean#L1586) · [`jump_energy`](DualPrimal.lean#L1602) |
| [`split_test`](DualPrimal.lean#L1657) | [`solve_test`](DualPrimal.lean#L919) |
| [`parallel_identity`](DualPrimal.lean#L1661) | [`split_test`](DualPrimal.lean#L1657) |
| [`parallel_min`](DualPrimal.lean#L1673) | [`form_nonneg`](DualPrimal.lean#L891) · [`parallel_identity`](DualPrimal.lean#L1661) |
| [`parallel_pos`](DualPrimal.lean#L1678) | [`form_nonneg`](DualPrimal.lean#L891) |
| [`parallel_le_cost`](DualPrimal.lean#L1686) | [`parallel_min`](DualPrimal.lean#L1673) |
| [`parallel_quarter`](DualPrimal.lean#L1694) | [`parallel_le_cost`](DualPrimal.lean#L1686) |
| [`jump_floor`](DualPrimal.lean#L1703) | [`parallel_pos`](DualPrimal.lean#L1678) · [`parallel_le_cost`](DualPrimal.lean#L1686) |
| [`reduce_jump`](DualPrimal.lean#L1709) | [`jump_in`](DualPrimal.lean#L1223) · [`jump_criterion`](DualPrimal.lean#L1621) · [`parallel_min`](DualPrimal.lean#L1673) |
| [`energy_iff_jumps`](DualPrimal.lean#L1726) | [`action_lower`](DualPrimal.lean#L1131) · [`stable_iff`](DualPrimal.lean#L1140) · [`joint_mean`](DualPrimal.lean#L1220) · [`joint_energy`](DualPrimal.lean#L1248) · [`jump_floor`](DualPrimal.lean#L1703) · [`reduce_jump`](DualPrimal.lean#L1709) |
| [`jump_expansion`](DualPrimal.lean#L1748) | — |
| [`one_direction`](DualPrimal.lean#L1754) | [`parallel_pos`](DualPrimal.lean#L1678) · [`parallel_quarter`](DualPrimal.lean#L1694) · [`jump_expansion`](DualPrimal.lean#L1748) |
| [`two_jump_bound`](DualPrimal.lean#L1767) | [`energy_iff_jumps`](DualPrimal.lean#L1726) · [`one_direction`](DualPrimal.lean#L1754) |
| [`radius_test`](DualPrimal.lean#L1776) | [`two_jump_bound`](DualPrimal.lean#L1767) |
| [`interpolate_jumps`](DualPrimal.lean#L1784) | [`parallel_quarter`](DualPrimal.lean#L1694) |
| [`exists_best`](DualPrimal.lean#L1806) | [`jump_floor`](DualPrimal.lean#L1703) |
| [`optimum_gap`](DualPrimal.lean#L1824) | [`interpolate_jumps`](DualPrimal.lean#L1784) |
| [`optimum_unique`](DualPrimal.lean#L1846) | [`optimum_gap`](DualPrimal.lean#L1824) |
| [`chart_energy`](DualPrimal.lean#L1861) | — |
| [`chart_parallel`](DualPrimal.lean#L1868) | [`chart_energy`](DualPrimal.lean#L1861) |
| [`parallel_smul`](DualPrimal.lean#L1873) | — |
| [`cost_smul`](DualPrimal.lean#L1880) | — |
| [`violating_test`](DualPrimal.lean#L1887) | [`optimum_gap`](DualPrimal.lean#L1824) · [`parallel_smul`](DualPrimal.lean#L1873) · [`cost_smul`](DualPrimal.lean#L1880) |
| [`active_toward`](DualPrimal.lean#L1918) | [`form_nonneg`](DualPrimal.lean#L891) · [`jump_expansion`](DualPrimal.lean#L1748) · [`chart_energy`](DualPrimal.lean#L1861) · [`chart_parallel`](DualPrimal.lean#L1868) · [`violating_test`](DualPrimal.lean#L1887) |
| [`optimum_interior`](DualPrimal.lean#L1972) | [`active_toward`](DualPrimal.lean#L1918) |
| [`optimum_bracket`](DualPrimal.lean#L1987) | [`active_toward`](DualPrimal.lean#L1918) · [`optimum_interior`](DualPrimal.lean#L1972) |
| [`parallel_parallelogram`](DualPrimal.lean#L2002) | — |
| [`cost_parallelogram`](DualPrimal.lean#L2009) | — |
| [`active_sum`](DualPrimal.lean#L2015) | [`parallel_smul`](DualPrimal.lean#L1873) · [`cost_smul`](DualPrimal.lean#L1880) · [`parallel_parallelogram`](DualPrimal.lean#L2002) · [`cost_parallelogram`](DualPrimal.lean#L2009) |
| [`slope_smul`](DualPrimal.lean#L2028) | — |
| [`zero_slope_between`](DualPrimal.lean#L2034) | [`slope_smul`](DualPrimal.lean#L2028) |
| [`single_jump`](DualPrimal.lean#L2060) | [`active_sum`](DualPrimal.lean#L2015) · [`zero_slope_between`](DualPrimal.lean#L2034) |
| [`direction_square`](DualPrimal.lean#L2084) | — |
| [`direction_lower`](DualPrimal.lean#L2090) | [`parallel_pos`](DualPrimal.lean#L1678) · [`direction_square`](DualPrimal.lean#L2084) |
| [`exact_direction`](DualPrimal.lean#L2098) | [`parallel_pos`](DualPrimal.lean#L1678) · [`optimum_bracket`](DualPrimal.lean#L1987) · [`single_jump`](DualPrimal.lean#L2060) · [`direction_square`](DualPrimal.lean#L2084) |
| [`maximin_identity`](DualPrimal.lean#L2109) | [`direction_lower`](DualPrimal.lean#L2090) · [`exact_direction`](DualPrimal.lean#L2098) |
| [`stationarity`](DualPrimal.lean#L2117) | — |
| [`relative_gap`](DualPrimal.lean#L2123) | [`parallel_pos`](DualPrimal.lean#L1678) · [`jump_expansion`](DualPrimal.lean#L1748) · [`optimum_interior`](DualPrimal.lean#L1972) · [`optimum_bracket`](DualPrimal.lean#L1987) · [`single_jump`](DualPrimal.lean#L2060) · [`stationarity`](DualPrimal.lean#L2117) |
| [`swap_attained`](DualPrimal.lean#L2144) | [`sharp_mode`](DualPrimal.lean#L1163) · [`swap_energy`](DualPrimal.lean#L1555) |
| [`jump_mode`](DualPrimal.lean#L2174) | [`joint_mean`](DualPrimal.lean#L1220) · [`joint_energy`](DualPrimal.lean#L1248) · [`bddc_unit`](DualPrimal.lean#L1280) · [`jump_energy`](DualPrimal.lean#L1602) · [`parallel_pos`](DualPrimal.lean#L1678) · [`jump_floor`](DualPrimal.lean#L1703) · [`reduce_jump`](DualPrimal.lean#L1709) · [`swap_attained`](DualPrimal.lean#L2144) |
| [`extreme_modes`](DualPrimal.lean#L2193) | [`mode_bounds`](DualPrimal.lean#L1181) · [`joint_mean`](DualPrimal.lean#L1220) · [`joint_energy`](DualPrimal.lean#L1248) · [`bddc_unit`](DualPrimal.lean#L1280) · [`jump_floor`](DualPrimal.lean#L1703) · [`reduce_jump`](DualPrimal.lean#L1709) · [`jump_mode`](DualPrimal.lean#L2174) |
| [`peak_jump`](DualPrimal.lean#L2211) | [`parallel_pos`](DualPrimal.lean#L1678) · [`chart_energy`](DualPrimal.lean#L1861) · [`chart_parallel`](DualPrimal.lean#L1868) · [`parallel_smul`](DualPrimal.lean#L1873) · [`cost_smul`](DualPrimal.lean#L1880) |
| [`peak_spectrum`](DualPrimal.lean#L2249) | [`extreme_modes`](DualPrimal.lean#L2193) · [`peak_jump`](DualPrimal.lean#L2211) |
| [`spectrum_iff_jumps`](DualPrimal.lean#L2254) | [`form_nonneg`](DualPrimal.lean#L891) · [`mode_bounds`](DualPrimal.lean#L1181) · [`joint_mean`](DualPrimal.lean#L1220) · [`joint_energy`](DualPrimal.lean#L1248) · [`jump_floor`](DualPrimal.lean#L1703) · [`reduce_jump`](DualPrimal.lean#L1709) · [`peak_spectrum`](DualPrimal.lean#L2249) |
| [`spectral_saddle`](DualPrimal.lean#L2283) | [`exists_best`](DualPrimal.lean#L1806) · [`optimum_interior`](DualPrimal.lean#L1972) · [`exact_direction`](DualPrimal.lean#L2098) · [`maximin_identity`](DualPrimal.lean#L2109) · [`relative_gap`](DualPrimal.lean#L2123) · [`extreme_modes`](DualPrimal.lean#L2193) · [`peak_jump`](DualPrimal.lean#L2211) · [`peak_spectrum`](DualPrimal.lean#L2249) |
| [`strict_spectral_loss`](DualPrimal.lean#L2294) | — |
| [`inverse_test`](DualPrimal.lean#L2304) | [`spectrum_iff_jumps`](DualPrimal.lean#L2254) |
| [`optimal_grid`](DualPrimal.lean#L2317) | [`proper_edge`](DualPrimal.lean#L1477) · [`active_edge`](DualPrimal.lean#L1482) · [`spectral_saddle`](DualPrimal.lean#L2283) |
| [`in_free`](DualPrimal.lean#L2339) | — |
| [`free_active`](DualPrimal.lean#L2341) | [`in_free`](DualPrimal.lean#L2339) |
| [`free_proper`](DualPrimal.lean#L2346) | — |
| [`hidden_wire`](DualPrimal.lean#L2387) | — |
| [`wire_den`](DualPrimal.lean#L2400) | — |
| [`wire_split`](DualPrimal.lean#L2403) | [`form_unique`](DualPrimal.lean#L903) · [`split_test`](DualPrimal.lean#L1657) · [`wire_den`](DualPrimal.lean#L2400) |
| [`wire_parallel`](DualPrimal.lean#L2416) | [`wire_den`](DualPrimal.lean#L2400) · [`wire_split`](DualPrimal.lean#L2403) |
| [`entry_bounds`](DualPrimal.lean#L2425) | [`wire_den`](DualPrimal.lean#L2400) |
| [`wire_criterion`](DualPrimal.lean#L2438) | [`in_free`](DualPrimal.lean#L2339) · [`wire_parallel`](DualPrimal.lean#L2416) |
| [`channel_floor`](DualPrimal.lean#L2457) | — |
| [`wire_floor`](DualPrimal.lean#L2461) | [`jump_floor`](DualPrimal.lean#L1703) · [`free_active`](DualPrimal.lean#L2341) · [`entry_bounds`](DualPrimal.lean#L2425) · [`wire_criterion`](DualPrimal.lean#L2438) · [`channel_floor`](DualPrimal.lean#L2457) |
| [`disconnected_best`](DualPrimal.lean#L2471) | [`wire_criterion`](DualPrimal.lean#L2438) · [`wire_floor`](DualPrimal.lean#L2461) |
| [`connected_best`](DualPrimal.lean#L2475) | [`wire_criterion`](DualPrimal.lean#L2438) · [`wire_floor`](DualPrimal.lean#L2461) |
| [`no_restricted_rule`](DualPrimal.lean#L2482) | [`optimum_unique`](DualPrimal.lean#L1846) · [`hidden_wire`](DualPrimal.lean#L2387) · [`disconnected_best`](DualPrimal.lean#L2471) · [`connected_best`](DualPrimal.lean#L2475) |
| [`competitive_iff`](DualPrimal.lean#L2498) | [`wire_criterion`](DualPrimal.lean#L2438) · [`channel_floor`](DualPrimal.lean#L2457) · [`wire_floor`](DualPrimal.lean#L2461) · [`disconnected_best`](DualPrimal.lean#L2471) · [`connected_best`](DualPrimal.lean#L2475) |
| [`compromise_interval`](DualPrimal.lean#L2521) | — |
| [`compromise_match`](DualPrimal.lean#L2529) | — |
| [`unavoidable`](DualPrimal.lean#L2536) | [`compromise_interval`](DualPrimal.lean#L2521) |
| [`penalty_minimum`](DualPrimal.lean#L2541) | [`compromise_interval`](DualPrimal.lean#L2521) · [`compromise_match`](DualPrimal.lean#L2529) |
| [`sharp_penalty`](DualPrimal.lean#L2554) | [`competitive_iff`](DualPrimal.lean#L2498) · [`compromise_match`](DualPrimal.lean#L2529) · [`penalty_minimum`](DualPrimal.lean#L2541) |
| [`restriction_price`](DualPrimal.lean#L2562) | [`jump_floor`](DualPrimal.lean#L1703) · [`peak_spectrum`](DualPrimal.lean#L2249) · [`spectrum_iff_jumps`](DualPrimal.lean#L2254) · [`free_active`](DualPrimal.lean#L2341) · [`free_proper`](DualPrimal.lean#L2346) · [`competitive_iff`](DualPrimal.lean#L2498) |
| [`ratio_pos`](DualPrimal.lean#L2590) | — |
| [`shunt_pos`](DualPrimal.lean#L2594) | [`ratio_pos`](DualPrimal.lean#L2590) |
| [`branch_solution`](DualPrimal.lean#L2636) | [`form_unique`](DualPrimal.lean#L903) · [`split_test`](DualPrimal.lean#L1657) · [`ratio_pos`](DualPrimal.lean#L2590) |
| [`branch_parallel`](DualPrimal.lean#L2648) | [`ratio_pos`](DualPrimal.lean#L2590) · [`branch_solution`](DualPrimal.lean#L2636) |
| [`direct_parallel`](DualPrimal.lean#L2674) | [`form_unique`](DualPrimal.lean#L903) · [`split_test`](DualPrimal.lean#L1657) |
| [`branch_exchange`](DualPrimal.lean#L2693) | [`parallel_min`](DualPrimal.lean#L1673) |
| [`twin_member`](DualPrimal.lean#L2721) | — |
| [`twin_active`](DualPrimal.lean#L2723) | [`twin_member`](DualPrimal.lean#L2721) |
| [`twin_proper`](DualPrimal.lean#L2728) | — |
| [`same_blocks`](DualPrimal.lean#L2737) | — |
| [`twin_parallel`](DualPrimal.lean#L2742) | [`branch_parallel`](DualPrimal.lean#L2648) · [`direct_parallel`](DualPrimal.lean#L2674) · [`branch_exchange`](DualPrimal.lean#L2693) |
| [`mass_pos`](DualPrimal.lean#L2758) | [`ratio_pos`](DualPrimal.lean#L2590) |
| [`mass_gain`](DualPrimal.lean#L2762) | [`ratio_pos`](DualPrimal.lean#L2590) |
| [`twin_cost`](DualPrimal.lean#L2768) | [`mass_gain`](DualPrimal.lean#L2762) |
| [`twin_criterion`](DualPrimal.lean#L2775) | [`twin_member`](DualPrimal.lean#L2721) · [`twin_parallel`](DualPrimal.lean#L2742) · [`mass_pos`](DualPrimal.lean#L2758) · [`twin_cost`](DualPrimal.lean#L2768) |
| [`twin_spectrum`](DualPrimal.lean#L2796) | [`extreme_modes`](DualPrimal.lean#L2193) · [`peak_jump`](DualPrimal.lean#L2211) · [`spectrum_iff_jumps`](DualPrimal.lean#L2254) · [`twin_active`](DualPrimal.lean#L2723) · [`twin_proper`](DualPrimal.lean#L2728) · [`twin_criterion`](DualPrimal.lean#L2775) |
| [`reverse_gain`](DualPrimal.lean#L2809) | [`gain_excess`](DualPrimal.lean#L634) · [`ratio_pos`](DualPrimal.lean#L2590) |
| [`informed_optimum`](DualPrimal.lean#L2816) | [`gain_ge`](DualPrimal.lean#L640) · [`exact_weight`](DualPrimal.lean#L644) · [`ratio_pos`](DualPrimal.lean#L2590) · [`reverse_gain`](DualPrimal.lean#L2809) |
| [`common_factor`](DualPrimal.lean#L2842) | [`gain_ge`](DualPrimal.lean#L640) · [`ratio_pos`](DualPrimal.lean#L2590) |
| [`price_identity`](DualPrimal.lean#L2862) | [`ratio_pos`](DualPrimal.lean#L2590) |
| [`price_pos`](DualPrimal.lean#L2869) | [`ratio_pos`](DualPrimal.lean#L2590) |
| [`price_lower`](DualPrimal.lean#L2874) | [`price_identity`](DualPrimal.lean#L2862) |
| [`sharp_block_price`](DualPrimal.lean#L2880) | [`common_factor`](DualPrimal.lean#L2842) · [`price_identity`](DualPrimal.lean#L2862) · [`price_pos`](DualPrimal.lean#L2869) · [`price_lower`](DualPrimal.lean#L2874) |
| [`unbounded_price`](DualPrimal.lean#L2902) | [`ratio_pos`](DualPrimal.lean#L2590) · [`same_blocks`](DualPrimal.lean#L2737) · [`informed_optimum`](DualPrimal.lean#L2816) · [`common_factor`](DualPrimal.lean#L2842) · [`price_pos`](DualPrimal.lean#L2869) · [`price_lower`](DualPrimal.lean#L2874) |
| [`optimal_twin_value`](DualPrimal.lean#L2926) | [`twin_spectrum`](DualPrimal.lean#L2796) · [`informed_optimum`](DualPrimal.lean#L2816) |
| [`spectral_obstruction`](DualPrimal.lean#L2934) | [`same_blocks`](DualPrimal.lean#L2737) · [`twin_spectrum`](DualPrimal.lean#L2796) · [`unbounded_price`](DualPrimal.lean#L2902) · [`optimal_twin_value`](DualPrimal.lean#L2926) |
| [`half_cost`](DualPrimal.lean#L2954) | [`direction_square`](DualPrimal.lean#L2084) · [`ratio_pos`](DualPrimal.lean#L2590) |
| [`half_bound`](DualPrimal.lean#L2977) | [`price_pos`](DualPrimal.lean#L2869) · [`half_cost`](DualPrimal.lean#L2954) |
| [`half_spectrum`](DualPrimal.lean#L2985) | [`spectrum_iff_jumps`](DualPrimal.lean#L2254) · [`half_bound`](DualPrimal.lean#L2977) |
| [`twin_comparable`](DualPrimal.lean#L2992) | — |
| [`guarantee_on_twins`](DualPrimal.lean#L3011) | [`same_blocks`](DualPrimal.lean#L2737) · [`twin_spectrum`](DualPrimal.lean#L2796) · [`optimal_twin_value`](DualPrimal.lean#L2926) · [`twin_comparable`](DualPrimal.lean#L2992) |
| [`forced_half`](DualPrimal.lean#L3019) | [`sharp_block_price`](DualPrimal.lean#L2880) · [`guarantee_on_twins`](DualPrimal.lean#L3011) |
| [`minimax_completions`](DualPrimal.lean#L3024) | [`twin_active`](DualPrimal.lean#L2723) · [`twin_proper`](DualPrimal.lean#L2728) · [`common_factor`](DualPrimal.lean#L2842) · [`price_pos`](DualPrimal.lean#L2869) · [`price_lower`](DualPrimal.lean#L2874) · [`half_spectrum`](DualPrimal.lean#L2985) · [`guarantee_on_twins`](DualPrimal.lean#L3011) |
| [`faceAverage_joint`](DualPrimal.lean#L3051) | — |
| [`residual_face`](DualPrimal.lean#L3061) | — |
| [`faceAverage_criterion`](DualPrimal.lean#L3078) | [`complementary_energy`](DualPrimal.lean#L1586) · [`faceAverage_joint`](DualPrimal.lean#L3051) · [`residual_face`](DualPrimal.lean#L3061) |
| [`compare_face_cost`](DualPrimal.lean#L3099) | [`envelope_ge`](DualPrimal.lean#L1012) · [`mean_stable`](DualPrimal.lean#L1251) · [`jump_criterion`](DualPrimal.lean#L1621) |
| [`scalar_from_matrix`](DualPrimal.lean#L3109) | [`envelope_ge`](DualPrimal.lean#L1012) · [`jump_criterion`](DualPrimal.lean#L1621) · [`faceAverage_criterion`](DualPrimal.lean#L3078) · [`compare_face_cost`](DualPrimal.lean#L3099) |
| [`deluxe_identity`](DualPrimal.lean#L3128) | [`parallel_identity`](DualPrimal.lean#L1661) |
| [`deluxe_stable`](DualPrimal.lean#L3136) | [`form_nonneg`](DualPrimal.lean#L891) · [`faceAverage_criterion`](DualPrimal.lean#L3078) · [`deluxe_identity`](DualPrimal.lean#L3128) |
| [`stable_peak`](DualPrimal.lean#L3154) | [`sharp_mode`](DualPrimal.lean#L1163) · [`chart_energy`](DualPrimal.lean#L1861) |
| [`face_unit`](DualPrimal.lean#L3206) | [`form_unique`](DualPrimal.lean#L903) · [`mode_of_eq`](DualPrimal.lean#L1106) · [`aux_test`](DualPrimal.lean#L1122) · [`joint_of_no_jump`](DualPrimal.lean#L1225) · [`joint_energy`](DualPrimal.lean#L1248) · [`jump_kernel`](DualPrimal.lean#L1267) · [`faceAverage_joint`](DualPrimal.lean#L3051) |
| [`face_peak`](DualPrimal.lean#L3223) | [`form_nonneg`](DualPrimal.lean#L891) · [`mode_bounds`](DualPrimal.lean#L1181) · [`joint_energy`](DualPrimal.lean#L1248) · [`faceAverage_joint`](DualPrimal.lean#L3051) · [`stable_peak`](DualPrimal.lean#L3154) · [`face_unit`](DualPrimal.lean#L3206) |
| [`face_top_stable`](DualPrimal.lean#L3237) | [`face_peak`](DualPrimal.lean#L3223) |
| [`deluxe_minimum`](DualPrimal.lean#L3242) | [`mode_bounds`](DualPrimal.lean#L1181) · [`joint_energy`](DualPrimal.lean#L1248) · [`faceAverage_joint`](DualPrimal.lean#L3051) · [`deluxe_stable`](DualPrimal.lean#L3136) · [`face_peak`](DualPrimal.lean#L3223) · [`face_top_stable`](DualPrimal.lean#L3237) |
| [`scalar_to_matrix_ratio`](DualPrimal.lean#L3252) | [`envelope_ge`](DualPrimal.lean#L1012) · [`mode_bounds`](DualPrimal.lean#L1181) · [`joint_mean`](DualPrimal.lean#L1220) · [`joint_energy`](DualPrimal.lean#L1248) · [`scalar_from_matrix`](DualPrimal.lean#L3109) · [`face_top_stable`](DualPrimal.lean#L3237) |
| [`scalar_as_face`](DualPrimal.lean#L3268) | — |
| [`price_envelope`](DualPrimal.lean#L3276) | [`ratio_pos`](DualPrimal.lean#L2590) |
| [`half_against_matrix`](DualPrimal.lean#L3286) | [`ratio_pos`](DualPrimal.lean#L2590) · [`scalar_to_matrix_ratio`](DualPrimal.lean#L3252) · [`price_envelope`](DualPrimal.lean#L3276) |
| [`against_scalars`](DualPrimal.lean#L3305) | [`scalar_as_face`](DualPrimal.lean#L3268) |
| [`minimax_matrices`](DualPrimal.lean#L3314) | [`twin_active`](DualPrimal.lean#L2723) · [`twin_proper`](DualPrimal.lean#L2728) · [`minimax_completions`](DualPrimal.lean#L3024) · [`half_against_matrix`](DualPrimal.lean#L3286) · [`against_scalars`](DualPrimal.lean#L3305) |
| [`twin_equal_value`](DualPrimal.lean#L3328) | [`ratio_pos`](DualPrimal.lean#L2590) · [`price_identity`](DualPrimal.lean#L2862) · [`price_pos`](DualPrimal.lean#L2869) |
| [`twin_deluxe`](DualPrimal.lean#L3341) | [`twin_active`](DualPrimal.lean#L2723) · [`twin_proper`](DualPrimal.lean#L2728) · [`twin_spectrum`](DualPrimal.lean#L2796) · [`price_pos`](DualPrimal.lean#L2869) · [`optimal_twin_value`](DualPrimal.lean#L2926) · [`twin_comparable`](DualPrimal.lean#L2992) · [`deluxe_minimum`](DualPrimal.lean#L3242) · [`scalar_as_face`](DualPrimal.lean#L3268) · [`half_against_matrix`](DualPrimal.lean#L3286) · [`twin_equal_value`](DualPrimal.lean#L3328) |
| [`twin_common_deluxe`](DualPrimal.lean#L3356) | [`same_blocks`](DualPrimal.lean#L2737) |
| [`residual_floor`](DualPrimal.lean#L3387) | [`faceAverage_joint`](DualPrimal.lean#L3051) · [`residual_face`](DualPrimal.lean#L3061) |
| [`residual_minimum`](DualPrimal.lean#L3411) | [`mode_bounds`](DualPrimal.lean#L1181) · [`joint_energy`](DualPrimal.lean#L1248) · [`faceAverage_joint`](DualPrimal.lean#L3051) · [`faceAverage_criterion`](DualPrimal.lean#L3078) · [`face_top_stable`](DualPrimal.lean#L3237) · [`residual_floor`](DualPrimal.lean#L3387) |
| [`proportional_spectra`](DualPrimal.lean#L3422) | [`residual_minimum`](DualPrimal.lean#L3411) |
| [`deluxe_mass`](DualPrimal.lean#L3442) | [`split_test`](DualPrimal.lean#L1657) |
| [`reciprocal_cost`](DualPrimal.lean#L3458) | [`ratio_pos`](DualPrimal.lean#L2590) · [`deluxe_mass`](DualPrimal.lean#L3442) |
| [`reciprocal_spectrum`](DualPrimal.lean#L3482) | [`peak_spectrum`](DualPrimal.lean#L2249) · [`price_pos`](DualPrimal.lean#L2869) · [`deluxe_minimum`](DualPrimal.lean#L3242) · [`scalar_as_face`](DualPrimal.lean#L3268) · [`proportional_spectra`](DualPrimal.lean#L3422) · [`reciprocal_cost`](DualPrimal.lean#L3458) |
| [`crossed_deluxe`](DualPrimal.lean#L3499) | [`form_unique`](DualPrimal.lean#L903) · [`solve_test`](DualPrimal.lean#L919) · [`ratio_pos`](DualPrimal.lean#L2590) |
| [`crossed_reciprocal`](DualPrimal.lean#L3515) | [`ratio_pos`](DualPrimal.lean#L2590) · [`crossed_deluxe`](DualPrimal.lean#L3499) |
| [`completion_invariant`](DualPrimal.lean#L3529) | [`twin_active`](DualPrimal.lean#L2723) · [`twin_proper`](DualPrimal.lean#L2728) · [`reciprocal_spectrum`](DualPrimal.lean#L3482) · [`crossed_reciprocal`](DualPrimal.lean#L3515) |
| [`pivot_pos`](DualPrimal.lean#L3563) | [`ratio_pos`](DualPrimal.lean#L2590) · [`shunt_pos`](DualPrimal.lean#L2594) |
| [`reduced_pos`](DualPrimal.lean#L3569) | [`ratio_pos`](DualPrimal.lean#L2590) · [`shunt_pos`](DualPrimal.lean#L2594) · [`pivot_pos`](DualPrimal.lean#L3563) |
| [`link_solution`](DualPrimal.lean#L3578) | [`form_unique`](DualPrimal.lean#L903) · [`split_test`](DualPrimal.lean#L1657) · [`pivot_pos`](DualPrimal.lean#L3563) · [`reduced_pos`](DualPrimal.lean#L3569) |
| [`parallel_work`](DualPrimal.lean#L3597) | [`split_test`](DualPrimal.lean#L1657) |
| [`link_mass_pos`](DualPrimal.lean#L3607) | [`reduced_pos`](DualPrimal.lean#L3569) |
| [`link_parallel`](DualPrimal.lean#L3610) | [`reduced_pos`](DualPrimal.lean#L3569) · [`link_solution`](DualPrimal.lean#L3578) · [`parallel_work`](DualPrimal.lean#L3597) |
| [`height_pos`](DualPrimal.lean#L3620) | [`ratio_pos`](DualPrimal.lean#L2590) · [`link_mass_pos`](DualPrimal.lean#L3607) |
| [`link_gain`](DualPrimal.lean#L3623) | [`ratio_pos`](DualPrimal.lean#L2590) · [`link_mass_pos`](DualPrimal.lean#L3607) |
| [`link_blocks`](DualPrimal.lean#L3641) | — |
| [`fixed_observation`](DualPrimal.lean#L3646) | — |
| [`link_denominator`](DualPrimal.lean#L3651) | [`direct_parallel`](DualPrimal.lean#L2674) · [`branch_exchange`](DualPrimal.lean#L2693) · [`link_parallel`](DualPrimal.lean#L3610) |
| [`link_numerator`](DualPrimal.lean#L3659) | [`link_gain`](DualPrimal.lean#L3623) · [`link_blocks`](DualPrimal.lean#L3641) |
| [`link_criterion`](DualPrimal.lean#L3666) | [`twin_member`](DualPrimal.lean#L2721) · [`link_mass_pos`](DualPrimal.lean#L3607) · [`link_denominator`](DualPrimal.lean#L3651) · [`link_numerator`](DualPrimal.lean#L3659) |
| [`link_spectrum`](DualPrimal.lean#L3685) | [`peak_spectrum`](DualPrimal.lean#L2249) · [`spectrum_iff_jumps`](DualPrimal.lean#L2254) · [`twin_active`](DualPrimal.lean#L2723) · [`twin_proper`](DualPrimal.lean#L2728) · [`link_criterion`](DualPrimal.lean#L3666) |
| [`half_peak`](DualPrimal.lean#L3693) | [`price_identity`](DualPrimal.lean#L2862) · [`price_pos`](DualPrimal.lean#L2869) |
| [`link_deluxe`](DualPrimal.lean#L3701) | [`price_pos`](DualPrimal.lean#L2869) · [`completion_invariant`](DualPrimal.lean#L3529) · [`link_blocks`](DualPrimal.lean#L3641) · [`link_spectrum`](DualPrimal.lean#L3685) · [`half_peak`](DualPrimal.lean#L3693) |
| [`equal_link_minimum`](DualPrimal.lean#L3709) | [`price_pos`](DualPrimal.lean#L2869) · [`price_lower`](DualPrimal.lean#L2874) · [`height_pos`](DualPrimal.lean#L3620) · [`link_spectrum`](DualPrimal.lean#L3685) · [`half_peak`](DualPrimal.lean#L3693) |
| [`equal_link_gap`](DualPrimal.lean#L3721) | [`link_deluxe`](DualPrimal.lean#L3701) · [`equal_link_minimum`](DualPrimal.lean#L3709) |
| [`middle_example`](DualPrimal.lean#L3730) | [`equal_link_gap`](DualPrimal.lean#L3721) |
| [`cost_difference`](DualPrimal.lean#L3759) | [`ratio_pos`](DualPrimal.lean#L2590) |
| [`isolated_cost`](DualPrimal.lean#L3767) | [`exact_weight`](DualPrimal.lean#L644) · [`ratio_pos`](DualPrimal.lean#L2590) · [`cost_difference`](DualPrimal.lean#L3759) |
| [`isolated_min`](DualPrimal.lean#L3782) | [`gain_ge`](DualPrimal.lean#L640) · [`exact_weight`](DualPrimal.lean#L644) · [`ratio_pos`](DualPrimal.lean#L2590) · [`height_pos`](DualPrimal.lean#L3620) · [`isolated_cost`](DualPrimal.lean#L3767) |
| [`imbalance_pos`](DualPrimal.lean#L3789) | [`height_pos`](DualPrimal.lean#L3620) |
| [`crossing_data`](DualPrimal.lean#L3797) | [`ratio_pos`](DualPrimal.lean#L2590) · [`cost_difference`](DualPrimal.lean#L3759) · [`imbalance_pos`](DualPrimal.lean#L3789) |
| [`crossing_min`](DualPrimal.lean#L3838) | [`gain_fall`](DualPrimal.lean#L1052) · [`ratio_pos`](DualPrimal.lean#L2590) · [`height_pos`](DualPrimal.lean#L3620) · [`crossing_data`](DualPrimal.lean#L3797) |
| [`reflect_peak`](DualPrimal.lean#L3850) | — |
| [`unique_link_choice`](DualPrimal.lean#L3853) | [`isolated_min`](DualPrimal.lean#L3782) · [`crossing_min`](DualPrimal.lean#L3838) · [`reflect_peak`](DualPrimal.lean#L3850) |
| [`optimal_links`](DualPrimal.lean#L3866) | [`link_spectrum`](DualPrimal.lean#L3685) · [`unique_link_choice`](DualPrimal.lean#L3853) |
| [`parts_definite`](DualPrimal.lean#L3894) | — |
| [`jointMin_pos`](DualPrimal.lean#L3906) | — |
| [`jointMin_split`](DualPrimal.lean#L3912) | — |
| [`jointMin_least`](DualPrimal.lean#L3918) | [`jointMin_split`](DualPrimal.lean#L3912) |
| [`diagCost_formula`](DualPrimal.lean#L3928) | [`jointMin_split`](DualPrimal.lean#L3912) |
| [`all_active`](DualPrimal.lean#L3941) | [`diagCost_formula`](DualPrimal.lean#L3928) |
| [`mix_identity`](DualPrimal.lean#L3947) | [`diagCost_formula`](DualPrimal.lean#L3928) |
| [`mix_lower`](DualPrimal.lean#L3953) | [`mix_identity`](DualPrimal.lean#L3947) |
| [`fixed_pair_minimum`](DualPrimal.lean#L3960) | [`all_active`](DualPrimal.lean#L3941) · [`mix_lower`](DualPrimal.lean#L3953) |
| [`tailor_pair`](DualPrimal.lean#L3976) | [`diagCost_formula`](DualPrimal.lean#L3928) |
| [`single_test_maximum`](DualPrimal.lean#L3993) | [`jointMin_pos`](DualPrimal.lean#L3906) · [`diagCost_formula`](DualPrimal.lean#L3928) · [`tailor_pair`](DualPrimal.lean#L3976) |
| [`two_weight_gap`](DualPrimal.lean#L4005) | [`fixed_pair_minimum`](DualPrimal.lean#L3960) · [`single_test_maximum`](DualPrimal.lean#L3993) |
| [`window_order`](DualPrimal.lean#L4028) | [`jointMin_pos`](DualPrimal.lean#L3906) |
| [`window_mono`](DualPrimal.lean#L4034) | — |
| [`fixed_window_mono`](DualPrimal.lean#L4038) | [`window_mono`](DualPrimal.lean#L4034) |
| [`test_window_antitone`](DualPrimal.lean#L4043) | [`window_mono`](DualPrimal.lean#L4034) |
| [`window_iff`](DualPrimal.lean#L4047) | — |
| [`clip_lower`](DualPrimal.lean#L4055) | — |
| [`clip_nonnegative`](DualPrimal.lean#L4065) | — |
| [`clip_attained`](DualPrimal.lean#L4081) | [`clip_nonnegative`](DualPrimal.lean#L4065) |
| [`scaled_diagonal`](DualPrimal.lean#L4105) | [`diagCost_formula`](DualPrimal.lean#L3928) |
| [`fit_lower`](DualPrimal.lean#L4111) | [`window_iff`](DualPrimal.lean#L4047) · [`clip_lower`](DualPrimal.lean#L4055) · [`scaled_diagonal`](DualPrimal.lean#L4105) |
| [`fit_attained`](DualPrimal.lean#L4119) | [`window_iff`](DualPrimal.lean#L4047) · [`clip_attained`](DualPrimal.lean#L4081) · [`scaled_diagonal`](DualPrimal.lean#L4105) |
| [`test_iff_fit`](DualPrimal.lean#L4131) | [`fit_lower`](DualPrimal.lean#L4111) · [`fit_attained`](DualPrimal.lean#L4119) |
| [`jump_scale`](DualPrimal.lean#L4149) | — |
| [`jump_range`](DualPrimal.lean#L4154) | [`jump_scale`](DualPrimal.lean#L4149) |
| [`faceDen_positive`](DualPrimal.lean#L4162) | — |
| [`fit_scale`](DualPrimal.lean#L4166) | — |
| [`fit_sort`](DualPrimal.lean#L4175) | — |
| [`jump_fold`](DualPrimal.lean#L4185) | [`jump_scale`](DualPrimal.lean#L4149) · [`fit_scale`](DualPrimal.lean#L4166) · [`fit_sort`](DualPrimal.lean#L4175) |
| [`fit_signed`](DualPrimal.lean#L4207) | [`jump_range`](DualPrimal.lean#L4154) · [`jump_fold`](DualPrimal.lean#L4185) |
| [`peak_greatest`](DualPrimal.lean#L4216) | [`jointMin_pos`](DualPrimal.lean#L3906) · [`test_iff_fit`](DualPrimal.lean#L4131) · [`fit_signed`](DualPrimal.lean#L4207) |
| [`peak_directions`](DualPrimal.lean#L4229) | [`test_iff_fit`](DualPrimal.lean#L4131) · [`jump_scale`](DualPrimal.lean#L4149) · [`jump_range`](DualPrimal.lean#L4154) · [`jump_fold`](DualPrimal.lean#L4185) |
| [`end_slack`](DualPrimal.lean#L4260) | [`scaled_diagonal`](DualPrimal.lean#L4105) |
| [`endpoint_bound`](DualPrimal.lean#L4267) | [`end_slack`](DualPrimal.lean#L4260) |
| [`endpoint_test`](DualPrimal.lean#L4280) | [`test_iff_fit`](DualPrimal.lean#L4131) |
| [`endpoint_unique`](DualPrimal.lean#L4288) | [`diagCost_formula`](DualPrimal.lean#L3928) |
| [`box_fixed_optimum`](DualPrimal.lean#L4303) | [`all_active`](DualPrimal.lean#L3941) · [`fixed_pair_minimum`](DualPrimal.lean#L3960) · [`window_order`](DualPrimal.lean#L4028) · [`endpoint_bound`](DualPrimal.lean#L4267) · [`endpoint_test`](DualPrimal.lean#L4280) · [`endpoint_unique`](DualPrimal.lean#L4288) |
| [`end_positive`](DualPrimal.lean#L4321) | — |
| [`first_window_peak`](DualPrimal.lean#L4325) | [`fit_lower`](DualPrimal.lean#L4111) · [`test_iff_fit`](DualPrimal.lean#L4131) · [`endpoint_bound`](DualPrimal.lean#L4267) · [`endpoint_test`](DualPrimal.lean#L4280) |
| [`first_unique_ratio`](DualPrimal.lean#L4340) | [`fit_lower`](DualPrimal.lean#L4111) · [`test_iff_fit`](DualPrimal.lean#L4131) · [`end_slack`](DualPrimal.lean#L4260) · [`endpoint_test`](DualPrimal.lean#L4280) · [`first_window_peak`](DualPrimal.lean#L4325) |
| [`fit_two_arcs`](DualPrimal.lean#L4363) | — |
| [`arc_comparison`](DualPrimal.lean#L4380) | — |
| [`outer_below`](DualPrimal.lean#L4386) | [`faceDen_positive`](DualPrimal.lean#L4162) · [`arc_comparison`](DualPrimal.lean#L4380) |
| [`tied_ratios`](DualPrimal.lean#L4402) | [`fit_two_arcs`](DualPrimal.lean#L4363) |
| [`fit_antitone`](DualPrimal.lean#L4417) | — |
| [`zero_ratio`](DualPrimal.lean#L4427) | — |
| [`axis_strict`](DualPrimal.lean#L4434) | [`fit_two_arcs`](DualPrimal.lean#L4363) · [`outer_below`](DualPrimal.lean#L4386) |
| [`plateau_peak`](DualPrimal.lean#L4446) | [`fit_antitone`](DualPrimal.lean#L4417) · [`zero_ratio`](DualPrimal.lean#L4427) · [`axis_strict`](DualPrimal.lean#L4434) |
| [`contact_root`](DualPrimal.lean#L4484) | — |
| [`contact_exists`](DualPrimal.lean#L4502) | [`contact_root`](DualPrimal.lean#L4484) |
| [`contact_square`](DualPrimal.lean#L4518) | — |
| [`contact_equation`](DualPrimal.lean#L4526) | — |
| [`contact_larger_root`](DualPrimal.lean#L4534) | [`faceDen_positive`](DualPrimal.lean#L4162) · [`contact_equation`](DualPrimal.lean#L4526) |
| [`interior_contact`](DualPrimal.lean#L4556) | [`contact_exists`](DualPrimal.lean#L4502) · [`contact_larger_root`](DualPrimal.lean#L4534) |
| [`contact_bounds`](DualPrimal.lean#L4562) | [`faceDen_positive`](DualPrimal.lean#L4162) · [`contact_square`](DualPrimal.lean#L4518) |
| [`interior_peak`](DualPrimal.lean#L4582) | [`fit_two_arcs`](DualPrimal.lean#L4363) · [`outer_below`](DualPrimal.lean#L4386) · [`contact_square`](DualPrimal.lean#L4518) · [`interior_contact`](DualPrimal.lean#L4556) |
| [`fitted_peak`](DualPrimal.lean#L4625) | [`end_positive`](DualPrimal.lean#L4321) · [`first_window_peak`](DualPrimal.lean#L4325) · [`first_unique_ratio`](DualPrimal.lean#L4340) · [`tied_ratios`](DualPrimal.lean#L4402) · [`plateau_peak`](DualPrimal.lean#L4446) · [`interior_contact`](DualPrimal.lean#L4556) · [`contact_bounds`](DualPrimal.lean#L4562) · [`interior_peak`](DualPrimal.lean#L4582) |
| [`box_fitted_optimum`](DualPrimal.lean#L4659) | [`peak_greatest`](DualPrimal.lean#L4216) · [`fitted_peak`](DualPrimal.lean#L4625) |
| [`all_peak_directions`](DualPrimal.lean#L4663) | [`jump_range`](DualPrimal.lean#L4154) · [`peak_directions`](DualPrimal.lean#L4229) · [`fitted_peak`](DualPrimal.lean#L4625) |
| [`middle_strict`](DualPrimal.lean#L4668) | [`interior_contact`](DualPrimal.lean#L4556) · [`contact_bounds`](DualPrimal.lean#L4562) |
| [`opening_threshold`](DualPrimal.lean#L4675) | [`middle_strict`](DualPrimal.lean#L4668) |
| [`fixed_threshold`](DualPrimal.lean#L4689) | — |
| [`saturation_threshold`](DualPrimal.lean#L4701) | [`fixed_pair_minimum`](DualPrimal.lean#L3960) · [`box_fixed_optimum`](DualPrimal.lean#L4303) · [`middle_strict`](DualPrimal.lean#L4668) · [`opening_threshold`](DualPrimal.lean#L4675) |
| [`gap_saturates`](DualPrimal.lean#L4716) | [`window_order`](DualPrimal.lean#L4028) · [`box_fixed_optimum`](DualPrimal.lean#L4303) · [`box_fitted_optimum`](DualPrimal.lean#L4659) · [`opening_threshold`](DualPrimal.lean#L4675) · [`fixed_threshold`](DualPrimal.lean#L4689) · [`saturation_threshold`](DualPrimal.lean#L4701) |
| [`bounded_thresholds`](DualPrimal.lean#L4734) | [`fixed_pair_minimum`](DualPrimal.lean#L3960) · [`window_order`](DualPrimal.lean#L4028) · [`box_fixed_optimum`](DualPrimal.lean#L4303) · [`box_fitted_optimum`](DualPrimal.lean#L4659) · [`opening_threshold`](DualPrimal.lean#L4675) · [`fixed_threshold`](DualPrimal.lean#L4689) · [`saturation_threshold`](DualPrimal.lean#L4701) |
| [`printed_denominator`](DualPrimal.lean#L4764) | — |
| [`ray_value`](DualPrimal.lean#L4768) | [`jointMin_pos`](DualPrimal.lean#L3906) · [`fit_lower`](DualPrimal.lean#L4111) · [`fit_attained`](DualPrimal.lean#L4119) · [`printed_denominator`](DualPrimal.lean#L4764) |
| [`ray_test_iff`](DualPrimal.lean#L4783) | [`jointMin_pos`](DualPrimal.lean#L3906) · [`test_iff_fit`](DualPrimal.lean#L4131) · [`printed_denominator`](DualPrimal.lean#L4764) |
| [`max_of_ray_minima`](DualPrimal.lean#L4790) | [`box_fitted_optimum`](DualPrimal.lean#L4659) · [`ray_test_iff`](DualPrimal.lean#L4783) |
| [`fixed_attains`](DualPrimal.lean#L4801) | [`jointMin_pos`](DualPrimal.lean#L3906) · [`diagCost_formula`](DualPrimal.lean#L3928) · [`all_active`](DualPrimal.lean#L3941) |
| [`fixed_upper_iff`](DualPrimal.lean#L4812) | [`jointMin_pos`](DualPrimal.lean#L3906) · [`diagCost_formula`](DualPrimal.lean#L3928) |
| [`min_of_fixed_maxima`](DualPrimal.lean#L4828) | [`box_fixed_optimum`](DualPrimal.lean#L4303) · [`fixed_attains`](DualPrimal.lean#L4801) · [`fixed_upper_iff`](DualPrimal.lean#L4812) |
| [`active_ratio_iff`](DualPrimal.lean#L4838) | [`all_peak_directions`](DualPrimal.lean#L4663) · [`ray_test_iff`](DualPrimal.lean#L4783) · [`max_of_ray_minima`](DualPrimal.lean#L4790) |
| [`first_threshold_ties`](DualPrimal.lean#L4844) | [`active_ratio_iff`](DualPrimal.lean#L4838) |
| [`plateau_directions`](DualPrimal.lean#L4850) | [`jump_scale`](DualPrimal.lean#L4149) · [`saturation_threshold`](DualPrimal.lean#L4701) · [`active_ratio_iff`](DualPrimal.lean#L4838) |
| [`window_forms`](DualPrimal.lean#L4901) | — |
| [`window_pair_surjective`](DualPrimal.lean#L4925) | — |
| [`window_input`](DualPrimal.lean#L4936) | [`window_forms`](DualPrimal.lean#L4901) |
| [`window_output`](DualPrimal.lean#L4942) | [`in_free`](DualPrimal.lean#L2339) · [`window_forms`](DualPrimal.lean#L4901) |
| [`diagonal_floor`](DualPrimal.lean#L4956) | [`jointMin_pos`](DualPrimal.lean#L3906) · [`jointMin_least`](DualPrimal.lean#L3918) |
| [`assembled_criterion`](DualPrimal.lean#L4963) | [`jointMin_least`](DualPrimal.lean#L3918) · [`window_pair_surjective`](DualPrimal.lean#L4925) · [`window_input`](DualPrimal.lean#L4936) · [`window_output`](DualPrimal.lean#L4942) · [`diagonal_floor`](DualPrimal.lean#L4956) |
| [`window_top_iff`](DualPrimal.lean#L4979) | [`free_active`](DualPrimal.lean#L2341) · [`free_proper`](DualPrimal.lean#L2346) · [`face_peak`](DualPrimal.lean#L3223) · [`residual_minimum`](DualPrimal.lean#L3411) · [`assembled_criterion`](DualPrimal.lean#L4963) |
| [`corner_extrema`](DualPrimal.lean#L4995) | [`free_active`](DualPrimal.lean#L2341) · [`free_proper`](DualPrimal.lean#L2346) · [`face_peak`](DualPrimal.lean#L3223) · [`window_top_iff`](DualPrimal.lean#L4979) |
| [`bounded_bddc`](DualPrimal.lean#L5001) | [`box_fixed_optimum`](DualPrimal.lean#L4303) · [`window_top_iff`](DualPrimal.lean#L4979) |
| [`ratio_homogeneous`](DualPrimal.lean#L5018) | [`diagCost_formula`](DualPrimal.lean#L3928) |
| [`ratio_swap`](DualPrimal.lean#L5027) | [`diagCost_formula`](DualPrimal.lean#L3928) |
| [`ratio_chart_max`](DualPrimal.lean#L5036) | [`jointMin_pos`](DualPrimal.lean#L3906) · [`ratio_homogeneous`](DualPrimal.lean#L5018) |
| [`fixed_ratio_max`](DualPrimal.lean#L5059) | [`fixed_upper_iff`](DualPrimal.lean#L4812) · [`ratio_swap`](DualPrimal.lean#L5027) · [`ratio_chart_max`](DualPrimal.lean#L5036) |
| [`spectrum_equals_peak`](DualPrimal.lean#L5085) | [`fixed_upper_iff`](DualPrimal.lean#L4812) · [`window_top_iff`](DualPrimal.lean#L4979) · [`corner_extrema`](DualPrimal.lean#L4995) · [`fixed_ratio_max`](DualPrimal.lean#L5059) |
| [`fitting_strict`](DualPrimal.lean#L5094) | — |
| [`fitted_strict_before`](DualPrimal.lean#L5113) | [`faceDen_positive`](DualPrimal.lean#L4162) · [`zero_ratio`](DualPrimal.lean#L4427) · [`fitted_peak`](DualPrimal.lean#L4625) · [`saturation_threshold`](DualPrimal.lean#L4701) · [`fitting_strict`](DualPrimal.lean#L5094) |
| [`fitted_value_drop`](DualPrimal.lean#L5131) | [`saturation_threshold`](DualPrimal.lean#L4701) · [`fitted_strict_before`](DualPrimal.lean#L5113) |
| [`gap_growth`](DualPrimal.lean#L5143) | [`fixed_threshold`](DualPrimal.lean#L4689) · [`fitted_value_drop`](DualPrimal.lean#L5131) |
| [`full_interval`](DualPrimal.lean#L5149) | [`fixed_threshold`](DualPrimal.lean#L4689) · [`saturation_threshold`](DualPrimal.lean#L4701) · [`gap_saturates`](DualPrimal.lean#L4716) · [`max_of_ray_minima`](DualPrimal.lean#L4790) · [`min_of_fixed_maxima`](DualPrimal.lean#L4828) |
| [`den_strict`](DualPrimal.lean#L5174) | [`jointMin_pos`](DualPrimal.lean#L3906) · [`printed_denominator`](DualPrimal.lean#L4764) |
| [`axis_unrestricted`](DualPrimal.lean#L5178) | [`jointMin_pos`](DualPrimal.lean#L3906) · [`diagCost_formula`](DualPrimal.lean#L3928) |
| [`real_ray_value`](DualPrimal.lean#L5188) | [`jointMin_pos`](DualPrimal.lean#L3906) · [`diagCost_formula`](DualPrimal.lean#L3928) · [`printed_denominator`](DualPrimal.lean#L4764) · [`den_strict`](DualPrimal.lean#L5174) · [`axis_unrestricted`](DualPrimal.lean#L5178) |
| [`excess_nonneg`](DualPrimal.lean#L5215) | [`ray_value`](DualPrimal.lean#L4768) · [`real_ray_value`](DualPrimal.lean#L5188) |
| [`excess_axis`](DualPrimal.lean#L5220) | [`jointMin_pos`](DualPrimal.lean#L3906) · [`diagCost_formula`](DualPrimal.lean#L3928) · [`ray_value`](DualPrimal.lean#L4768) · [`excess_nonneg`](DualPrimal.lean#L5215) |
| [`ratio_positive`](DualPrimal.lean#L5232) | [`jump_scale`](DualPrimal.lean#L4149) |
| [`excess_scaled`](DualPrimal.lean#L5236) | [`jump_scale`](DualPrimal.lean#L4149) · [`jump_fold`](DualPrimal.lean#L4185) · [`den_strict`](DualPrimal.lean#L5174) |
| [`excess_aligned`](DualPrimal.lean#L5253) | [`faceDen_positive`](DualPrimal.lean#L4162) |
| [`excess_comparison`](DualPrimal.lean#L5262) | [`jump_scale`](DualPrimal.lean#L4149) · [`jump_fold`](DualPrimal.lean#L4185) · [`excess_nonneg`](DualPrimal.lean#L5215) · [`excess_scaled`](DualPrimal.lean#L5236) |
| [`excess_zero_iff`](DualPrimal.lean#L5272) | [`jump_scale`](DualPrimal.lean#L4149) · [`jump_range`](DualPrimal.lean#L4154) · [`den_strict`](DualPrimal.lean#L5174) · [`excess_scaled`](DualPrimal.lean#L5236) |
| [`change_radius_spec`](DualPrimal.lean#L5308) | — |
| [`change_sign_factor`](DualPrimal.lean#L5318) | [`change_radius_spec`](DualPrimal.lean#L5308) |
| [`change_before`](DualPrimal.lean#L5324) | [`change_radius_spec`](DualPrimal.lean#L5308) · [`change_sign_factor`](DualPrimal.lean#L5318) |
| [`change_after`](DualPrimal.lean#L5328) | [`change_sign_factor`](DualPrimal.lean#L5318) |
| [`split_distance`](DualPrimal.lean#L5333) | [`fit_two_arcs`](DualPrimal.lean#L4363) |
| [`early_distance`](DualPrimal.lean#L5350) | — |
| [`distance_under_full`](DualPrimal.lean#L5355) | [`split_distance`](DualPrimal.lean#L5333) |
| [`early_envelope`](DualPrimal.lean#L5363) | [`change_radius_spec`](DualPrimal.lean#L5308) · [`change_before`](DualPrimal.lean#L5324) · [`split_distance`](DualPrimal.lean#L5333) · [`early_distance`](DualPrimal.lean#L5350) · [`distance_under_full`](DualPrimal.lean#L5355) |
| [`distance_square`](DualPrimal.lean#L5376) | — |
| [`distance_outer`](DualPrimal.lean#L5382) | — |
| [`arc_ratio_lt`](DualPrimal.lean#L5388) | [`change_after`](DualPrimal.lean#L5328) |
| [`distance_arc_bound`](DualPrimal.lean#L5396) | [`faceDen_positive`](DualPrimal.lean#L4162) · [`change_radius_spec`](DualPrimal.lean#L5308) · [`change_after`](DualPrimal.lean#L5328) · [`split_distance`](DualPrimal.lean#L5333) · [`distance_square`](DualPrimal.lean#L5376) · [`distance_outer`](DualPrimal.lean#L5382) · [`arc_ratio_lt`](DualPrimal.lean#L5388) |
| [`distance_antitone`](DualPrimal.lean#L5425) | [`fit_antitone`](DualPrimal.lean#L4417) |
| [`strict_ceiling`](DualPrimal.lean#L5432) | [`change_radius_spec`](DualPrimal.lean#L5308) · [`distance_arc_bound`](DualPrimal.lean#L5396) · [`distance_antitone`](DualPrimal.lean#L5425) |
| [`early_distance_eq`](DualPrimal.lean#L5440) | [`change_radius_spec`](DualPrimal.lean#L5308) · [`change_sign_factor`](DualPrimal.lean#L5318) · [`change_before`](DualPrimal.lean#L5324) · [`split_distance`](DualPrimal.lean#L5333) · [`early_distance`](DualPrimal.lean#L5350) · [`early_envelope`](DualPrimal.lean#L5363) |
| [`arc_excess_margin`](DualPrimal.lean#L5474) | — |
| [`excess_threshold`](DualPrimal.lean#L5479) | [`change_radius_spec`](DualPrimal.lean#L5308) · [`arc_excess_margin`](DualPrimal.lean#L5474) |
| [`excess_ceiling`](DualPrimal.lean#L5503) | [`jump_range`](DualPrimal.lean#L4154) · [`faceDen_positive`](DualPrimal.lean#L4162) · [`excess_axis`](DualPrimal.lean#L5220) · [`ratio_positive`](DualPrimal.lean#L5232) · [`excess_comparison`](DualPrimal.lean#L5262) · [`strict_ceiling`](DualPrimal.lean#L5432) |
| [`excess_approach`](DualPrimal.lean#L5513) | [`excess_nonneg`](DualPrimal.lean#L5215) · [`excess_aligned`](DualPrimal.lean#L5253) |
| [`excess_before`](DualPrimal.lean#L5540) | [`early_envelope`](DualPrimal.lean#L5363) · [`arc_ratio_lt`](DualPrimal.lean#L5388) · [`distance_arc_bound`](DualPrimal.lean#L5396) · [`early_distance_eq`](DualPrimal.lean#L5440) |
| [`sharp_excess`](DualPrimal.lean#L5560) | [`jump_range`](DualPrimal.lean#L4154) · [`faceDen_positive`](DualPrimal.lean#L4162) · [`excess_axis`](DualPrimal.lean#L5220) · [`excess_aligned`](DualPrimal.lean#L5253) · [`excess_comparison`](DualPrimal.lean#L5262) · [`excess_threshold`](DualPrimal.lean#L5479) · [`excess_ceiling`](DualPrimal.lean#L5503) · [`excess_approach`](DualPrimal.lean#L5513) · [`excess_before`](DualPrimal.lean#L5540) |
| [`excess_active_iff`](DualPrimal.lean#L5588) | [`jump_scale`](DualPrimal.lean#L4149) · [`jump_range`](DualPrimal.lean#L4154) · [`jump_fold`](DualPrimal.lean#L4185) · [`den_strict`](DualPrimal.lean#L5174) · [`excess_axis`](DualPrimal.lean#L5220) · [`excess_scaled`](DualPrimal.lean#L5236) · [`excess_threshold`](DualPrimal.lean#L5479) · [`excess_before`](DualPrimal.lean#L5540) |
| [`pointwise_exact`](DualPrimal.lean#L5616) | [`excess_axis`](DualPrimal.lean#L5220) · [`ratio_positive`](DualPrimal.lean#L5232) · [`excess_zero_iff`](DualPrimal.lean#L5272) |
| [`not_uniform`](DualPrimal.lean#L5628) | [`excess_approach`](DualPrimal.lean#L5513) · [`pointwise_exact`](DualPrimal.lean#L5616) |
| [`excess_limit`](DualPrimal.lean#L5634) | [`faceDen_positive`](DualPrimal.lean#L4162) · [`excess_axis`](DualPrimal.lean#L5220) · [`excess_aligned`](DualPrimal.lean#L5253) |
| [`distance_tail`](DualPrimal.lean#L5658) | — |
| [`cone_identity`](DualPrimal.lean#L5664) | — |
| [`distance_order`](DualPrimal.lean#L5670) | [`faceDen_positive`](DualPrimal.lean#L4162) · [`den_strict`](DualPrimal.lean#L5174) · [`distance_tail`](DualPrimal.lean#L5658) · [`cone_identity`](DualPrimal.lean#L5664) |
| [`cone_maximum`](DualPrimal.lean#L5689) | [`jump_range`](DualPrimal.lean#L4154) · [`faceDen_positive`](DualPrimal.lean#L4162) · [`excess_nonneg`](DualPrimal.lean#L5215) · [`excess_axis`](DualPrimal.lean#L5220) · [`excess_aligned`](DualPrimal.lean#L5253) · [`excess_comparison`](DualPrimal.lean#L5262) · [`excess_zero_iff`](DualPrimal.lean#L5272) · [`distance_tail`](DualPrimal.lean#L5658) · [`distance_order`](DualPrimal.lean#L5670) |
| [`scaled_identity`](DualPrimal.lean#L5716) | [`cone_maximum`](DualPrimal.lean#L5689) |
| [`profile_identity`](DualPrimal.lean#L5723) | [`faceDen_positive`](DualPrimal.lean#L4162) · [`scaled_identity`](DualPrimal.lean#L5716) |
| [`profile_all`](DualPrimal.lean#L5737) | [`excess_axis`](DualPrimal.lean#L5220) · [`profile_identity`](DualPrimal.lean#L5723) |
| [`profile_side`](DualPrimal.lean#L5747) | [`faceDen_positive`](DualPrimal.lean#L4162) · [`profile_all`](DualPrimal.lean#L5737) |
| [`correction_identity`](DualPrimal.lean#L5770) | [`profile_all`](DualPrimal.lean#L5737) |
| [`correction_peak`](DualPrimal.lean#L5780) | — |
| [`correction_uniform`](DualPrimal.lean#L5791) | [`profile_side`](DualPrimal.lean#L5747) · [`correction_identity`](DualPrimal.lean#L5770) |
| [`scaled_absolute`](DualPrimal.lean#L5824) | [`profile_side`](DualPrimal.lean#L5747) |
| [`profile_uniform`](DualPrimal.lean#L5830) | [`correction_peak`](DualPrimal.lean#L5780) · [`correction_uniform`](DualPrimal.lean#L5791) · [`scaled_absolute`](DualPrimal.lean#L5824) |
| [`sharp_profile_bracket`](DualPrimal.lean#L5844) | [`correction_peak`](DualPrimal.lean#L5780) · [`correction_uniform`](DualPrimal.lean#L5791) · [`scaled_absolute`](DualPrimal.lean#L5824) |
| [`sharp_profile_limit`](DualPrimal.lean#L5859) | [`correction_peak`](DualPrimal.lean#L5780) · [`correction_uniform`](DualPrimal.lean#L5791) · [`sharp_profile_bracket`](DualPrimal.lean#L5844) |
| [`soft_residual`](DualPrimal.lean#L5886) | — |
| [`filter_identity`](DualPrimal.lean#L5903) | [`excess_aligned`](DualPrimal.lean#L5253) · [`soft_residual`](DualPrimal.lean#L5886) |
| [`fixed_active_iff`](DualPrimal.lean#L5915) | [`jointMin_pos`](DualPrimal.lean#L3906) · [`end_slack`](DualPrimal.lean#L4260) · [`fixed_threshold`](DualPrimal.lean#L4689) · [`printed_denominator`](DualPrimal.lean#L4764) |
| [`small_ratio_bounds`](DualPrimal.lean#L5948) | — |
| [`scaled_range`](DualPrimal.lean#L5956) | — |
| [`finite_peak_root`](DualPrimal.lean#L5960) | [`small_ratio_bounds`](DualPrimal.lean#L5948) · [`scaled_range`](DualPrimal.lean#L5956) |
| [`peak_cross`](DualPrimal.lean#L5985) | — |
| [`peak_slack_pos`](DualPrimal.lean#L5991) | [`faceDen_positive`](DualPrimal.lean#L4162) · [`small_ratio_bounds`](DualPrimal.lean#L5948) · [`scaled_range`](DualPrimal.lean#L5956) |
| [`inverse_width`](DualPrimal.lean#L6004) | — |
| [`finite_profile_eq`](DualPrimal.lean#L6009) | [`profile_all`](DualPrimal.lean#L5737) |
| [`finite_strict_peak`](DualPrimal.lean#L6016) | [`faceDen_positive`](DualPrimal.lean#L4162) · [`peak_cross`](DualPrimal.lean#L5985) · [`peak_slack_pos`](DualPrimal.lean#L5991) · [`inverse_width`](DualPrimal.lean#L6004) · [`finite_profile_eq`](DualPrimal.lean#L6009) |
| [`finite_peak_characterization`](DualPrimal.lean#L6035) | [`finite_peak_root`](DualPrimal.lean#L5960) · [`inverse_width`](DualPrimal.lean#L6004) · [`finite_strict_peak`](DualPrimal.lean#L6016) |
| [`peak_displacement`](DualPrimal.lean#L6064) | [`small_ratio_bounds`](DualPrimal.lean#L5948) · [`scaled_range`](DualPrimal.lean#L5956) · [`inverse_width`](DualPrimal.lean#L6004) · [`finite_peak_characterization`](DualPrimal.lean#L6035) |
| [`finite_peak_limit`](DualPrimal.lean#L6090) | [`peak_displacement`](DualPrimal.lean#L6064) |
| [`factor_order`](DualPrimal.lean#L6124) | — |
| [`finite_peak_moves`](DualPrimal.lean#L6138) | [`faceDen_positive`](DualPrimal.lean#L4162) · [`small_ratio_bounds`](DualPrimal.lean#L5948) · [`scaled_range`](DualPrimal.lean#L5956) · [`inverse_width`](DualPrimal.lean#L6004) · [`finite_peak_characterization`](DualPrimal.lean#L6035) · [`factor_order`](DualPrimal.lean#L6124) |
| [`displacement_remainder`](DualPrimal.lean#L6175) | [`finite_peak_characterization`](DualPrimal.lean#L6035) |
| [`scaled_shift_above`](DualPrimal.lean#L6183) | [`small_ratio_bounds`](DualPrimal.lean#L5948) · [`scaled_range`](DualPrimal.lean#L5956) · [`inverse_width`](DualPrimal.lean#L6004) · [`finite_peak_characterization`](DualPrimal.lean#L6035) · [`peak_displacement`](DualPrimal.lean#L6064) · [`displacement_remainder`](DualPrimal.lean#L6175) |
| [`second_shift_limit`](DualPrimal.lean#L6207) | [`finite_peak_limit`](DualPrimal.lean#L6090) · [`displacement_remainder`](DualPrimal.lean#L6175) |
| [`phase_den_pos`](DualPrimal.lean#L6243) | — |
| [`switch_strict`](DualPrimal.lean#L6252) | — |
| [`first_small`](DualPrimal.lean#L6259) | — |
| [`switch_data`](DualPrimal.lean#L6273) | [`first_small`](DualPrimal.lean#L6259) |
| [`choice_data`](DualPrimal.lean#L6282) | [`switch_strict`](DualPrimal.lean#L6252) · [`switch_data`](DualPrimal.lean#L6273) |
| [`phase_slack`](DualPrimal.lean#L6294) | — |
| [`phase_bound_best`](DualPrimal.lean#L6302) | [`choice_data`](DualPrimal.lean#L6282) · [`phase_slack`](DualPrimal.lean#L6294) |
| [`phase_fixed_unique`](DualPrimal.lean#L6308) | [`choice_data`](DualPrimal.lean#L6282) · [`phase_slack`](DualPrimal.lean#L6294) |
| [`phase_fixed_least`](DualPrimal.lean#L6341) | [`phase_den_pos`](DualPrimal.lean#L6243) · [`choice_data`](DualPrimal.lean#L6282) · [`phase_slack`](DualPrimal.lean#L6294) · [`phase_bound_best`](DualPrimal.lean#L6302) · [`phase_fixed_unique`](DualPrimal.lean#L6308) |
| [`phase_axis`](DualPrimal.lean#L6365) | — |
| [`phase_equal`](DualPrimal.lean#L6369) | — |
| [`phase_one_pos`](DualPrimal.lean#L6374) | [`phase_den_pos`](DualPrimal.lean#L6243) |
| [`phase_peak_exists`](DualPrimal.lean#L6377) | [`phase_one_pos`](DualPrimal.lean#L6374) |
| [`phase_floor`](DualPrimal.lean#L6387) | [`phase_axis`](DualPrimal.lean#L6365) · [`phase_equal`](DualPrimal.lean#L6369) |
| [`phase_peak_unique`](DualPrimal.lean#L6396) | [`phase_one_pos`](DualPrimal.lean#L6374) |
| [`phase_fold`](DualPrimal.lean#L6403) | [`jump_scale`](DualPrimal.lean#L4149) |
| [`phase_peak_greatest`](DualPrimal.lean#L6425) | [`clip_lower`](DualPrimal.lean#L4055) · [`clip_attained`](DualPrimal.lean#L4081) · [`jump_range`](DualPrimal.lean#L4154) · [`jump_fold`](DualPrimal.lean#L4185) · [`phase_den_pos`](DualPrimal.lean#L6243) · [`phase_floor`](DualPrimal.lean#L6387) · [`phase_fold`](DualPrimal.lean#L6403) |
| [`phase_minimax`](DualPrimal.lean#L6456) | [`phase_den_pos`](DualPrimal.lean#L6243) · [`phase_fixed_least`](DualPrimal.lean#L6341) · [`phase_peak_greatest`](DualPrimal.lean#L6425) |
| [`phase_no_gain`](DualPrimal.lean#L6462) | [`switch_data`](DualPrimal.lean#L6273) · [`phase_equal`](DualPrimal.lean#L6369) · [`phase_minimax`](DualPrimal.lean#L6456) |
| [`phase_arcs`](DualPrimal.lean#L6481) | [`fit_two_arcs`](DualPrimal.lean#L4363) |
| [`phase_lim_small`](DualPrimal.lean#L6494) | — |
| [`phase_lim_large`](DualPrimal.lean#L6498) | — |
| [`phase_saturation_upper`](DualPrimal.lean#L6502) | [`phase_arcs`](DualPrimal.lean#L6481) · [`phase_lim_small`](DualPrimal.lean#L6494) · [`phase_lim_large`](DualPrimal.lean#L6498) |
| [`phase_saturation_iff`](DualPrimal.lean#L6520) | [`fit_antitone`](DualPrimal.lean#L4417) · [`phase_equal`](DualPrimal.lean#L6369) · [`phase_one_pos`](DualPrimal.lean#L6374) · [`phase_floor`](DualPrimal.lean#L6387) · [`phase_arcs`](DualPrimal.lean#L6481) · [`phase_lim_small`](DualPrimal.lean#L6494) · [`phase_lim_large`](DualPrimal.lean#L6498) · [`phase_saturation_upper`](DualPrimal.lean#L6502) |
| [`phase_balanced`](DualPrimal.lean#L6553) | — |
| [`phase_open_data`](DualPrimal.lean#L6559) | [`first_small`](DualPrimal.lean#L6259) · [`phase_balanced`](DualPrimal.lean#L6553) |
| [`phase_open_iff`](DualPrimal.lean#L6569) | [`clip_lower`](DualPrimal.lean#L4055) · [`phase_slack`](DualPrimal.lean#L6294) · [`phase_axis`](DualPrimal.lean#L6365) · [`phase_one_pos`](DualPrimal.lean#L6374) · [`phase_floor`](DualPrimal.lean#L6387) · [`phase_no_gain`](DualPrimal.lean#L6462) · [`phase_open_data`](DualPrimal.lean#L6559) |
| [`phase_middle_root`](DualPrimal.lean#L6612) | [`switch_strict`](DualPrimal.lean#L6252) · [`switch_data`](DualPrimal.lean#L6273) |
| [`phase_contact`](DualPrimal.lean#L6635) | [`phase_one_pos`](DualPrimal.lean#L6374) · [`phase_arcs`](DualPrimal.lean#L6481) |
| [`phase_mid_solution`](DualPrimal.lean#L6699) | [`switch_strict`](DualPrimal.lean#L6252) · [`switch_data`](DualPrimal.lean#L6273) · [`phase_peak_unique`](DualPrimal.lean#L6396) · [`phase_middle_root`](DualPrimal.lean#L6612) · [`phase_contact`](DualPrimal.lean#L6635) |
| [`phase_tied`](DualPrimal.lean#L6714) | [`phase_arcs`](DualPrimal.lean#L6481) |
| [`phase_after_tie`](DualPrimal.lean#L6719) | [`phase_axis`](DualPrimal.lean#L6365) · [`phase_equal`](DualPrimal.lean#L6369) |
| [`phase_scale_criterion`](DualPrimal.lean#L6738) | [`switch_strict`](DualPrimal.lean#L6252) · [`first_small`](DualPrimal.lean#L6259) |
| [`phase_reference`](DualPrimal.lean#L6747) | [`phase_scale_criterion`](DualPrimal.lean#L6738) |
| [`phase_quarter`](DualPrimal.lean#L6753) | [`phase_scale_criterion`](DualPrimal.lean#L6738) |
| [`primalCoupling_range`](DualPrimal.lean#L6766) | — |
| [`primalCoupling_inverse`](DualPrimal.lean#L6771) | — |
| [`primalCoupling_anchors`](DualPrimal.lean#L6779) | — |
| [`primal_squares`](DualPrimal.lean#L6786) | — |
| [`primal_positive`](DualPrimal.lean#L6792) | [`primal_squares`](DualPrimal.lean#L6786) |
| [`primal_positive_iff`](DualPrimal.lean#L6807) | [`primal_positive`](DualPrimal.lean#L6792) |
| [`primal_split`](DualPrimal.lean#L6817) | — |
| [`primal_minimum`](DualPrimal.lean#L6825) | [`primal_split`](DualPrimal.lean#L6817) |
| [`primal_normalization`](DualPrimal.lean#L6837) | — |
| [`primal_family_anchor`](DualPrimal.lean#L6846) | — |
| [`phase_forms`](DualPrimal.lean#L6884) | — |
| [`phase_input`](DualPrimal.lean#L6892) | [`phase_forms`](DualPrimal.lean#L6884) |
| [`phase_output`](DualPrimal.lean#L6898) | [`in_free`](DualPrimal.lean#L2339) · [`phase_forms`](DualPrimal.lean#L6884) |
| [`phase_cost_unit`](DualPrimal.lean#L6915) | [`primal_normalization`](DualPrimal.lean#L6837) |
| [`primal_scale_positive`](DualPrimal.lean#L6921) | [`primalCoupling_range`](DualPrimal.lean#L6766) |
| [`phase_assembled_criterion`](DualPrimal.lean#L6927) | [`window_pair_surjective`](DualPrimal.lean#L4925) · [`primal_minimum`](DualPrimal.lean#L6825) · [`phase_input`](DualPrimal.lean#L6892) · [`phase_output`](DualPrimal.lean#L6898) · [`phase_cost_unit`](DualPrimal.lean#L6915) · [`primal_scale_positive`](DualPrimal.lean#L6921) |
| [`phase_spectrum`](DualPrimal.lean#L6955) | [`free_active`](DualPrimal.lean#L2341) · [`free_proper`](DualPrimal.lean#L2346) · [`face_peak`](DualPrimal.lean#L3223) · [`residual_minimum`](DualPrimal.lean#L3411) · [`primal_scale_positive`](DualPrimal.lean#L6921) · [`phase_assembled_criterion`](DualPrimal.lean#L6927) |
| [`phase_spectrum_iff`](DualPrimal.lean#L6975) | [`primal_scale_positive`](DualPrimal.lean#L6921) · [`phase_spectrum`](DualPrimal.lean#L6955) |
| [`primalCoupling_quarter`](DualPrimal.lean#L6983) | — |
| [`primalCoupling_two_fifths`](DualPrimal.lean#L6991) | — |
| [`phase_forms_anchor`](DualPrimal.lean#L6999) | — |
| [`phase_spectrum_anchor`](DualPrimal.lean#L7021) | [`phase_forms_anchor`](DualPrimal.lean#L6999) |
| [`phase_relative_contact`](DualPrimal.lean#L7034) | — |
| [`phase_relative`](DualPrimal.lean#L7060) | [`phase_relative_contact`](DualPrimal.lean#L7034) |
| [`relative_radicals_three`](DualPrimal.lean#L7097) | — |
| [`phase_relative_three`](DualPrimal.lean#L7114) | [`phase_relative`](DualPrimal.lean#L7060) · [`relative_radicals_three`](DualPrimal.lean#L7097) |
| [`phase_relative_sharp`](DualPrimal.lean#L7124) | [`phase_relative_contact`](DualPrimal.lean#L7034) · [`phase_relative`](DualPrimal.lean#L7060) |
| [`physical_parameter_strict`](DualPrimal.lean#L7142) | — |
| [`physical_left_strict`](DualPrimal.lean#L7151) | [`physical_parameter_strict`](DualPrimal.lean#L7142) |
| [`physical_right_strict`](DualPrimal.lean#L7165) | — |
| [`physical_right_transform`](DualPrimal.lean#L7187) | — |
| [`physical_gap_contact`](DualPrimal.lean#L7197) | [`physical_right_transform`](DualPrimal.lean#L7187) |
| [`physical_two_bounds`](DualPrimal.lean#L7219) | [`physical_right_transform`](DualPrimal.lean#L7187) |
| [`phase_physical_core`](DualPrimal.lean#L7231) | [`physical_parameter_strict`](DualPrimal.lean#L7142) · [`physical_left_strict`](DualPrimal.lean#L7151) · [`physical_right_strict`](DualPrimal.lean#L7165) · [`physical_gap_contact`](DualPrimal.lean#L7197) · [`physical_two_bounds`](DualPrimal.lean#L7219) |
| [`phase_physical_sharp`](DualPrimal.lean#L7266) | [`physical_gap_contact`](DualPrimal.lean#L7197) · [`phase_physical_core`](DualPrimal.lean#L7231) |
| [`phase_corner_iff`](DualPrimal.lean#L7281) | [`phase_lim_small`](DualPrimal.lean#L6494) · [`phase_lim_large`](DualPrimal.lean#L6498) · [`phase_saturation_iff`](DualPrimal.lean#L6520) |
| [`phase_two_sharp_bounds`](DualPrimal.lean#L7290) | [`phase_floor`](DualPrimal.lean#L6387) · [`phase_minimax`](DualPrimal.lean#L6456) · [`phase_open_data`](DualPrimal.lean#L6559) · [`phase_open_iff`](DualPrimal.lean#L6569) · [`phase_quarter`](DualPrimal.lean#L6753) · [`phase_relative_three`](DualPrimal.lean#L7114) · [`physical_gap_contact`](DualPrimal.lean#L7197) · [`phase_physical_core`](DualPrimal.lean#L7231) · [`phase_corner_iff`](DualPrimal.lean#L7281) |
| [`phase_attained`](DualPrimal.lean#L7336) | [`phase_peak_exists`](DualPrimal.lean#L6377) · [`phase_corner_iff`](DualPrimal.lean#L7281) · [`phase_two_sharp_bounds`](DualPrimal.lean#L7290) |
| [`phase_best_spectrum`](DualPrimal.lean#L7347) | [`choice_data`](DualPrimal.lean#L6282) · [`phase_bound_best`](DualPrimal.lean#L6302) · [`phase_fixed_unique`](DualPrimal.lean#L6308) · [`phase_fixed_least`](DualPrimal.lean#L6341) · [`primalCoupling_range`](DualPrimal.lean#L6766) · [`primal_scale_positive`](DualPrimal.lean#L6921) · [`phase_spectrum`](DualPrimal.lean#L6955) · [`phase_spectrum_iff`](DualPrimal.lean#L6975) |
| [`phase_path_signs`](DualPrimal.lean#L7380) | — |
| [`phase_fan`](DualPrimal.lean#L7416) | [`switch_strict`](DualPrimal.lean#L6252) · [`first_small`](DualPrimal.lean#L6259) · [`switch_data`](DualPrimal.lean#L6273) · [`phase_peak_unique`](DualPrimal.lean#L6396) · [`phase_contact`](DualPrimal.lean#L6635) · [`phase_path_signs`](DualPrimal.lean#L7380) |
| [`phase_path_limit`](DualPrimal.lean#L7439) | — |
| [`phase_selection_limit`](DualPrimal.lean#L7457) | [`phase_path_signs`](DualPrimal.lean#L7380) · [`phase_fan`](DualPrimal.lean#L7416) · [`phase_path_limit`](DualPrimal.lean#L7439) |
| [`phase_no_continuous_selection`](DualPrimal.lean#L7476) | [`phase_selection_limit`](DualPrimal.lean#L7457) |
| [`phase_before_axis`](DualPrimal.lean#L7489) | [`phase_arcs`](DualPrimal.lean#L6481) · [`phase_lim_small`](DualPrimal.lean#L6494) · [`phase_saturation_iff`](DualPrimal.lean#L6520) |
| [`phase_rate_balance`](DualPrimal.lean#L7508) | [`switch_data`](DualPrimal.lean#L6273) · [`phase_mid_solution`](DualPrimal.lean#L6699) · [`phase_before_axis`](DualPrimal.lean#L7489) |
| [`phase_rate_formula`](DualPrimal.lean#L7525) | [`switch_data`](DualPrimal.lean#L6273) · [`phase_rate_balance`](DualPrimal.lean#L7508) |
| [`phase_rate_value`](DualPrimal.lean#L7540) | [`switch_data`](DualPrimal.lean#L6273) · [`phase_one_pos`](DualPrimal.lean#L6374) · [`phase_arcs`](DualPrimal.lean#L6481) · [`phase_lim_small`](DualPrimal.lean#L6494) · [`phase_saturation_iff`](DualPrimal.lean#L6520) · [`phase_mid_solution`](DualPrimal.lean#L6699) |
| [`phase_root_continuous`](DualPrimal.lean#L7560) | — |
| [`phase_finite_rate_limit`](DualPrimal.lean#L7566) | [`phase_rate_formula`](DualPrimal.lean#L7525) · [`phase_root_continuous`](DualPrimal.lean#L7560) |
| [`phase_infinite_rate_limit`](DualPrimal.lean#L7576) | [`phase_rate_balance`](DualPrimal.lean#L7508) |
| [`phase_quarter_limit`](DualPrimal.lean#L7592) | [`phase_quarter`](DualPrimal.lean#L6753) · [`phase_finite_rate_limit`](DualPrimal.lean#L7566) |
| [`phase_mean_jump`](DualPrimal.lean#L7634) | — |
| [`phase_mean_center`](DualPrimal.lean#L7639) | — |
| [`phase_mean_direction`](DualPrimal.lean#L7651) | — |
| [`phase_moment_pos`](DualPrimal.lean#L7671) | [`first_small`](DualPrimal.lean#L6259) |
| [`phase_diagonal_data`](DualPrimal.lean#L7680) | [`phase_moment_pos`](DualPrimal.lean#L7671) |
| [`phase_mixed_excess`](DualPrimal.lean#L7694) | [`phase_mean_center`](DualPrimal.lean#L7639) · [`phase_moment_pos`](DualPrimal.lean#L7671) · [`phase_diagonal_data`](DualPrimal.lean#L7680) |
| [`phase_mixed_iff`](DualPrimal.lean#L7705) | [`phase_mean_center`](DualPrimal.lean#L7639) · [`phase_mean_direction`](DualPrimal.lean#L7651) · [`phase_moment_pos`](DualPrimal.lean#L7671) · [`phase_diagonal_data`](DualPrimal.lean#L7680) · [`phase_mixed_excess`](DualPrimal.lean#L7694) |
| [`phase_mixed_rank`](DualPrimal.lean#L7740) | [`phase_diagonal_data`](DualPrimal.lean#L7680) · [`phase_mixed_iff`](DualPrimal.lean#L7705) |
| [`phase_mixed_weights`](DualPrimal.lean#L7745) | [`phase_diagonal_data`](DualPrimal.lean#L7680) · [`phase_mixed_excess`](DualPrimal.lean#L7694) · [`phase_mixed_iff`](DualPrimal.lean#L7705) |
| [`phase_mixed_value`](DualPrimal.lean#L7761) | [`phase_mean_center`](DualPrimal.lean#L7639) · [`phase_moment_pos`](DualPrimal.lean#L7671) · [`phase_mixed_iff`](DualPrimal.lean#L7705) |
| [`phase_mixed_mass`](DualPrimal.lean#L7774) | [`phase_moment_pos`](DualPrimal.lean#L7671) · [`phase_diagonal_data`](DualPrimal.lean#L7680) |
| [`phase_mixed_pair`](DualPrimal.lean#L7791) | [`phase_mixed_mass`](DualPrimal.lean#L7774) |
| [`phase_single_test`](DualPrimal.lean#L7805) | [`phase_den_pos`](DualPrimal.lean#L6243) · [`phase_mean_jump`](DualPrimal.lean#L7634) |
| [`phase_single_improves`](DualPrimal.lean#L7821) | [`phase_den_pos`](DualPrimal.lean#L6243) · [`phase_mixed_rank`](DualPrimal.lean#L7740) · [`phase_single_test`](DualPrimal.lean#L7805) |
| [`phase_moment_slack`](DualPrimal.lean#L7834) | — |
| [`phase_mean_slack`](DualPrimal.lean#L7851) | — |
| [`phase_mean_down`](DualPrimal.lean#L7862) | — |
| [`phase_support_iff`](DualPrimal.lean#L7878) | [`phase_mean_direction`](DualPrimal.lean#L7651) · [`phase_mean_down`](DualPrimal.lean#L7862) |
| [`phase_mean_le`](DualPrimal.lean#L7917) | [`choice_data`](DualPrimal.lean#L6282) · [`phase_moment_slack`](DualPrimal.lean#L7834) · [`phase_mean_slack`](DualPrimal.lean#L7851) |
| [`phase_mixed_criterion`](DualPrimal.lean#L7925) | [`choice_data`](DualPrimal.lean#L6282) · [`phase_moment_slack`](DualPrimal.lean#L7834) · [`phase_mean_slack`](DualPrimal.lean#L7851) · [`phase_support_iff`](DualPrimal.lean#L7878) · [`phase_mean_le`](DualPrimal.lean#L7917) |
| [`phase_mixed_equal`](DualPrimal.lean#L7942) | [`switch_strict`](DualPrimal.lean#L6252) · [`switch_data`](DualPrimal.lean#L6273) · [`choice_data`](DualPrimal.lean#L6282) · [`phase_moment_slack`](DualPrimal.lean#L7834) · [`phase_mixed_criterion`](DualPrimal.lean#L7925) |
| [`phase_mixed_zero`](DualPrimal.lean#L7997) | [`phase_mixed_criterion`](DualPrimal.lean#L7925) |
| [`phase_mixed_threshold`](DualPrimal.lean#L8014) | [`phase_moment_pos`](DualPrimal.lean#L7671) · [`phase_mixed_criterion`](DualPrimal.lean#L7925) |
| [`phase_mixed_rank_one`](DualPrimal.lean#L8022) | [`phase_den_pos`](DualPrimal.lean#L6243) · [`phase_peak_exists`](DualPrimal.lean#L6377) · [`phase_peak_greatest`](DualPrimal.lean#L6425) · [`phase_open_iff`](DualPrimal.lean#L6569) · [`phase_mixed_rank`](DualPrimal.lean#L7740) · [`phase_single_test`](DualPrimal.lean#L7805) |
| [`phase_mixed_exists`](DualPrimal.lean#L8038) | [`phase_mixed_iff`](DualPrimal.lean#L7705) · [`phase_mixed_rank_one`](DualPrimal.lean#L8022) |
| [`phase_mixed_all_rank_two`](DualPrimal.lean#L8047) | [`phase_open_iff`](DualPrimal.lean#L6569) · [`phase_mixed_rank`](DualPrimal.lean#L7740) · [`phase_mixed_rank_one`](DualPrimal.lean#L8022) · [`phase_mixed_exists`](DualPrimal.lean#L8038) |
| [`phase_mixed_some_rank_two`](DualPrimal.lean#L8060) | [`phase_diagonal_data`](DualPrimal.lean#L7680) · [`phase_mixed_iff`](DualPrimal.lean#L7705) · [`phase_mixed_equal`](DualPrimal.lean#L7942) · [`phase_mixed_zero`](DualPrimal.lean#L7997) · [`phase_mixed_threshold`](DualPrimal.lean#L8014) |
| [`phase_mixed_value_all`](DualPrimal.lean#L8082) | [`choice_data`](DualPrimal.lean#L6282) · [`phase_mean_le`](DualPrimal.lean#L7917) · [`phase_mixed_exists`](DualPrimal.lean#L8038) |
| [`phase_moment_columns`](DualPrimal.lean#L8095) | — |
| [`phase_moment_single_iff`](DualPrimal.lean#L8130) | [`phase_moment_columns`](DualPrimal.lean#L8095) |
| [`phase_moment_two_tests`](DualPrimal.lean#L8141) | [`phase_den_pos`](DualPrimal.lean#L6243) · [`phase_moment_columns`](DualPrimal.lean#L8095) |
| [`phase_mixed_unique_iff`](DualPrimal.lean#L8163) | [`phase_mixed_iff`](DualPrimal.lean#L7705) · [`phase_mixed_equal`](DualPrimal.lean#L7942) · [`phase_mixed_rank_one`](DualPrimal.lean#L8022) · [`phase_mixed_exists`](DualPrimal.lean#L8038) · [`phase_mixed_some_rank_two`](DualPrimal.lean#L8060) |
| [`reference_pair_coefficients`](DualPrimal.lean#L8213) | — |
| [`reference_mass_data`](DualPrimal.lean#L8219) | — |
| [`reference_envelope_square`](DualPrimal.lean#L8230) | [`reference_pair_coefficients`](DualPrimal.lean#L8213) · [`reference_mass_data`](DualPrimal.lean#L8219) |
| [`reference_pair_optimum`](DualPrimal.lean#L8241) | [`reference_mass_data`](DualPrimal.lean#L8219) · [`reference_envelope_square`](DualPrimal.lean#L8230) |
| [`reference_envelope_max`](DualPrimal.lean#L8266) | [`reference_mass_data`](DualPrimal.lean#L8219) |
| [`reference_envelope_values`](DualPrimal.lean#L8280) | — |
| [`reference_pair_maximin`](DualPrimal.lean#L8286) | [`reference_pair_optimum`](DualPrimal.lean#L8241) · [`reference_envelope_max`](DualPrimal.lean#L8266) |
| [`reference_pair_moment`](DualPrimal.lean#L8295) | [`phase_mixed_pair`](DualPrimal.lean#L7791) |
| [`reference_test_offset`](DualPrimal.lean#L8314) | [`diagCost_formula`](DualPrimal.lean#L3928) |
| [`reference_single_optimum`](DualPrimal.lean#L8326) | [`window_iff`](DualPrimal.lean#L4047) · [`ray_value`](DualPrimal.lean#L4768) · [`reference_test_offset`](DualPrimal.lean#L8314) |
| [`reference_single_maximin`](DualPrimal.lean#L8344) | [`saturation_threshold`](DualPrimal.lean#L4701) · [`max_of_ray_minima`](DualPrimal.lean#L4790) · [`reference_single_optimum`](DualPrimal.lean#L8326) |
| [`reference_envelope_comparison`](DualPrimal.lean#L8356) | [`reference_mass_data`](DualPrimal.lean#L8219) |
| [`reference_diagonal_plot`](DualPrimal.lean#L8369) | — |
| [`reference_envelope_plot`](DualPrimal.lean#L8376) | [`reference_mass_data`](DualPrimal.lean#L8219) |
| [`reference_envelope_interval`](DualPrimal.lean#L8394) | [`reference_envelope_comparison`](DualPrimal.lean#L8356) |
| [`growth_parameters`](DualPrimal.lean#L8421) | [`phase_den_pos`](DualPrimal.lean#L6243) · [`first_small`](DualPrimal.lean#L6259) |
| [`growth_component`](DualPrimal.lean#L8450) | [`phase_den_pos`](DualPrimal.lean#L6243) · [`first_small`](DualPrimal.lean#L6259) · [`growth_parameters`](DualPrimal.lean#L8421) |
| [`growth_lower`](DualPrimal.lean#L8478) | [`growth_component`](DualPrimal.lean#L8450) |
| [`growth_square`](DualPrimal.lean#L8496) | [`first_small`](DualPrimal.lean#L6259) · [`growth_parameters`](DualPrimal.lean#L8421) |
| [`growth_ray`](DualPrimal.lean#L8508) | [`growth_parameters`](DualPrimal.lean#L8421) · [`growth_square`](DualPrimal.lean#L8496) |
| [`growth_spectral_sharp`](DualPrimal.lean#L8539) | [`phase_open_data`](DualPrimal.lean#L6559) · [`primalCoupling_range`](DualPrimal.lean#L6766) · [`primal_scale_positive`](DualPrimal.lean#L6921) · [`phase_spectrum`](DualPrimal.lean#L6955) · [`primalCoupling_two_fifths`](DualPrimal.lean#L6991) · [`growth_lower`](DualPrimal.lean#L8478) · [`growth_ray`](DualPrimal.lean#L8508) |
| [`growth_reference`](DualPrimal.lean#L8582) | [`phase_reference`](DualPrimal.lean#L6747) · [`primalCoupling_anchors`](DualPrimal.lean#L6779) · [`growth_spectral_sharp`](DualPrimal.lean#L8539) |
| [`phase_at_first`](DualPrimal.lean#L8593) | [`first_small`](DualPrimal.lean#L6259) · [`phase_peak_exists`](DualPrimal.lean#L6377) · [`phase_peak_unique`](DualPrimal.lean#L6396) · [`phase_no_gain`](DualPrimal.lean#L6462) · [`phase_arcs`](DualPrimal.lean#L6481) · [`phase_balanced`](DualPrimal.lean#L6553) |
| [`phase_fitted_drop`](DualPrimal.lean#L8612) | [`fitting_strict`](DualPrimal.lean#L5094) · [`phase_axis`](DualPrimal.lean#L6365) · [`phase_one_pos`](DualPrimal.lean#L6374) · [`phase_floor`](DualPrimal.lean#L6387) · [`phase_saturation_iff`](DualPrimal.lean#L6520) |
| [`phase_first_before_last`](DualPrimal.lean#L8638) | [`first_small`](DualPrimal.lean#L6259) |
| [`phase_gap_peak`](DualPrimal.lean#L8647) | [`first_small`](DualPrimal.lean#L6259) · [`phase_peak_exists`](DualPrimal.lean#L6377) · [`phase_floor`](DualPrimal.lean#L6387) · [`phase_no_gain`](DualPrimal.lean#L6462) · [`phase_saturation_iff`](DualPrimal.lean#L6520) · [`phase_open_data`](DualPrimal.lean#L6559) · [`phase_open_iff`](DualPrimal.lean#L6569) · [`phase_first_before_last`](DualPrimal.lean#L8638) |
| [`phase_physical_extrema`](DualPrimal.lean#L8663) | [`phase_peak_greatest`](DualPrimal.lean#L6425) · [`primalCoupling_range`](DualPrimal.lean#L6766) · [`primal_scale_positive`](DualPrimal.lean#L6921) · [`primalCoupling_quarter`](DualPrimal.lean#L6983) · [`phase_two_sharp_bounds`](DualPrimal.lean#L7290) · [`phase_best_spectrum`](DualPrimal.lean#L7347) |
| [`slope_denominator_pos`](DualPrimal.lean#L8690) | — |
| [`physical_slope_formula`](DualPrimal.lean#L8694) | [`slope_denominator_pos`](DualPrimal.lean#L8690) |
| [`slope_polynomial_order`](DualPrimal.lean#L8708) | — |
| [`slope_polynomial_strict`](DualPrimal.lean#L8720) | [`slope_polynomial_order`](DualPrimal.lean#L8708) |
| [`slope_root`](DualPrimal.lean#L8726) | — |
| [`slope_root_signs`](DualPrimal.lean#L8738) | [`slope_polynomial_order`](DualPrimal.lean#L8708) |
| [`slope_divided_difference`](DualPrimal.lean#L8755) | — |
| [`slope_remainder_lower`](DualPrimal.lean#L8761) | — |
| [`slope_remainder_pos`](DualPrimal.lean#L8769) | [`slope_remainder_lower`](DualPrimal.lean#L8761) |
| [`slope_small_argument`](DualPrimal.lean#L8773) | — |
| [`physical_slope_gt_iff`](DualPrimal.lean#L8779) | [`slope_denominator_pos`](DualPrimal.lean#L8690) · [`physical_slope_formula`](DualPrimal.lean#L8694) · [`slope_divided_difference`](DualPrimal.lean#L8755) |
| [`physical_slope_derivative`](DualPrimal.lean#L8789) | [`slope_denominator_pos`](DualPrimal.lean#L8690) · [`physical_slope_formula`](DualPrimal.lean#L8694) · [`slope_divided_difference`](DualPrimal.lean#L8755) |
| [`physical_slope_increasing`](DualPrimal.lean#L8817) | [`slope_root_signs`](DualPrimal.lean#L8738) · [`slope_remainder_lower`](DualPrimal.lean#L8761) · [`slope_remainder_pos`](DualPrimal.lean#L8769) · [`slope_small_argument`](DualPrimal.lean#L8773) · [`physical_slope_gt_iff`](DualPrimal.lean#L8779) |
| [`physical_slope_decreasing`](DualPrimal.lean#L8837) | [`slope_root_signs`](DualPrimal.lean#L8738) · [`slope_remainder_pos`](DualPrimal.lean#L8769) · [`physical_slope_gt_iff`](DualPrimal.lean#L8779) |
| [`physical_slope_peak`](DualPrimal.lean#L8850) | [`slope_polynomial_strict`](DualPrimal.lean#L8720) · [`slope_root`](DualPrimal.lean#L8726) · [`physical_slope_increasing`](DualPrimal.lean#L8817) · [`physical_slope_decreasing`](DualPrimal.lean#L8837) |
| [`physical_peak_bracket`](DualPrimal.lean#L8878) | [`slope_root_signs`](DualPrimal.lean#L8738) |
| [`physical_peak_values`](DualPrimal.lean#L8894) | [`slope_denominator_pos`](DualPrimal.lean#L8690) · [`physical_slope_formula`](DualPrimal.lean#L8694) · [`physical_peak_bracket`](DualPrimal.lean#L8878) |
| [`growth_curvature_data`](DualPrimal.lean#L8916) | [`growth_parameters`](DualPrimal.lean#L8421) |
| [`growth_curvature_component`](DualPrimal.lean#L8927) | [`first_small`](DualPrimal.lean#L6259) · [`growth_parameters`](DualPrimal.lean#L8421) · [`growth_curvature_data`](DualPrimal.lean#L8916) |
| [`growth_quadratic`](DualPrimal.lean#L8948) | [`growth_curvature_component`](DualPrimal.lean#L8927) |
| [`growth_step_identity`](DualPrimal.lean#L8962) | [`growth_parameters`](DualPrimal.lean#L8421) · [`growth_curvature_data`](DualPrimal.lean#L8916) |
| [`growth_step_admissible`](DualPrimal.lean#L8977) | [`growth_parameters`](DualPrimal.lean#L8421) · [`growth_curvature_data`](DualPrimal.lean#L8916) · [`growth_step_identity`](DualPrimal.lean#L8962) |
| [`growth_step_square`](DualPrimal.lean#L8992) | [`first_small`](DualPrimal.lean#L6259) · [`growth_parameters`](DualPrimal.lean#L8421) · [`growth_curvature_data`](DualPrimal.lean#L8916) · [`growth_step_identity`](DualPrimal.lean#L8962) |
| [`growth_step_optimal`](DualPrimal.lean#L9008) | [`growth_parameters`](DualPrimal.lean#L8421) · [`growth_curvature_data`](DualPrimal.lean#L8916) · [`growth_quadratic`](DualPrimal.lean#L8948) · [`growth_step_admissible`](DualPrimal.lean#L8977) · [`growth_step_square`](DualPrimal.lean#L8992) |
| [`growth_spectral_quadratic`](DualPrimal.lean#L9032) | [`first_small`](DualPrimal.lean#L6259) · [`phase_balanced`](DualPrimal.lean#L6553) · [`primalCoupling_range`](DualPrimal.lean#L6766) · [`primal_scale_positive`](DualPrimal.lean#L6921) · [`phase_spectrum`](DualPrimal.lean#L6955) · [`primalCoupling_two_fifths`](DualPrimal.lean#L6991) · [`growth_quadratic`](DualPrimal.lean#L8948) |
| [`growth_curvature_sharp`](DualPrimal.lean#L9053) | [`first_small`](DualPrimal.lean#L6259) · [`phase_balanced`](DualPrimal.lean#L6553) · [`primalCoupling_range`](DualPrimal.lean#L6766) · [`phase_spectrum_iff`](DualPrimal.lean#L6975) · [`primalCoupling_two_fifths`](DualPrimal.lean#L6991) · [`growth_step_admissible`](DualPrimal.lean#L8977) · [`growth_step_optimal`](DualPrimal.lean#L9008) · [`growth_spectral_quadratic`](DualPrimal.lean#L9032) |
| [`growth_curvature_example`](DualPrimal.lean#L9082) | [`phase_scale_criterion`](DualPrimal.lean#L6738) |
| [`growth_curvature_anchor`](DualPrimal.lean#L9091) | [`phase_spectrum_iff`](DualPrimal.lean#L6975) · [`growth_step_optimal`](DualPrimal.lean#L9008) · [`growth_curvature_sharp`](DualPrimal.lean#L9053) · [`growth_curvature_example`](DualPrimal.lean#L9082) |
| [`reference_curvature_test`](DualPrimal.lean#L9122) | — |
| [`reference_curvature_component`](DualPrimal.lean#L9129) | [`phase_den_pos`](DualPrimal.lean#L6243) · [`reference_curvature_test`](DualPrimal.lean#L9122) |
| [`reference_curvature_lower`](DualPrimal.lean#L9146) | [`reference_curvature_component`](DualPrimal.lean#L9129) |
| [`reference_curvature_ray`](DualPrimal.lean#L9159) | — |
| [`reference_curvature_data`](DualPrimal.lean#L9172) | [`phase_reference`](DualPrimal.lean#L6747) · [`primalCoupling_anchors`](DualPrimal.lean#L6779) |
| [`reference_curvature_spectrum`](DualPrimal.lean#L9179) | [`primalCoupling_anchors`](DualPrimal.lean#L6779) · [`phase_spectrum`](DualPrimal.lean#L6955) · [`reference_curvature_lower`](DualPrimal.lean#L9146) |
| [`reference_curvature_sharp`](DualPrimal.lean#L9189) | [`phase_spectrum`](DualPrimal.lean#L6955) · [`growth_lower`](DualPrimal.lean#L8478) · [`growth_ray`](DualPrimal.lean#L8508) · [`growth_reference`](DualPrimal.lean#L8582) · [`reference_curvature_ray`](DualPrimal.lean#L9159) · [`reference_curvature_data`](DualPrimal.lean#L9172) · [`reference_curvature_spectrum`](DualPrimal.lean#L9179) |
| [`reflection_injective`](DualPrimal.lean#L9241) | — |
| [`reflection_span`](DualPrimal.lean#L9246) | — |
| [`reflection_independent`](DualPrimal.lean#L9251) | [`reflection_injective`](DualPrimal.lean#L9241) · [`reflection_span`](DualPrimal.lean#L9246) |
| [`reflection_space`](DualPrimal.lean#L9259) | [`reflection_injective`](DualPrimal.lean#L9241) · [`reflection_span`](DualPrimal.lean#L9246) |
| [`reflection_symmetric`](DualPrimal.lean#L9275) | — |
| [`reflection_target`](DualPrimal.lean#L9282) | — |
| [`reflection_norm`](DualPrimal.lean#L9296) | — |
| [`reflection_circle_compact`](DualPrimal.lean#L9304) | — |
| [`reflection_euclidean`](DualPrimal.lean#L9315) | — |
| [`reflection_scalar_fit`](DualPrimal.lean#L9319) | — |
| [`reflection_per_jump`](DualPrimal.lean#L9327) | [`reflection_scalar_fit`](DualPrimal.lean#L9319) |
| [`reflection_worst_exists`](DualPrimal.lean#L9335) | [`reflection_circle_compact`](DualPrimal.lean#L9304) |
| [`reflection_axis_mean`](DualPrimal.lean#L9346) | [`reflection_euclidean`](DualPrimal.lean#L9315) |
| [`reflection_fixed_floor`](DualPrimal.lean#L9354) | [`reflection_axis_mean`](DualPrimal.lean#L9346) |
| [`reflection_zero_worst`](DualPrimal.lean#L9376) | — |
| [`reflection_unique_best`](DualPrimal.lean#L9386) | [`reflection_fixed_floor`](DualPrimal.lean#L9354) · [`reflection_zero_worst`](DualPrimal.lean#L9376) |
| [`reflection_minimax_gap`](DualPrimal.lean#L9398) | [`reflection_space`](DualPrimal.lean#L9259) · [`reflection_target`](DualPrimal.lean#L9282) · [`reflection_per_jump`](DualPrimal.lean#L9327) · [`reflection_fixed_floor`](DualPrimal.lean#L9354) · [`reflection_zero_worst`](DualPrimal.lean#L9376) |
| [`trace_annihilator`](DualPrimal.lean#L9432) | — |
| [`trace_identity`](DualPrimal.lean#L9457) | — |
| [`trace_diagonal`](DualPrimal.lean#L9464) | — |
| [`trace_axis`](DualPrimal.lean#L9478) | — |
| [`trace_fixed`](DualPrimal.lean#L9482) | [`trace_identity`](DualPrimal.lean#L9457) · [`trace_diagonal`](DualPrimal.lean#L9464) · [`trace_axis`](DualPrimal.lean#L9478) |
| [`trace_fewer`](DualPrimal.lean#L9495) | [`trace_annihilator`](DualPrimal.lean#L9432) · [`trace_axis`](DualPrimal.lean#L9478) |
| [`trace_full`](DualPrimal.lean#L9505) | [`trace_identity`](DualPrimal.lean#L9457) · [`trace_diagonal`](DualPrimal.lean#L9464) |
| [`trace_two_blocks`](DualPrimal.lean#L9524) | [`trace_fixed`](DualPrimal.lean#L9482) · [`trace_fewer`](DualPrimal.lean#L9495) · [`trace_full`](DualPrimal.lean#L9505) |
