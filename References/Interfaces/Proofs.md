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
