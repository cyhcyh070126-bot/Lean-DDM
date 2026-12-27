# Direct proof references for interface operators and probe design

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
| [`moment_action`](DualPrimal.lean#L9565) | — |
| [`moment_inner`](DualPrimal.lean#L9571) | [`moment_action`](DualPrimal.lean#L9565) |
| [`moment_entry_symm`](DualPrimal.lean#L9583) | — |
| [`moment_map_injective`](DualPrimal.lean#L9587) | [`moment_inner`](DualPrimal.lean#L9571) |
| [`moment_exists_inverse`](DualPrimal.lean#L9600) | [`moment_map_injective`](DualPrimal.lean#L9587) |
| [`moment_dual_row`](DualPrimal.lean#L9605) | [`moment_inner`](DualPrimal.lean#L9571) |
| [`moment_inverse_symm`](DualPrimal.lean#L9610) | [`moment_dual_row`](DualPrimal.lean#L9605) |
| [`moment_inverse_injective`](DualPrimal.lean#L9615) | [`moment_dual_row`](DualPrimal.lean#L9605) |
| [`moment_inverse_diag`](DualPrimal.lean#L9621) | [`moment_dual_row`](DualPrimal.lean#L9605) |
| [`moment_trace_pos`](DualPrimal.lean#L9636) | [`moment_inverse_diag`](DualPrimal.lean#L9621) |
| [`moment_loss_nonneg`](DualPrimal.lean#L9641) | — |
| [`moment_singular`](DualPrimal.lean#L9645) | [`moment_loss_nonneg`](DualPrimal.lean#L9641) |
| [`moment_fit_admissible`](DualPrimal.lean#L9666) | — |
| [`moment_loss_rows`](DualPrimal.lean#L9675) | — |
| [`moment_scaled_row`](DualPrimal.lean#L9681) | [`moment_inner`](DualPrimal.lean#L9571) |
| [`moment_scaled_expansion`](DualPrimal.lean#L9687) | [`moment_loss_rows`](DualPrimal.lean#L9675) · [`moment_scaled_row`](DualPrimal.lean#L9681) |
| [`moment_scaled_gap`](DualPrimal.lean#L9704) | [`moment_scaled_expansion`](DualPrimal.lean#L9687) |
| [`moment_scaled_minimum`](DualPrimal.lean#L9712) | [`moment_loss_nonneg`](DualPrimal.lean#L9641) · [`moment_fit_admissible`](DualPrimal.lean#L9666) · [`moment_scaled_gap`](DualPrimal.lean#L9704) |
| [`moment_minimum`](DualPrimal.lean#L9724) | [`moment_inverse_symm`](DualPrimal.lean#L9610) · [`moment_trace_pos`](DualPrimal.lean#L9636) · [`moment_scaled_minimum`](DualPrimal.lean#L9712) |
| [`moment_gap`](DualPrimal.lean#L9729) | [`moment_trace_pos`](DualPrimal.lean#L9636) · [`moment_scaled_gap`](DualPrimal.lean#L9704) |
| [`moment_zero_iff`](DualPrimal.lean#L9734) | [`moment_loss_rows`](DualPrimal.lean#L9675) |
| [`moment_unique`](DualPrimal.lean#L9753) | [`moment_inverse_injective`](DualPrimal.lean#L9615) · [`moment_gap`](DualPrimal.lean#L9729) · [`moment_zero_iff`](DualPrimal.lean#L9734) |
| [`moment_map_eye`](DualPrimal.lean#L9758) | — |
| [`moment_optimal_iff`](DualPrimal.lean#L9763) | [`trace_identity`](DualPrimal.lean#L9457) · [`moment_exists_inverse`](DualPrimal.lean#L9600) · [`moment_trace_pos`](DualPrimal.lean#L9636) · [`moment_singular`](DualPrimal.lean#L9645) · [`moment_scaled_minimum`](DualPrimal.lean#L9712) · [`moment_minimum`](DualPrimal.lean#L9724) · [`moment_unique`](DualPrimal.lean#L9753) · [`moment_map_eye`](DualPrimal.lean#L9758) |
| [`attenuation_entry`](DualPrimal.lean#L9813) | — |
| [`attenuation_map`](DualPrimal.lean#L9829) | [`attenuation_entry`](DualPrimal.lean#L9813) |
| [`attenuation_dual`](DualPrimal.lean#L9838) | [`moment_inverse_symm`](DualPrimal.lean#L9610) |
| [`attenuation_sum_leverage`](DualPrimal.lean#L9849) | — |
| [`attenuation_sum_dual`](DualPrimal.lean#L9856) | [`moment_inner`](DualPrimal.lean#L9571) |
| [`attenuation_leverage_eq`](DualPrimal.lean#L9865) | [`moment_inner`](DualPrimal.lean#L9571) · [`attenuation_dual`](DualPrimal.lean#L9838) |
| [`attenuation_leverage`](DualPrimal.lean#L9870) | [`attenuation_leverage_eq`](DualPrimal.lean#L9865) |
| [`attenuation_trace`](DualPrimal.lean#L9884) | — |
| [`attenuation_trace_pos`](DualPrimal.lean#L9889) | [`attenuation_leverage`](DualPrimal.lean#L9870) |
| [`attenuation_equation`](DualPrimal.lean#L9906) | [`attenuation_map`](DualPrimal.lean#L9829) · [`attenuation_dual`](DualPrimal.lean#L9838) |
| [`attenuation_value`](DualPrimal.lean#L9924) | [`moment_inverse_symm`](DualPrimal.lean#L9610) · [`moment_trace_pos`](DualPrimal.lean#L9636) · [`moment_scaled_minimum`](DualPrimal.lean#L9712) · [`attenuation_trace`](DualPrimal.lean#L9884) · [`attenuation_trace_pos`](DualPrimal.lean#L9889) · [`attenuation_equation`](DualPrimal.lean#L9906) |
| [`attenuation_singular`](DualPrimal.lean#L9947) | [`moment_singular`](DualPrimal.lean#L9645) |
| [`attenuation_injective`](DualPrimal.lean#L9963) | [`attenuation_singular`](DualPrimal.lean#L9947) |
| [`attenuation_criterion`](DualPrimal.lean#L9970) | [`moment_trace_pos`](DualPrimal.lean#L9636) · [`attenuation_trace_pos`](DualPrimal.lean#L9889) · [`attenuation_value`](DualPrimal.lean#L9924) |
| [`attenuation_budget`](DualPrimal.lean#L9991) | [`attenuation_sum_leverage`](DualPrimal.lean#L9849) |
| [`attenuation_cost`](DualPrimal.lean#L9995) | [`moment_trace_pos`](DualPrimal.lean#L9636) · [`attenuation_sum_dual`](DualPrimal.lean#L9856) · [`attenuation_leverage`](DualPrimal.lean#L9870) · [`attenuation_budget`](DualPrimal.lean#L9991) |
| [`attenuation_no_reserve`](DualPrimal.lean#L10008) | [`trace_axis`](DualPrimal.lean#L9478) · [`moment_exists_inverse`](DualPrimal.lean#L9600) · [`moment_loss_nonneg`](DualPrimal.lean#L9641) · [`attenuation_injective`](DualPrimal.lean#L9963) · [`attenuation_criterion`](DualPrimal.lean#L9970) · [`attenuation_cost`](DualPrimal.lean#L9995) |
| [`probe_square`](DualPrimal.lean#L10033) | — |
| [`probe_gap_row`](DualPrimal.lean#L10042) | [`probe_square`](DualPrimal.lean#L10033) |
| [`probe_gap_identity`](DualPrimal.lean#L10053) | [`attenuation_sum_leverage`](DualPrimal.lean#L9849) · [`attenuation_sum_dual`](DualPrimal.lean#L9856) · [`probe_gap_row`](DualPrimal.lean#L10042) |
| [`probe_gap_nonneg`](DualPrimal.lean#L10067) | [`attenuation_leverage`](DualPrimal.lean#L9870) |
| [`probe_stability`](DualPrimal.lean#L10080) | [`attenuation_leverage`](DualPrimal.lean#L9870) · [`attenuation_criterion`](DualPrimal.lean#L9970) · [`attenuation_cost`](DualPrimal.lean#L9995) · [`probe_gap_identity`](DualPrimal.lean#L10053) |
| [`probe_bound`](DualPrimal.lean#L10101) | [`moment_exists_inverse`](DualPrimal.lean#L9600) · [`attenuation_injective`](DualPrimal.lean#L9963) · [`probe_stability`](DualPrimal.lean#L10080) |
| [`probe_matching`](DualPrimal.lean#L10115) | [`attenuation_criterion`](DualPrimal.lean#L9970) · [`probe_bound`](DualPrimal.lean#L10101) |
| [`probe_uniform_bound`](DualPrimal.lean#L10125) | [`probe_bound`](DualPrimal.lean#L10101) |
| [`frame_identity_inverse`](DualPrimal.lean#L10149) | [`moment_map_eye`](DualPrimal.lean#L9758) |
| [`frame_unit_orthogonal`](DualPrimal.lean#L10155) | [`attenuation_leverage_eq`](DualPrimal.lean#L9865) · [`frame_identity_inverse`](DualPrimal.lean#L10149) |
| [`reserve_sum`](DualPrimal.lean#L10187) | — |
| [`reserve_pos`](DualPrimal.lean#L10195) | [`reserve_sum`](DualPrimal.lean#L10187) |
| [`reserve_cost`](DualPrimal.lean#L10204) | — |
| [`reserve_balance`](DualPrimal.lean#L10217) | [`reserve_sum`](DualPrimal.lean#L10187) |
| [`level_mass`](DualPrimal.lean#L10234) | — |
| [`level_unit`](DualPrimal.lean#L10239) | [`reserve_sum`](DualPrimal.lean#L10187) · [`level_mass`](DualPrimal.lean#L10234) |
| [`level_separation`](DualPrimal.lean#L10247) | [`frame_unit_orthogonal`](DualPrimal.lean#L10155) |
| [`level_spans`](DualPrimal.lean#L10257) | [`moment_inverse_injective`](DualPrimal.lean#L9615) · [`frame_identity_inverse`](DualPrimal.lean#L10149) |
| [`level_action`](DualPrimal.lean#L10270) | [`moment_action`](DualPrimal.lean#L9565) · [`level_separation`](DualPrimal.lean#L10247) |
| [`level_dual`](DualPrimal.lean#L10294) | [`moment_map_injective`](DualPrimal.lean#L9587) · [`moment_inverse_injective`](DualPrimal.lean#L9615) · [`attenuation_dual`](DualPrimal.lean#L9838) · [`level_action`](DualPrimal.lean#L10270) |
| [`level_statistics`](DualPrimal.lean#L10307) | [`level_mass`](DualPrimal.lean#L10234) · [`level_dual`](DualPrimal.lean#L10294) |
| [`reserve_short`](DualPrimal.lean#L10329) | [`trace_axis`](DualPrimal.lean#L9478) · [`moment_exists_inverse`](DualPrimal.lean#L9600) · [`moment_loss_nonneg`](DualPrimal.lean#L9641) · [`moment_singular`](DualPrimal.lean#L9645) · [`attenuation_sum_leverage`](DualPrimal.lean#L9849) · [`attenuation_leverage`](DualPrimal.lean#L9870) · [`attenuation_injective`](DualPrimal.lean#L9963) |
| [`reserve_above_one`](DualPrimal.lean#L10355) | — |
| [`reserve_zero_gap`](DualPrimal.lean#L10361) | [`attenuation_criterion`](DualPrimal.lean#L9970) · [`attenuation_cost`](DualPrimal.lean#L9995) · [`probe_gap_identity`](DualPrimal.lean#L10053) · [`probe_gap_nonneg`](DualPrimal.lean#L10067) · [`reserve_pos`](DualPrimal.lean#L10195) · [`reserve_cost`](DualPrimal.lean#L10204) |
| [`reserve_stationary`](DualPrimal.lean#L10378) | [`attenuation_leverage`](DualPrimal.lean#L9870) · [`attenuation_criterion`](DualPrimal.lean#L9970) · [`reserve_pos`](DualPrimal.lean#L10195) · [`reserve_zero_gap`](DualPrimal.lean#L10361) |
| [`reserve_mass_relations`](DualPrimal.lean#L10417) | — |
| [`reserve_leverage`](DualPrimal.lean#L10429) | [`attenuation_sum_leverage`](DualPrimal.lean#L9849) · [`reserve_pos`](DualPrimal.lean#L10195) · [`reserve_above_one`](DualPrimal.lean#L10355) · [`reserve_zero_gap`](DualPrimal.lean#L10361) · [`reserve_stationary`](DualPrimal.lean#L10378) · [`reserve_mass_relations`](DualPrimal.lean#L10417) |
| [`reserve_unique_masses`](DualPrimal.lean#L10471) | [`moment_exists_inverse`](DualPrimal.lean#L9600) · [`attenuation_injective`](DualPrimal.lean#L9963) · [`reserve_pos`](DualPrimal.lean#L10195) · [`reserve_stationary`](DualPrimal.lean#L10378) · [`reserve_mass_relations`](DualPrimal.lean#L10417) · [`reserve_leverage`](DualPrimal.lean#L10429) |
| [`reserve_all_designs`](DualPrimal.lean#L10482) | [`moment_exists_inverse`](DualPrimal.lean#L9600) · [`attenuation_sum_dual`](DualPrimal.lean#L9856) · [`attenuation_injective`](DualPrimal.lean#L9963) · [`attenuation_criterion`](DualPrimal.lean#L9970) · [`reserve_pos`](DualPrimal.lean#L10195) · [`reserve_balance`](DualPrimal.lean#L10217) · [`level_unit`](DualPrimal.lean#L10239) · [`level_spans`](DualPrimal.lean#L10257) · [`level_statistics`](DualPrimal.lean#L10307) · [`reserve_stationary`](DualPrimal.lean#L10378) · [`reserve_leverage`](DualPrimal.lean#L10429) |
| [`level_attains`](DualPrimal.lean#L10535) | [`probe_bound`](DualPrimal.lean#L10101) · [`reserve_pos`](DualPrimal.lean#L10195) · [`reserve_cost`](DualPrimal.lean#L10204) · [`reserve_all_designs`](DualPrimal.lean#L10482) |
| [`sample_pair`](DualPrimal.lean#L10564) | [`moment_inner`](DualPrimal.lean#L9571) |
| [`sample_loss`](DualPrimal.lean#L10568) | [`attenuation_map`](DualPrimal.lean#L9829) · [`sample_pair`](DualPrimal.lean#L10564) |
| [`floor_basic`](DualPrimal.lean#L10582) | — |
| [`floor_total_pos`](DualPrimal.lean#L10600) | [`floor_basic`](DualPrimal.lean#L10582) |
| [`floor_direction_spans`](DualPrimal.lean#L10615) | [`sample_loss`](DualPrimal.lean#L10568) |
| [`floor_cauchy`](DualPrimal.lean#L10632) | — |
| [`floor_probe_necessary`](DualPrimal.lean#L10636) | [`attenuation_leverage_eq`](DualPrimal.lean#L9865) · [`sample_loss`](DualPrimal.lean#L10568) · [`floor_cauchy`](DualPrimal.lean#L10632) |
| [`floor_square`](DualPrimal.lean#L10676) | — |
| [`floor_support`](DualPrimal.lean#L10684) | [`floor_square`](DualPrimal.lean#L10676) |
| [`floor_support_total`](DualPrimal.lean#L10702) | [`attenuation_sum_leverage`](DualPrimal.lean#L9849) · [`attenuation_leverage`](DualPrimal.lean#L9870) · [`floor_basic`](DualPrimal.lean#L10582) · [`floor_support`](DualPrimal.lean#L10684) |
| [`floor_budget`](DualPrimal.lean#L10714) | [`floor_probe_necessary`](DualPrimal.lean#L10636) |
| [`floor_stability`](DualPrimal.lean#L10722) | [`floor_probe_necessary`](DualPrimal.lean#L10636) · [`floor_support_total`](DualPrimal.lean#L10702) · [`floor_budget`](DualPrimal.lean#L10714) |
| [`floor_bound`](DualPrimal.lean#L10730) | [`moment_exists_inverse`](DualPrimal.lean#L9600) · [`floor_total_pos`](DualPrimal.lean#L10600) · [`floor_direction_spans`](DualPrimal.lean#L10615) · [`floor_probe_necessary`](DualPrimal.lean#L10636) · [`floor_stability`](DualPrimal.lean#L10722) |
| [`floor_unique_masses`](DualPrimal.lean#L10746) | [`moment_exists_inverse`](DualPrimal.lean#L9600) · [`floor_basic`](DualPrimal.lean#L10582) · [`floor_total_pos`](DualPrimal.lean#L10600) · [`floor_direction_spans`](DualPrimal.lean#L10615) · [`floor_probe_necessary`](DualPrimal.lean#L10636) · [`floor_stability`](DualPrimal.lean#L10722) |
| [`floor_short`](DualPrimal.lean#L10780) | [`trace_axis`](DualPrimal.lean#L9478) · [`moment_exists_inverse`](DualPrimal.lean#L9600) · [`attenuation_sum_leverage`](DualPrimal.lean#L9849) · [`attenuation_leverage`](DualPrimal.lean#L9870) · [`floor_direction_spans`](DualPrimal.lean#L10615) · [`floor_probe_necessary`](DualPrimal.lean#L10636) |
| [`frame_interior_iff`](DualPrimal.lean#L10815) | — |
| [`frame_binary_count`](DualPrimal.lean#L10819) | — |
| [`frame_binary`](DualPrimal.lean#L10825) | [`frame_binary_count`](DualPrimal.lean#L10819) |
| [`frame_fractional_pair`](DualPrimal.lean#L10857) | [`frame_interior_iff`](DualPrimal.lean#L10815) · [`frame_binary_count`](DualPrimal.lean#L10819) |
| [`frame_pair_sum`](DualPrimal.lean#L10892) | — |
| [`frame_boundary_values`](DualPrimal.lean#L10911) | — |
| [`frame_mix_coefficients`](DualPrimal.lean#L10917) | — |
| [`frame_boundary_orthogonal`](DualPrimal.lean#L10930) | [`frame_unit_orthogonal`](DualPrimal.lean#L10155) |
| [`frame_mix_mass`](DualPrimal.lean#L10941) | — |
| [`frame_mix_preserves`](DualPrimal.lean#L10956) | [`frame_pair_sum`](DualPrimal.lean#L10892) |
| [`frame_boundary_shrink`](DualPrimal.lean#L10966) | [`frame_interior_iff`](DualPrimal.lean#L10815) |
| [`frame_mix_restore`](DualPrimal.lean#L10984) | [`frame_mix_coefficients`](DualPrimal.lean#L10917) · [`frame_boundary_orthogonal`](DualPrimal.lean#L10930) · [`frame_mix_mass`](DualPrimal.lean#L10941) · [`frame_mix_preserves`](DualPrimal.lean#L10956) |
| [`frame_realization`](DualPrimal.lean#L11013) | [`frame_interior_iff`](DualPrimal.lean#L10815) · [`frame_binary`](DualPrimal.lean#L10825) · [`frame_fractional_pair`](DualPrimal.lean#L10857) · [`frame_pair_sum`](DualPrimal.lean#L10892) · [`frame_boundary_values`](DualPrimal.lean#L10911) · [`frame_boundary_shrink`](DualPrimal.lean#L10966) · [`frame_mix_restore`](DualPrimal.lean#L10984) |
| [`design_quad_admissible`](DualPrimal.lean#L11058) | — |
| [`design_quad_sum`](DualPrimal.lean#L11064) | — |
| [`design_quad_budget`](DualPrimal.lean#L11069) | — |
| [`design_quad_profile`](DualPrimal.lean#L11075) | [`design_quad_budget`](DualPrimal.lean#L11069) |
| [`design_quad_level`](DualPrimal.lean#L11093) | — |
| [`design_quad_active`](DualPrimal.lean#L11108) | [`design_quad_profile`](DualPrimal.lean#L11075) · [`design_quad_level`](DualPrimal.lean#L11093) |
| [`design_quad_lower`](DualPrimal.lean#L11121) | [`design_quad_sum`](DualPrimal.lean#L11064) · [`design_quad_level`](DualPrimal.lean#L11093) · [`design_quad_active`](DualPrimal.lean#L11108) |
| [`design_quad_plateau`](DualPrimal.lean#L11133) | [`design_quad_profile`](DualPrimal.lean#L11075) |
| [`design_quad_upper`](DualPrimal.lean#L11139) | [`design_quad_sum`](DualPrimal.lean#L11064) · [`design_quad_plateau`](DualPrimal.lean#L11133) |
| [`design_quad_masses`](DualPrimal.lean#L11151) | [`reserve_pos`](DualPrimal.lean#L10195) · [`level_mass`](DualPrimal.lean#L10234) · [`design_quad_sum`](DualPrimal.lean#L11064) |
| [`design_quad_active_masses`](DualPrimal.lean#L11170) | [`design_quad_active`](DualPrimal.lean#L11108) · [`design_quad_masses`](DualPrimal.lean#L11151) |
| [`design_quad_plateau_masses`](DualPrimal.lean#L11177) | [`design_quad_sum`](DualPrimal.lean#L11064) · [`design_quad_plateau`](DualPrimal.lean#L11133) · [`design_quad_masses`](DualPrimal.lean#L11151) |
| [`spread_vertex`](DualPrimal.lean#L11210) | — |
| [`spread_loss`](DualPrimal.lean#L11222) | — |
| [`spread_vertex_loss`](DualPrimal.lean#L11240) | [`spread_vertex`](DualPrimal.lean#L11210) · [`spread_loss`](DualPrimal.lean#L11222) |
| [`spread_affine`](DualPrimal.lean#L11250) | [`spread_loss`](DualPrimal.lean#L11222) · [`spread_vertex_loss`](DualPrimal.lean#L11240) |
| [`spread_protects_iff`](DualPrimal.lean#L11259) | [`spread_vertex`](DualPrimal.lean#L11210) · [`spread_vertex_loss`](DualPrimal.lean#L11240) · [`spread_affine`](DualPrimal.lean#L11250) |
| [`spread_values`](DualPrimal.lean#L11279) | [`spread_protects_iff`](DualPrimal.lean#L11259) |
| [`floor_frame_dot`](DualPrimal.lean#L11302) | [`moment_inner`](DualPrimal.lean#L9571) |
| [`floor_frame_diag`](DualPrimal.lean#L11311) | — |
| [`floor_frame_weight`](DualPrimal.lean#L11317) | [`frame_unit_orthogonal`](DualPrimal.lean#L10155) · [`floor_basic`](DualPrimal.lean#L10582) |
| [`floor_frame_pair`](DualPrimal.lean#L11339) | [`floor_frame_dot`](DualPrimal.lean#L11302) · [`floor_frame_weight`](DualPrimal.lean#L11317) |
| [`floor_frame_remainder`](DualPrimal.lean#L11352) | [`floor_basic`](DualPrimal.lean#L10582) · [`floor_frame_diag`](DualPrimal.lean#L11311) · [`floor_frame_pair`](DualPrimal.lean#L11339) |
| [`floor_frame_scale`](DualPrimal.lean#L11375) | [`floor_basic`](DualPrimal.lean#L10582) |
| [`floor_frame_mass`](DualPrimal.lean#L11382) | [`floor_frame_scale`](DualPrimal.lean#L11375) |
| [`floor_frame_sample`](DualPrimal.lean#L11390) | [`floor_frame_scale`](DualPrimal.lean#L11375) |
| [`floor_frame_power`](DualPrimal.lean#L11401) | [`floor_basic`](DualPrimal.lean#L10582) · [`floor_frame_dot`](DualPrimal.lean#L11302) · [`floor_frame_sample`](DualPrimal.lean#L11390) |
| [`floor_frame_gap`](DualPrimal.lean#L11417) | [`sample_loss`](DualPrimal.lean#L10568) · [`floor_frame_remainder`](DualPrimal.lean#L11352) · [`floor_frame_sample`](DualPrimal.lean#L11390) · [`floor_frame_power`](DualPrimal.lean#L11401) |
| [`floor_frame_safe`](DualPrimal.lean#L11429) | [`floor_basic`](DualPrimal.lean#L10582) · [`floor_frame_gap`](DualPrimal.lean#L11417) |
| [`floor_frame_equal`](DualPrimal.lean#L11439) | [`floor_basic`](DualPrimal.lean#L10582) · [`floor_frame_diag`](DualPrimal.lean#L11311) · [`floor_frame_gap`](DualPrimal.lean#L11417) |
| [`floor_attains`](DualPrimal.lean#L11450) | [`floor_basic`](DualPrimal.lean#L10582) · [`floor_total_pos`](DualPrimal.lean#L10600) · [`frame_realization`](DualPrimal.lean#L11013) · [`floor_frame_mass`](DualPrimal.lean#L11382) · [`floor_frame_safe`](DualPrimal.lean#L11429) |
| [`floor_plane_term`](DualPrimal.lean#L11468) | — |
| [`floor_plane_low`](DualPrimal.lean#L11475) | [`floor_plane_term`](DualPrimal.lean#L11468) |
| [`floor_plane_high`](DualPrimal.lean#L11500) | — |
| [`floor_quad_profile`](DualPrimal.lean#L11514) | — |
| [`floor_plane_low_masses`](DualPrimal.lean#L11528) | [`floor_plane_term`](DualPrimal.lean#L11468) · [`floor_plane_low`](DualPrimal.lean#L11475) |
| [`floor_plane_high_masses`](DualPrimal.lean#L11541) | [`floor_plane_high`](DualPrimal.lean#L11500) |
| [`floor_quad_masses`](DualPrimal.lean#L11550) | [`floor_quad_profile`](DualPrimal.lean#L11514) |
| [`floor_plane_trace_active_mass`](DualPrimal.lean#L11563) | — |
| [`floor_plane_trace_plateau_mass`](DualPrimal.lean#L11573) | — |
| [`floor_plane_middle_difference`](DualPrimal.lean#L11580) | — |
| [`floor_plane_plateau_difference`](DualPrimal.lean#L11593) | [`floor_plane_trace_plateau_mass`](DualPrimal.lean#L11573) |
| [`floor_plane_mass_switch`](DualPrimal.lean#L11600) | [`floor_plane_middle_difference`](DualPrimal.lean#L11580) · [`floor_plane_plateau_difference`](DualPrimal.lean#L11593) |
| [`floor_plane_examples`](DualPrimal.lean#L11629) | — |
| [`plane_axes_mass`](DualPrimal.lean#L11651) | — |
| [`plane_axes_inverse`](DualPrimal.lean#L11659) | — |
| [`plane_axes_statistics`](DualPrimal.lean#L11671) | — |
| [`plane_axes_reserve`](DualPrimal.lean#L11691) | — |
| [`plane_axes_protects`](DualPrimal.lean#L11704) | [`attenuation_criterion`](DualPrimal.lean#L9970) · [`plane_axes_inverse`](DualPrimal.lean#L11659) · [`plane_axes_statistics`](DualPrimal.lean#L11671) · [`plane_axes_reserve`](DualPrimal.lean#L11691) |
| [`plane_axes_tail`](DualPrimal.lean#L11725) | [`moment_trace_pos`](DualPrimal.lean#L9636) · [`attenuation_trace_pos`](DualPrimal.lean#L9889) · [`attenuation_value`](DualPrimal.lean#L9924) · [`plane_axes_inverse`](DualPrimal.lean#L11659) · [`plane_axes_statistics`](DualPrimal.lean#L11671) · [`plane_axes_reserve`](DualPrimal.lean#L11691) |
| [`plane_axes_trace_iff`](DualPrimal.lean#L11739) | [`plane_axes_protects`](DualPrimal.lean#L11704) · [`plane_axes_tail`](DualPrimal.lean#L11725) |
| [`plane_axes_samples`](DualPrimal.lean#L11748) | — |
| [`plane_axes_power`](DualPrimal.lean#L11756) | [`sample_loss`](DualPrimal.lean#L10568) · [`plane_axes_samples`](DualPrimal.lean#L11748) |
| [`plane_axes_safe`](DualPrimal.lean#L11773) | [`plane_axes_power`](DualPrimal.lean#L11756) |
| [`plane_axes_floor_iff`](DualPrimal.lean#L11790) | [`plane_axes_power`](DualPrimal.lean#L11756) · [`plane_axes_safe`](DualPrimal.lean#L11773) |
| [`reserve_leverage_level`](DualPrimal.lean#L11821) | — |
| [`reserve_cost_level`](DualPrimal.lean#L11853) | — |
| [`reserve_common_levels`](DualPrimal.lean#L11888) | [`reserve_leverage_level`](DualPrimal.lean#L11821) · [`reserve_cost_level`](DualPrimal.lean#L11853) |
| [`design_plane_live`](DualPrimal.lean#L11932) | — |
| [`design_plane_low`](DualPrimal.lean#L11939) | [`design_plane_live`](DualPrimal.lean#L11932) |
| [`design_plane_split`](DualPrimal.lean#L11979) | — |
| [`design_plane_middle`](DualPrimal.lean#L12005) | [`design_plane_split`](DualPrimal.lean#L11979) |
| [`design_plane_high`](DualPrimal.lean#L12058) | [`design_plane_split`](DualPrimal.lean#L11979) |
| [`design_plane_den_pos`](DualPrimal.lean#L12083) | — |
| [`design_plane_ceiling_gap`](DualPrimal.lean#L12088) | — |
| [`design_plane_plateau_gap`](DualPrimal.lean#L12098) | — |
| [`design_plane_tight_gap`](DualPrimal.lean#L12105) | — |
| [`design_plane_strict_ceiling`](DualPrimal.lean#L12113) | [`design_plane_den_pos`](DualPrimal.lean#L12083) · [`design_plane_ceiling_gap`](DualPrimal.lean#L12088) |
| [`design_plane_strict_plateau`](DualPrimal.lean#L12119) | [`design_plane_den_pos`](DualPrimal.lean#L12083) · [`design_plane_plateau_gap`](DualPrimal.lean#L12098) |
| [`design_plane_strict_tight`](DualPrimal.lean#L12125) | [`design_plane_den_pos`](DualPrimal.lean#L12083) · [`design_plane_tight_gap`](DualPrimal.lean#L12105) |
| [`design_plane_endpoints`](DualPrimal.lean#L12132) | — |
| [`design_plane_plateau_margin`](DualPrimal.lean#L12136) | — |
| [`design_four_den_pos`](DualPrimal.lean#L12142) | — |
| [`design_four_fraction`](DualPrimal.lean#L12147) | [`design_four_den_pos`](DualPrimal.lean#L12142) |
| [`design_four_plateau_gap`](DualPrimal.lean#L12157) | [`design_four_den_pos`](DualPrimal.lean#L12142) · [`design_four_fraction`](DualPrimal.lean#L12147) |
| [`design_four_tight_gap`](DualPrimal.lean#L12166) | [`design_four_den_pos`](DualPrimal.lean#L12142) · [`design_four_fraction`](DualPrimal.lean#L12147) |
| [`design_four_strict_plateau`](DualPrimal.lean#L12175) | [`design_four_den_pos`](DualPrimal.lean#L12142) · [`design_four_plateau_gap`](DualPrimal.lean#L12157) |
| [`design_four_strict_tight`](DualPrimal.lean#L12181) | [`design_four_den_pos`](DualPrimal.lean#L12142) · [`design_four_tight_gap`](DualPrimal.lean#L12166) |
| [`design_four_endpoints`](DualPrimal.lean#L12190) | — |
| [`design_four_plateau_margin`](DualPrimal.lean#L12194) | — |
| [`design_contact`](DualPrimal.lean#L12199) | — |
| [`design_plane_ceiling_contact`](DualPrimal.lean#L12217) | [`design_plane_den_pos`](DualPrimal.lean#L12083) · [`design_plane_ceiling_gap`](DualPrimal.lean#L12088) · [`design_contact`](DualPrimal.lean#L12199) |
| [`design_plane_plateau_contact`](DualPrimal.lean#L12228) | [`design_plane_den_pos`](DualPrimal.lean#L12083) · [`design_plane_plateau_gap`](DualPrimal.lean#L12098) · [`design_contact`](DualPrimal.lean#L12199) |
| [`design_four_plateau_contact`](DualPrimal.lean#L12237) | [`design_four_den_pos`](DualPrimal.lean#L12142) · [`design_four_plateau_gap`](DualPrimal.lean#L12157) · [`design_contact`](DualPrimal.lean#L12199) |
| [`tight_inverse`](DualPrimal.lean#L12266) | [`moment_map_eye`](DualPrimal.lean#L9758) |
| [`tight_statistics`](DualPrimal.lean#L12274) | — |
| [`tight_value_test`](DualPrimal.lean#L12289) | [`moment_trace_pos`](DualPrimal.lean#L9636) · [`attenuation_trace_pos`](DualPrimal.lean#L9889) · [`tight_inverse`](DualPrimal.lean#L12266) · [`tight_statistics`](DualPrimal.lean#L12274) |
| [`tight_realization`](DualPrimal.lean#L12324) | [`level_mass`](DualPrimal.lean#L10234) · [`frame_realization`](DualPrimal.lean#L11013) · [`tight_statistics`](DualPrimal.lean#L12274) |
| [`tight_bottleneck`](DualPrimal.lean#L12351) | [`attenuation_sum_leverage`](DualPrimal.lean#L9849) · [`attenuation_leverage`](DualPrimal.lean#L9870) · [`tight_inverse`](DualPrimal.lean#L12266) |
| [`tight_optimum`](DualPrimal.lean#L12366) | [`attenuation_value`](DualPrimal.lean#L9924) · [`tight_inverse`](DualPrimal.lean#L12266) · [`tight_value_test`](DualPrimal.lean#L12289) · [`tight_realization`](DualPrimal.lean#L12324) · [`tight_bottleneck`](DualPrimal.lean#L12351) |
| [`tight_solution`](DualPrimal.lean#L12390) | [`reserve_leverage_level`](DualPrimal.lean#L11821) · [`tight_optimum`](DualPrimal.lean#L12366) |
| [`design_plane_tight_low`](DualPrimal.lean#L12411) | [`design_plane_live`](DualPrimal.lean#L11932) · [`tight_optimum`](DualPrimal.lean#L12366) |
| [`design_plane_tight`](DualPrimal.lean#L12431) | [`design_plane_live`](DualPrimal.lean#L11932) · [`tight_optimum`](DualPrimal.lean#L12366) |
| [`design_four_tight`](DualPrimal.lean#L12443) | [`tight_optimum`](DualPrimal.lean#L12366) |
| [`reaction_floor_rows`](DualPrimal.lean#L12478) | — |
| [`reaction_floor_square`](DualPrimal.lean#L12484) | — |
| [`reaction_floor_sum`](DualPrimal.lean#L12487) | [`reaction_floor_rows`](DualPrimal.lean#L12478) |
| [`reaction_floor_vector_iff`](DualPrimal.lean#L12494) | [`reaction_floor_rows`](DualPrimal.lean#L12478) · [`reaction_floor_sum`](DualPrimal.lean#L12487) |
| [`reaction_floor_rectangular`](DualPrimal.lean#L12512) | [`reaction_floor_sum`](DualPrimal.lean#L12487) · [`reaction_floor_vector_iff`](DualPrimal.lean#L12494) |
| [`reaction_floor_iff`](DualPrimal.lean#L12520) | [`reaction_floor_vector_iff`](DualPrimal.lean#L12494) |
| [`reaction_floor_spread_iff`](DualPrimal.lean#L12528) | [`spread_vertex`](DualPrimal.lean#L11210) · [`spread_vertex_loss`](DualPrimal.lean#L11240) · [`spread_affine`](DualPrimal.lean#L11250) · [`reaction_floor_iff`](DualPrimal.lean#L12520) |
| [`reaction_floor_spread_rectangular`](DualPrimal.lean#L12552) | [`reaction_floor_sum`](DualPrimal.lean#L12487) · [`reaction_floor_vector_iff`](DualPrimal.lean#L12494) · [`reaction_floor_spread_iff`](DualPrimal.lean#L12528) |
| [`reaction_floor_cauchy`](DualPrimal.lean#L12562) | — |
| [`reaction_floor_action`](DualPrimal.lean#L12568) | [`reaction_floor_spread_rectangular`](DualPrimal.lean#L12552) · [`reaction_floor_cauchy`](DualPrimal.lean#L12562) |
| [`reaction_floor_sub`](DualPrimal.lean#L12579) | — |
| [`reaction_floor_response`](DualPrimal.lean#L12586) | [`reaction_floor_action`](DualPrimal.lean#L12568) · [`reaction_floor_sub`](DualPrimal.lean#L12579) |
| [`reaction_floor_response_iff`](DualPrimal.lean#L12596) | [`spread_vertex`](DualPrimal.lean#L11210) · [`reaction_floor_rows`](DualPrimal.lean#L12478) · [`reaction_floor_square`](DualPrimal.lean#L12484) · [`reaction_floor_sub`](DualPrimal.lean#L12579) · [`reaction_floor_response`](DualPrimal.lean#L12586) |
| [`reserve_optimum`](DualPrimal.lean#L12635) | [`level_attains`](DualPrimal.lean#L10535) · [`frame_realization`](DualPrimal.lean#L11013) |
| [`reserve_solution`](DualPrimal.lean#L12644) | [`reserve_pos`](DualPrimal.lean#L10195) · [`reserve_short`](DualPrimal.lean#L10329) · [`reserve_common_levels`](DualPrimal.lean#L11888) · [`reserve_optimum`](DualPrimal.lean#L12635) |
| [`design_plane_exact`](DualPrimal.lean#L12660) | [`design_plane_live`](DualPrimal.lean#L11932) · [`design_plane_low`](DualPrimal.lean#L11939) · [`design_plane_middle`](DualPrimal.lean#L12005) · [`design_plane_high`](DualPrimal.lean#L12058) · [`reserve_optimum`](DualPrimal.lean#L12635) |
| [`design_quad_exact`](DualPrimal.lean#L12676) | [`design_quad_admissible`](DualPrimal.lean#L11058) · [`design_quad_lower`](DualPrimal.lean#L11121) · [`design_quad_upper`](DualPrimal.lean#L11139) · [`reserve_optimum`](DualPrimal.lean#L12635) |
| [`floor_optimum`](DualPrimal.lean#L12688) | [`floor_bound`](DualPrimal.lean#L10730) · [`floor_attains`](DualPrimal.lean#L11450) |
| [`floor_solution`](DualPrimal.lean#L12693) | [`floor_total_pos`](DualPrimal.lean#L10600) · [`floor_short`](DualPrimal.lean#L10780) · [`reserve_leverage_level`](DualPrimal.lean#L11821) · [`floor_optimum`](DualPrimal.lean#L12688) |
| [`common_design_iff`](DualPrimal.lean#L12718) | [`reserve_unique_masses`](DualPrimal.lean#L10471) · [`reserve_all_designs`](DualPrimal.lean#L10482) · [`floor_total_pos`](DualPrimal.lean#L10600) · [`floor_unique_masses`](DualPrimal.lean#L10746) · [`frame_realization`](DualPrimal.lean#L11013) · [`floor_frame_safe`](DualPrimal.lean#L11429) · [`reserve_optimum`](DualPrimal.lean#L12635) · [`floor_optimum`](DualPrimal.lean#L12688) |
| [`common_levels_optima`](DualPrimal.lean#L12748) | [`reserve_common_levels`](DualPrimal.lean#L11888) · [`reserve_optimum`](DualPrimal.lean#L12635) · [`floor_optimum`](DualPrimal.lean#L12688) · [`common_design_iff`](DualPrimal.lean#L12718) |
| [`floor_plane_exact`](DualPrimal.lean#L12761) | [`floor_plane_low`](DualPrimal.lean#L11475) · [`floor_plane_high`](DualPrimal.lean#L11500) · [`design_plane_live`](DualPrimal.lean#L11932) · [`floor_optimum`](DualPrimal.lean#L12688) |
| [`floor_quad_exact`](DualPrimal.lean#L12772) | [`design_quad_admissible`](DualPrimal.lean#L11058) · [`floor_quad_profile`](DualPrimal.lean#L11514) · [`floor_optimum`](DualPrimal.lean#L12688) |
| [`frontier_square`](DualPrimal.lean#L12786) | [`attenuation_sum_leverage`](DualPrimal.lean#L9849) · [`probe_square`](DualPrimal.lean#L10033) |
| [`frontier_head_limit`](DualPrimal.lean#L12799) | — |
| [`frontier_tail_limit`](DualPrimal.lean#L12810) | — |
| [`frontier_support_left`](DualPrimal.lean#L12818) | — |
| [`frontier_support_right`](DualPrimal.lean#L12837) | — |
| [`frontier_direction`](DualPrimal.lean#L12863) | [`attenuation_leverage_eq`](DualPrimal.lean#L9865) · [`sample_loss`](DualPrimal.lean#L10568) |
| [`frontier_tail`](DualPrimal.lean#L12872) | [`attenuation_sum_leverage`](DualPrimal.lean#L9849) · [`attenuation_sum_dual`](DualPrimal.lean#L9856) · [`attenuation_leverage`](DualPrimal.lean#L9870) · [`attenuation_criterion`](DualPrimal.lean#L9970) · [`attenuation_cost`](DualPrimal.lean#L9995) |
| [`frontier_upper`](DualPrimal.lean#L12888) | [`moment_exists_inverse`](DualPrimal.lean#L9600) · [`attenuation_sum_leverage`](DualPrimal.lean#L9849) · [`attenuation_leverage`](DualPrimal.lean#L9870) · [`attenuation_injective`](DualPrimal.lean#L9963) · [`design_plane_live`](DualPrimal.lean#L11932) · [`frontier_square`](DualPrimal.lean#L12786) · [`frontier_head_limit`](DualPrimal.lean#L12799) · [`frontier_tail_limit`](DualPrimal.lean#L12810) · [`frontier_support_left`](DualPrimal.lean#L12818) · [`frontier_support_right`](DualPrimal.lean#L12837) · [`frontier_direction`](DualPrimal.lean#L12863) · [`frontier_tail`](DualPrimal.lean#L12872) |
| [`frontier_exact`](DualPrimal.lean#L12918) | [`plane_axes_mass`](DualPrimal.lean#L11651) · [`plane_axes_protects`](DualPrimal.lean#L11704) · [`plane_axes_safe`](DualPrimal.lean#L11773) · [`frontier_upper`](DualPrimal.lean#L12888) |
| [`frontier_allocation`](DualPrimal.lean#L12933) | — |
| [`frontier_branch`](DualPrimal.lean#L12944) | — |
| [`frontier_start`](DualPrimal.lean#L12955) | [`design_plane_live`](DualPrimal.lean#L11932) · [`design_plane_middle`](DualPrimal.lean#L12005) · [`design_plane_high`](DualPrimal.lean#L12058) · [`reserve_optimum`](DualPrimal.lean#L12635) |
| [`frontier_end`](DualPrimal.lean#L12981) | [`floor_plane_high`](DualPrimal.lean#L11500) · [`design_plane_live`](DualPrimal.lean#L11932) · [`floor_optimum`](DualPrimal.lean#L12688) |
| [`frontier_empty`](DualPrimal.lean#L12987) | [`frontier_end`](DualPrimal.lean#L12981) |
| [`frontier_limits`](DualPrimal.lean#L12993) | — |
| [`frontier_clamp`](DualPrimal.lean#L13008) | [`frontier_allocation`](DualPrimal.lean#L12933) · [`frontier_branch`](DualPrimal.lean#L12944) · [`frontier_limits`](DualPrimal.lean#L12993) |
| [`frontier_constrained`](DualPrimal.lean#L13053) | [`plane_axes_mass`](DualPrimal.lean#L11651) · [`plane_axes_protects`](DualPrimal.lean#L11704) · [`plane_axes_floor_iff`](DualPrimal.lean#L11790) · [`frontier_exact`](DualPrimal.lean#L12918) · [`frontier_allocation`](DualPrimal.lean#L12933) · [`frontier_branch`](DualPrimal.lean#L12944) · [`frontier_start`](DualPrimal.lean#L12955) · [`frontier_clamp`](DualPrimal.lean#L13008) |
| [`frontier_end_witness`](DualPrimal.lean#L13069) | [`plane_axes_mass`](DualPrimal.lean#L11651) · [`plane_axes_floor_iff`](DualPrimal.lean#L11790) · [`frontier_allocation`](DualPrimal.lean#L12933) · [`frontier_branch`](DualPrimal.lean#L12944) |
| [`plane_axes_first`](DualPrimal.lean#L13083) | — |
| [`frontier_same_mass`](DualPrimal.lean#L13087) | [`reserve_unique_masses`](DualPrimal.lean#L10471) · [`floor_unique_masses`](DualPrimal.lean#L10746) · [`plane_axes_mass`](DualPrimal.lean#L11651) · [`plane_axes_protects`](DualPrimal.lean#L11704) · [`design_plane_live`](DualPrimal.lean#L11932) · [`common_levels_optima`](DualPrimal.lean#L12748) · [`frontier_allocation`](DualPrimal.lean#L12933) · [`frontier_branch`](DualPrimal.lean#L12944) · [`frontier_start`](DualPrimal.lean#L12955) · [`frontier_end`](DualPrimal.lean#L12981) · [`frontier_end_witness`](DualPrimal.lean#L13069) · [`plane_axes_first`](DualPrimal.lean#L13083) |
| [`frontier_coincidence`](DualPrimal.lean#L13116) | [`frontier_same_mass`](DualPrimal.lean#L13087) |
| [`frontier_cost`](DualPrimal.lean#L13132) | — |
| [`frontier_examples`](DualPrimal.lean#L13139) | [`frontier_constrained`](DualPrimal.lean#L13053) |
| [`balance_exchange`](DualPrimal.lean#L13187) | — |
| [`balance_redistribute`](DualPrimal.lean#L13207) | [`balance_exchange`](DualPrimal.lean#L13187) |
| [`balance_exists`](DualPrimal.lean#L13265) | [`balance_redistribute`](DualPrimal.lean#L13207) |
| [`mix_total`](DualPrimal.lean#L13338) | — |
| [`mix_moment_bound`](DualPrimal.lean#L13350) | — |
| [`mix_admissible`](DualPrimal.lean#L13371) | [`mix_moment_bound`](DualPrimal.lean#L13350) |
| [`pool_exists`](DualPrimal.lean#L13427) | — |
| [`scale_sample`](DualPrimal.lean#L13517) | — |
| [`scale_mass`](DualPrimal.lean#L13522) | — |
| [`scale_spans`](DualPrimal.lean#L13527) | [`moment_inverse_injective`](DualPrimal.lean#L9615) · [`frame_identity_inverse`](DualPrimal.lean#L10149) · [`scale_sample`](DualPrimal.lean#L13517) |
| [`scale_orthogonal`](DualPrimal.lean#L13539) | [`frame_unit_orthogonal`](DualPrimal.lean#L10155) |
| [`scale_action`](DualPrimal.lean#L13550) | [`moment_action`](DualPrimal.lean#L9565) · [`scale_sample`](DualPrimal.lean#L13517) · [`scale_orthogonal`](DualPrimal.lean#L13539) |
| [`scale_dual`](DualPrimal.lean#L13569) | [`moment_map_injective`](DualPrimal.lean#L9587) · [`moment_inverse_injective`](DualPrimal.lean#L9615) · [`attenuation_dual`](DualPrimal.lean#L9838) · [`scale_action`](DualPrimal.lean#L13550) |
| [`scale_statistics`](DualPrimal.lean#L13582) | [`scale_mass`](DualPrimal.lean#L13522) · [`scale_dual`](DualPrimal.lean#L13569) |
| [`scale_monotone`](DualPrimal.lean#L13603) | — |
| [`scale_safe`](DualPrimal.lean#L13619) | [`floor_frame_sample`](DualPrimal.lean#L11390) · [`floor_frame_safe`](DualPrimal.lean#L11429) · [`scale_sample`](DualPrimal.lean#L13517) · [`scale_monotone`](DualPrimal.lean#L13603) |
| [`scale_protects`](DualPrimal.lean#L13634) | [`moment_exists_inverse`](DualPrimal.lean#L9600) · [`attenuation_sum_dual`](DualPrimal.lean#L9856) · [`attenuation_criterion`](DualPrimal.lean#L9970) · [`floor_basic`](DualPrimal.lean#L10582) · [`scale_spans`](DualPrimal.lean#L13527) · [`scale_statistics`](DualPrimal.lean#L13582) |
| [`scale_sufficient`](DualPrimal.lean#L13649) | [`floor_basic`](DualPrimal.lean#L10582) · [`frame_realization`](DualPrimal.lean#L11013) · [`scale_mass`](DualPrimal.lean#L13522) · [`scale_safe`](DualPrimal.lean#L13619) · [`scale_protects`](DualPrimal.lean#L13634) |
| [`joint_row`](DualPrimal.lean#L13677) | [`attenuation_leverage_eq`](DualPrimal.lean#L9865) · [`attenuation_criterion`](DualPrimal.lean#L9970) · [`sample_loss`](DualPrimal.lean#L10568) · [`floor_cauchy`](DualPrimal.lean#L10632) |
| [`joint_rescale`](DualPrimal.lean#L13694) | — |
| [`joint_necessary`](DualPrimal.lean#L13714) | [`moment_exists_inverse`](DualPrimal.lean#L9600) · [`attenuation_sum_leverage`](DualPrimal.lean#L9849) · [`attenuation_sum_dual`](DualPrimal.lean#L9856) · [`attenuation_leverage`](DualPrimal.lean#L9870) · [`attenuation_injective`](DualPrimal.lean#L9963) · [`floor_basic`](DualPrimal.lean#L10582) · [`balance_exists`](DualPrimal.lean#L13265) · [`mix_total`](DualPrimal.lean#L13338) · [`mix_admissible`](DualPrimal.lean#L13371) · [`pool_exists`](DualPrimal.lean#L13427) · [`joint_row`](DualPrimal.lean#L13677) · [`joint_rescale`](DualPrimal.lean#L13694) |
| [`joint_profile_iff`](DualPrimal.lean#L13745) | [`scale_sufficient`](DualPrimal.lean#L13649) · [`joint_necessary`](DualPrimal.lean#L13714) |
| [`scalar_support_row`](DualPrimal.lean#L13774) | — |
| [`scalar_certificate_bound`](DualPrimal.lean#L13790) | [`scalar_support_row`](DualPrimal.lean#L13774) |
| [`scalar_certificate_gap`](DualPrimal.lean#L13819) | [`scalar_certificate_bound`](DualPrimal.lean#L13790) |
| [`scalar_certificate_minimal`](DualPrimal.lean#L13829) | [`scalar_certificate_gap`](DualPrimal.lean#L13819) |
| [`scalar_certificate_unique`](DualPrimal.lean#L13837) | [`scalar_certificate_gap`](DualPrimal.lean#L13819) · [`scalar_certificate_minimal`](DualPrimal.lean#L13829) |
| [`scalar_fill`](DualPrimal.lean#L13874) | — |
| [`scalar_cap_order`](DualPrimal.lean#L13901) | — |
| [`scalar_clip_row`](DualPrimal.lean#L13911) | [`scalar_cap_order`](DualPrimal.lean#L13901) |
| [`scalar_certificate_clip`](DualPrimal.lean#L13973) | [`scalar_fill`](DualPrimal.lean#L13874) · [`scalar_cap_order`](DualPrimal.lean#L13901) · [`scalar_clip_row`](DualPrimal.lean#L13911) |
| [`joint_weight_pos`](DualPrimal.lean#L14001) | [`floor_basic`](DualPrimal.lean#L10582) |
| [`joint_weight_pool`](DualPrimal.lean#L14005) | [`floor_basic`](DualPrimal.lean#L10582) |
| [`joint_weight_floor`](DualPrimal.lean#L14013) | [`floor_basic`](DualPrimal.lean#L10582) |
| [`joint_weight_price`](DualPrimal.lean#L14020) | [`floor_basic`](DualPrimal.lean#L10582) |
| [`joint_to_scalar`](DualPrimal.lean#L14025) | [`joint_weight_floor`](DualPrimal.lean#L14013) · [`joint_weight_price`](DualPrimal.lean#L14020) |
| [`joint_price_pos`](DualPrimal.lean#L14035) | — |
| [`joint_clip_row`](DualPrimal.lean#L14042) | — |
| [`joint_clip_cost`](DualPrimal.lean#L14055) | [`joint_clip_row`](DualPrimal.lean#L14042) |
| [`joint_clip_exists`](DualPrimal.lean#L14067) | [`joint_price_pos`](DualPrimal.lean#L14035) · [`joint_clip_cost`](DualPrimal.lean#L14055) |
| [`joint_from_clip`](DualPrimal.lean#L14101) | [`joint_weight_pool`](DualPrimal.lean#L14005) · [`joint_weight_floor`](DualPrimal.lean#L14013) · [`joint_weight_price`](DualPrimal.lean#L14020) |
| [`joint_scalar_iff`](DualPrimal.lean#L14116) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_profile_iff`](DualPrimal.lean#L13745) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_to_scalar`](DualPrimal.lean#L14025) · [`joint_clip_exists`](DualPrimal.lean#L14067) · [`joint_from_clip`](DualPrimal.lean#L14101) |
| [`joint_one_parameter`](DualPrimal.lean#L14130) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_price_pos`](DualPrimal.lean#L14035) · [`joint_clip_exists`](DualPrimal.lean#L14067) · [`joint_scalar_iff`](DualPrimal.lean#L14116) |
| [`joint_of_minimum`](DualPrimal.lean#L14150) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_price_pos`](DualPrimal.lean#L14035) · [`joint_scalar_iff`](DualPrimal.lean#L14116) |
| [`joint_certificate`](DualPrimal.lean#L14170) | [`floor_basic`](DualPrimal.lean#L10582) · [`scalar_certificate_minimal`](DualPrimal.lean#L13829) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_of_minimum`](DualPrimal.lean#L14150) |
| [`limit_monotone`](DualPrimal.lean#L14193) | — |
| [`limit_strict`](DualPrimal.lean#L14203) | — |
| [`limit_root`](DualPrimal.lean#L14222) | — |
| [`limit_continuous`](DualPrimal.lean#L14251) | [`limit_monotone`](DualPrimal.lean#L14193) · [`limit_strict`](DualPrimal.lean#L14203) |
| [`limit_selection`](DualPrimal.lean#L14278) | [`limit_root`](DualPrimal.lean#L14222) · [`limit_continuous`](DualPrimal.lean#L14251) |
| [`triple_support_of_bounds`](DualPrimal.lean#L14313) | — |
| [`triple_tied`](DualPrimal.lean#L14371) | [`triple_support_of_bounds`](DualPrimal.lean#L14313) |
| [`triple_single`](DualPrimal.lean#L14399) | [`triple_support_of_bounds`](DualPrimal.lean#L14313) |
| [`triple_live`](DualPrimal.lean#L14414) | — |
| [`triple_level`](DualPrimal.lean#L14417) | — |
| [`triple_direction`](DualPrimal.lean#L14422) | [`floor_optimum`](DualPrimal.lean#L12688) · [`triple_live`](DualPrimal.lean#L14414) · [`triple_level`](DualPrimal.lean#L14417) |
| [`triple_empty`](DualPrimal.lean#L14428) | [`triple_direction`](DualPrimal.lean#L14422) |
| [`triple_base_support`](DualPrimal.lean#L14435) | [`triple_tied`](DualPrimal.lean#L14371) |
| [`triple_shared_support`](DualPrimal.lean#L14442) | [`triple_tied`](DualPrimal.lean#L14371) |
| [`triple_free_support`](DualPrimal.lean#L14446) | [`triple_single`](DualPrimal.lean#L14399) |
| [`triple_floor_support`](DualPrimal.lean#L14451) | [`triple_single`](DualPrimal.lean#L14399) |
| [`triple_optimum`](DualPrimal.lean#L14456) | [`joint_certificate`](DualPrimal.lean#L14170) · [`triple_live`](DualPrimal.lean#L14414) · [`triple_level`](DualPrimal.lean#L14417) |
| [`triple_base`](DualPrimal.lean#L14475) | [`triple_base_support`](DualPrimal.lean#L14435) · [`triple_optimum`](DualPrimal.lean#L14456) |
| [`triple_shared`](DualPrimal.lean#L14481) | [`triple_shared_support`](DualPrimal.lean#L14442) · [`triple_optimum`](DualPrimal.lean#L14456) |
| [`triple_free`](DualPrimal.lean#L14494) | [`triple_free_support`](DualPrimal.lean#L14446) · [`triple_optimum`](DualPrimal.lean#L14456) |
| [`triple_floor`](DualPrimal.lean#L14506) | [`triple_floor_support`](DualPrimal.lean#L14451) · [`triple_optimum`](DualPrimal.lean#L14456) |
| [`triple_frontier`](DualPrimal.lean#L14527) | [`triple_base`](DualPrimal.lean#L14475) · [`triple_shared`](DualPrimal.lean#L14481) · [`triple_free`](DualPrimal.lean#L14494) · [`triple_floor`](DualPrimal.lean#L14506) |
| [`triple_above`](DualPrimal.lean#L14545) | [`triple_empty`](DualPrimal.lean#L14428) |
| [`triple_contact`](DualPrimal.lean#L14552) | — |
| [`triple_multiplier_growth`](DualPrimal.lean#L14562) | — |
| [`triple_multiplier_endpoints`](DualPrimal.lean#L14578) | — |
| [`triple_scenarios`](DualPrimal.lean#L14583) | [`triple_base_support`](DualPrimal.lean#L14435) · [`triple_shared_support`](DualPrimal.lean#L14442) · [`triple_free_support`](DualPrimal.lean#L14446) · [`triple_floor_support`](DualPrimal.lean#L14451) · [`triple_optimum`](DualPrimal.lean#L14456) |
| [`capacity_cancel`](DualPrimal.lean#L14629) | — |
| [`capacity_continuous`](DualPrimal.lean#L14634) | [`capacity_cancel`](DualPrimal.lean#L14629) |
| [`capacity_selection`](DualPrimal.lean#L14639) | [`capacity_continuous`](DualPrimal.lean#L14634) |
| [`strict_capacity_open`](DualPrimal.lean#L14648) | [`scalar_cap_order`](DualPrimal.lean#L13901) · [`capacity_selection`](DualPrimal.lean#L14639) |
| [`weak_capacity_open`](DualPrimal.lean#L14678) | [`scalar_cap_order`](DualPrimal.lean#L13901) · [`capacity_selection`](DualPrimal.lean#L14639) |
| [`weak_capacity_zero`](DualPrimal.lean#L14707) | [`scalar_cap_order`](DualPrimal.lean#L13901) · [`capacity_cancel`](DualPrimal.lean#L14629) |
| [`capacity_large_parameter`](DualPrimal.lean#L14719) | [`capacity_cancel`](DualPrimal.lean#L14629) |
| [`strict_capacity_large`](DualPrimal.lean#L14738) | [`scalar_cap_order`](DualPrimal.lean#L13901) · [`capacity_large_parameter`](DualPrimal.lean#L14719) |
| [`capacity_meet`](DualPrimal.lean#L14765) | [`scalar_cap_order`](DualPrimal.lean#L13901) · [`strict_capacity_open`](DualPrimal.lean#L14648) · [`weak_capacity_open`](DualPrimal.lean#L14678) · [`weak_capacity_zero`](DualPrimal.lean#L14707) · [`strict_capacity_large`](DualPrimal.lean#L14738) |
| [`scalar_crossing`](DualPrimal.lean#L14795) | [`scalar_certificate_clip`](DualPrimal.lean#L13973) · [`limit_selection`](DualPrimal.lean#L14278) · [`capacity_meet`](DualPrimal.lean#L14765) |
| [`capacity_no_domination`](DualPrimal.lean#L14817) | — |
| [`capacity_levels_order`](DualPrimal.lean#L14841) | [`capacity_no_domination`](DualPrimal.lean#L14817) |
| [`capacity_sums_monotone`](DualPrimal.lean#L14859) | [`scalar_cap_order`](DualPrimal.lean#L13901) · [`capacity_cancel`](DualPrimal.lean#L14629) · [`capacity_levels_order`](DualPrimal.lean#L14841) |
| [`capacity_step`](DualPrimal.lean#L14912) | — |
| [`capacity_geometric`](DualPrimal.lean#L14938) | [`capacity_step`](DualPrimal.lean#L14912) |
| [`capacity_midpoint`](DualPrimal.lean#L14953) | [`capacity_geometric`](DualPrimal.lean#L14938) |
| [`capacity_start`](DualPrimal.lean#L14965) | [`capacity_meet`](DualPrimal.lean#L14765) · [`capacity_sums_monotone`](DualPrimal.lean#L14859) |
| [`scalar_bisection`](DualPrimal.lean#L14977) | [`scalar_certificate_clip`](DualPrimal.lean#L13973) · [`capacity_sums_monotone`](DualPrimal.lean#L14859) · [`capacity_geometric`](DualPrimal.lean#L14938) · [`capacity_midpoint`](DualPrimal.lean#L14953) · [`capacity_start`](DualPrimal.lean#L14965) |
| [`tied_weight_pos`](DualPrimal.lean#L15006) | — |
| [`tied_floor_cost`](DualPrimal.lean#L15009) | — |
| [`tied_allocation`](DualPrimal.lean#L15013) | — |
| [`tied_level`](DualPrimal.lean#L15023) | [`capacity_no_domination`](DualPrimal.lean#L14817) · [`tied_weight_pos`](DualPrimal.lean#L15006) · [`tied_floor_cost`](DualPrimal.lean#L15009) · [`tied_allocation`](DualPrimal.lean#L15013) |
| [`tied_capacity_sums`](DualPrimal.lean#L15048) | [`capacity_cancel`](DualPrimal.lean#L14629) · [`tied_level`](DualPrimal.lean#L15023) |
| [`tied_interval_lower`](DualPrimal.lean#L15070) | — |
| [`tied_crossing_interval`](DualPrimal.lean#L15076) | [`capacity_sums_monotone`](DualPrimal.lean#L14859) · [`tied_weight_pos`](DualPrimal.lean#L15006) · [`tied_floor_cost`](DualPrimal.lean#L15009) · [`tied_capacity_sums`](DualPrimal.lean#L15048) · [`tied_interval_lower`](DualPrimal.lean#L15070) |
| [`tied_certificate`](DualPrimal.lean#L15105) | [`scalar_certificate_clip`](DualPrimal.lean#L13973) · [`limit_selection`](DualPrimal.lean#L14278) · [`tied_weight_pos`](DualPrimal.lean#L15006) · [`tied_floor_cost`](DualPrimal.lean#L15009) · [`tied_allocation`](DualPrimal.lean#L15013) · [`tied_level`](DualPrimal.lean#L15023) · [`tied_interval_lower`](DualPrimal.lean#L15070) · [`tied_crossing_interval`](DualPrimal.lean#L15076) |
| [`tied_nonunique`](DualPrimal.lean#L15124) | [`limit_selection`](DualPrimal.lean#L14278) · [`tied_weight_pos`](DualPrimal.lean#L15006) · [`tied_floor_cost`](DualPrimal.lean#L15009) · [`tied_crossing_interval`](DualPrimal.lean#L15076) |
| [`tied_optimum`](DualPrimal.lean#L15136) | [`joint_certificate`](DualPrimal.lean#L14170) · [`tied_certificate`](DualPrimal.lean#L15105) |
| [`joint_ceiling_support`](DualPrimal.lean#L15161) | — |
| [`joint_ceiling_sum`](DualPrimal.lean#L15181) | [`joint_weight_floor`](DualPrimal.lean#L14013) |
| [`joint_infeasible`](DualPrimal.lean#L15188) | [`floor_optimum`](DualPrimal.lean#L12688) |
| [`joint_support`](DualPrimal.lean#L15195) | [`floor_basic`](DualPrimal.lean#L10582) · [`floor_total_pos`](DualPrimal.lean#L10600) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_certificate`](DualPrimal.lean#L14170) · [`scalar_crossing`](DualPrimal.lean#L14795) · [`joint_ceiling_support`](DualPrimal.lean#L15161) · [`joint_ceiling_sum`](DualPrimal.lean#L15181) |
| [`joint_row_equality`](DualPrimal.lean#L15214) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_rescale`](DualPrimal.lean#L13694) · [`scalar_certificate_unique`](DualPrimal.lean#L13837) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_weight_floor`](DualPrimal.lean#L14013) · [`joint_weight_price`](DualPrimal.lean#L14020) |
| [`joint_scale_bound`](DualPrimal.lean#L15247) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_price_pos`](DualPrimal.lean#L14035) |
| [`joint_defect_square`](DualPrimal.lean#L15285) | — |
| [`joint_defect_zero`](DualPrimal.lean#L15295) | — |
| [`joint_pullback`](DualPrimal.lean#L15304) | — |
| [`joint_no_excess`](DualPrimal.lean#L15333) | [`joint_defect_zero`](DualPrimal.lean#L15295) |
| [`joint_rigidity`](DualPrimal.lean#L15358) | [`attenuation_sum_leverage`](DualPrimal.lean#L9849) · [`attenuation_sum_dual`](DualPrimal.lean#L9856) · [`attenuation_leverage`](DualPrimal.lean#L9870) · [`floor_basic`](DualPrimal.lean#L10582) · [`balance_exists`](DualPrimal.lean#L13265) · [`mix_total`](DualPrimal.lean#L13338) · [`mix_admissible`](DualPrimal.lean#L13371) · [`joint_row`](DualPrimal.lean#L13677) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_price_pos`](DualPrimal.lean#L14035) · [`joint_row_equality`](DualPrimal.lean#L15214) · [`joint_scale_bound`](DualPrimal.lean#L15247) · [`joint_defect_square`](DualPrimal.lean#L15285) · [`joint_pullback`](DualPrimal.lean#L15304) · [`joint_no_excess`](DualPrimal.lean#L15333) |
| [`joint_scalar_pooled`](DualPrimal.lean#L15411) | [`floor_basic`](DualPrimal.lean#L10582) · [`scalar_certificate_unique`](DualPrimal.lean#L13837) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_weight_pool`](DualPrimal.lean#L14005) · [`joint_clip_exists`](DualPrimal.lean#L14067) |
| [`joint_factor`](DualPrimal.lean#L15424) | — |
| [`joint_all_designs`](DualPrimal.lean#L15451) | [`moment_exists_inverse`](DualPrimal.lean#L9600) · [`attenuation_injective`](DualPrimal.lean#L9963) · [`floor_basic`](DualPrimal.lean#L10582) · [`scale_mass`](DualPrimal.lean#L13522) · [`scale_safe`](DualPrimal.lean#L13619) · [`scale_protects`](DualPrimal.lean#L13634) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_weight_floor`](DualPrimal.lean#L14013) · [`joint_weight_price`](DualPrimal.lean#L14020) · [`joint_price_pos`](DualPrimal.lean#L14035) · [`joint_rigidity`](DualPrimal.lean#L15358) · [`joint_scalar_pooled`](DualPrimal.lean#L15411) · [`joint_factor`](DualPrimal.lean#L15424) |
| [`price_nonneg`](DualPrimal.lean#L15510) | — |
| [`price_weighted`](DualPrimal.lean#L15515) | — |
| [`price_exact`](DualPrimal.lean#L15527) | — |
| [`floor_price_identity`](DualPrimal.lean#L15541) | [`price_exact`](DualPrimal.lean#L15527) |
| [`price_ceiling`](DualPrimal.lean#L15558) | — |
| [`price_square`](DualPrimal.lean#L15572) | [`price_weighted`](DualPrimal.lean#L15515) · [`price_exact`](DualPrimal.lean#L15527) · [`price_ceiling`](DualPrimal.lean#L15558) |
| [`price_line`](DualPrimal.lean#L15592) | — |
| [`joint_tangent`](DualPrimal.lean#L15602) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_price_pos`](DualPrimal.lean#L14035) · [`joint_scalar_iff`](DualPrimal.lean#L14116) · [`floor_price_identity`](DualPrimal.lean#L15541) · [`price_square`](DualPrimal.lean#L15572) · [`price_line`](DualPrimal.lean#L15592) |
| [`joint_concavity`](DualPrimal.lean#L15620) | — |
| [`joint_concave`](DualPrimal.lean#L15631) | [`floor_optimum`](DualPrimal.lean#L12688) · [`joint_support`](DualPrimal.lean#L15195) · [`joint_tangent`](DualPrimal.lean#L15602) · [`joint_concavity`](DualPrimal.lean#L15620) |
| [`threshold_level_pos`](DualPrimal.lean#L15659) | — |
| [`threshold_ratio_order`](DualPrimal.lean#L15666) | — |
| [`threshold_capacity`](DualPrimal.lean#L15673) | [`capacity_cancel`](DualPrimal.lean#L14629) |
| [`threshold_component`](DualPrimal.lean#L15681) | — |
| [`threshold_continuous`](DualPrimal.lean#L15689) | [`threshold_component`](DualPrimal.lean#L15681) |
| [`threshold_monotone`](DualPrimal.lean#L15695) | — |
| [`threshold_gap`](DualPrimal.lean#L15707) | — |
| [`threshold_large`](DualPrimal.lean#L15728) | [`capacity_large_parameter`](DualPrimal.lean#L14719) · [`threshold_capacity`](DualPrimal.lean#L15673) |
| [`threshold_pair`](DualPrimal.lean#L15747) | [`threshold_continuous`](DualPrimal.lean#L15689) · [`threshold_monotone`](DualPrimal.lean#L15695) · [`threshold_gap`](DualPrimal.lean#L15707) · [`threshold_large`](DualPrimal.lean#L15728) |
| [`threshold_row`](DualPrimal.lean#L15774) | [`threshold_ratio_order`](DualPrimal.lean#L15666) · [`threshold_capacity`](DualPrimal.lean#L15673) |
| [`threshold_unit`](DualPrimal.lean#L15792) | [`threshold_level_pos`](DualPrimal.lean#L15659) |
| [`threshold_support`](DualPrimal.lean#L15807) | [`scalar_certificate_clip`](DualPrimal.lean#L13973) · [`threshold_level_pos`](DualPrimal.lean#L15659) · [`threshold_pair`](DualPrimal.lean#L15747) · [`threshold_row`](DualPrimal.lean#L15774) · [`threshold_unit`](DualPrimal.lean#L15792) |
| [`corner_level_strict`](DualPrimal.lean#L15852) | — |
| [`corner_is_interior`](DualPrimal.lean#L15873) | [`floor_basic`](DualPrimal.lean#L10582) · [`floor_total_pos`](DualPrimal.lean#L10600) · [`joint_ceiling_sum`](DualPrimal.lean#L15181) |
| [`corner_two_lines`](DualPrimal.lean#L15889) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_price_pos`](DualPrimal.lean#L14035) · [`joint_certificate`](DualPrimal.lean#L14170) · [`joint_support`](DualPrimal.lean#L15195) · [`floor_price_identity`](DualPrimal.lean#L15541) · [`joint_tangent`](DualPrimal.lean#L15602) |
| [`joint_corner_criterion`](DualPrimal.lean#L15908) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`threshold_level_pos`](DualPrimal.lean#L15659) · [`threshold_support`](DualPrimal.lean#L15807) · [`corner_is_interior`](DualPrimal.lean#L15873) · [`corner_two_lines`](DualPrimal.lean#L15889) |
| [`many_capacity`](DualPrimal.lean#L15934) | — |
| [`many_ratio`](DualPrimal.lean#L15957) | — |
| [`many_square_profile`](DualPrimal.lean#L15973) | — |
| [`many_weights_bound`](DualPrimal.lean#L15991) | — |
| [`many_weights_strict`](DualPrimal.lean#L15997) | — |
| [`many_nonmaximal`](DualPrimal.lean#L16002) | — |
| [`many_enumerate`](DualPrimal.lean#L16011) | [`many_nonmaximal`](DualPrimal.lean#L16002) |
| [`many_large_corner`](DualPrimal.lean#L16026) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_corner_criterion`](DualPrimal.lean#L15908) · [`many_capacity`](DualPrimal.lean#L15934) · [`many_ratio`](DualPrimal.lean#L15957) |
| [`many_square_corners`](DualPrimal.lean#L16036) | [`corner_level_strict`](DualPrimal.lean#L15852) · [`many_square_profile`](DualPrimal.lean#L15973) · [`many_enumerate`](DualPrimal.lean#L16011) · [`many_large_corner`](DualPrimal.lean#L16026) |
| [`many_ramp`](DualPrimal.lean#L16046) | — |
| [`many_ramp_sum`](DualPrimal.lean#L16063) | [`many_ramp`](DualPrimal.lean#L16046) |
| [`many_term`](DualPrimal.lean#L16069) | — |
| [`many_level_formula`](DualPrimal.lean#L16094) | [`many_ramp_sum`](DualPrimal.lean#L16063) · [`many_term`](DualPrimal.lean#L16069) |
| [`many_explicit`](DualPrimal.lean#L16109) | [`corner_level_strict`](DualPrimal.lean#L15852) · [`many_square_profile`](DualPrimal.lean#L15973) · [`many_weights_bound`](DualPrimal.lean#L15991) · [`many_weights_strict`](DualPrimal.lean#L15997) · [`many_large_corner`](DualPrimal.lean#L16026) · [`many_level_formula`](DualPrimal.lean#L16094) |
| [`many_unbounded`](DualPrimal.lean#L16135) | [`many_square_profile`](DualPrimal.lean#L15973) · [`many_weights_bound`](DualPrimal.lean#L15991) · [`many_explicit`](DualPrimal.lean#L16109) |
| [`threshold_free`](DualPrimal.lean#L16153) | — |
| [`threshold_exchange`](DualPrimal.lean#L16165) | [`threshold_free`](DualPrimal.lean#L16153) |
| [`threshold_location`](DualPrimal.lean#L16193) | [`threshold_ratio_order`](DualPrimal.lean#L15666) |
| [`threshold_profile`](DualPrimal.lean#L16212) | [`threshold_level_pos`](DualPrimal.lean#L15659) · [`threshold_free`](DualPrimal.lean#L16153) · [`threshold_location`](DualPrimal.lean#L16193) |
| [`threshold_free_capacity`](DualPrimal.lean#L16237) | — |
| [`threshold_band`](DualPrimal.lean#L16252) | [`threshold_profile`](DualPrimal.lean#L16212) · [`threshold_free_capacity`](DualPrimal.lean#L16237) |
| [`threshold_necessary`](DualPrimal.lean#L16317) | [`threshold_exchange`](DualPrimal.lean#L16165) · [`threshold_profile`](DualPrimal.lean#L16212) · [`threshold_band`](DualPrimal.lean#L16252) |
| [`threshold_iff`](DualPrimal.lean#L16337) | [`threshold_support`](DualPrimal.lean#L15807) · [`threshold_necessary`](DualPrimal.lean#L16317) |
| [`threshold_minimum`](DualPrimal.lean#L16363) | — |
| [`threshold_tail_positive`](DualPrimal.lean#L16377) | — |
| [`threshold_expansion`](DualPrimal.lean#L16384) | [`threshold_tail_positive`](DualPrimal.lean#L16377) |
| [`threshold_finite`](DualPrimal.lean#L16399) | [`threshold_monotone`](DualPrimal.lean#L15695) · [`threshold_minimum`](DualPrimal.lean#L16363) · [`threshold_expansion`](DualPrimal.lean#L16384) |
| [`threshold_nested`](DualPrimal.lean#L16414) | [`threshold_tail_positive`](DualPrimal.lean#L16377) |
| [`threshold_decreasing`](DualPrimal.lean#L16431) | [`threshold_monotone`](DualPrimal.lean#L15695) · [`threshold_minimum`](DualPrimal.lean#L16363) · [`threshold_expansion`](DualPrimal.lean#L16384) · [`threshold_nested`](DualPrimal.lean#L16414) |
| [`threshold_terminal`](DualPrimal.lean#L16448) | [`threshold_decreasing`](DualPrimal.lean#L16431) |
| [`price_perspective`](DualPrimal.lean#L16474) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_price_pos`](DualPrimal.lean#L14035) · [`joint_scalar_iff`](DualPrimal.lean#L14116) |
| [`price_approach`](DualPrimal.lean#L16518) | — |
| [`price_approach_div`](DualPrimal.lean#L16529) | — |
| [`price_difference`](DualPrimal.lean#L16534) | — |
| [`price_variation`](DualPrimal.lean#L16541) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_price_pos`](DualPrimal.lean#L14035) · [`price_perspective`](DualPrimal.lean#L16474) · [`price_approach`](DualPrimal.lean#L16518) · [`price_approach_div`](DualPrimal.lean#L16529) · [`price_difference`](DualPrimal.lean#L16534) |
| [`mem_corner_keys`](DualPrimal.lean#L16647) | — |
| [`corner_saturated`](DualPrimal.lean#L16656) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_weight_pool`](DualPrimal.lean#L14005) |
| [`corner_keys_card`](DualPrimal.lean#L16667) | [`floor_basic`](DualPrimal.lean#L10582) · [`corner_saturated`](DualPrimal.lean#L16656) |
| [`corner_levels_card`](DualPrimal.lean#L16688) | [`corner_keys_card`](DualPrimal.lean#L16667) |
| [`joint_corner_count`](DualPrimal.lean#L16694) | [`mem_corner_keys`](DualPrimal.lean#L16647) · [`corner_levels_card`](DualPrimal.lean#L16688) |
| [`joint_corner_ncard`](DualPrimal.lean#L16705) | [`joint_corner_count`](DualPrimal.lean#L16694) |
| [`many_corner_lower`](DualPrimal.lean#L16715) | [`many_explicit`](DualPrimal.lean#L16109) |
| [`many_corner_ncard`](DualPrimal.lean#L16727) | [`many_square_profile`](DualPrimal.lean#L15973) · [`many_weights_bound`](DualPrimal.lean#L15991) · [`joint_corner_ncard`](DualPrimal.lean#L16705) · [`many_corner_lower`](DualPrimal.lean#L16715) |
| [`velocity_coordinate`](DualPrimal.lean#L16752) | — |
| [`velocity_bound`](DualPrimal.lean#L16773) | [`velocity_coordinate`](DualPrimal.lean#L16752) |
| [`velocity_clip`](DualPrimal.lean#L16783) | [`velocity_bound`](DualPrimal.lean#L16773) |
| [`velocity_sum`](DualPrimal.lean#L16804) | — |
| [`velocity_capacity_identity`](DualPrimal.lean#L16810) | — |
| [`velocity_weak`](DualPrimal.lean#L16816) | [`scalar_cap_order`](DualPrimal.lean#L13901) · [`velocity_sum`](DualPrimal.lean#L16804) · [`velocity_capacity_identity`](DualPrimal.lean#L16810) |
| [`velocity_strict`](DualPrimal.lean#L16845) | [`velocity_bound`](DualPrimal.lean#L16773) · [`velocity_sum`](DualPrimal.lean#L16804) · [`velocity_capacity_identity`](DualPrimal.lean#L16810) |
| [`price_variation_certificate`](DualPrimal.lean#L16886) | [`scalar_certificate_clip`](DualPrimal.lean#L13973) · [`velocity_bound`](DualPrimal.lean#L16773) · [`velocity_clip`](DualPrimal.lean#L16783) · [`velocity_weak`](DualPrimal.lean#L16816) · [`velocity_strict`](DualPrimal.lean#L16845) |
| [`tangent_certificate`](DualPrimal.lean#L16909) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_price_pos`](DualPrimal.lean#L14035) · [`price_variation`](DualPrimal.lean#L16541) · [`price_variation_certificate`](DualPrimal.lean#L16886) |
| [`tangent_price_injective`](DualPrimal.lean#L16923) | — |
| [`joint_corner_iff`](DualPrimal.lean#L16931) | [`floor_basic`](DualPrimal.lean#L10582) · [`floor_total_pos`](DualPrimal.lean#L10600) · [`floor_optimum`](DualPrimal.lean#L12688) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`joint_price_pos`](DualPrimal.lean#L14035) · [`joint_ceiling_sum`](DualPrimal.lean#L15181) · [`joint_support`](DualPrimal.lean#L15195) · [`joint_corner_criterion`](DualPrimal.lean#L15908) · [`threshold_necessary`](DualPrimal.lean#L16317) · [`tangent_certificate`](DualPrimal.lean#L16909) · [`tangent_price_injective`](DualPrimal.lean#L16923) |
| [`joint_corner_locations`](DualPrimal.lean#L16954) | [`joint_corner_iff`](DualPrimal.lean#L16931) |
| [`joint_corner_bound`](DualPrimal.lean#L16960) | [`joint_corner_ncard`](DualPrimal.lean#L16705) · [`joint_corner_locations`](DualPrimal.lean#L16954) |
| [`joint_corner_sharp`](DualPrimal.lean#L16965) | [`many_square_profile`](DualPrimal.lean#L15973) · [`many_weights_bound`](DualPrimal.lean#L15991) · [`many_corner_ncard`](DualPrimal.lean#L16727) · [`joint_corner_locations`](DualPrimal.lean#L16954) |
| [`joint_corner_dimension`](DualPrimal.lean#L16972) | [`floor_solution`](DualPrimal.lean#L12693) · [`joint_corner_bound`](DualPrimal.lean#L16960) |
| [`joint_corner_finite_test`](DualPrimal.lean#L16989) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`threshold_finite`](DualPrimal.lean#L16399) · [`joint_corner_iff`](DualPrimal.lean#L16931) |
| [`joint_corner_terminal`](DualPrimal.lean#L17005) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`corner_level_strict`](DualPrimal.lean#L15852) · [`threshold_terminal`](DualPrimal.lean#L16448) · [`joint_corner_finite_test`](DualPrimal.lean#L16989) |
| [`joint_many_iff`](DualPrimal.lean#L17028) | [`many_square_profile`](DualPrimal.lean#L15973) · [`many_weights_bound`](DualPrimal.lean#L15991) · [`many_weights_strict`](DualPrimal.lean#L15997) · [`many_level_formula`](DualPrimal.lean#L16094) · [`many_explicit`](DualPrimal.lean#L16109) · [`joint_corner_locations`](DualPrimal.lean#L16954) |
| [`joint_six_levels`](DualPrimal.lean#L17042) | [`joint_many_iff`](DualPrimal.lean#L17028) |
| [`joint_six_ceiling`](DualPrimal.lean#L17049) | [`floor_optimum`](DualPrimal.lean#L12688) · [`many_square_profile`](DualPrimal.lean#L15973) · [`many_weights_bound`](DualPrimal.lean#L15991) |
| [`branch_mass_pos`](DualPrimal.lean#L17086) | — |
| [`branch_cost_one`](DualPrimal.lean#L17090) | — |
| [`large_level`](DualPrimal.lean#L17095) | [`branch_mass_pos`](DualPrimal.lean#L17086) · [`branch_cost_one`](DualPrimal.lean#L17090) |
| [`branch_weight_sum`](DualPrimal.lean#L17123) | [`branch_mass_pos`](DualPrimal.lean#L17086) |
| [`large_row`](DualPrimal.lean#L17145) | [`scalar_cap_order`](DualPrimal.lean#L13901) · [`threshold_capacity`](DualPrimal.lean#L15673) |
| [`large_branch`](DualPrimal.lean#L17178) | [`scalar_clip_row`](DualPrimal.lean#L13911) · [`scalar_certificate_clip`](DualPrimal.lean#L13973) · [`large_level`](DualPrimal.lean#L17095) · [`branch_weight_sum`](DualPrimal.lean#L17123) · [`large_row`](DualPrimal.lean#L17145) |
| [`large_clip`](DualPrimal.lean#L17204) | [`large_branch`](DualPrimal.lean#L17178) |
| [`large_price`](DualPrimal.lean#L17229) | [`branch_mass_pos`](DualPrimal.lean#L17086) |
| [`large_square`](DualPrimal.lean#L17285) | [`joint_certificate`](DualPrimal.lean#L14170) · [`many_square_profile`](DualPrimal.lean#L15973) · [`large_branch`](DualPrimal.lean#L17178) · [`large_price`](DualPrimal.lean#L17229) |
| [`large_six`](DualPrimal.lean#L17302) | [`many_weights_bound`](DualPrimal.lean#L15991) · [`large_square`](DualPrimal.lean#L17285) |
| [`redundant_trial_pos`](DualPrimal.lean#L17342) | — |
| [`redundant_step_pos`](DualPrimal.lean#L17346) | — |
| [`redundant_row_bounds`](DualPrimal.lean#L17352) | [`redundant_step_pos`](DualPrimal.lean#L17346) |
| [`redundant_row_strict`](DualPrimal.lean#L17368) | [`redundant_step_pos`](DualPrimal.lean#L17346) |
| [`redundant_sum`](DualPrimal.lean#L17375) | — |
| [`redundant_profile`](DualPrimal.lean#L17389) | [`redundant_trial_pos`](DualPrimal.lean#L17342) · [`redundant_row_bounds`](DualPrimal.lean#L17352) · [`redundant_sum`](DualPrimal.lean#L17375) |
| [`redundant_bound`](DualPrimal.lean#L17431) | [`redundant_trial_pos`](DualPrimal.lean#L17342) |
| [`redundant_corner`](DualPrimal.lean#L17462) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_corner_criterion`](DualPrimal.lean#L15908) · [`redundant_trial_pos`](DualPrimal.lean#L17342) · [`redundant_row_bounds`](DualPrimal.lean#L17352) · [`redundant_row_strict`](DualPrimal.lean#L17368) · [`redundant_profile`](DualPrimal.lean#L17389) · [`redundant_bound`](DualPrimal.lean#L17431) |
| [`redundant_explicit`](DualPrimal.lean#L17490) | [`floor_basic`](DualPrimal.lean#L10582) · [`joint_weight_pos`](DualPrimal.lean#L14001) · [`corner_level_strict`](DualPrimal.lean#L15852) · [`joint_corner_dimension`](DualPrimal.lean#L16972) · [`redundant_trial_pos`](DualPrimal.lean#L17342) · [`redundant_row_bounds`](DualPrimal.lean#L17352) · [`redundant_row_strict`](DualPrimal.lean#L17368) · [`redundant_profile`](DualPrimal.lean#L17389) · [`redundant_corner`](DualPrimal.lean#L17462) |
| [`joint_corner_sharp_redundant`](DualPrimal.lean#L17517) | [`redundant_profile`](DualPrimal.lean#L17389) · [`redundant_explicit`](DualPrimal.lean#L17490) |
| [`redundant_term`](DualPrimal.lean#L17533) | [`redundant_trial_pos`](DualPrimal.lean#L17342) · [`redundant_step_pos`](DualPrimal.lean#L17346) · [`redundant_row_bounds`](DualPrimal.lean#L17352) |
| [`redundant_level_formula`](DualPrimal.lean#L17559) | [`many_ramp_sum`](DualPrimal.lean#L16063) · [`redundant_trial_pos`](DualPrimal.lean#L17342) · [`redundant_row_bounds`](DualPrimal.lean#L17352) · [`redundant_sum`](DualPrimal.lean#L17375) · [`redundant_term`](DualPrimal.lean#L17533) |
| [`redundant_levels`](DualPrimal.lean#L17581) | [`redundant_corner`](DualPrimal.lean#L17462) · [`redundant_level_formula`](DualPrimal.lean#L17559) |
| [`redundant_endpoint`](DualPrimal.lean#L17587) | [`joint_ceiling_sum`](DualPrimal.lean#L15181) · [`redundant_trial_pos`](DualPrimal.lean#L17342) · [`redundant_row_bounds`](DualPrimal.lean#L17352) · [`redundant_row_strict`](DualPrimal.lean#L17368) · [`redundant_profile`](DualPrimal.lean#L17389) · [`redundant_level_formula`](DualPrimal.lean#L17559) |
| [`step_triangle`](DualPrimal.lean#L17630) | — |
| [`step_forward`](DualPrimal.lean#L17652) | [`reaction_floor_square`](DualPrimal.lean#L12484) · [`reaction_floor_action`](DualPrimal.lean#L12568) · [`step_triangle`](DualPrimal.lean#L17630) |
| [`gain_identity_action`](DualPrimal.lean#L17667) | — |
| [`gain_identity_mass`](DualPrimal.lean#L17671) | [`gain_identity_action`](DualPrimal.lean#L17667) |
| [`gain_identity`](DualPrimal.lean#L17676) | [`gain_identity_mass`](DualPrimal.lean#L17671) |
| [`step_rank_action`](DualPrimal.lean#L17682) | — |
| [`step_rank_loss`](DualPrimal.lean#L17688) | [`reaction_floor_square`](DualPrimal.lean#L12484) · [`step_rank_action`](DualPrimal.lean#L17682) |
| [`step_rank_gain`](DualPrimal.lean#L17702) | [`gain_identity_action`](DualPrimal.lean#L17667) · [`gain_identity_mass`](DualPrimal.lean#L17671) · [`step_rank_action`](DualPrimal.lean#L17682) |
| [`step_reverse`](DualPrimal.lean#L17715) | [`spread_vertex`](DualPrimal.lean#L11210) · [`gain_identity`](DualPrimal.lean#L17676) · [`step_rank_loss`](DualPrimal.lean#L17688) · [`step_rank_gain`](DualPrimal.lean#L17702) |
| [`step_bound_iff`](DualPrimal.lean#L17744) | [`step_forward`](DualPrimal.lean#L17652) · [`step_reverse`](DualPrimal.lean#L17715) |
| [`step_geometric`](DualPrimal.lean#L17749) | — |
| [`step_six_iff`](DualPrimal.lean#L17761) | [`many_square_profile`](DualPrimal.lean#L15973) · [`many_weights_bound`](DualPrimal.lean#L15991) · [`joint_six_ceiling`](DualPrimal.lean#L17049) · [`step_bound_iff`](DualPrimal.lean#L17744) |
| [`six_parseval`](DualPrimal.lean#L17786) | — |
| [`six_scale_pos`](DualPrimal.lean#L17795) | — |
| [`six_probe_achieves`](DualPrimal.lean#L17799) | [`scale_mass`](DualPrimal.lean#L13522) · [`scale_safe`](DualPrimal.lean#L13619) · [`joint_weight_floor`](DualPrimal.lean#L14013) · [`many_square_profile`](DualPrimal.lean#L15973) · [`many_weights_bound`](DualPrimal.lean#L15991) · [`six_parseval`](DualPrimal.lean#L17786) · [`six_scale_pos`](DualPrimal.lean#L17795) |
| [`six_probe_sample`](DualPrimal.lean#L17811) | [`sample_loss`](DualPrimal.lean#L10568) · [`many_square_profile`](DualPrimal.lean#L15973) · [`many_weights_bound`](DualPrimal.lean#L15991) · [`six_scale_pos`](DualPrimal.lean#L17795) |
| [`six_probe_witness`](DualPrimal.lean#L17828) | [`step_rank_loss`](DualPrimal.lean#L17688) · [`step_rank_gain`](DualPrimal.lean#L17702) · [`six_parseval`](DualPrimal.lean#L17786) · [`six_probe_sample`](DualPrimal.lean#L17811) |
| [`step_work_self`](DualPrimal.lean#L17870) | — |
| [`step_work_comm`](DualPrimal.lean#L17873) | — |
| [`step_work_add`](DualPrimal.lean#L17876) | — |
| [`step_work_sub`](DualPrimal.lean#L17880) | — |
| [`step_work_scale`](DualPrimal.lean#L17884) | — |
| [`passive_reaction_iff`](DualPrimal.lean#L17888) | [`gain_identity_action`](DualPrimal.lean#L17667) · [`step_work_self`](DualPrimal.lean#L17870) · [`step_work_comm`](DualPrimal.lean#L17873) · [`step_work_sub`](DualPrimal.lean#L17880) · [`step_work_scale`](DualPrimal.lean#L17884) |
| [`step_polarization`](DualPrimal.lean#L17907) | [`step_work_add`](DualPrimal.lean#L17876) · [`step_work_sub`](DualPrimal.lean#L17880) |
| [`step_reciprocal_gain`](DualPrimal.lean#L17922) | [`step_work_self`](DualPrimal.lean#L17870) · [`step_work_scale`](DualPrimal.lean#L17884) · [`step_polarization`](DualPrimal.lean#L17907) |
| [`step_work_corrected`](DualPrimal.lean#L17940) | [`gain_identity_action`](DualPrimal.lean#L17667) |
| [`passive_gain_nonneg`](DualPrimal.lean#L17948) | — |
| [`passive_work_bound`](DualPrimal.lean#L17957) | [`step_work_self`](DualPrimal.lean#L17870) · [`step_work_corrected`](DualPrimal.lean#L17940) |
| [`passive_gain_upper`](DualPrimal.lean#L17984) | [`reaction_floor_square`](DualPrimal.lean#L12484) · [`reaction_floor_action`](DualPrimal.lean#L12568) · [`step_work_comm`](DualPrimal.lean#L17873) · [`step_reciprocal_gain`](DualPrimal.lean#L17922) · [`step_work_corrected`](DualPrimal.lean#L17940) · [`passive_gain_nonneg`](DualPrimal.lean#L17948) · [`passive_work_bound`](DualPrimal.lean#L17957) |
| [`passive_rank`](DualPrimal.lean#L18001) | [`step_rank_action`](DualPrimal.lean#L17682) |
| [`passive_rank_test`](DualPrimal.lean#L18021) | [`spread_vertex`](DualPrimal.lean#L11210) · [`step_rank_loss`](DualPrimal.lean#L17688) · [`step_rank_gain`](DualPrimal.lean#L17702) · [`passive_rank`](DualPrimal.lean#L18001) |
| [`passive_sample_bound`](DualPrimal.lean#L18033) | [`passive_rank_test`](DualPrimal.lean#L18021) |
| [`passive_floor_failure`](DualPrimal.lean#L18048) | [`passive_sample_bound`](DualPrimal.lean#L18033) |
| [`passive_gain_lower`](DualPrimal.lean#L18068) | [`passive_floor_failure`](DualPrimal.lean#L18048) |
| [`passive_minimax`](DualPrimal.lean#L18087) | [`passive_gain_nonneg`](DualPrimal.lean#L17948) · [`passive_gain_upper`](DualPrimal.lean#L17984) · [`passive_gain_lower`](DualPrimal.lean#L18068) |
| [`passive_design_iff`](DualPrimal.lean#L18100) | [`passive_gain_nonneg`](DualPrimal.lean#L17948) · [`passive_gain_upper`](DualPrimal.lean#L17984) · [`passive_sample_bound`](DualPrimal.lean#L18033) |
| [`passive_six_minimax`](DualPrimal.lean#L18136) | [`many_square_profile`](DualPrimal.lean#L15973) · [`many_weights_bound`](DualPrimal.lean#L15991) · [`joint_six_ceiling`](DualPrimal.lean#L17049) · [`passive_minimax`](DualPrimal.lean#L18087) |
| [`passive_six_formula`](DualPrimal.lean#L18146) | — |
| [`passive_rank_path`](DualPrimal.lean#L18157) | [`gain_identity_action`](DualPrimal.lean#L17667) · [`step_rank_action`](DualPrimal.lean#L17682) · [`six_parseval`](DualPrimal.lean#L17786) |
| [`passive_six_zero`](DualPrimal.lean#L18169) | [`many_square_profile`](DualPrimal.lean#L15973) · [`many_weights_bound`](DualPrimal.lean#L15991) · [`six_parseval`](DualPrimal.lean#L17786) · [`six_probe_achieves`](DualPrimal.lean#L17799) · [`passive_gain_upper`](DualPrimal.lean#L17984) · [`passive_sample_bound`](DualPrimal.lean#L18033) · [`passive_six_formula`](DualPrimal.lean#L18146) |
| [`passive_six_contraction`](DualPrimal.lean#L18183) | [`passive_six_formula`](DualPrimal.lean#L18146) |
| [`passive_six_radius`](DualPrimal.lean#L18187) | [`passive_six_formula`](DualPrimal.lean#L18146) |
| [`passive_six_design`](DualPrimal.lean#L18215) | [`many_square_profile`](DualPrimal.lean#L15973) · [`many_weights_bound`](DualPrimal.lean#L15991) · [`passive_design_iff`](DualPrimal.lean#L18100) · [`passive_six_radius`](DualPrimal.lean#L18187) |
| [`passive_trace_reduction`](DualPrimal.lean#L18225) | [`passive_six_design`](DualPrimal.lean#L18215) |
| [`passive_trace_early`](DualPrimal.lean#L18230) | [`large_six`](DualPrimal.lean#L17302) |
| [`passive_trace_ceiling`](DualPrimal.lean#L18251) | [`large_six`](DualPrimal.lean#L17302) |
| [`passive_trace_outside`](DualPrimal.lean#L18272) | [`passive_trace_reduction`](DualPrimal.lean#L18225) · [`passive_trace_ceiling`](DualPrimal.lean#L18251) |
| [`passive_trace_top`](DualPrimal.lean#L18277) | [`passive_trace_reduction`](DualPrimal.lean#L18225) · [`passive_trace_early`](DualPrimal.lean#L18230) |
| [`passive_trace_jump`](DualPrimal.lean#L18283) | [`passive_trace_outside`](DualPrimal.lean#L18272) · [`passive_trace_top`](DualPrimal.lean#L18277) |
| [`passive_trace_discontinuous`](DualPrimal.lean#L18292) | [`passive_trace_jump`](DualPrimal.lean#L18283) |
| [`passive_trace_exists`](DualPrimal.lean#L18305) | [`floor_optimum`](DualPrimal.lean#L12688) · [`joint_support`](DualPrimal.lean#L15195) · [`many_square_profile`](DualPrimal.lean#L15973) · [`many_weights_bound`](DualPrimal.lean#L15991) · [`joint_six_ceiling`](DualPrimal.lean#L17049) · [`passive_six_radius`](DualPrimal.lean#L18187) · [`passive_trace_reduction`](DualPrimal.lean#L18225) |
| [`passive_plateau`](DualPrimal.lean#L18330) | [`passive_trace_reduction`](DualPrimal.lean#L18225) |
| [`passive_support_restrict`](DualPrimal.lean#L18340) | [`passive_plateau`](DualPrimal.lean#L18330) |
| [`passive_support_extend`](DualPrimal.lean#L18347) | [`joint_six_ceiling`](DualPrimal.lean#L17049) · [`passive_trace_early`](DualPrimal.lean#L18230) · [`passive_plateau`](DualPrimal.lean#L18330) |
| [`passive_corner_transfer`](DualPrimal.lean#L18377) | [`passive_trace_ceiling`](DualPrimal.lean#L18251) · [`passive_plateau`](DualPrimal.lean#L18330) · [`passive_support_restrict`](DualPrimal.lean#L18340) · [`passive_support_extend`](DualPrimal.lean#L18347) |
| [`passive_five_corners`](DualPrimal.lean#L18391) | [`joint_six_levels`](DualPrimal.lean#L17042) · [`passive_corner_transfer`](DualPrimal.lean#L18377) |
| [`passive_rate_minimax`](DualPrimal.lean#L18417) | [`many_square_profile`](DualPrimal.lean#L15973) · [`many_weights_bound`](DualPrimal.lean#L15991) · [`joint_six_ceiling`](DualPrimal.lean#L17049) · [`passive_minimax`](DualPrimal.lean#L18087) |
| [`passive_balance`](DualPrimal.lean#L18431) | — |
| [`passive_optimal_relaxation`](DualPrimal.lean#L18445) | [`passive_balance`](DualPrimal.lean#L18431) |
| [`passive_relaxed_example`](DualPrimal.lean#L18464) | [`passive_six_formula`](DualPrimal.lean#L18146) |
| [`shear_action`](DualPrimal.lean#L18472) | — |
| [`shear_positive_work`](DualPrimal.lean#L18476) | [`gain_identity_action`](DualPrimal.lean#L17667) · [`shear_action`](DualPrimal.lean#L18472) |
| [`shear_not_reciprocal`](DualPrimal.lean#L18490) | [`shear_action`](DualPrimal.lean#L18472) |
| [`shear_loss`](DualPrimal.lean#L18496) | [`shear_action`](DualPrimal.lean#L18472) |
| [`shear_counterexample`](DualPrimal.lean#L18505) | [`gain_identity_action`](DualPrimal.lean#L17667) · [`six_probe_sample`](DualPrimal.lean#L17811) · [`passive_six_formula`](DualPrimal.lean#L18146) · [`shear_action`](DualPrimal.lean#L18472) · [`shear_loss`](DualPrimal.lean#L18496) |
| [`nested_fixed_unique`](DualPrimal.lean#L18532) | — |
| [`nested_defect_limit`](DualPrimal.lean#L18542) | — |
| [`nested_limit_iff`](DualPrimal.lean#L18553) | [`nested_fixed_unique`](DualPrimal.lean#L18532) · [`nested_defect_limit`](DualPrimal.lean#L18542) |
| [`nested_decay_suffices`](DualPrimal.lean#L18571) | — |
| [`nested_separate_iff`](DualPrimal.lean#L18584) | [`nested_decay_suffices`](DualPrimal.lean#L18571) |
| [`nested_half_maps`](DualPrimal.lean#L18604) | — |
| [`nested_path_exact`](DualPrimal.lean#L18616) | — |
| [`nested_exact_bias`](DualPrimal.lean#L18632) | [`nested_path_exact`](DualPrimal.lean#L18616) |
| [`nested_counterexample`](DualPrimal.lean#L18643) | [`nested_path_exact`](DualPrimal.lean#L18616) · [`nested_exact_bias`](DualPrimal.lean#L18632) |
| [`nested_pair_outer_bound`](DualPrimal.lean#L18661) | — |
| [`nested_pair_inner_bound`](DualPrimal.lean#L18675) | — |
| [`nested_pair_outer`](DualPrimal.lean#L18691) | — |
| [`nested_pair_inner`](DualPrimal.lean#L18718) | — |
| [`nested_pair_iff`](DualPrimal.lean#L18733) | [`nested_limit_iff`](DualPrimal.lean#L18553) · [`nested_decay_suffices`](DualPrimal.lean#L18571) · [`nested_pair_outer`](DualPrimal.lean#L18691) · [`nested_pair_inner`](DualPrimal.lean#L18718) |
| [`polar_root_exists`](DualPrimal.lean#L18775) | — |
| [`polar_root_increasing`](DualPrimal.lean#L18787) | — |
| [`polar_root_unique`](DualPrimal.lean#L18796) | [`polar_root_increasing`](DualPrimal.lean#L18787) |
| [`polar_feasible`](DualPrimal.lean#L18803) | — |
| [`polar_tangent`](DualPrimal.lean#L18808) | [`polar_feasible`](DualPrimal.lean#L18803) |
| [`polar_remainder`](DualPrimal.lean#L18819) | [`polar_tangent`](DualPrimal.lean#L18808) |
| [`polar_minimum`](DualPrimal.lean#L18835) | [`polar_remainder`](DualPrimal.lean#L18819) |
| [`polar_minimum_eq_iff`](DualPrimal.lean#L18842) | [`polar_remainder`](DualPrimal.lean#L18819) |
| [`polar_root_bracket`](DualPrimal.lean#L18857) | [`polar_root_increasing`](DualPrimal.lean#L18787) |
| [`polar_cost_bracket`](DualPrimal.lean#L18872) | [`polar_root_bracket`](DualPrimal.lean#L18857) |
| [`polar_dot`](DualPrimal.lean#L18894) | — |
| [`polar_shift`](DualPrimal.lean#L18902) | [`polar_dot`](DualPrimal.lean#L18894) |
| [`polar_ge_two`](DualPrimal.lean#L18921) | [`polar_shift`](DualPrimal.lean#L18902) |
| [`polar_cap`](DualPrimal.lean#L18932) | [`polar_shift`](DualPrimal.lean#L18902) · [`polar_ge_two`](DualPrimal.lean#L18921) |
| [`polar_cost`](DualPrimal.lean#L18946) | [`polar_dot`](DualPrimal.lean#L18894) |
| [`polar_work`](DualPrimal.lean#L18967) | — |
| [`polar_unit_pair`](DualPrimal.lean#L18985) | — |
| [`polar_attained_gain`](DualPrimal.lean#L18992) | [`polar_unit_pair`](DualPrimal.lean#L18985) |
| [`polar_attain`](DualPrimal.lean#L19015) | [`polar_work`](DualPrimal.lean#L18967) · [`polar_attained_gain`](DualPrimal.lean#L18992) |
| [`polar_threshold`](DualPrimal.lean#L19069) | [`polar_minimum`](DualPrimal.lean#L18835) · [`polar_cap`](DualPrimal.lean#L18932) · [`polar_cost`](DualPrimal.lean#L18946) · [`polar_work`](DualPrimal.lean#L18967) · [`polar_attain`](DualPrimal.lean#L19015) |
| [`polar_critical`](DualPrimal.lean#L19082) | [`polar_root_exists`](DualPrimal.lean#L18775) · [`polar_root_unique`](DualPrimal.lean#L18796) · [`polar_threshold`](DualPrimal.lean#L19069) |
| [`spectral_crossing`](DualPrimal.lean#L19107) | — |
| [`scaled_product_lower`](DualPrimal.lean#L19133) | — |
| [`scaled_product`](DualPrimal.lean#L19152) | [`scaled_product_lower`](DualPrimal.lean#L19133) |
| [`scaled_lower_pq`](DualPrimal.lean#L19165) | [`polar_cost`](DualPrimal.lean#L18946) · [`scaled_product`](DualPrimal.lean#L19152) |
| [`scaled_lower`](DualPrimal.lean#L19184) | [`scaled_lower_pq`](DualPrimal.lean#L19165) |
| [`spectral_budget`](DualPrimal.lean#L19193) | [`polar_work`](DualPrimal.lean#L18967) · [`spectral_crossing`](DualPrimal.lean#L19107) · [`scaled_lower`](DualPrimal.lean#L19184) |
| [`spectral_rotation`](DualPrimal.lean#L19202) | — |
| [`spectral_flip`](DualPrimal.lean#L19213) | — |
| [`spectral_critical`](DualPrimal.lean#L19223) | [`spectral_budget`](DualPrimal.lean#L19193) · [`spectral_rotation`](DualPrimal.lean#L19202) · [`spectral_flip`](DualPrimal.lean#L19213) |
| [`spectral_quarter`](DualPrimal.lean#L19230) | [`spectral_critical`](DualPrimal.lean#L19223) |
| [`spectral_relaxation`](DualPrimal.lean#L19235) | [`spectral_critical`](DualPrimal.lean#L19223) |
| [`spectral_gap`](DualPrimal.lean#L19246) | [`polar_minimum`](DualPrimal.lean#L18835) · [`polar_minimum_eq_iff`](DualPrimal.lean#L18842) |
| [`spectral_separation`](DualPrimal.lean#L19259) | [`polar_threshold`](DualPrimal.lean#L19069) · [`spectral_quarter`](DualPrimal.lean#L19230) |
| [`general_shift`](DualPrimal.lean#L19274) | [`polar_dot`](DualPrimal.lean#L18894) |
| [`general_cap`](DualPrimal.lean#L19293) | [`general_shift`](DualPrimal.lean#L19274) |
| [`gain_endpoint`](DualPrimal.lean#L19311) | — |
| [`gain_root`](DualPrimal.lean#L19318) | [`gain_endpoint`](DualPrimal.lean#L19311) |
| [`gain_feasible`](DualPrimal.lean#L19336) | — |
| [`gain_tangent`](DualPrimal.lean#L19341) | [`gain_feasible`](DualPrimal.lean#L19336) |
| [`gain_remainder`](DualPrimal.lean#L19352) | [`gain_tangent`](DualPrimal.lean#L19341) |
| [`gain_minimum`](DualPrimal.lean#L19368) | [`gain_remainder`](DualPrimal.lean#L19352) |
| [`gain_unique`](DualPrimal.lean#L19375) | [`gain_feasible`](DualPrimal.lean#L19336) · [`gain_remainder`](DualPrimal.lean#L19352) · [`gain_minimum`](DualPrimal.lean#L19368) |
| [`gain_attained_gain`](DualPrimal.lean#L19392) | [`polar_unit_pair`](DualPrimal.lean#L18985) |
| [`gain_attain`](DualPrimal.lean#L19415) | [`polar_work`](DualPrimal.lean#L18967) · [`gain_attained_gain`](DualPrimal.lean#L19392) |
| [`gain_threshold`](DualPrimal.lean#L19466) | [`polar_cost`](DualPrimal.lean#L18946) · [`polar_work`](DualPrimal.lean#L18967) · [`general_cap`](DualPrimal.lean#L19293) · [`gain_minimum`](DualPrimal.lean#L19368) · [`gain_attain`](DualPrimal.lean#L19415) |
| [`gain_critical`](DualPrimal.lean#L19479) | [`gain_root`](DualPrimal.lean#L19318) · [`gain_unique`](DualPrimal.lean#L19375) · [`gain_threshold`](DualPrimal.lean#L19466) |
| [`gain_gap`](DualPrimal.lean#L19487) | [`gain_endpoint`](DualPrimal.lean#L19311) · [`gain_minimum`](DualPrimal.lean#L19368) |
| [`gain_window`](DualPrimal.lean#L19500) | [`spectral_critical`](DualPrimal.lean#L19223) · [`gain_threshold`](DualPrimal.lean#L19466) |
| [`gain_window_exists`](DualPrimal.lean#L19506) | [`gain_root`](DualPrimal.lean#L19318) · [`gain_gap`](DualPrimal.lean#L19487) · [`gain_window`](DualPrimal.lean#L19500) |
| [`completion_real_iff`](DualPrimal.lean#L19532) | — |
| [`completion_gap`](DualPrimal.lean#L19540) | — |
| [`completion_lower`](DualPrimal.lean#L19545) | [`completion_gap`](DualPrimal.lean#L19540) |
| [`completion_equal_iff`](DualPrimal.lean#L19549) | [`completion_gap`](DualPrimal.lean#L19540) |
| [`completion_witness`](DualPrimal.lean#L19565) | — |
| [`completion_minimum`](DualPrimal.lean#L19572) | [`completion_lower`](DualPrimal.lean#L19545) · [`completion_witness`](DualPrimal.lean#L19565) |
| [`completion_real_minimum`](DualPrimal.lean#L19578) | [`completion_real_iff`](DualPrimal.lean#L19532) · [`completion_lower`](DualPrimal.lean#L19545) · [`completion_witness`](DualPrimal.lean#L19565) |
| [`completion_comparison`](DualPrimal.lean#L19585) | — |
| [`completion_counterexample`](DualPrimal.lean#L19595) | [`completion_equal_iff`](DualPrimal.lean#L19549) · [`completion_witness`](DualPrimal.lean#L19565) · [`completion_minimum`](DualPrimal.lean#L19572) · [`completion_real_minimum`](DualPrimal.lean#L19578) · [`completion_comparison`](DualPrimal.lean#L19585) |
| [`completion_family_strict`](DualPrimal.lean#L19617) | — |
| [`completion_family_root`](DualPrimal.lean#L19624) | [`completion_family_strict`](DualPrimal.lean#L19617) |
| [`completion_family_witness`](DualPrimal.lean#L19644) | — |
| [`completion_family_identity`](DualPrimal.lean#L19650) | — |
| [`completion_family_bound`](DualPrimal.lean#L19657) | [`completion_family_identity`](DualPrimal.lean#L19650) |
| [`completion_family_minimum`](DualPrimal.lean#L19679) | [`completion_family_witness`](DualPrimal.lean#L19644) · [`completion_family_bound`](DualPrimal.lean#L19657) |
| [`completion_family_gap`](DualPrimal.lean#L19686) | — |
| [`equal_weight`](DualPrimal.lean#L19721) | [`gain_endpoint`](DualPrimal.lean#L19311) · [`gain_threshold`](DualPrimal.lean#L19466) |
| [`nondecrease`](DualPrimal.lean#L19730) | — |
| [`returns_require_gain`](DualPrimal.lean#L19744) | [`nondecrease`](DualPrimal.lean#L19730) |
| [`transpose_pair`](DualPrimal.lean#L19760) | — |
| [`return_threshold`](DualPrimal.lean#L19770) | [`gain_endpoint`](DualPrimal.lean#L19311) · [`equal_weight`](DualPrimal.lean#L19721) · [`returns_require_gain`](DualPrimal.lean#L19744) · [`transpose_pair`](DualPrimal.lean#L19760) |
| [`return_window`](DualPrimal.lean#L19778) | [`spectral_critical`](DualPrimal.lean#L19223) · [`return_threshold`](DualPrimal.lean#L19770) |
| [`strict_separation`](DualPrimal.lean#L19784) | [`return_window`](DualPrimal.lean#L19778) |
| [`exchange_small`](DualPrimal.lean#L19799) | — |
| [`exchange_large`](DualPrimal.lean#L19820) | [`polar_work`](DualPrimal.lean#L18967) |
| [`exchange_upper`](DualPrimal.lean#L19855) | [`exchange_small`](DualPrimal.lean#L19799) · [`exchange_large`](DualPrimal.lean#L19820) |
| [`exchange_scale`](DualPrimal.lean#L19868) | — |
| [`exchange_swap`](DualPrimal.lean#L19875) | — |
| [`exchange_low_witness`](DualPrimal.lean#L19885) | — |
| [`exchange_high_witness`](DualPrimal.lean#L19901) | — |
| [`exchange_witness`](DualPrimal.lean#L19930) | [`exchange_low_witness`](DualPrimal.lean#L19885) · [`exchange_high_witness`](DualPrimal.lean#L19901) |
| [`exchange_envelope`](DualPrimal.lean#L19942) | [`exchange_upper`](DualPrimal.lean#L19855) |
| [`exchange_repeat`](DualPrimal.lean#L19955) | [`exchange_scale`](DualPrimal.lean#L19868) · [`exchange_swap`](DualPrimal.lean#L19875) |
| [`exchange_sharp`](DualPrimal.lean#L19965) | [`exchange_witness`](DualPrimal.lean#L19930) · [`exchange_envelope`](DualPrimal.lean#L19942) · [`exchange_repeat`](DualPrimal.lean#L19955) |
| [`exchange_rate`](DualPrimal.lean#L19977) | — |
| [`exchange_decay_iff`](DualPrimal.lean#L20003) | [`exchange_envelope`](DualPrimal.lean#L19942) · [`exchange_sharp`](DualPrimal.lean#L19965) · [`exchange_rate`](DualPrimal.lean#L19977) |
| [`exchange_decay_iff_no_return`](DualPrimal.lean#L20018) | [`return_threshold`](DualPrimal.lean#L19770) · [`exchange_decay_iff`](DualPrimal.lean#L20003) |
| [`exchange_rescale`](DualPrimal.lean#L20031) | — |
| [`exchange_transition`](DualPrimal.lean#L20047) | — |
| [`exchange_support`](DualPrimal.lean#L20059) | — |
| [`exchange_interior`](DualPrimal.lean#L20070) | — |
| [`exchange_optimal`](DualPrimal.lean#L20104) | [`exchange_support`](DualPrimal.lean#L20059) · [`exchange_interior`](DualPrimal.lean#L20070) |
| [`exchange_positive_gain`](DualPrimal.lean#L20129) | [`exchange_rescale`](DualPrimal.lean#L20031) |
| [`exchange_optimal_gain`](DualPrimal.lean#L20140) | [`exchange_rate`](DualPrimal.lean#L19977) · [`exchange_rescale`](DualPrimal.lean#L20031) · [`exchange_optimal`](DualPrimal.lean#L20104) · [`exchange_positive_gain`](DualPrimal.lean#L20129) |
| [`exchange_gain_sharp`](DualPrimal.lean#L20155) | [`exchange_sharp`](DualPrimal.lean#L19965) · [`exchange_rescale`](DualPrimal.lean#L20031) |
| [`exchange_optimal_horizon`](DualPrimal.lean#L20163) | [`exchange_optimal`](DualPrimal.lean#L20104) · [`exchange_positive_gain`](DualPrimal.lean#L20129) · [`exchange_optimal_gain`](DualPrimal.lean#L20140) |
| [`compression_bessel`](DualPrimal.lean#L20182) | — |
| [`compression_row`](DualPrimal.lean#L20193) | [`compression_bessel`](DualPrimal.lean#L20182) |
| [`compression_cost`](DualPrimal.lean#L20216) | [`compression_bessel`](DualPrimal.lean#L20182) · [`compression_row`](DualPrimal.lean#L20193) |
| [`compression_work`](DualPrimal.lean#L20238) | — |
| [`compression_extend`](DualPrimal.lean#L20248) | — |
| [`compression_angle`](DualPrimal.lean#L20282) | — |
| [`compression_rotate`](DualPrimal.lean#L20294) | — |
| [`compression_plane`](DualPrimal.lean#L20308) | [`compression_extend`](DualPrimal.lean#L20248) · [`compression_angle`](DualPrimal.lean#L20282) · [`compression_rotate`](DualPrimal.lean#L20294) |
| [`compression_pythagoras`](DualPrimal.lean#L20335) | — |
| [`compression_exact`](DualPrimal.lean#L20343) | [`compression_pythagoras`](DualPrimal.lean#L20335) |
| [`compression_gain_block`](DualPrimal.lean#L20352) | — |
| [`compression_gain`](DualPrimal.lean#L20368) | [`compression_cost`](DualPrimal.lean#L20216) · [`compression_work`](DualPrimal.lean#L20238) · [`compression_plane`](DualPrimal.lean#L20308) · [`compression_pythagoras`](DualPrimal.lean#L20335) · [`compression_exact`](DualPrimal.lean#L20343) · [`compression_gain_block`](DualPrimal.lean#L20352) |
| [`compression_determinant`](DualPrimal.lean#L20386) | — |
| [`compression_spectral_block`](DualPrimal.lean#L20401) | [`compression_determinant`](DualPrimal.lean#L20386) |
| [`compression_pair`](DualPrimal.lean#L20423) | [`compression_plane`](DualPrimal.lean#L20308) |
| [`compression_spectral_left`](DualPrimal.lean#L20435) | [`compression_cost`](DualPrimal.lean#L20216) · [`compression_work`](DualPrimal.lean#L20238) · [`compression_spectral_block`](DualPrimal.lean#L20401) · [`compression_pair`](DualPrimal.lean#L20423) |
| [`compression_spectral`](DualPrimal.lean#L20468) | [`compression_spectral_left`](DualPrimal.lean#L20435) |
| [`compression_lift_eval`](DualPrimal.lean#L20492) | — |
| [`compression_lift_work`](DualPrimal.lean#L20500) | [`compression_bessel`](DualPrimal.lean#L20182) · [`compression_lift_eval`](DualPrimal.lean#L20492) |
| [`compression_lift_apply`](DualPrimal.lean#L20507) | [`compression_lift_eval`](DualPrimal.lean#L20492) |
| [`compression_lift_cost`](DualPrimal.lean#L20518) | [`compression_pythagoras`](DualPrimal.lean#L20335) · [`compression_lift_eval`](DualPrimal.lean#L20492) |
| [`compression_gain_lift`](DualPrimal.lean#L20553) | [`compression_pythagoras`](DualPrimal.lean#L20335) · [`compression_lift_work`](DualPrimal.lean#L20500) · [`compression_lift_apply`](DualPrimal.lean#L20507) · [`compression_lift_cost`](DualPrimal.lean#L20518) |
| [`measured_gain_iff`](DualPrimal.lean#L20573) | [`compression_gain`](DualPrimal.lean#L20368) · [`compression_gain_lift`](DualPrimal.lean#L20553) |
| [`compression_flip_lift`](DualPrimal.lean#L20583) | [`compression_lift_eval`](DualPrimal.lean#L20492) · [`compression_lift_work`](DualPrimal.lean#L20500) · [`compression_lift_cost`](DualPrimal.lean#L20518) |
| [`compression_rotation_lift`](DualPrimal.lean#L20606) | [`compression_lift_eval`](DualPrimal.lean#L20492) · [`compression_lift_work`](DualPrimal.lean#L20500) · [`compression_lift_cost`](DualPrimal.lean#L20518) |
| [`measured_spectral_threshold`](DualPrimal.lean#L20634) | [`spectral_critical`](DualPrimal.lean#L19223) · [`compression_spectral`](DualPrimal.lean#L20468) · [`compression_flip_lift`](DualPrimal.lean#L20583) · [`compression_rotation_lift`](DualPrimal.lean#L20606) |
| [`measured_spectral_iff`](DualPrimal.lean#L20653) | [`spectral_critical`](DualPrimal.lean#L19223) · [`measured_spectral_threshold`](DualPrimal.lean#L20634) |
| [`measured_gain_threshold`](DualPrimal.lean#L20663) | [`gain_root`](DualPrimal.lean#L19318) · [`gain_unique`](DualPrimal.lean#L19375) · [`gain_threshold`](DualPrimal.lean#L19466) · [`measured_gain_iff`](DualPrimal.lean#L20573) |
| [`compression_gain_axis`](DualPrimal.lean#L20684) | [`polar_work`](DualPrimal.lean#L18967) · [`gain_attained_gain`](DualPrimal.lean#L19392) · [`compression_pythagoras`](DualPrimal.lean#L20335) · [`compression_lift_eval`](DualPrimal.lean#L20492) · [`compression_lift_work`](DualPrimal.lean#L20500) · [`compression_lift_apply`](DualPrimal.lean#L20507) |
| [`compression_gain_trial`](DualPrimal.lean#L20751) | [`compression_gain_axis`](DualPrimal.lean#L20684) |
| [`compression_flip_axis`](DualPrimal.lean#L20761) | [`compression_lift_eval`](DualPrimal.lean#L20492) |
| [`compression_flip_trial`](DualPrimal.lean#L20780) | [`compression_flip_axis`](DualPrimal.lean#L20761) |
| [`uniform_axes`](DualPrimal.lean#L20803) | — |
| [`uniform_step_compress`](DualPrimal.lean#L20809) | [`compression_cost`](DualPrimal.lean#L20216) · [`compression_work`](DualPrimal.lean#L20238) · [`compression_pythagoras`](DualPrimal.lean#L20335) · [`compression_pair`](DualPrimal.lean#L20423) · [`uniform_axes`](DualPrimal.lean#L20803) |
| [`uniform_step_upper`](DualPrimal.lean#L20834) | [`exchange_upper`](DualPrimal.lean#L19855) · [`uniform_step_compress`](DualPrimal.lean#L20809) |
| [`uniform_step_lift`](DualPrimal.lean#L20846) | [`compression_lift_work`](DualPrimal.lean#L20500) · [`compression_lift_apply`](DualPrimal.lean#L20507) · [`compression_lift_cost`](DualPrimal.lean#L20518) |
| [`uniform_exchange_lift`](DualPrimal.lean#L20868) | [`uniform_step_lift`](DualPrimal.lean#L20846) |
| [`uniform_exchange_envelope`](DualPrimal.lean#L20880) | [`uniform_step_upper`](DualPrimal.lean#L20834) |
| [`uniform_exchange_attained`](DualPrimal.lean#L20894) | [`exchange_witness`](DualPrimal.lean#L19930) · [`exchange_repeat`](DualPrimal.lean#L19955) · [`compression_pythagoras`](DualPrimal.lean#L20335) · [`uniform_axes`](DualPrimal.lean#L20803) · [`uniform_exchange_lift`](DualPrimal.lean#L20868) |
| [`uniform_exchange_sharp`](DualPrimal.lean#L20908) | [`uniform_exchange_envelope`](DualPrimal.lean#L20880) · [`uniform_exchange_attained`](DualPrimal.lean#L20894) |
| [`uniform_exchange_decay_iff`](DualPrimal.lean#L20924) | [`exchange_sharp`](DualPrimal.lean#L19965) · [`exchange_decay_iff`](DualPrimal.lean#L20003) · [`uniform_exchange_sharp`](DualPrimal.lean#L20908) |
| [`allocation_dual`](DualPrimal.lean#L20942) | — |
| [`allocation_sum`](DualPrimal.lean#L20987) | — |
| [`allocation_row`](DualPrimal.lean#L21000) | — |
| [`allocation_unique`](DualPrimal.lean#L21005) | [`allocation_sum`](DualPrimal.lean#L20987) · [`allocation_row`](DualPrimal.lean#L21000) |
| [`allocation_frontier`](DualPrimal.lean#L21025) | [`allocation_sum`](DualPrimal.lean#L20987) · [`allocation_unique`](DualPrimal.lean#L21005) |
| [`allocation_endpoint`](DualPrimal.lean#L21045) | [`allocation_dual`](DualPrimal.lean#L20942) · [`allocation_sum`](DualPrimal.lean#L20987) · [`allocation_row`](DualPrimal.lean#L21000) · [`allocation_unique`](DualPrimal.lean#L21005) |
| [`allocation_price`](DualPrimal.lean#L21066) | — |
| [`allocation_tail_price`](DualPrimal.lean#L21082) | [`allocation_price`](DualPrimal.lean#L21066) |
| [`allocation_head_price`](DualPrimal.lean#L21093) | [`allocation_price`](DualPrimal.lean#L21066) |
| [`allocation_normalize`](DualPrimal.lean#L21104) | — |
| [`allocation_polar_frontier`](DualPrimal.lean#L21112) | [`allocation_frontier`](DualPrimal.lean#L21025) · [`allocation_tail_price`](DualPrimal.lean#L21082) · [`allocation_normalize`](DualPrimal.lean#L21104) |
| [`allocation_polar_endpoint`](DualPrimal.lean#L21130) | [`allocation_endpoint`](DualPrimal.lean#L21045) · [`allocation_tail_price`](DualPrimal.lean#L21082) · [`allocation_head_price`](DualPrimal.lean#L21093) · [`allocation_normalize`](DualPrimal.lean#L21104) |
| [`allocation_root_spec`](DualPrimal.lean#L21174) | [`polar_root_exists`](DualPrimal.lean#L18775) |
| [`allocation_trial`](DualPrimal.lean#L21181) | [`polar_feasible`](DualPrimal.lean#L18803) · [`polar_minimum`](DualPrimal.lean#L18835) · [`allocation_root_spec`](DualPrimal.lean#L21174) |
| [`allocation_ratio_bounds`](DualPrimal.lean#L21186) | — |
| [`allocation_first_trial`](DualPrimal.lean#L21193) | [`allocation_trial`](DualPrimal.lean#L21181) · [`allocation_ratio_bounds`](DualPrimal.lean#L21186) |
| [`allocation_slope_bounds`](DualPrimal.lean#L21203) | [`allocation_root_spec`](DualPrimal.lean#L21174) · [`allocation_ratio_bounds`](DualPrimal.lean#L21186) |
| [`allocation_secant`](DualPrimal.lean#L21234) | [`allocation_root_spec`](DualPrimal.lean#L21174) · [`allocation_trial`](DualPrimal.lean#L21181) · [`allocation_ratio_bounds`](DualPrimal.lean#L21186) · [`allocation_first_trial`](DualPrimal.lean#L21193) · [`allocation_slope_bounds`](DualPrimal.lean#L21203) |
| [`allocation_strict`](DualPrimal.lean#L21254) | [`allocation_secant`](DualPrimal.lean#L21234) |
| [`allocation_continuous`](DualPrimal.lean#L21259) | [`allocation_secant`](DualPrimal.lean#L21234) |
| [`allocation_left`](DualPrimal.lean#L21272) | [`polar_feasible`](DualPrimal.lean#L18803) · [`allocation_root_spec`](DualPrimal.lean#L21174) · [`allocation_ratio_bounds`](DualPrimal.lean#L21186) · [`allocation_first_trial`](DualPrimal.lean#L21193) |
| [`allocation_right`](DualPrimal.lean#L21291) | [`allocation_root_spec`](DualPrimal.lean#L21174) · [`allocation_trial`](DualPrimal.lean#L21181) · [`allocation_ratio_bounds`](DualPrimal.lean#L21186) |
| [`allocation_cross_iff`](DualPrimal.lean#L21305) | [`polar_root_unique`](DualPrimal.lean#L18796) · [`allocation_root_spec`](DualPrimal.lean#L21174) · [`allocation_ratio_bounds`](DualPrimal.lean#L21186) |
| [`allocation_crossing`](DualPrimal.lean#L21319) | [`allocation_strict`](DualPrimal.lean#L21254) · [`allocation_continuous`](DualPrimal.lean#L21259) · [`allocation_left`](DualPrimal.lean#L21272) · [`allocation_right`](DualPrimal.lean#L21291) · [`allocation_cross_iff`](DualPrimal.lean#L21305) |
| [`allocation_order`](DualPrimal.lean#L21337) | [`allocation_strict`](DualPrimal.lean#L21254) · [`allocation_cross_iff`](DualPrimal.lean#L21305) |
| [`allocation_frame_mass`](DualPrimal.lean#L21389) | — |
| [`allocation_frame_sum`](DualPrimal.lean#L21398) | [`allocation_normalize`](DualPrimal.lean#L21104) · [`allocation_frame_mass`](DualPrimal.lean#L21389) |
| [`allocation_frame_cost`](DualPrimal.lean#L21416) | — |
| [`allocation_frame_pair`](DualPrimal.lean#L21438) | [`allocation_root_spec`](DualPrimal.lean#L21174) · [`allocation_ratio_bounds`](DualPrimal.lean#L21186) |
| [`allocation_frame_floors`](DualPrimal.lean#L21509) | [`measured_spectral_threshold`](DualPrimal.lean#L20634) · [`measured_gain_threshold`](DualPrimal.lean#L20663) · [`allocation_frame_cost`](DualPrimal.lean#L21416) · [`allocation_frame_pair`](DualPrimal.lean#L21438) |
| [`allocation_normal`](DualPrimal.lean#L21544) | — |
| [`allocation_plane`](DualPrimal.lean#L21565) | [`allocation_normal`](DualPrimal.lean#L21544) |
| [`allocation_two_columns`](DualPrimal.lean#L21580) | [`compression_bessel`](DualPrimal.lean#L20182) |
| [`allocation_axis_equality`](DualPrimal.lean#L21611) | [`compression_bessel`](DualPrimal.lean#L20182) |
| [`allocation_test_gain`](DualPrimal.lean#L21635) | [`compression_gain_trial`](DualPrimal.lean#L20751) · [`allocation_plane`](DualPrimal.lean#L21565) · [`allocation_two_columns`](DualPrimal.lean#L21580) · [`allocation_axis_equality`](DualPrimal.lean#L21611) |
| [`allocation_test_spectral`](DualPrimal.lean#L21660) | [`compression_flip_trial`](DualPrimal.lean#L20780) · [`allocation_normal`](DualPrimal.lean#L21544) |
| [`allocation_energy`](DualPrimal.lean#L21704) | — |
| [`allocation_rigidity`](DualPrimal.lean#L21711) | [`allocation_test_gain`](DualPrimal.lean#L21635) |
| [`allocation_comparison`](DualPrimal.lean#L21737) | [`allocation_polar_frontier`](DualPrimal.lean#L21112) · [`allocation_polar_endpoint`](DualPrimal.lean#L21130) · [`allocation_root_spec`](DualPrimal.lean#L21174) · [`allocation_ratio_bounds`](DualPrimal.lean#L21186) · [`allocation_cross_iff`](DualPrimal.lean#L21305) · [`allocation_test_gain`](DualPrimal.lean#L21635) · [`allocation_test_spectral`](DualPrimal.lean#L21660) · [`allocation_energy`](DualPrimal.lean#L21704) · [`allocation_rigidity`](DualPrimal.lean#L21711) |
| [`allocation_optimal`](DualPrimal.lean#L21794) | [`allocation_frame_sum`](DualPrimal.lean#L21398) · [`allocation_frame_floors`](DualPrimal.lean#L21509) · [`allocation_comparison`](DualPrimal.lean#L21737) |
| [`allocation_spectral_maximum`](DualPrimal.lean#L21832) | [`allocation_test_spectral`](DualPrimal.lean#L21660) |
| [`allocation_retained_lt`](DualPrimal.lean#L21853) | — |
| [`allocation_strict_trial`](DualPrimal.lean#L21863) | [`polar_feasible`](DualPrimal.lean#L18803) · [`polar_minimum_eq_iff`](DualPrimal.lean#L18842) · [`allocation_root_spec`](DualPrimal.lean#L21174) · [`allocation_trial`](DualPrimal.lean#L21181) |
| [`allocation_strict_support`](DualPrimal.lean#L21886) | [`allocation_strict_trial`](DualPrimal.lean#L21863) |
| [`allocation_concavity`](DualPrimal.lean#L21912) | [`allocation_retained_lt`](DualPrimal.lean#L21853) · [`allocation_strict_support`](DualPrimal.lean#L21886) |
| [`allocation_tradeoff`](DualPrimal.lean#L21926) | [`allocation_tail_price`](DualPrimal.lean#L21082) · [`allocation_root_spec`](DualPrimal.lean#L21174) · [`allocation_retained_lt`](DualPrimal.lean#L21853) · [`allocation_strict_support`](DualPrimal.lean#L21886) |
| [`switch_diagonal`](DualPrimal.lean#L21964) | — |
| [`switch_columns`](DualPrimal.lean#L21972) | [`switch_diagonal`](DualPrimal.lean#L21964) |
| [`switch_angle`](DualPrimal.lean#L21992) | — |
| [`switch_first_row`](DualPrimal.lean#L21997) | — |
| [`switch_second_row`](DualPrimal.lean#L22001) | — |
| [`switch_combine`](DualPrimal.lean#L22008) | — |
| [`switch_projected`](DualPrimal.lean#L22021) | [`switch_columns`](DualPrimal.lean#L21972) · [`switch_angle`](DualPrimal.lean#L21992) · [`switch_first_row`](DualPrimal.lean#L21997) · [`switch_second_row`](DualPrimal.lean#L22001) · [`switch_combine`](DualPrimal.lean#L22008) |
| [`switch_contraction`](DualPrimal.lean#L22040) | [`switch_projected`](DualPrimal.lean#L22021) |
| [`switch_factor_nonneg`](DualPrimal.lean#L22048) | — |
| [`switch_factor_lt`](DualPrimal.lean#L22055) | — |
| [`switch_energy_product`](DualPrimal.lean#L22064) | [`switch_contraction`](DualPrimal.lean#L22040) · [`switch_factor_nonneg`](DualPrimal.lean#L22048) |
| [`switch_geometric`](DualPrimal.lean#L22075) | [`switch_factor_nonneg`](DualPrimal.lean#L22048) · [`switch_energy_product`](DualPrimal.lean#L22064) |
| [`switch_flip`](DualPrimal.lean#L22086) | — |
| [`switch_stability_iff`](DualPrimal.lean#L22100) | [`switch_factor_nonneg`](DualPrimal.lean#L22048) · [`switch_factor_lt`](DualPrimal.lean#L22055) · [`switch_geometric`](DualPrimal.lean#L22075) · [`switch_flip`](DualPrimal.lean#L22086) |
| [`switch_transient`](DualPrimal.lean#L22121) | — |
| [`switch_weighted_pair`](DualPrimal.lean#L22129) | — |
| [`switch_periodic`](DualPrimal.lean#L22144) | [`switch_weighted_pair`](DualPrimal.lean#L22129) |
| [`switch_weighted_window`](DualPrimal.lean#L22158) | [`spectral_critical`](DualPrimal.lean#L19223) · [`gain_endpoint`](DualPrimal.lean#L19311) · [`switch_periodic`](DualPrimal.lean#L22144) |
| [`switch_two_planes`](DualPrimal.lean#L22186) | [`compression_bessel`](DualPrimal.lean#L20182) · [`compression_row`](DualPrimal.lean#L20193) |
| [`switch_axis_energy`](DualPrimal.lean#L22209) | [`compression_pythagoras`](DualPrimal.lean#L20335) |
| [`switch_dimensional_step`](DualPrimal.lean#L22217) | [`compression_bessel`](DualPrimal.lean#L20182) · [`compression_extend`](DualPrimal.lean#L20248) · [`switch_projected`](DualPrimal.lean#L22021) · [`switch_two_planes`](DualPrimal.lean#L22186) · [`switch_axis_energy`](DualPrimal.lean#L22209) |
| [`switch_axes_comparison`](DualPrimal.lean#L22247) | — |
| [`switch_dimensional_bound`](DualPrimal.lean#L22258) | [`switch_factor_nonneg`](DualPrimal.lean#L22048) · [`switch_dimensional_step`](DualPrimal.lean#L22217) · [`switch_axes_comparison`](DualPrimal.lean#L22247) |
| [`switch_dimensional_flip`](DualPrimal.lean#L22277) | [`compression_flip_axis`](DualPrimal.lean#L20761) |
| [`switch_dimensional_iff`](DualPrimal.lean#L22303) | [`switch_factor_nonneg`](DualPrimal.lean#L22048) · [`switch_factor_lt`](DualPrimal.lean#L22055) · [`switch_dimensional_bound`](DualPrimal.lean#L22258) · [`switch_dimensional_flip`](DualPrimal.lean#L22277) |
| [`schedule_cost`](DualPrimal.lean#L22336) | — |
| [`schedule_transport`](DualPrimal.lean#L22351) | [`schedule_cost`](DualPrimal.lean#L22336) |
| [`schedule_upper`](DualPrimal.lean#L22368) | [`exchange_rescale`](DualPrimal.lean#L20031) · [`exchange_positive_gain`](DualPrimal.lean#L20129) · [`uniform_step_upper`](DualPrimal.lean#L20834) |
| [`schedule_attained`](DualPrimal.lean#L22379) | [`exchange_rescale`](DualPrimal.lean#L20031) · [`exchange_positive_gain`](DualPrimal.lean#L20129) · [`uniform_exchange_attained`](DualPrimal.lean#L20894) · [`schedule_transport`](DualPrimal.lean#L22351) |
| [`schedule_balance`](DualPrimal.lean#L22407) | [`exchange_interior`](DualPrimal.lean#L20070) |
| [`schedule_plane`](DualPrimal.lean#L22440) | [`exchange_low_witness`](DualPrimal.lean#L19885) · [`exchange_rescale`](DualPrimal.lean#L20031) · [`exchange_optimal`](DualPrimal.lean#L20104) · [`exchange_optimal_gain`](DualPrimal.lean#L20140) · [`schedule_balance`](DualPrimal.lean#L22407) |
| [`schedule_support`](DualPrimal.lean#L22492) | [`exchange_optimal`](DualPrimal.lean#L20104) · [`exchange_optimal_gain`](DualPrimal.lean#L20140) · [`compression_pythagoras`](DualPrimal.lean#L20335) · [`uniform_axes`](DualPrimal.lean#L20803) · [`uniform_step_lift`](DualPrimal.lean#L20846) · [`schedule_transport`](DualPrimal.lean#L22351) · [`schedule_plane`](DualPrimal.lean#L22440) |
| [`schedule_saddle`](DualPrimal.lean#L22547) | [`exchange_optimal`](DualPrimal.lean#L20104) · [`schedule_support`](DualPrimal.lean#L22492) |
| [`schedule_gain_succ`](DualPrimal.lean#L22619) | — |
| [`schedule_envelope`](DualPrimal.lean#L22625) | [`exchange_positive_gain`](DualPrimal.lean#L20129) · [`schedule_upper`](DualPrimal.lean#L22368) · [`schedule_gain_succ`](DualPrimal.lean#L22619) |
| [`schedule_sharp`](DualPrimal.lean#L22642) | [`schedule_attained`](DualPrimal.lean#L22379) · [`schedule_gain_succ`](DualPrimal.lean#L22619) · [`schedule_envelope`](DualPrimal.lean#L22625) |
| [`schedule_adversary`](DualPrimal.lean#L22665) | [`exchange_optimal_gain`](DualPrimal.lean#L20140) · [`schedule_saddle`](DualPrimal.lean#L22547) · [`schedule_gain_succ`](DualPrimal.lean#L22619) |
| [`schedule_minimax`](DualPrimal.lean#L22686) | [`schedule_envelope`](DualPrimal.lean#L22625) · [`schedule_adversary`](DualPrimal.lean#L22665) |
| [`redundant_intact`](DualPrimal.lean#L22724) | — |
| [`redundant_mass`](DualPrimal.lean#L22736) | [`redundant_intact`](DualPrimal.lean#L22724) |
| [`redundant_axis`](DualPrimal.lean#L22742) | — |
| [`redundant_diagonal`](DualPrimal.lean#L22764) | [`redundant_intact`](DualPrimal.lean#L22724) · [`redundant_axis`](DualPrimal.lean#L22742) |
| [`redundant_thresholds`](DualPrimal.lean#L22787) | [`measured_spectral_threshold`](DualPrimal.lean#L20634) · [`measured_gain_threshold`](DualPrimal.lean#L20663) · [`uniform_axes`](DualPrimal.lean#L20803) · [`redundant_diagonal`](DualPrimal.lean#L22764) |
| [`redundant_column`](DualPrimal.lean#L22837) | — |
| [`redundant_equal`](DualPrimal.lean#L22849) | [`gain_root`](DualPrimal.lean#L19318) · [`redundant_thresholds`](DualPrimal.lean#L22787) |
| [`redundant_strict`](DualPrimal.lean#L22876) | [`gain_feasible`](DualPrimal.lean#L19336) · [`gain_minimum`](DualPrimal.lean#L19368) |
| [`redundant_longest`](DualPrimal.lean#L22892) | [`redundant_mass`](DualPrimal.lean#L22736) |
| [`redundant_suboptimal`](DualPrimal.lean#L22912) | [`gain_root`](DualPrimal.lean#L19318) · [`redundant_thresholds`](DualPrimal.lean#L22787) · [`redundant_column`](DualPrimal.lean#L22837) · [`redundant_strict`](DualPrimal.lean#L22876) · [`redundant_longest`](DualPrimal.lean#L22892) |
| [`reflection_work`](DualPrimal.lean#L22939) | — |
| [`reflection_cycle`](DualPrimal.lean#L22945) | [`reflection_work`](DualPrimal.lean#L22939) |
| [`reflection_budget`](DualPrimal.lean#L22968) | — |
| [`reflection_obstruction`](DualPrimal.lean#L22990) | [`reflection_cycle`](DualPrimal.lean#L22945) · [`reflection_budget`](DualPrimal.lean#L22968) |
| [`reflection_gap`](DualPrimal.lean#L23012) | [`spectral_critical`](DualPrimal.lean#L19223) · [`reflection_obstruction`](DualPrimal.lean#L22990) |
| [`drift_orthogonal`](DualPrimal.lean#L23029) | [`compression_bessel`](DualPrimal.lean#L20182) |
| [`drift_projection`](DualPrimal.lean#L23055) | [`drift_orthogonal`](DualPrimal.lean#L23029) |
| [`drift_nonneg`](DualPrimal.lean#L23072) | — |
| [`drift_compare`](DualPrimal.lean#L23078) | [`switch_axes_comparison`](DualPrimal.lean#L22247) · [`drift_projection`](DualPrimal.lean#L23055) |
| [`drift_step`](DualPrimal.lean#L23100) | [`switch_dimensional_step`](DualPrimal.lean#L22217) |
| [`drift_product`](DualPrimal.lean#L23119) | [`switch_factor_nonneg`](DualPrimal.lean#L22048) · [`switch_axes_comparison`](DualPrimal.lean#L22247) · [`drift_nonneg`](DualPrimal.lean#L23072) · [`drift_compare`](DualPrimal.lean#L23078) · [`drift_step`](DualPrimal.lean#L23100) |
| [`schedule_quadratic`](DualPrimal.lean#L23162) | — |
| [`schedule_penalty_bound`](DualPrimal.lean#L23180) | — |
| [`schedule_penalty`](DualPrimal.lean#L23203) | [`exchange_optimal`](DualPrimal.lean#L20104) · [`schedule_support`](DualPrimal.lean#L22492) · [`schedule_quadratic`](DualPrimal.lean#L23162) · [`schedule_penalty_bound`](DualPrimal.lean#L23180) |
| [`axis_step_eq`](DualPrimal.lean#L23271) | — |
| [`axis_step_solve`](DualPrimal.lean#L23276) | — |
| [`axis_append`](DualPrimal.lean#L23281) | — |
| [`axis_admits_append`](DualPrimal.lean#L23288) | — |
| [`axis_interior_append`](DualPrimal.lean#L23292) | — |
| [`axis_word_of_trajectory`](DualPrimal.lean#L23296) | [`axis_step_solve`](DualPrimal.lean#L23276) |
| [`axis_trajectory_of_word`](DualPrimal.lean#L23310) | [`axis_step_eq`](DualPrimal.lean#L23271) · [`axis_append`](DualPrimal.lean#L23281) · [`axis_admits_append`](DualPrimal.lean#L23288) |
| [`axis_common_cap`](DualPrimal.lean#L23337) | — |
| [`axis_probe_apply`](DualPrimal.lean#L23358) | — |
| [`axis_reset`](DualPrimal.lean#L23361) | [`axis_probe_apply`](DualPrimal.lean#L23358) |
| [`reset_alternative`](DualPrimal.lean#L23381) | [`axis_step_eq`](DualPrimal.lean#L23271) |
| [`reset_long`](DualPrimal.lean#L23393) | [`axis_append`](DualPrimal.lean#L23281) · [`axis_admits_append`](DualPrimal.lean#L23288) |
| [`reset_nondecay`](DualPrimal.lean#L23416) | [`axis_trajectory_of_word`](DualPrimal.lean#L23310) |
| [`budget_flip_fails`](DualPrimal.lean#L23430) | [`switch_dimensional_flip`](DualPrimal.lean#L22277) |
| [`axis_return_alternative`](DualPrimal.lean#L23442) | [`axis_probe_apply`](DualPrimal.lean#L23358) · [`reset_alternative`](DualPrimal.lean#L23381) |
| [`axis_long_words`](DualPrimal.lean#L23450) | [`axis_admits_append`](DualPrimal.lean#L23288) · [`axis_interior_append`](DualPrimal.lean#L23292) · [`axis_common_cap`](DualPrimal.lean#L23337) · [`axis_reset`](DualPrimal.lean#L23361) · [`reset_long`](DualPrimal.lean#L23393) · [`axis_return_alternative`](DualPrimal.lean#L23442) |
| [`axis_test_of_decay`](DualPrimal.lean#L23477) | [`reset_nondecay`](DualPrimal.lean#L23416) · [`axis_long_words`](DualPrimal.lean#L23450) |
| [`axis_probe_work`](DualPrimal.lean#L23494) | [`axis_probe_apply`](DualPrimal.lean#L23358) |
| [`axis_input_probe`](DualPrimal.lean#L23505) | [`axis_probe_apply`](DualPrimal.lean#L23358) · [`axis_probe_work`](DualPrimal.lean#L23494) |
| [`axis_output_probe`](DualPrimal.lean#L23520) | [`axis_probe_apply`](DualPrimal.lean#L23358) · [`axis_probe_work`](DualPrimal.lean#L23494) |
| [`axis_normal_form`](DualPrimal.lean#L23534) | — |
| [`axis_observation_bound`](DualPrimal.lean#L23539) | [`axis_step_eq`](DualPrimal.lean#L23271) · [`axis_interior_append`](DualPrimal.lean#L23292) · [`axis_output_probe`](DualPrimal.lean#L23520) · [`axis_normal_form`](DualPrimal.lean#L23534) |
| [`axis_product_bound`](DualPrimal.lean#L23569) | [`axis_step_eq`](DualPrimal.lean#L23271) · [`axis_append`](DualPrimal.lean#L23281) · [`axis_interior_append`](DualPrimal.lean#L23292) · [`axis_input_probe`](DualPrimal.lean#L23505) · [`axis_normal_form`](DualPrimal.lean#L23534) · [`axis_observation_bound`](DualPrimal.lean#L23539) |
| [`axis_probe_scale`](DualPrimal.lean#L23599) | — |
| [`axis_margin_estimate`](DualPrimal.lean#L23634) | — |
| [`axis_extrapolate_eq`](DualPrimal.lean#L23657) | — |
| [`axis_extrapolate_work`](DualPrimal.lean#L23662) | [`axis_extrapolate_eq`](DualPrimal.lean#L23657) |
| [`axis_extrapolate_cost`](DualPrimal.lean#L23670) | [`axis_extrapolate_eq`](DualPrimal.lean#L23657) |
| [`axis_extrapolate_interior`](DualPrimal.lean#L23686) | [`axis_margin_estimate`](DualPrimal.lean#L23634) · [`axis_extrapolate_work`](DualPrimal.lean#L23662) · [`axis_extrapolate_cost`](DualPrimal.lean#L23670) |
| [`axis_step_mix`](DualPrimal.lean#L23697) | [`axis_step_eq`](DualPrimal.lean#L23271) · [`axis_step_solve`](DualPrimal.lean#L23276) · [`axis_extrapolate_eq`](DualPrimal.lean#L23657) |
| [`axis_product_decay`](DualPrimal.lean#L23708) | [`axis_append`](DualPrimal.lean#L23281) · [`axis_interior_append`](DualPrimal.lean#L23292) · [`axis_margin_estimate`](DualPrimal.lean#L23634) · [`axis_extrapolate_interior`](DualPrimal.lean#L23686) · [`axis_step_mix`](DualPrimal.lean#L23697) |
| [`axis_decay_of_test`](DualPrimal.lean#L23741) | [`axis_word_of_trajectory`](DualPrimal.lean#L23296) · [`axis_product_bound`](DualPrimal.lean#L23569) · [`axis_probe_scale`](DualPrimal.lean#L23599) · [`axis_margin_estimate`](DualPrimal.lean#L23634) · [`axis_product_decay`](DualPrimal.lean#L23708) |
| [`axis_cutoff_iff`](DualPrimal.lean#L23766) | [`budget_flip_fails`](DualPrimal.lean#L23430) · [`axis_test_of_decay`](DualPrimal.lean#L23477) · [`axis_decay_of_test`](DualPrimal.lean#L23741) |
| [`axis_rate_axis`](DualPrimal.lean#L23820) | — |
| [`axis_rate_floor`](DualPrimal.lean#L23824) | — |
| [`axis_rate_nonneg`](DualPrimal.lean#L23830) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_rate_floor`](DualPrimal.lean#L23824) |
| [`axis_tail_nonneg`](DualPrimal.lean#L23836) | — |
| [`axis_cost_split`](DualPrimal.lean#L23841) | [`axis_rate_axis`](DualPrimal.lean#L23820) |
| [`axis_ratio_iff`](DualPrimal.lean#L23851) | [`axis_cost_split`](DualPrimal.lean#L23841) |
| [`axis_high_test`](DualPrimal.lean#L23856) | [`switch_dimensional_iff`](DualPrimal.lean#L22303) · [`axis_test_of_decay`](DualPrimal.lean#L23477) · [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_rate_floor`](DualPrimal.lean#L23824) |
| [`axis_word_prices`](DualPrimal.lean#L23866) | [`axis_tail_nonneg`](DualPrimal.lean#L23836) · [`axis_cost_split`](DualPrimal.lean#L23841) · [`axis_ratio_iff`](DualPrimal.lean#L23851) |
| [`axis_excursion_prices`](DualPrimal.lean#L23879) | [`axis_word_prices`](DualPrimal.lean#L23866) |
| [`axis_price_minimum`](DualPrimal.lean#L23884) | [`axis_high_test`](DualPrimal.lean#L23856) · [`axis_excursion_prices`](DualPrimal.lean#L23879) |
| [`axis_sample_upper`](DualPrimal.lean#L23902) | [`axis_excursion_prices`](DualPrimal.lean#L23879) |
| [`axis_samples_bounded`](DualPrimal.lean#L23911) | [`axis_high_test`](DualPrimal.lean#L23856) · [`axis_sample_upper`](DualPrimal.lean#L23902) |
| [`axis_test_iff_weight`](DualPrimal.lean#L23916) | [`axis_tail_nonneg`](DualPrimal.lean#L23836) · [`axis_cost_split`](DualPrimal.lean#L23841) · [`axis_excursion_prices`](DualPrimal.lean#L23879) · [`axis_price_minimum`](DualPrimal.lean#L23884) · [`axis_sample_upper`](DualPrimal.lean#L23902) · [`axis_samples_bounded`](DualPrimal.lean#L23911) |
| [`critical_weight_iff`](DualPrimal.lean#L23940) | [`axis_cutoff_iff`](DualPrimal.lean#L23766) · [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_rate_nonneg`](DualPrimal.lean#L23830) · [`axis_test_iff_weight`](DualPrimal.lean#L23916) |
| [`critical_weight_least`](DualPrimal.lean#L23948) | [`axis_samples_bounded`](DualPrimal.lean#L23911) · [`critical_weight_iff`](DualPrimal.lean#L23940) |
| [`axis_horizon_subset`](DualPrimal.lean#L23975) | — |
| [`axis_horizon_mono`](DualPrimal.lean#L23982) | [`axis_samples_bounded`](DualPrimal.lean#L23911) · [`axis_horizon_subset`](DualPrimal.lean#L23975) |
| [`axis_horizon_limit`](DualPrimal.lean#L23995) | [`axis_samples_bounded`](DualPrimal.lean#L23911) · [`axis_horizon_subset`](DualPrimal.lean#L23975) · [`axis_horizon_mono`](DualPrimal.lean#L23982) |
| [`axis_product_continuous`](DualPrimal.lean#L24016) | — |
| [`budget_scaled`](DualPrimal.lean#L24028) | — |
| [`axis_scaled_interior`](DualPrimal.lean#L24047) | [`budget_scaled`](DualPrimal.lean#L24028) |
| [`axis_closed_test`](DualPrimal.lean#L24056) | [`axis_product_continuous`](DualPrimal.lean#L24016) · [`axis_scaled_interior`](DualPrimal.lean#L24047) |
| [`critical_weight_witness`](DualPrimal.lean#L24071) | [`axis_test_iff_weight`](DualPrimal.lean#L23916) · [`axis_closed_test`](DualPrimal.lean#L24056) |
| [`axis_work_column`](DualPrimal.lean#L24093) | — |
| [`axis_energy_rows`](DualPrimal.lean#L24107) | [`switch_first_row`](DualPrimal.lean#L21997) |
| [`axis_near_row`](DualPrimal.lean#L24120) | [`switch_first_row`](DualPrimal.lean#L21997) |
| [`axis_far_row`](DualPrimal.lean#L24135) | — |
| [`axis_split_rows`](DualPrimal.lean#L24140) | — |
| [`axis_chord`](DualPrimal.lean#L24177) | — |
| [`cubic_price_cap`](DualPrimal.lean#L24188) | — |
| [`cubic_near_reserve`](DualPrimal.lean#L24195) | [`axis_chord`](DualPrimal.lean#L24177) |
| [`cubic_near_constants`](DualPrimal.lean#L24228) | — |
| [`cubic_far_constants`](DualPrimal.lean#L24244) | — |
| [`cubic_far_reserve`](DualPrimal.lean#L24275) | [`cubic_far_constants`](DualPrimal.lean#L24244) |
| [`cubic_projected`](DualPrimal.lean#L24303) | [`axis_energy_rows`](DualPrimal.lean#L24107) · [`axis_near_row`](DualPrimal.lean#L24120) · [`axis_far_row`](DualPrimal.lean#L24135) · [`axis_split_rows`](DualPrimal.lean#L24140) · [`cubic_price_cap`](DualPrimal.lean#L24188) · [`cubic_near_reserve`](DualPrimal.lean#L24195) · [`cubic_near_constants`](DualPrimal.lean#L24228) · [`cubic_far_constants`](DualPrimal.lean#L24244) · [`cubic_far_reserve`](DualPrimal.lean#L24275) |
| [`axis_energy_coordinates`](DualPrimal.lean#L24374) | [`compression_pythagoras`](DualPrimal.lean#L20335) |
| [`axis_energy_step`](DualPrimal.lean#L24382) | [`compression_bessel`](DualPrimal.lean#L20182) · [`compression_work`](DualPrimal.lean#L20238) · [`compression_extend`](DualPrimal.lean#L20248) · [`switch_two_planes`](DualPrimal.lean#L22186) · [`axis_step_eq`](DualPrimal.lean#L23271) · [`axis_energy_coordinates`](DualPrimal.lean#L24374) |
| [`axis_test_of_nonincrease`](DualPrimal.lean#L24412) | — |
| [`axis_test_of_energy`](DualPrimal.lean#L24439) | [`axis_energy_step`](DualPrimal.lean#L24382) · [`axis_test_of_nonincrease`](DualPrimal.lean#L24412) |
| [`cubic_plane_bound`](DualPrimal.lean#L24448) | [`axis_work_column`](DualPrimal.lean#L24093) · [`cubic_price_cap`](DualPrimal.lean#L24188) · [`cubic_projected`](DualPrimal.lean#L24303) |
| [`critical_weight_cubic_upper`](DualPrimal.lean#L24459) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_rate_floor`](DualPrimal.lean#L23824) · [`axis_test_iff_weight`](DualPrimal.lean#L23916) · [`cubic_price_cap`](DualPrimal.lean#L24188) · [`axis_test_of_energy`](DualPrimal.lean#L24439) · [`cubic_plane_bound`](DualPrimal.lean#L24448) |
| [`axis_closed_bound`](DualPrimal.lean#L24481) | [`axis_product_bound`](DualPrimal.lean#L23569) · [`axis_probe_scale`](DualPrimal.lean#L23599) · [`axis_product_continuous`](DualPrimal.lean#L24016) · [`axis_scaled_interior`](DualPrimal.lean#L24047) |
| [`axis_no_expanding_word`](DualPrimal.lean#L24501) | [`axis_append`](DualPrimal.lean#L23281) · [`axis_admits_append`](DualPrimal.lean#L23288) · [`axis_closed_bound`](DualPrimal.lean#L24481) |
| [`axis_block_multiply`](DualPrimal.lean#L24529) | [`axis_append`](DualPrimal.lean#L23281) · [`axis_admits_append`](DualPrimal.lean#L23288) |
| [`axis_block_step`](DualPrimal.lean#L24539) | [`compression_lift_work`](DualPrimal.lean#L20500) · [`compression_lift_apply`](DualPrimal.lean#L20507) · [`compression_lift_cost`](DualPrimal.lean#L20518) · [`axis_step_solve`](DualPrimal.lean#L23276) |
| [`axis_block_returns`](DualPrimal.lean#L24560) | [`compression_pythagoras`](DualPrimal.lean#L20335) · [`axis_no_expanding_word`](DualPrimal.lean#L24501) |
| [`axis_quadratic_root`](DualPrimal.lean#L24574) | — |
| [`axis_block_threshold`](DualPrimal.lean#L24591) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_rate_nonneg`](DualPrimal.lean#L23830) · [`axis_test_iff_weight`](DualPrimal.lean#L23916) · [`axis_block_returns`](DualPrimal.lean#L24560) · [`axis_quadratic_root`](DualPrimal.lean#L24574) |
| [`axis_square_threshold`](DualPrimal.lean#L24602) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_rate_nonneg`](DualPrimal.lean#L23830) · [`axis_test_iff_weight`](DualPrimal.lean#L23916) · [`axis_block_returns`](DualPrimal.lean#L24560) · [`axis_quadratic_root`](DualPrimal.lean#L24574) |
| [`axis_triangle_square`](DualPrimal.lean#L24631) | [`axis_block_multiply`](DualPrimal.lean#L24529) |
| [`axis_triangle_trace`](DualPrimal.lean#L24646) | — |
| [`axis_shear_obstruction`](DualPrimal.lean#L24661) | [`reflection_work`](DualPrimal.lean#L22939) · [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_block_step`](DualPrimal.lean#L24539) · [`axis_square_threshold`](DualPrimal.lean#L24602) · [`axis_triangle_square`](DualPrimal.lean#L24631) · [`axis_triangle_trace`](DualPrimal.lean#L24646) |
| [`shear_price_one`](DualPrimal.lean#L24708) | — |
| [`cubic_shear_gain`](DualPrimal.lean#L24715) | — |
| [`critical_weight_cubic_lower`](DualPrimal.lean#L24728) | [`axis_shear_obstruction`](DualPrimal.lean#L24661) · [`shear_price_one`](DualPrimal.lean#L24708) · [`cubic_shear_gain`](DualPrimal.lean#L24715) |
| [`critical_weight_asymptotic`](DualPrimal.lean#L24764) | [`critical_weight_cubic_upper`](DualPrimal.lean#L24459) · [`critical_weight_cubic_lower`](DualPrimal.lean#L24728) |
| [`critical_weight_scale`](DualPrimal.lean#L24794) | [`axis_test_iff_weight`](DualPrimal.lean#L23916) · [`critical_weight_least`](DualPrimal.lean#L23948) |
| [`critical_weight_profile`](DualPrimal.lean#L24815) | [`critical_weight_asymptotic`](DualPrimal.lean#L24764) · [`critical_weight_scale`](DualPrimal.lean#L24794) |
| [`axis_planar_decay`](DualPrimal.lean#L24843) | [`compression_pythagoras`](DualPrimal.lean#L20335) · [`compression_lift_work`](DualPrimal.lean#L20500) · [`compression_lift_apply`](DualPrimal.lean#L20507) · [`compression_lift_cost`](DualPrimal.lean#L20518) |
| [`critical_weight_reflection`](DualPrimal.lean#L24864) | [`reflection_obstruction`](DualPrimal.lean#L22990) · [`axis_rate_axis`](DualPrimal.lean#L23820) · [`critical_weight_least`](DualPrimal.lean#L23948) · [`axis_planar_decay`](DualPrimal.lean#L24843) |
| [`axis_uniform_row`](DualPrimal.lean#L24878) | [`switch_first_row`](DualPrimal.lean#L21997) |
| [`axis_quarter_plane`](DualPrimal.lean#L24890) | [`switch_diagonal`](DualPrimal.lean#L21964) · [`axis_energy_rows`](DualPrimal.lean#L24107) · [`axis_uniform_row`](DualPrimal.lean#L24878) |
| [`critical_weight_quarter`](DualPrimal.lean#L24913) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_rate_floor`](DualPrimal.lean#L23824) · [`axis_test_iff_weight`](DualPrimal.lean#L23916) · [`axis_test_of_energy`](DualPrimal.lean#L24439) · [`axis_quarter_plane`](DualPrimal.lean#L24890) |
| [`critical_weight_zero`](DualPrimal.lean#L24922) | [`critical_weight_least`](DualPrimal.lean#L23948) · [`critical_weight_quarter`](DualPrimal.lean#L24913) |
| [`axis_planar_work`](DualPrimal.lean#L24931) | — |
| [`critical_weight_three_steps`](DualPrimal.lean#L24939) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_block_multiply`](DualPrimal.lean#L24529) · [`axis_block_step`](DualPrimal.lean#L24539) · [`axis_block_threshold`](DualPrimal.lean#L24591) · [`axis_planar_work`](DualPrimal.lean#L24931) |
| [`cap_young`](DualPrimal.lean#L24978) | — |
| [`cap_polarize`](DualPrimal.lean#L24986) | — |
| [`cap_split`](DualPrimal.lean#L24993) | — |
| [`cap_moments`](DualPrimal.lean#L25001) | [`cap_split`](DualPrimal.lean#L24993) |
| [`cap_cost`](DualPrimal.lean#L25021) | [`cap_young`](DualPrimal.lean#L24978) · [`cap_polarize`](DualPrimal.lean#L24986) · [`cap_moments`](DualPrimal.lean#L25001) |
| [`cap_price_work`](DualPrimal.lean#L25053) | [`compression_work`](DualPrimal.lean#L20238) |
| [`cap_affine`](DualPrimal.lean#L25074) | — |
| [`cap_linear`](DualPrimal.lean#L25122) | — |
| [`cap_read_eq`](DualPrimal.lean#L25128) | [`axis_step_eq`](DualPrimal.lean#L23271) |
| [`cap_angle`](DualPrimal.lean#L25139) | — |
| [`cap_support`](DualPrimal.lean#L25147) | [`cap_cost`](DualPrimal.lean#L25021) · [`cap_price_work`](DualPrimal.lean#L25053) · [`cap_affine`](DualPrimal.lean#L25074) · [`cap_read_eq`](DualPrimal.lean#L25128) · [`cap_angle`](DualPrimal.lean#L25139) |
| [`cap_quadratic`](DualPrimal.lean#L25174) | — |
| [`cap_scaled`](DualPrimal.lean#L25248) | [`cap_quadratic`](DualPrimal.lean#L25174) |
| [`cap_accept_sound`](DualPrimal.lean#L25277) | [`cap_support`](DualPrimal.lean#L25147) · [`cap_scaled`](DualPrimal.lean#L25248) |
| [`cap_cover_sound`](DualPrimal.lean#L25306) | — |
| [`cap_table_sound`](DualPrimal.lean#L25321) | — |
| [`cap_start`](DualPrimal.lean#L25363) | — |
| [`cap_height`](DualPrimal.lean#L25371) | — |
| [`cap_segment`](DualPrimal.lean#L25378) | — |
| [`cap_bracket`](DualPrimal.lean#L25401) | [`cap_segment`](DualPrimal.lean#L25378) |
| [`cap_tangent`](DualPrimal.lean#L25425) | — |
| [`cap_chord`](DualPrimal.lean#L25431) | — |
| [`cap_parabolic`](DualPrimal.lean#L25439) | — |
| [`cap_abscissa`](DualPrimal.lean#L25450) | — |
| [`cap_vertex_bound`](DualPrimal.lean#L25456) | [`cap_start`](DualPrimal.lean#L25363) · [`cap_height`](DualPrimal.lean#L25371) · [`cap_bracket`](DualPrimal.lean#L25401) · [`cap_tangent`](DualPrimal.lean#L25425) · [`cap_chord`](DualPrimal.lean#L25431) · [`cap_abscissa`](DualPrimal.lean#L25450) |
| [`cap_upper_curve`](DualPrimal.lean#L25483) | [`cap_height`](DualPrimal.lean#L25371) · [`cap_bracket`](DualPrimal.lean#L25401) · [`cap_parabolic`](DualPrimal.lean#L25439) |
| [`cap_signed_vertices`](DualPrimal.lean#L25509) | [`cap_linear`](DualPrimal.lean#L25122) · [`cap_accept_sound`](DualPrimal.lean#L25277) · [`cap_cover_sound`](DualPrimal.lean#L25306) · [`cap_vertex_bound`](DualPrimal.lean#L25456) |
| [`cap_read_eval`](DualPrimal.lean#L25527) | — |
| [`cap_output`](DualPrimal.lean#L25535) | [`cap_table_sound`](DualPrimal.lean#L25321) · [`cap_signed_vertices`](DualPrimal.lean#L25509) · [`cap_read_eval`](DualPrimal.lean#L25527) |
| [`cap_lower_slope`](DualPrimal.lean#L25576) | [`cap_abscissa`](DualPrimal.lean#L25450) |
| [`cap_dual_square`](DualPrimal.lean#L25592) | — |
| [`cap_negative_small`](DualPrimal.lean#L25601) | — |
| [`cap_negative_bound`](DualPrimal.lean#L25612) | — |
| [`cap_low_height`](DualPrimal.lean#L25624) | — |
| [`cap_positive_projection`](DualPrimal.lean#L25643) | [`switch_two_planes`](DualPrimal.lean#L22186) · [`cap_read_eq`](DualPrimal.lean#L25128) · [`cap_vertex_bound`](DualPrimal.lean#L25456) · [`cap_read_eval`](DualPrimal.lean#L25527) |
| [`cap_negative_projection`](DualPrimal.lean#L25670) | [`cap_support`](DualPrimal.lean#L25147) · [`cap_height`](DualPrimal.lean#L25371) · [`cap_read_eval`](DualPrimal.lean#L25527) · [`cap_lower_slope`](DualPrimal.lean#L25576) · [`cap_dual_square`](DualPrimal.lean#L25592) · [`cap_negative_small`](DualPrimal.lean#L25601) · [`cap_negative_bound`](DualPrimal.lean#L25612) · [`cap_low_height`](DualPrimal.lean#L25624) |
| [`cap_extend`](DualPrimal.lean#L25720) | [`compression_extend`](DualPrimal.lean#L20248) |
| [`axis_test_of_region`](DualPrimal.lean#L25731) | [`cap_extend`](DualPrimal.lean#L25720) |
| [`cap_kernel`](DualPrimal.lean#L26423) | — |
| [`cap_geometry`](DualPrimal.lean#L26427) | — |
| [`cap_sufficient`](DualPrimal.lean#L26445) | [`cap_abscissa`](DualPrimal.lean#L25450) · [`cap_upper_curve`](DualPrimal.lean#L25483) · [`cap_output`](DualPrimal.lean#L25535) · [`cap_low_height`](DualPrimal.lean#L25624) · [`cap_positive_projection`](DualPrimal.lean#L25643) · [`cap_negative_projection`](DualPrimal.lean#L25670) · [`axis_test_of_region`](DualPrimal.lean#L25731) |
| [`critical_weight_cap`](DualPrimal.lean#L26474) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_rate_floor`](DualPrimal.lean#L23824) · [`axis_test_iff_weight`](DualPrimal.lean#L23916) · [`cap_kernel`](DualPrimal.lean#L26423) · [`cap_geometry`](DualPrimal.lean#L26427) · [`cap_sufficient`](DualPrimal.lean#L26445) |
| [`critical_weight_bracket`](DualPrimal.lean#L26486) | [`critical_weight_three_steps`](DualPrimal.lean#L24939) · [`critical_weight_cap`](DualPrimal.lean#L26474) |
| [`axis_frame_angle`](DualPrimal.lean#L26509) | — |
| [`axis_three_bessel`](DualPrimal.lean#L26540) | — |
| [`axis_three_pythagoras`](DualPrimal.lean#L26554) | — |
| [`axis_rotated_norm`](DualPrimal.lean#L26566) | — |
| [`axis_frame_row`](DualPrimal.lean#L26586) | [`axis_three_bessel`](DualPrimal.lean#L26540) |
| [`axis_frame_cost`](DualPrimal.lean#L26605) | [`axis_frame_row`](DualPrimal.lean#L26586) |
| [`axis_turn_eval`](DualPrimal.lean#L26630) | — |
| [`axis_turn_contract`](DualPrimal.lean#L26635) | [`axis_three_bessel`](DualPrimal.lean#L26540) · [`axis_three_pythagoras`](DualPrimal.lean#L26554) · [`axis_turn_eval`](DualPrimal.lean#L26630) |
| [`axis_adjoint_contract`](DualPrimal.lean#L26648) | — |
| [`axis_turn_work`](DualPrimal.lean#L26656) | [`axis_adjoint_contract`](DualPrimal.lean#L26648) |
| [`axis_turn_adjoint`](DualPrimal.lean#L26664) | [`axis_turn_eval`](DualPrimal.lean#L26630) |
| [`axis_turn_columns`](DualPrimal.lean#L26675) | [`axis_turn_adjoint`](DualPrimal.lean#L26664) |
| [`axis_turn_price`](DualPrimal.lean#L26687) | [`axis_rotated_norm`](DualPrimal.lean#L26566) · [`axis_frame_cost`](DualPrimal.lean#L26605) · [`axis_turn_contract`](DualPrimal.lean#L26635) · [`axis_turn_adjoint`](DualPrimal.lean#L26664) · [`axis_turn_columns`](DualPrimal.lean#L26675) |
| [`axis_turn_input`](DualPrimal.lean#L26734) | — |
| [`axis_turn_inverse`](DualPrimal.lean#L26746) | [`axis_turn_columns`](DualPrimal.lean#L26675) |
| [`axis_turn_output`](DualPrimal.lean#L26758) | — |
| [`axis_turn_update`](DualPrimal.lean#L26770) | — |
| [`axis_transfer_step`](DualPrimal.lean#L26778) | [`compression_extend`](DualPrimal.lean#L20248) · [`axis_frame_angle`](DualPrimal.lean#L26509) · [`axis_turn_contract`](DualPrimal.lean#L26635) · [`axis_turn_work`](DualPrimal.lean#L26656) · [`axis_turn_price`](DualPrimal.lean#L26687) · [`axis_turn_input`](DualPrimal.lean#L26734) · [`axis_turn_inverse`](DualPrimal.lean#L26746) · [`axis_turn_output`](DualPrimal.lean#L26758) · [`axis_turn_update`](DualPrimal.lean#L26770) |
| [`axis_transfer_word`](DualPrimal.lean#L26802) | [`compression_extend`](DualPrimal.lean#L20248) · [`axis_transfer_step`](DualPrimal.lean#L26778) |
| [`axis_transfer_return`](DualPrimal.lean#L26833) | [`axis_transfer_word`](DualPrimal.lean#L26802) |
| [`axis_horizon_iff`](DualPrimal.lean#L26849) | [`axis_tail_nonneg`](DualPrimal.lean#L23836) · [`axis_cost_split`](DualPrimal.lean#L23841) · [`axis_excursion_prices`](DualPrimal.lean#L23879) · [`axis_price_minimum`](DualPrimal.lean#L23884) · [`axis_samples_bounded`](DualPrimal.lean#L23911) · [`axis_horizon_subset`](DualPrimal.lean#L23975) |
| [`axis_horizon_one`](DualPrimal.lean#L26896) | [`axis_samples_bounded`](DualPrimal.lean#L23911) · [`axis_horizon_subset`](DualPrimal.lean#L23975) |
| [`axis_horizon_compare`](DualPrimal.lean#L26905) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_transfer_return`](DualPrimal.lean#L26833) · [`axis_horizon_iff`](DualPrimal.lean#L26849) · [`axis_horizon_one`](DualPrimal.lean#L26896) |
| [`critical_weight_compare`](DualPrimal.lean#L26935) | [`axis_horizon_limit`](DualPrimal.lean#L23995) · [`axis_horizon_compare`](DualPrimal.lean#L26905) |
| [`critical_weight_upper_three`](DualPrimal.lean#L26952) | [`critical_weight_compare`](DualPrimal.lean#L26935) |
| [`critical_weight_lower_three`](DualPrimal.lean#L26964) | [`critical_weight_least`](DualPrimal.lean#L23948) · [`critical_weight_compare`](DualPrimal.lean#L26935) |
| [`critical_weight_three`](DualPrimal.lean#L26980) | [`critical_weight_upper_three`](DualPrimal.lean#L26952) · [`critical_weight_lower_three`](DualPrimal.lean#L26964) |
| [`metric_interval`](DualPrimal.lean#L27003) | — |
| [`metric_trial_iff`](DualPrimal.lean#L27037) | — |
| [`metric_input_anchor`](DualPrimal.lean#L27043) | [`compression_pythagoras`](DualPrimal.lean#L20335) · [`axis_step_eq`](DualPrimal.lean#L23271) · [`axis_probe_apply`](DualPrimal.lean#L23358) |
| [`metric_output_anchor`](DualPrimal.lean#L27068) | [`axis_step_eq`](DualPrimal.lean#L23271) · [`axis_probe_apply`](DualPrimal.lean#L23358) |
| [`metric_pairwise`](DualPrimal.lean#L27093) | [`compression_extend`](DualPrimal.lean#L20248) · [`axis_interior_append`](DualPrimal.lean#L23292) · [`axis_input_probe`](DualPrimal.lean#L23505) · [`axis_output_probe`](DualPrimal.lean#L23520) · [`axis_probe_scale`](DualPrimal.lean#L23599) · [`metric_interval`](DualPrimal.lean#L27003) · [`metric_trial_iff`](DualPrimal.lean#L27037) · [`metric_input_anchor`](DualPrimal.lean#L27043) · [`metric_output_anchor`](DualPrimal.lean#L27068) |
| [`metric_of_plane`](DualPrimal.lean#L27127) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_rate_floor`](DualPrimal.lean#L23824) · [`axis_energy_step`](DualPrimal.lean#L24382) |
| [`metric_axis_test`](DualPrimal.lean#L27137) | [`axis_test_of_nonincrease`](DualPrimal.lean#L24412) |
| [`metric_price_minimum`](DualPrimal.lean#L27141) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_rate_nonneg`](DualPrimal.lean#L23830) · [`axis_word_prices`](DualPrimal.lean#L23866) · [`axis_quarter_plane`](DualPrimal.lean#L24890) · [`metric_pairwise`](DualPrimal.lean#L27093) · [`metric_of_plane`](DualPrimal.lean#L27127) |
| [`metric_sample_bound`](DualPrimal.lean#L27172) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_rate_nonneg`](DualPrimal.lean#L23830) · [`axis_word_prices`](DualPrimal.lean#L23866) · [`metric_pairwise`](DualPrimal.lean#L27093) |
| [`metric_samples_bounded`](DualPrimal.lean#L27182) | [`axis_quarter_plane`](DualPrimal.lean#L24890) · [`metric_of_plane`](DualPrimal.lean#L27127) · [`metric_sample_bound`](DualPrimal.lean#L27172) |
| [`metric_weight_iff`](DualPrimal.lean#L27192) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_rate_nonneg`](DualPrimal.lean#L23830) · [`axis_tail_nonneg`](DualPrimal.lean#L23836) · [`axis_cost_split`](DualPrimal.lean#L23841) · [`axis_word_prices`](DualPrimal.lean#L23866) · [`metric_pairwise`](DualPrimal.lean#L27093) · [`metric_price_minimum`](DualPrimal.lean#L27141) · [`metric_sample_bound`](DualPrimal.lean#L27172) · [`metric_samples_bounded`](DualPrimal.lean#L27182) |
| [`critical_le_metric`](DualPrimal.lean#L27213) | [`axis_test_iff_weight`](DualPrimal.lean#L23916) · [`metric_axis_test`](DualPrimal.lean#L27137) · [`metric_samples_bounded`](DualPrimal.lean#L27182) · [`metric_weight_iff`](DualPrimal.lean#L27192) |
| [`metric_cubic_bound`](DualPrimal.lean#L27220) | [`cubic_price_cap`](DualPrimal.lean#L24188) · [`cubic_plane_bound`](DualPrimal.lean#L24448) · [`metric_of_plane`](DualPrimal.lean#L27127) · [`metric_weight_iff`](DualPrimal.lean#L27192) |
| [`axis_mirror_apply`](DualPrimal.lean#L27257) | — |
| [`axis_mirror_self`](DualPrimal.lean#L27260) | [`axis_mirror_apply`](DualPrimal.lean#L27257) |
| [`axis_mirror_perp`](DualPrimal.lean#L27264) | [`axis_mirror_apply`](DualPrimal.lean#L27257) |
| [`axis_mirror_twice`](DualPrimal.lean#L27267) | [`axis_mirror_apply`](DualPrimal.lean#L27257) · [`axis_mirror_self`](DualPrimal.lean#L27260) |
| [`axis_mirror_symm`](DualPrimal.lean#L27272) | [`axis_mirror_apply`](DualPrimal.lean#L27257) |
| [`axis_mirror_norm`](DualPrimal.lean#L27277) | [`axis_mirror_twice`](DualPrimal.lean#L27267) · [`axis_mirror_symm`](DualPrimal.lean#L27272) |
| [`axis_mirror_work`](DualPrimal.lean#L27282) | [`axis_mirror_symm`](DualPrimal.lean#L27272) · [`axis_mirror_norm`](DualPrimal.lean#L27277) |
| [`axis_mirror_cost`](DualPrimal.lean#L27289) | [`axis_mirror_self`](DualPrimal.lean#L27260) · [`axis_mirror_perp`](DualPrimal.lean#L27264) · [`axis_mirror_norm`](DualPrimal.lean#L27277) |
| [`form_sum`](DualPrimal.lean#L27301) | — |
| [`form_symmetric`](DualPrimal.lean#L27310) | [`axis_mirror_self`](DualPrimal.lean#L27260) · [`axis_mirror_perp`](DualPrimal.lean#L27264) · [`axis_mirror_twice`](DualPrimal.lean#L27267) · [`form_sum`](DualPrimal.lean#L27301) |
| [`common_of_metric`](DualPrimal.lean#L27332) | — |
| [`form_circle_min`](DualPrimal.lean#L27369) | — |
| [`form_plane_fit`](DualPrimal.lean#L27391) | — |
| [`form_on_step`](DualPrimal.lean#L27398) | [`axis_mirror_work`](DualPrimal.lean#L27282) · [`axis_mirror_cost`](DualPrimal.lean#L27289) · [`form_symmetric`](DualPrimal.lean#L27310) |
| [`axis_state_eq`](DualPrimal.lean#L27410) | — |
| [`form_transfer`](DualPrimal.lean#L27425) | [`compression_extend`](DualPrimal.lean#L20248) · [`compression_pythagoras`](DualPrimal.lean#L20335) · [`axis_energy_coordinates`](DualPrimal.lean#L24374) · [`axis_transfer_step`](DualPrimal.lean#L26778) · [`form_circle_min`](DualPrimal.lean#L27369) · [`form_plane_fit`](DualPrimal.lean#L27391) · [`form_on_step`](DualPrimal.lean#L27398) · [`axis_state_eq`](DualPrimal.lean#L27410) |
| [`common_form_metric`](DualPrimal.lean#L27461) | [`common_of_metric`](DualPrimal.lean#L27332) · [`form_transfer`](DualPrimal.lean#L27425) |
| [`common_form_iff`](DualPrimal.lean#L27471) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`metric_weight_iff`](DualPrimal.lean#L27192) · [`common_form_metric`](DualPrimal.lean#L27461) |
| [`form_planar_necessary`](DualPrimal.lean#L27498) | [`compression_lift_work`](DualPrimal.lean#L20500) · [`compression_lift_apply`](DualPrimal.lean#L20507) · [`compression_lift_cost`](DualPrimal.lean#L20518) · [`axis_step_solve`](DualPrimal.lean#L23276) · [`axis_planar_work`](DualPrimal.lean#L24931) · [`axis_mirror_work`](DualPrimal.lean#L27282) · [`axis_mirror_cost`](DualPrimal.lean#L27289) · [`form_symmetric`](DualPrimal.lean#L27310) |
| [`form_barrier_lt`](DualPrimal.lean#L27526) | — |
| [`no_quadratic_at`](DualPrimal.lean#L27530) | [`form_planar_necessary`](DualPrimal.lean#L27498) |
| [`no_quadratic_open`](DualPrimal.lean#L27546) | [`form_barrier_lt`](DualPrimal.lean#L27526) · [`no_quadratic_at`](DualPrimal.lean#L27530) |
| [`metric_weight_lower`](DualPrimal.lean#L27556) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`metric_samples_bounded`](DualPrimal.lean#L27182) · [`metric_weight_iff`](DualPrimal.lean#L27192) · [`common_of_metric`](DualPrimal.lean#L27332) · [`no_quadratic_open`](DualPrimal.lean#L27546) |
| [`stable_without_quadratic`](DualPrimal.lean#L27570) | [`axis_decay_of_test`](DualPrimal.lean#L23741) · [`cap_kernel`](DualPrimal.lean#L26423) · [`cap_geometry`](DualPrimal.lean#L26427) · [`cap_sufficient`](DualPrimal.lean#L26445) · [`no_quadratic_at`](DualPrimal.lean#L27530) |
| [`disk_support`](DualPrimal.lean#L27616) | — |
| [`disk_bound`](DualPrimal.lean#L27623) | [`cap_segment`](DualPrimal.lean#L25378) · [`cap_chord`](DualPrimal.lean#L25431) · [`disk_support`](DualPrimal.lean#L27616) |
| [`disk_row`](DualPrimal.lean#L27692) | — |
| [`disk_read_scale`](DualPrimal.lean#L27707) | — |
| [`disk_entry`](DualPrimal.lean#L27721) | [`cap_accept_sound`](DualPrimal.lean#L25277) · [`cap_cover_sound`](DualPrimal.lean#L25306) · [`disk_row`](DualPrimal.lean#L27692) · [`disk_read_scale`](DualPrimal.lean#L27707) |
| [`disk_interpolate`](DualPrimal.lean#L27744) | [`cap_linear`](DualPrimal.lean#L25122) · [`disk_bound`](DualPrimal.lean#L27623) |
| [`disk_project`](DualPrimal.lean#L27786) | [`disk_entry`](DualPrimal.lean#L27721) · [`disk_interpolate`](DualPrimal.lean#L27744) |
| [`disk_small`](DualPrimal.lean#L27805) | — |
| [`disk_balance`](DualPrimal.lean#L27812) | [`disk_small`](DualPrimal.lean#L27805) |
| [`disk_contact`](DualPrimal.lean#L27831) | [`cap_support`](DualPrimal.lean#L25147) · [`disk_balance`](DualPrimal.lean#L27812) |
| [`disk_unit`](DualPrimal.lean#L27873) | — |
| [`disk_duality`](DualPrimal.lean#L27878) | [`disk_unit`](DualPrimal.lean#L27873) |
| [`axis_energy_smul`](DualPrimal.lean#L27895) | — |
| [`disk_lift`](DualPrimal.lean#L27901) | [`axis_energy_coordinates`](DualPrimal.lean#L24374) · [`disk_unit`](DualPrimal.lean#L27873) · [`axis_energy_smul`](DualPrimal.lean#L27895) |
| [`disk_metric`](DualPrimal.lean#L27921) | [`axis_energy_coordinates`](DualPrimal.lean#L24374) · [`cap_read_eval`](DualPrimal.lean#L25527) · [`cap_extend`](DualPrimal.lean#L25720) · [`disk_duality`](DualPrimal.lean#L27878) · [`disk_lift`](DualPrimal.lean#L27901) |
| [`disk_positive_inputs`](DualPrimal.lean#L28257) | — |
| [`disk_positive_normals`](DualPrimal.lean#L28260) | — |
| [`disk_positive_kernel`](DualPrimal.lean#L28263) | — |
| [`disk_negative_inputs`](DualPrimal.lean#L28334) | — |
| [`disk_negative_normals`](DualPrimal.lean#L28337) | — |
| [`disk_negative_kernel`](DualPrimal.lean#L28340) | — |
| [`disk_closed_step`](DualPrimal.lean#L28351) | [`disk_project`](DualPrimal.lean#L27786) · [`disk_contact`](DualPrimal.lean#L27831) · [`disk_metric`](DualPrimal.lean#L27921) · [`disk_positive_inputs`](DualPrimal.lean#L28257) · [`disk_positive_normals`](DualPrimal.lean#L28260) · [`disk_positive_kernel`](DualPrimal.lean#L28263) · [`disk_negative_inputs`](DualPrimal.lean#L28334) · [`disk_negative_normals`](DualPrimal.lean#L28337) · [`disk_negative_kernel`](DualPrimal.lean#L28340) |
| [`metric_weight_upper`](DualPrimal.lean#L28373) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_rate_floor`](DualPrimal.lean#L23824) · [`metric_weight_iff`](DualPrimal.lean#L27192) · [`disk_closed_step`](DualPrimal.lean#L28351) |
| [`metric_weight_bracket`](DualPrimal.lean#L28383) | [`metric_weight_lower`](DualPrimal.lean#L27556) · [`metric_weight_upper`](DualPrimal.lean#L28373) |
| [`axis_price_strict`](DualPrimal.lean#L28401) | [`axis_tail_nonneg`](DualPrimal.lean#L23836) · [`axis_cost_split`](DualPrimal.lean#L23841) · [`critical_weight_least`](DualPrimal.lean#L23948) · [`critical_weight_witness`](DualPrimal.lean#L24071) |
| [`axis_price_approx`](DualPrimal.lean#L28421) | [`axis_tail_nonneg`](DualPrimal.lean#L23836) · [`axis_cost_split`](DualPrimal.lean#L23841) · [`axis_excursion_prices`](DualPrimal.lean#L23879) · [`axis_price_minimum`](DualPrimal.lean#L23884) · [`axis_test_iff_weight`](DualPrimal.lean#L23916) · [`axis_price_strict`](DualPrimal.lean#L28401) |
| [`axis_price_mono`](DualPrimal.lean#L28443) | [`axis_rate_axis`](DualPrimal.lean#L23820) |
| [`metric_floor`](DualPrimal.lean#L28457) | [`metric_samples_bounded`](DualPrimal.lean#L27182) |
| [`weight_perturbation`](DualPrimal.lean#L28464) | [`axis_test_iff_weight`](DualPrimal.lean#L23916) · [`critical_weight_least`](DualPrimal.lean#L23948) · [`metric_weight_iff`](DualPrimal.lean#L27192) · [`axis_price_mono`](DualPrimal.lean#L28443) · [`metric_floor`](DualPrimal.lean#L28457) |
| [`metric_weight_scale`](DualPrimal.lean#L28479) | [`metric_weight_iff`](DualPrimal.lean#L27192) · [`metric_floor`](DualPrimal.lean#L28457) |
| [`scaled_bracket`](DualPrimal.lean#L28512) | — |
| [`profile_brackets`](DualPrimal.lean#L28518) | [`critical_weight_scale`](DualPrimal.lean#L24794) · [`critical_weight_bracket`](DualPrimal.lean#L26486) · [`metric_weight_bracket`](DualPrimal.lean#L28383) · [`metric_weight_scale`](DualPrimal.lean#L28479) · [`scaled_bracket`](DualPrimal.lean#L28512) |
| [`profile_gap`](DualPrimal.lean#L28540) | [`profile_brackets`](DualPrimal.lean#L28518) |
| [`profile_floor`](DualPrimal.lean#L28552) | [`critical_weight_least`](DualPrimal.lean#L23948) · [`metric_floor`](DualPrimal.lean#L28457) · [`profile_brackets`](DualPrimal.lean#L28518) |
| [`metric_weight_profile`](DualPrimal.lean#L28567) | [`critical_weight_profile`](DualPrimal.lean#L24815) · [`critical_le_metric`](DualPrimal.lean#L27213) · [`metric_cubic_bound`](DualPrimal.lean#L27220) · [`metric_weight_scale`](DualPrimal.lean#L28479) |
| [`metric_weight_ratio`](DualPrimal.lean#L28603) | [`critical_weight_profile`](DualPrimal.lean#L24815) · [`metric_weight_profile`](DualPrimal.lean#L28567) |
| [`budget_action`](DualPrimal.lean#L28627) | — |
| [`budget_add`](DualPrimal.lean#L28642) | — |
| [`budget_patch_eval`](DualPrimal.lean#L28673) | — |
| [`budget_patch_work`](DualPrimal.lean#L28678) | [`axis_probe_apply`](DualPrimal.lean#L23358) |
| [`budget_patch_square`](DualPrimal.lean#L28684) | — |
| [`budget_radius_pos`](DualPrimal.lean#L28728) | — |
| [`budget_transient_gt`](DualPrimal.lean#L28733) | — |
| [`budget_patch_cost`](DualPrimal.lean#L28738) | [`budget_action`](DualPrimal.lean#L28627) · [`budget_patch_square`](DualPrimal.lean#L28684) |
| [`budget_patch_admits`](DualPrimal.lean#L28755) | [`budget_add`](DualPrimal.lean#L28642) · [`budget_patch_work`](DualPrimal.lean#L28678) · [`budget_radius_pos`](DualPrimal.lean#L28728) · [`budget_patch_cost`](DualPrimal.lean#L28738) |
| [`budget_correct`](DualPrimal.lean#L28776) | [`axis_normal_form`](DualPrimal.lean#L23534) · [`budget_patch_eval`](DualPrimal.lean#L28673) · [`budget_patch_admits`](DualPrimal.lean#L28755) |
| [`budget_step_eq`](DualPrimal.lean#L28789) | [`axis_step_eq`](DualPrimal.lean#L23271) · [`axis_step_solve`](DualPrimal.lean#L23276) |
| [`budget_decay_of_bound`](DualPrimal.lean#L28806) | [`axis_word_of_trajectory`](DualPrimal.lean#L23296) |
| [`budget_bound_of_decay`](DualPrimal.lean#L28815) | [`axis_trajectory_of_word`](DualPrimal.lean#L23310) |
| [`budget_unit_bound`](DualPrimal.lean#L28827) | [`axis_step_eq`](DualPrimal.lean#L23271) · [`budget_action`](DualPrimal.lean#L28627) |
| [`budget_rate_bounds`](DualPrimal.lean#L28846) | [`budget_radius_pos`](DualPrimal.lean#L28728) |
| [`budget_rate_eq`](DualPrimal.lean#L28854) | [`budget_radius_pos`](DualPrimal.lean#L28728) |
| [`budget_mix`](DualPrimal.lean#L28878) | [`axis_append`](DualPrimal.lean#L23281) · [`axis_admits_append`](DualPrimal.lean#L23288) |
| [`budget_interpolate`](DualPrimal.lean#L28901) | [`budget_mix`](DualPrimal.lean#L28878) |
| [`budget_shrink`](DualPrimal.lean#L28911) | [`budget_radius_pos`](DualPrimal.lean#L28728) · [`budget_correct`](DualPrimal.lean#L28776) · [`budget_step_eq`](DualPrimal.lean#L28789) · [`budget_rate_eq`](DualPrimal.lean#L28854) · [`budget_interpolate`](DualPrimal.lean#L28901) |
| [`budget_radial`](DualPrimal.lean#L28930) | [`axis_step_eq`](DualPrimal.lean#L23271) · [`axis_step_solve`](DualPrimal.lean#L23276) · [`budget_interpolate`](DualPrimal.lean#L28901) |
| [`budget_open`](DualPrimal.lean#L28966) | [`budget_decay_of_bound`](DualPrimal.lean#L28806) · [`budget_bound_of_decay`](DualPrimal.lean#L28815) · [`budget_radial`](DualPrimal.lean#L28930) |
| [`budget_decay_mono`](DualPrimal.lean#L28987) | [`budget_decay_of_bound`](DualPrimal.lean#L28806) · [`budget_bound_of_decay`](DualPrimal.lean#L28815) |
| [`budget_probe`](DualPrimal.lean#L29006) | [`axis_probe_apply`](DualPrimal.lean#L23358) · [`axis_probe_work`](DualPrimal.lean#L23494) · [`axis_normal_form`](DualPrimal.lean#L23534) · [`budget_transient_gt`](DualPrimal.lean#L28733) |
| [`budget_trial_fails`](DualPrimal.lean#L29048) | [`reset_alternative`](DualPrimal.lean#L23381) · [`reset_long`](DualPrimal.lean#L23393) · [`reset_nondecay`](DualPrimal.lean#L23416) · [`budget_flip_fails`](DualPrimal.lean#L23430) · [`budget_transient_gt`](DualPrimal.lean#L28733) · [`budget_probe`](DualPrimal.lean#L29006) |
| [`budget_limit_bounds`](DualPrimal.lean#L29066) | — |
| [`budget_bound_mono`](DualPrimal.lean#L29077) | — |
| [`budget_first`](DualPrimal.lean#L29082) | [`budget_decay_of_bound`](DualPrimal.lean#L28806) · [`budget_unit_bound`](DualPrimal.lean#L28827) |
| [`budget_open_bound`](DualPrimal.lean#L29089) | [`axis_normal_form`](DualPrimal.lean#L23534) · [`budget_transient_gt`](DualPrimal.lean#L28733) · [`budget_unit_bound`](DualPrimal.lean#L28827) |
| [`budget_endpoint_bound`](DualPrimal.lean#L29120) | [`axis_product_continuous`](DualPrimal.lean#L24016) · [`budget_scaled`](DualPrimal.lean#L24028) · [`budget_limit_bounds`](DualPrimal.lean#L29066) · [`budget_open_bound`](DualPrimal.lean#L29089) |
| [`budget_limit_rate`](DualPrimal.lean#L29140) | [`budget_shrink`](DualPrimal.lean#L28911) · [`budget_limit_bounds`](DualPrimal.lean#L29066) · [`budget_endpoint_bound`](DualPrimal.lean#L29120) |
| [`budget_limit_iff`](DualPrimal.lean#L29147) | [`budget_transient_gt`](DualPrimal.lean#L28733) · [`budget_decay_of_bound`](DualPrimal.lean#L28806) · [`budget_rate_bounds`](DualPrimal.lean#L28846) · [`budget_open`](DualPrimal.lean#L28966) · [`budget_decay_mono`](DualPrimal.lean#L28987) · [`budget_trial_fails`](DualPrimal.lean#L29048) · [`budget_limit_bounds`](DualPrimal.lean#L29066) · [`budget_limit_rate`](DualPrimal.lean#L29140) |
| [`budget_limit_strict`](DualPrimal.lean#L29171) | [`budget_first`](DualPrimal.lean#L29082) · [`budget_limit_iff`](DualPrimal.lean#L29147) |
| [`budget_limit_intrinsic`](DualPrimal.lean#L29178) | [`budget_limit_bounds`](DualPrimal.lean#L29066) · [`budget_limit_iff`](DualPrimal.lean#L29147) |
| [`budget_window_bounds`](DualPrimal.lean#L29212) | — |
| [`budget_window_below`](DualPrimal.lean#L29221) | — |
| [`budget_split`](DualPrimal.lean#L29232) | — |
| [`budget_blocks`](DualPrimal.lean#L29237) | [`axis_append`](DualPrimal.lean#L23281) · [`axis_admits_append`](DualPrimal.lean#L23288) · [`budget_unit_bound`](DualPrimal.lean#L28827) · [`budget_window_below`](DualPrimal.lean#L29221) · [`budget_split`](DualPrimal.lean#L29232) |
| [`budget_window_lower`](DualPrimal.lean#L29267) | [`budget_decay_of_bound`](DualPrimal.lean#L28806) · [`budget_rate_bounds`](DualPrimal.lean#L28846) · [`budget_shrink`](DualPrimal.lean#L28911) · [`budget_limit_bounds`](DualPrimal.lean#L29066) · [`budget_limit_iff`](DualPrimal.lean#L29147) · [`budget_window_bounds`](DualPrimal.lean#L29212) · [`budget_blocks`](DualPrimal.lean#L29237) |
| [`budget_slope_pos`](DualPrimal.lean#L29292) | [`budget_radius_pos`](DualPrimal.lean#L28728) |
| [`budget_rate_gap`](DualPrimal.lean#L29297) | [`budget_radius_pos`](DualPrimal.lean#L28728) |
| [`budget_log`](DualPrimal.lean#L29321) | — |
| [`budget_window_upper`](DualPrimal.lean#L29332) | [`budget_transient_gt`](DualPrimal.lean#L28733) · [`budget_rate_bounds`](DualPrimal.lean#L28846) · [`budget_limit_bounds`](DualPrimal.lean#L29066) · [`budget_limit_rate`](DualPrimal.lean#L29140) · [`budget_slope_pos`](DualPrimal.lean#L29292) · [`budget_rate_gap`](DualPrimal.lean#L29297) · [`budget_log`](DualPrimal.lean#L29321) |
| [`budget_window_enclosure`](DualPrimal.lean#L29367) | [`budget_limit_bounds`](DualPrimal.lean#L29066) · [`budget_window_lower`](DualPrimal.lean#L29267) · [`budget_window_upper`](DualPrimal.lean#L29332) |
| [`budget_window_limit`](DualPrimal.lean#L29387) | [`budget_window_lower`](DualPrimal.lean#L29267) · [`budget_window_upper`](DualPrimal.lean#L29332) |
| [`budget_window_multiple`](DualPrimal.lean#L29402) | [`axis_append`](DualPrimal.lean#L23281) · [`axis_admits_append`](DualPrimal.lean#L23288) · [`budget_window_bounds`](DualPrimal.lean#L29212) · [`budget_window_below`](DualPrimal.lean#L29221) · [`budget_split`](DualPrimal.lean#L29232) |
| [`budget_plateau`](DualPrimal.lean#L29442) | [`axis_rate_axis`](DualPrimal.lean#L23820) · [`axis_rate_floor`](DualPrimal.lean#L23824) · [`critical_weight_iff`](DualPrimal.lean#L23940) · [`budget_limit_bounds`](DualPrimal.lean#L29066) · [`budget_limit_iff`](DualPrimal.lean#L29147) |
| [`budget_cost_compare`](DualPrimal.lean#L29465) | — |
| [`budget_limit_compare`](DualPrimal.lean#L29478) | [`budget_limit_bounds`](DualPrimal.lean#L29066) · [`budget_cost_compare`](DualPrimal.lean#L29465) |
