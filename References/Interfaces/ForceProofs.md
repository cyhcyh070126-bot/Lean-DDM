# Direct proof references for nonlinear interface solvers

Each row links to its Lean statement. Inputs are direct uses of other named theorems in the same file, extracted from proof terms. The [declaration table](force_graph.csv) also lists type references, definitions and imported names.

## Finite chains and storage inequalities

| Lean theorem | Direct inputs |
|---|---|
| [`initial_cons`](ForceLoop.lean#L36) | — |
| [`mass_nonneg`](ForceLoop.lean#L58) | — |
| [`initial_bound`](ForceLoop.lean#L64) | [`mass_nonneg`](ForceLoop.lean#L58) |
| [`scale_initial`](ForceLoop.lean#L69) | — |
| [`scale_mass`](ForceLoop.lean#L73) | — |
| [`scale_work`](ForceLoop.lean#L81) | [`scale_initial`](ForceLoop.lean#L69) |
| [`scale_action`](ForceLoop.lean#L91) | [`scale_mass`](ForceLoop.lean#L73) · [`scale_work`](ForceLoop.lean#L81) |
| [`action_lower`](ForceLoop.lean#L97) | [`initial_bound`](ForceLoop.lean#L64) |
| [`zero_score`](ForceLoop.lean#L108) | — |
| [`scores_upper`](ForceLoop.lean#L111) | [`action_lower`](ForceLoop.lean#L97) |
| [`potential_upper`](ForceLoop.lean#L121) | [`zero_score`](ForceLoop.lean#L108) · [`scores_upper`](ForceLoop.lean#L111) |
| [`path_score_le`](ForceLoop.lean#L125) | [`scores_upper`](ForceLoop.lean#L111) |
| [`potential_nonneg`](ForceLoop.lean#L129) | [`zero_score`](ForceLoop.lean#L108) · [`scores_upper`](ForceLoop.lean#L111) |
| [`potential_lower`](ForceLoop.lean#L133) | [`path_score_le`](ForceLoop.lean#L125) |
| [`path_dual`](ForceLoop.lean#L148) | [`scale_initial`](ForceLoop.lean#L69) · [`scale_action`](ForceLoop.lean#L91) · [`action_lower`](ForceLoop.lean#L97) · [`path_score_le`](ForceLoop.lean#L125) · [`potential_nonneg`](ForceLoop.lean#L129) |
| [`potential_test`](ForceLoop.lean#L167) | [`zero_score`](ForceLoop.lean#L108) |
| [`action_nonneg`](ForceLoop.lean#L175) | [`action_lower`](ForceLoop.lean#L97) |
| [`path_norm_sq`](ForceLoop.lean#L203) | [`potential_nonneg`](ForceLoop.lean#L129) |
| [`path_storage`](ForceLoop.lean#L207) | [`zero_score`](ForceLoop.lean#L108) · [`path_score_le`](ForceLoop.lean#L125) · [`path_norm_sq`](ForceLoop.lean#L203) |
| [`storage_path`](ForceLoop.lean#L218) | — |
| [`path_criterion`](ForceLoop.lean#L232) | [`path_storage`](ForceLoop.lean#L207) · [`storage_path`](ForceLoop.lean#L218) |
| [`storage_project`](ForceLoop.lean#L243) | — |
| [`storage_coercive`](ForceLoop.lean#L252) | — |
| [`path_coercive`](ForceLoop.lean#L256) | [`path_storage`](ForceLoop.lean#L207) · [`storage_coercive`](ForceLoop.lean#L252) |
| [`history_norm_comparison`](ForceLoop.lean#L266) | [`potential_upper`](ForceLoop.lean#L121) · [`potential_lower`](ForceLoop.lean#L133) · [`path_norm_sq`](ForceLoop.lean#L203) |
| [`storage_of_block`](ForceLoop.lean#L281) | — |
| [`path_bound_of_norm`](ForceLoop.lean#L289) | — |

## The damping interval for a family of tangents

| Lean theorem | Direct inputs |
|---|---|
| [`damp_apply`](ForceLoop.lean#L314) | — |
| [`damp_work`](ForceLoop.lean#L317) | — |
| [`damp_zero_bound`](ForceLoop.lean#L326) | [`path_bound_of_norm`](ForceLoop.lean#L289) |
| [`damp_strong`](ForceLoop.lean#L329) | [`path_coercive`](ForceLoop.lean#L256) · [`damp_apply`](ForceLoop.lean#L314) |
| [`damp_small`](ForceLoop.lean#L335) | [`path_bound_of_norm`](ForceLoop.lean#L289) · [`damp_apply`](ForceLoop.lean#L314) |
| [`damp_weak`](ForceLoop.lean#L360) | [`damp_work`](ForceLoop.lean#L317) · [`damp_zero_bound`](ForceLoop.lean#L326) |
| [`path_pair`](ForceLoop.lean#L376) | — |
| [`damp_interior`](ForceLoop.lean#L385) | [`damp_work`](ForceLoop.lean#L317) · [`damp_zero_bound`](ForceLoop.lean#L326) |
| [`damp_zero_floor`](ForceLoop.lean#L411) | [`path_bound_of_norm`](ForceLoop.lean#L289) |
| [`damp_expand`](ForceLoop.lean#L425) | [`mass_nonneg`](ForceLoop.lean#L58) · [`damp_work`](ForceLoop.lean#L317) · [`damp_zero_floor`](ForceLoop.lean#L411) |
| [`damp_interval`](ForceLoop.lean#L436) | [`damp_zero_bound`](ForceLoop.lean#L326) · [`damp_strong`](ForceLoop.lean#L329) · [`damp_weak`](ForceLoop.lean#L360) · [`path_pair`](ForceLoop.lean#L376) · [`damp_interior`](ForceLoop.lean#L385) · [`damp_expand`](ForceLoop.lean#L425) |
| [`damp_exists`](ForceLoop.lean#L458) | [`damp_small`](ForceLoop.lean#L335) |
| [`damping_critical`](ForceLoop.lean#L477) | [`path_criterion`](ForceLoop.lean#L232) · [`damp_interval`](ForceLoop.lean#L436) · [`damp_exists`](ForceLoop.lean#L458) |
| [`damping_obstruction`](ForceLoop.lean#L484) | [`damp_strong`](ForceLoop.lean#L329) |
| [`stable_storage`](ForceLoop.lean#L491) | [`path_storage`](ForceLoop.lean#L207) · [`history_norm_comparison`](ForceLoop.lean#L266) |

## Least squares and a bound on retained history

| Lean theorem | Direct inputs |
|---|---|
| [`mix_scale`](ForceLoop.lean#L519) | — |
| [`least_orthogonal`](ForceLoop.lean#L523) | — |
| [`fit_of_least`](ForceLoop.lean#L540) | [`mix_scale`](ForceLoop.lean#L519) · [`least_orthogonal`](ForceLoop.lean#L523) |
| [`fit_idle`](ForceLoop.lean#L549) | — |
| [`fit_normal`](ForceLoop.lean#L552) | — |
| [`fit_pythagoras`](ForceLoop.lean#L558) | — |
| [`fit_bound`](ForceLoop.lean#L565) | [`fit_pythagoras`](ForceLoop.lean#L558) |
| [`fit_columns`](ForceLoop.lean#L569) | — |
| [`mix_bound`](ForceLoop.lean#L584) | — |
| [`fit_length`](ForceLoop.lean#L589) | [`fit_bound`](ForceLoop.lean#L565) · [`fit_columns`](ForceLoop.lean#L569) |

## Retained singular modes

| Lean theorem | Direct inputs |
|---|---|
| [`mix_modes`](ForceLoop.lean#L611) | — |
| [`sum_column`](ForceLoop.lean#L616) | — |
| [`coeffs_sq`](ForceLoop.lean#L621) | [`sum_column`](ForceLoop.lean#L616) |
| [`mix_inner`](ForceLoop.lean#L638) | — |
| [`mix_orthogonal`](ForceLoop.lean#L642) | [`mix_inner`](ForceLoop.lean#L638) |
| [`mix_sq`](ForceLoop.lean#L651) | [`mix_inner`](ForceLoop.lean#L638) · [`mix_orthogonal`](ForceLoop.lean#L642) |
| [`fit_from_modes`](ForceLoop.lean#L662) | [`mix_modes`](ForceLoop.lean#L611) · [`coeffs_sq`](ForceLoop.lean#L621) · [`mix_inner`](ForceLoop.lean#L638) · [`mix_orthogonal`](ForceLoop.lean#L642) · [`mix_sq`](ForceLoop.lean#L651) |

## Local response bounds

| Lean theorem | Direct inputs |
|---|---|
| [`secant_reverse`](ForceLoop.lean#L703) | — |
| [`secant_swap`](ForceLoop.lean#L709) | [`secant_reverse`](ForceLoop.lean#L703) |
| [`secant_from_derivative`](ForceLoop.lean#L715) | — |
| [`secant_from_lipschitz`](ForceLoop.lean#L727) | [`secant_from_derivative`](ForceLoop.lean#L715) |
| [`residual_strong`](ForceLoop.lean#L739) | [`storage_coercive`](ForceLoop.lean#L252) · [`damp_apply`](ForceLoop.lean#L314) |
| [`inverse_bound`](ForceLoop.lean#L753) | — |
| [`tangent_bound`](ForceLoop.lean#L761) | [`storage_project`](ForceLoop.lean#L243) · [`damp_apply`](ForceLoop.lean#L314) |
| [`local_residual_bounds`](ForceLoop.lean#L775) | [`residual_strong`](ForceLoop.lean#L739) · [`inverse_bound`](ForceLoop.lean#L753) · [`tangent_bound`](ForceLoop.lean#L761) |

## Damped interface quasi-Newton iteration

| Lean theorem | Direct inputs |
|---|---|
| [`iqn_identity`](ForceLoop.lean#L804) | — |
| [`iqn_empty`](ForceLoop.lean#L816) | — |
| [`iqn_length`](ForceLoop.lean#L822) | [`fit_length`](ForceLoop.lean#L589) · [`secant_swap`](ForceLoop.lean#L709) · [`residual_strong`](ForceLoop.lean#L739) · [`inverse_bound`](ForceLoop.lean#L753) |
| [`iqn_step_length`](ForceLoop.lean#L831) | [`fit_bound`](ForceLoop.lean#L565) · [`mix_bound`](ForceLoop.lean#L584) · [`iqn_identity`](ForceLoop.lean#L804) |
| [`discrepancy_norm`](ForceLoop.lean#L844) | [`mix_bound`](ForceLoop.lean#L584) · [`secant_swap`](ForceLoop.lean#L709) |
| [`iqn_defect`](ForceLoop.lean#L856) | [`damp_apply`](ForceLoop.lean#L314) · [`iqn_identity`](ForceLoop.lean#L804) |
| [`iqn_remainder`](ForceLoop.lean#L868) | [`discrepancy_norm`](ForceLoop.lean#L844) · [`iqn_defect`](ForceLoop.lean#L856) |
| [`iqn_directional`](ForceLoop.lean#L878) | [`storage_project`](ForceLoop.lean#L243) · [`fit_normal`](ForceLoop.lean#L552) |
| [`iqn_local`](ForceLoop.lean#L893) | [`iqn_step_length`](ForceLoop.lean#L831) · [`iqn_remainder`](ForceLoop.lean#L868) · [`iqn_directional`](ForceLoop.lean#L878) |

## Confinement before evaluation of the next residual

| Lean theorem | Direct inputs |
|---|---|
| [`stay_inside`](ForceLoop.lean#L922) | — |
| [`ball_limit`](ForceLoop.lean#L969) | — |
| [`residual_vanish`](ForceLoop.lean#L985) | — |

## A rank-one least-squares problem

| Lean theorem | Direct inputs |
|---|---|
| [`row_positive`](ForceLoop.lean#L1012) | — |
| [`row_equation`](ForceLoop.lean#L1017) | — |
| [`row_size`](ForceLoop.lean#L1028) | — |
| [`row_minimum`](ForceLoop.lean#L1033) | [`row_size`](ForceLoop.lean#L1028) |
| [`row_best_unique`](ForceLoop.lean#L1050) | [`row_minimum`](ForceLoop.lean#L1033) |
| [`row_fit`](ForceLoop.lean#L1067) | [`row_equation`](ForceLoop.lean#L1017) · [`row_size`](ForceLoop.lean#L1028) |
| [`row_invariant_scale`](ForceLoop.lean#L1086) | — |

## Dynamic Aitken relaxation and scalar IQN

| Lean theorem | Direct inputs |
|---|---|
| [`aitken_secant`](ForceLoop.lean#L1113) | — |
| [`scalar_iqn_cancel`](ForceLoop.lean#L1121) | [`iqn_identity`](ForceLoop.lean#L804) · [`row_equation`](ForceLoop.lean#L1017) |
| [`scalar_iqn_collinear`](ForceLoop.lean#L1129) | [`row_equation`](ForceLoop.lean#L1017) · [`scalar_iqn_cancel`](ForceLoop.lean#L1121) |
| [`biased_equilibrium`](ForceLoop.lean#L1147) | — |
| [`biased_aitken`](ForceLoop.lean#L1153) | [`aitken_secant`](ForceLoop.lean#L1113) |
| [`biased_iqn`](ForceLoop.lean#L1165) | [`row_positive`](ForceLoop.lean#L1012) · [`scalar_iqn_collinear`](ForceLoop.lean#L1129) |
| [`biased_true_residual`](ForceLoop.lean#L1182) | — |

## An outward drift with a unique root

| Lean theorem | Direct inputs |
|---|---|
| [`drift_far`](ForceLoop.lean#L1197) | — |
| [`drift_continuous`](ForceLoop.lean#L1200) | — |
| [`drift_root`](ForceLoop.lean#L1216) | — |
| [`drift_move`](ForceLoop.lean#L1222) | [`drift_far`](ForceLoop.lean#L1197) |
| [`drift_diff`](ForceLoop.lean#L1227) | [`drift_far`](ForceLoop.lean#L1197) |
| [`drift_diff_ne`](ForceLoop.lean#L1235) | [`drift_diff`](ForceLoop.lean#L1227) |
| [`drift_aitken`](ForceLoop.lean#L1240) | [`aitken_secant`](ForceLoop.lean#L1113) · [`drift_far`](ForceLoop.lean#L1197) · [`drift_move`](ForceLoop.lean#L1222) · [`drift_diff`](ForceLoop.lean#L1227) · [`drift_diff_ne`](ForceLoop.lean#L1235) |
| [`drift_full_rank`](ForceLoop.lean#L1260) | [`row_positive`](ForceLoop.lean#L1012) · [`drift_diff_ne`](ForceLoop.lean#L1235) |
| [`drift_iqn`](ForceLoop.lean#L1265) | [`scalar_iqn_cancel`](ForceLoop.lean#L1121) · [`drift_far`](ForceLoop.lean#L1197) · [`drift_diff`](ForceLoop.lean#L1227) · [`drift_full_rank`](ForceLoop.lean#L1260) |
| [`drift_iqn_jump`](ForceLoop.lean#L1278) | [`drift_full_rank`](ForceLoop.lean#L1260) · [`drift_iqn`](ForceLoop.lean#L1265) |

## Divergence with a vanishing proxy residual

| Lean theorem | Direct inputs |
|---|---|
| [`drift_decay`](ForceLoop.lean#L1292) | [`drift_far`](ForceLoop.lean#L1197) |
| [`drift_linear_escape`](ForceLoop.lean#L1300) | [`drift_decay`](ForceLoop.lean#L1292) |
| [`drift_aitken_run`](ForceLoop.lean#L1313) | [`drift_move`](ForceLoop.lean#L1222) · [`drift_aitken`](ForceLoop.lean#L1240) · [`drift_linear_escape`](ForceLoop.lean#L1300) |
| [`drift_iqn_run`](ForceLoop.lean#L1331) | [`drift_move`](ForceLoop.lean#L1222) · [`drift_iqn_jump`](ForceLoop.lean#L1278) · [`drift_linear_escape`](ForceLoop.lean#L1300) |
| [`drift_fixed_run`](ForceLoop.lean#L1356) | [`drift_far`](ForceLoop.lean#L1197) · [`drift_move`](ForceLoop.lean#L1222) · [`drift_decay`](ForceLoop.lean#L1292) |

## The assembled error of one sweep

| Lean theorem | Direct inputs |
|---|---|
| [`sweep_eq`](ForceLoop.lean#L1395) | — |
| [`sweep_fixed`](ForceLoop.lean#L1400) | — |
| [`sweep_size`](ForceLoop.lean#L1404) | — |
| [`defect_propagation`](ForceLoop.lean#L1408) | [`sweep_eq`](ForceLoop.lean#L1395) |
| [`defect_upper`](ForceLoop.lean#L1414) | [`defect_propagation`](ForceLoop.lean#L1408) |
| [`defect_reverse`](ForceLoop.lean#L1424) | [`sweep_eq`](ForceLoop.lean#L1395) |
| [`forced_exit`](ForceLoop.lean#L1432) | [`defect_reverse`](ForceLoop.lean#L1424) |
| [`defect_direction`](ForceLoop.lean#L1437) | [`defect_propagation`](ForceLoop.lean#L1408) |
| [`residual_sandwich`](ForceLoop.lean#L1445) | — |
| [`two_residuals`](ForceLoop.lean#L1453) | [`residual_sandwich`](ForceLoop.lean#L1445) |
| [`bias_sandwich`](ForceLoop.lean#L1463) | [`sweep_fixed`](ForceLoop.lean#L1400) · [`residual_sandwich`](ForceLoop.lean#L1445) |

## Error histories and escape

| Lean theorem | Direct inputs |
|---|---|
| [`propagation_step`](ForceLoop.lean#L1481) | — |
| [`propagation_le`](ForceLoop.lean#L1492) | [`propagation_step`](ForceLoop.lean#L1481) |
| [`propagation_ge`](ForceLoop.lean#L1501) | [`propagation_step`](ForceLoop.lean#L1481) |
| [`retained_nn`](ForceLoop.lean#L1512) | — |
| [`propagated_error`](ForceLoop.lean#L1519) | [`defect_upper`](ForceLoop.lean#L1414) · [`propagation_le`](ForceLoop.lean#L1492) |
| [`propagated_direction`](ForceLoop.lean#L1530) | [`defect_direction`](ForceLoop.lean#L1437) · [`propagation_ge`](ForceLoop.lean#L1501) · [`retained_nn`](ForceLoop.lean#L1512) |
| [`propagated_exit`](ForceLoop.lean#L1540) | [`propagated_direction`](ForceLoop.lean#L1530) |

## Variable positive relaxation

| Lean theorem | Direct inputs |
|---|---|
| [`elapsed_succ`](ForceLoop.lean#L1562) | — |
| [`memory_succ`](ForceLoop.lean#L1565) | — |
| [`memory_nn`](ForceLoop.lean#L1569) | [`retained_nn`](ForceLoop.lean#L1512) |
| [`memory_decay`](ForceLoop.lean#L1573) | [`elapsed_succ`](ForceLoop.lean#L1562) · [`memory_succ`](ForceLoop.lean#L1565) · [`memory_nn`](ForceLoop.lean#L1569) |
| [`memory_vanish`](ForceLoop.lean#L1588) | [`memory_nn`](ForceLoop.lean#L1569) · [`memory_decay`](ForceLoop.lean#L1573) |
| [`memory_iff`](ForceLoop.lean#L1596) | [`retained_nn`](ForceLoop.lean#L1512) · [`elapsed_succ`](ForceLoop.lean#L1562) · [`memory_succ`](ForceLoop.lean#L1565) · [`memory_vanish`](ForceLoop.lean#L1588) |

## Persistent bias and the limiting state

| Lean theorem | Direct inputs |
|---|---|
| [`affine_step`](ForceLoop.lean#L1657) | — |
| [`affine_run`](ForceLoop.lean#L1664) | [`memory_succ`](ForceLoop.lean#L1565) · [`affine_step`](ForceLoop.lean#L1657) |
| [`affine_limit_iff`](ForceLoop.lean#L1673) | [`memory_iff`](ForceLoop.lean#L1596) · [`affine_run`](ForceLoop.lean#L1664) |
| [`affine_fixed`](ForceLoop.lean#L1693) | [`affine_run`](ForceLoop.lean#L1664) |
| [`affine_fixed_iff`](ForceLoop.lean#L1698) | [`affine_fixed`](ForceLoop.lean#L1693) |
| [`affine_two_cycle`](ForceLoop.lean#L1723) | [`affine_step`](ForceLoop.lean#L1657) |
| [`affine_persistent`](ForceLoop.lean#L1737) | [`propagation_step`](ForceLoop.lean#L1481) · [`memory_succ`](ForceLoop.lean#L1565) |
| [`aligned_drift`](ForceLoop.lean#L1748) | [`propagation_ge`](ForceLoop.lean#L1501) · [`retained_nn`](ForceLoop.lean#L1512) · [`memory_vanish`](ForceLoop.lean#L1588) · [`affine_persistent`](ForceLoop.lean#L1737) |

## One-time shocks, unstable feedback and arbitrarily slow convergence

| Lean theorem | Direct inputs |
|---|---|
| [`expansion_floor`](ForceLoop.lean#L1766) | [`elapsed_succ`](ForceLoop.lean#L1562) |
| [`expansion_diverges`](ForceLoop.lean#L1779) | [`expansion_floor`](ForceLoop.lean#L1766) |
| [`outward_feedback`](ForceLoop.lean#L1787) | [`expansion_diverges`](ForceLoop.lean#L1779) |
| [`quadratic_local`](ForceLoop.lean#L1803) | — |
| [`quadratic_escape`](ForceLoop.lean#L1810) | [`sweep_eq`](ForceLoop.lean#L1395) · [`expansion_diverges`](ForceLoop.lean#L1779) |
| [`one_shock_decay`](ForceLoop.lean#L1819) | — |
| [`slow_schedule`](ForceLoop.lean#L1833) | [`sweep_eq`](ForceLoop.lean#L1395) |

## Existence and uniqueness within the certified ball

| Lean theorem | Direct inputs |
|---|---|
| [`unique_on`](ForceLoop.lean#L1878) | — |
| [`root_distance`](ForceLoop.lean#L1885) | — |
| [`interface_limit`](ForceLoop.lean#L1897) | [`stay_inside`](ForceLoop.lean#L922) · [`ball_limit`](ForceLoop.lean#L969) · [`residual_vanish`](ForceLoop.lean#L985) · [`unique_on`](ForceLoop.lean#L1878) |

## Local convergence with a finite history

| Lean theorem | Direct inputs |
|---|---|
| [`tangent_response`](ForceLoop.lean#L1942) | [`local_residual_bounds`](ForceLoop.lean#L775) |
| [`iqn_solve`](ForceLoop.lean#L1950) | [`iqn_step_length`](ForceLoop.lean#L831) · [`iqn_local`](ForceLoop.lean#L893) · [`interface_limit`](ForceLoop.lean#L1897) · [`tangent_response`](ForceLoop.lean#L1942) |
| [`iqn_solve_cutoff`](ForceLoop.lean#L1983) | [`iqn_length`](ForceLoop.lean#L822) · [`iqn_solve`](ForceLoop.lean#L1950) |

## Accuracy at a prescribed proxy tolerance

| Lean theorem | Direct inputs |
|---|---|
| [`defect_at_root`](ForceLoop.lean#L2011) | — |
| [`two_tests`](ForceLoop.lean#L2015) | — |
| [`true_test`](ForceLoop.lean#L2021) | [`two_tests`](ForceLoop.lean#L2015) |
| [`force_exclusion`](ForceLoop.lean#L2027) | [`two_tests`](ForceLoop.lean#L2015) |
| [`bias_distance_lower`](ForceLoop.lean#L2032) | — |
| [`bias_distance_upper`](ForceLoop.lean#L2040) | — |
| [`incompatible_bias`](ForceLoop.lean#L2046) | — |
| [`excluded_run`](ForceLoop.lean#L2057) | [`incompatible_bias`](ForceLoop.lean#L2046) |
| [`safe_bias`](ForceLoop.lean#L2064) | [`bias_distance_upper`](ForceLoop.lean#L2040) |
| [`uncertain_reference`](ForceLoop.lean#L2072) | [`incompatible_bias`](ForceLoop.lean#L2046) |
| [`proxy_tolerance`](ForceLoop.lean#L2085) | — |
| [`measured_exclusion`](ForceLoop.lean#L2090) | — |
| [`input_cell_exclusion`](ForceLoop.lean#L2098) | [`incompatible_bias`](ForceLoop.lean#L2046) |

## Sharp endpoint tests

| Lean theorem | Direct inputs |
|---|---|
| [`scalar_candidates`](ForceLoop.lean#L2115) | — |
| [`scalar_some`](ForceLoop.lean#L2120) | [`scalar_candidates`](ForceLoop.lean#L2115) |
| [`scalar_all`](ForceLoop.lean#L2133) | [`scalar_candidates`](ForceLoop.lean#L2115) |
| [`scalar_middle`](ForceLoop.lean#L2145) | [`scalar_some`](ForceLoop.lean#L2120) · [`scalar_all`](ForceLoop.lean#L2133) |
| [`scalar_endpoint`](ForceLoop.lean#L2154) | — |

## Feasibility with a state-dependent error direction

| Lean theorem | Direct inputs |
|---|---|
| [`quadratic_test`](ForceLoop.lean#L2186) | — |
| [`window_zero`](ForceLoop.lean#L2192) | — |
| [`window_negative`](ForceLoop.lean#L2195) | — |
| [`quadratic_iff`](ForceLoop.lean#L2202) | [`quadratic_test`](ForceLoop.lean#L2186) |
| [`window_iff`](ForceLoop.lean#L2216) | [`window_zero`](ForceLoop.lean#L2192) · [`quadratic_iff`](ForceLoop.lean#L2202) |
| [`amplitude_union`](ForceLoop.lean#L2227) | [`window_iff`](ForceLoop.lean#L2216) |
| [`amplitude_zero`](ForceLoop.lean#L2237) | — |
| [`all_amplitudes`](ForceLoop.lean#L2241) | — |

## Last feasible amplitude

| Lean theorem | Direct inputs |
|---|---|
| [`endpoint_included`](ForceLoop.lean#L2256) | [`window_iff`](ForceLoop.lean#L2216) |
| [`endpoint_dominates`](ForceLoop.lean#L2262) | [`quadratic_iff`](ForceLoop.lean#L2202) · [`window_iff`](ForceLoop.lean#L2216) |
| [`finite_iff_endpoints`](ForceLoop.lean#L2272) | [`all_amplitudes`](ForceLoop.lean#L2241) · [`endpoint_included`](ForceLoop.lean#L2256) · [`endpoint_dominates`](ForceLoop.lean#L2262) |
| [`last_amplitude`](ForceLoop.lean#L2287) | [`endpoint_included`](ForceLoop.lean#L2256) · [`endpoint_dominates`](ForceLoop.lean#L2262) · [`finite_iff_endpoints`](ForceLoop.lean#L2272) |
| [`amplitude_closed`](ForceLoop.lean#L2302) | — |
| [`amplitude_max`](ForceLoop.lean#L2318) | [`amplitude_closed`](ForceLoop.lean#L2302) |
| [`bounded_when_nonzero`](ForceLoop.lean#L2323) | — |
| [`unbounded_zero`](ForceLoop.lean#L2339) | [`bounded_when_nonzero`](ForceLoop.lean#L2323) |

## First gap and detached feasible intervals

| Lean theorem | Direct inputs |
|---|---|
| [`initial_interval`](ForceLoop.lean#L2353) | — |
| [`gap_counterexample`](ForceLoop.lean#L2372) | — |
| [`amplitude_down`](ForceLoop.lean#L2383) | — |
| [`radial_interval`](ForceLoop.lean#L2397) | [`amplitude_down`](ForceLoop.lean#L2383) |
| [`radial_unbounded`](ForceLoop.lean#L2402) | [`amplitude_down`](ForceLoop.lean#L2383) |
| [`continuous_folding`](ForceLoop.lean#L2414) | — |
| [`two_intervals`](ForceLoop.lean#L2417) | — |
| [`interval_gap`](ForceLoop.lean#L2452) | [`two_intervals`](ForceLoop.lean#L2417) |

## The support of the attainable set

| Lean theorem | Direct inputs |
|---|---|
| [`dual_adjoint`](ForceLoop.lean#L2483) | — |
| [`reach_amplitude`](ForceLoop.lean#L2487) | — |
| [`attain_ball`](ForceLoop.lean#L2492) | — |
| [`support_bound`](ForceLoop.lean#L2501) | — |
| [`support_attained`](ForceLoop.lean#L2510) | [`attain_ball`](ForceLoop.lean#L2492) |
| [`reach_dual`](ForceLoop.lean#L2517) | [`attain_ball`](ForceLoop.lean#L2492) · [`support_bound`](ForceLoop.lean#L2501) |
| [`reach_dual_finite`](ForceLoop.lean#L2540) | [`reach_dual`](ForceLoop.lean#L2517) |

## Directional thresholds

| Lean theorem | Direct inputs |
|---|---|
| [`price_exists`](ForceLoop.lean#L2560) | — |
| [`zero_lower`](ForceLoop.lean#L2566) | — |
| [`limit_nonneg`](ForceLoop.lean#L2571) | [`price_exists`](ForceLoop.lean#L2560) · [`zero_lower`](ForceLoop.lean#L2566) |
| [`direction_iff`](ForceLoop.lean#L2575) | [`reach_dual`](ForceLoop.lean#L2517) · [`price_exists`](ForceLoop.lean#L2560) · [`zero_lower`](ForceLoop.lean#L2566) |
| [`directional_threshold`](ForceLoop.lean#L2599) | [`reach_amplitude`](ForceLoop.lean#L2487) · [`direction_iff`](ForceLoop.lean#L2575) |
| [`exact_inverse`](ForceLoop.lean#L2610) | — |
| [`limit_inverse`](ForceLoop.lean#L2625) | [`limit_nonneg`](ForceLoop.lean#L2571) · [`direction_iff`](ForceLoop.lean#L2575) · [`exact_inverse`](ForceLoop.lean#L2610) |

## Extrema over unit directions

| Lean theorem | Direct inputs |
|---|---|
| [`normalize_vector`](ForceLoop.lean#L2649) | — |
| [`unit_extremes`](ForceLoop.lean#L2654) | [`normalize_vector`](ForceLoop.lean#L2649) |
| [`direction_upper`](ForceLoop.lean#L2681) | [`support_bound`](ForceLoop.lean#L2501) |
| [`every_direction`](ForceLoop.lean#L2686) | [`reach_dual`](ForceLoop.lean#L2517) · [`direction_upper`](ForceLoop.lean#L2681) |
| [`reach_cap`](ForceLoop.lean#L2705) | [`support_bound`](ForceLoop.lean#L2501) |
| [`high_attained`](ForceLoop.lean#L2718) | [`support_attained`](ForceLoop.lean#L2510) · [`reach_cap`](ForceLoop.lean#L2705) |
| [`reach_smaller`](ForceLoop.lean#L2734) | — |
| [`some_direction`](ForceLoop.lean#L2749) | [`reach_cap`](ForceLoop.lean#L2705) · [`high_attained`](ForceLoop.lean#L2718) · [`reach_smaller`](ForceLoop.lean#L2734) |

## Accuracy of all returned candidates and null spaces

| Lean theorem | Direct inputs |
|---|---|
| [`all_returns`](ForceLoop.lean#L2768) | — |
| [`null_force`](ForceLoop.lean#L2787) | [`direction_upper`](ForceLoop.lean#L2681) |
| [`null_state`](ForceLoop.lean#L2797) | — |
| [`force_projection`](ForceLoop.lean#L2808) | [`support_bound`](ForceLoop.lean#L2501) |
| [`same_field_norm`](ForceLoop.lean#L2818) | — |

## Projection onto the linear response set

| Lean theorem | Direct inputs |
|---|---|
| [`best_exists`](ForceLoop.lean#L2839) | — |
| [`best_le`](ForceLoop.lean#L2851) | — |
| [`best_change`](ForceLoop.lean#L2860) | — |
| [`best_feasible`](ForceLoop.lean#L2875) | [`best_le`](ForceLoop.lean#L2851) |
| [`feedback_size`](ForceLoop.lean#L2886) | — |

## Convergence of projected subproblems

| Lean theorem | Direct inputs |
|---|---|
| [`projected_exists`](ForceLoop.lean#L2907) | [`best_exists`](ForceLoop.lean#L2839) |
| [`projected_rate`](ForceLoop.lean#L2916) | [`best_change`](ForceLoop.lean#L2860) |
| [`projected_solution`](ForceLoop.lean#L2934) | [`projected_rate`](ForceLoop.lean#L2916) |

## Sharp robustness to an unknown nonlinear feedback

| Lean theorem | Direct inputs |
|---|---|
| [`tilt_feedback`](ForceLoop.lean#L2963) | — |
| [`tilt_inner`](ForceLoop.lean#L2973) | — |
| [`feedback_necessary`](ForceLoop.lean#L2989) | [`normalize_vector`](ForceLoop.lean#L2649) · [`tilt_feedback`](ForceLoop.lean#L2963) · [`tilt_inner`](ForceLoop.lean#L2973) |
| [`feedback_support`](ForceLoop.lean#L3007) | [`reach_dual`](ForceLoop.lean#L2517) · [`feedback_size`](ForceLoop.lean#L2886) |
| [`feedback_sufficient`](ForceLoop.lean#L3020) | [`best_feasible`](ForceLoop.lean#L2875) · [`projected_exists`](ForceLoop.lean#L2907) · [`projected_solution`](ForceLoop.lean#L2934) · [`feedback_support`](ForceLoop.lean#L3007) |
| [`robust_iff`](ForceLoop.lean#L3031) | [`feedback_necessary`](ForceLoop.lean#L2989) · [`feedback_sufficient`](ForceLoop.lean#L3020) |

## From a field error to a force tolerance

| Lean theorem | Direct inputs |
|---|---|
| [`field_robust_iff`](ForceLoop.lean#L3054) | [`attain_ball`](ForceLoop.lean#L2492) · [`feedback_necessary`](ForceLoop.lean#L2989) · [`feedback_sufficient`](ForceLoop.lean#L3020) |
| [`spare_scale`](ForceLoop.lean#L3081) | — |
| [`fieldCosts_ne`](ForceLoop.lean#L3087) | [`normalize_vector`](ForceLoop.lean#L2649) |
| [`spare_nonneg`](ForceLoop.lean#L3092) | [`feedback_necessary`](ForceLoop.lean#L2989) |
| [`critical_field`](ForceLoop.lean#L3098) | [`normalize_vector`](ForceLoop.lean#L2649) · [`field_robust_iff`](ForceLoop.lean#L3054) · [`spare_scale`](ForceLoop.lean#L3081) · [`fieldCosts_ne`](ForceLoop.lean#L3087) · [`spare_nonneg`](ForceLoop.lean#L3092) |
| [`field_zero`](ForceLoop.lean#L3124) | — |
| [`robust_no_offset`](ForceLoop.lean#L3135) | [`feedback_sufficient`](ForceLoop.lean#L3020) |
| [`isotropic_threshold`](ForceLoop.lean#L3147) | [`field_robust_iff`](ForceLoop.lean#L3054) |

## Accuracy of every admissible return

| Lean theorem | Direct inputs |
|---|---|
| [`exact_large`](ForceLoop.lean#L3179) | [`feedback_sufficient`](ForceLoop.lean#L3020) |
| [`linear_state`](ForceLoop.lean#L3196) | [`reach_dual`](ForceLoop.lean#L2517) |
| [`pointwise_accuracy`](ForceLoop.lean#L3208) | [`linear_state`](ForceLoop.lean#L3196) |
| [`accuracy_iff`](ForceLoop.lean#L3235) | [`attain_ball`](ForceLoop.lean#L2492) · [`normalize_vector`](ForceLoop.lean#L2649) · [`feedback_size`](ForceLoop.lean#L2886) · [`tilt_feedback`](ForceLoop.lean#L2963) · [`tilt_inner`](ForceLoop.lean#L2973) · [`exact_large`](ForceLoop.lean#L3179) · [`pointwise_accuracy`](ForceLoop.lean#L3208) |

## The most favorable nonlinear feedback

| Lean theorem | Direct inputs |
|---|---|
| [`realize_at`](ForceLoop.lean#L3277) | [`normalize_vector`](ForceLoop.lean#L2649) |
| [`reduce_to_tolerance`](ForceLoop.lean#L3302) | — |
| [`best_on_boundary`](ForceLoop.lean#L3315) | [`attain_ball`](ForceLoop.lean#L2492) |
| [`possible_iff`](ForceLoop.lean#L3325) | [`best_exists`](ForceLoop.lean#L2839) · [`best_feasible`](ForceLoop.lean#L2875) · [`feedback_size`](ForceLoop.lean#L2886) · [`realize_at`](ForceLoop.lean#L3277) · [`reduce_to_tolerance`](ForceLoop.lean#L3302) · [`best_on_boundary`](ForceLoop.lean#L3315) |
| [`possible_support`](ForceLoop.lean#L3348) | [`reach_dual`](ForceLoop.lean#L2517) · [`possible_iff`](ForceLoop.lean#L3325) |

## Field and directional thresholds with a fixed intercept

| Lean theorem | Direct inputs |
|---|---|
| [`budgets`](ForceLoop.lean#L3368) | [`robust_iff`](ForceLoop.lean#L3031) · [`accuracy_iff`](ForceLoop.lean#L3235) · [`possible_support`](ForceLoop.lean#L3348) |
| [`budget_fields`](ForceLoop.lean#L3381) | [`attain_ball`](ForceLoop.lean#L2492) |
| [`field_budget_limit`](ForceLoop.lean#L3398) | [`normalize_vector`](ForceLoop.lean#L2649) · [`spare_scale`](ForceLoop.lean#L3081) · [`fieldCosts_ne`](ForceLoop.lean#L3087) · [`budget_fields`](ForceLoop.lean#L3381) |
| [`three_field_limits`](ForceLoop.lean#L3421) | [`critical_field`](ForceLoop.lean#L3098) · [`budgets`](ForceLoop.lean#L3368) · [`field_budget_limit`](ForceLoop.lean#L3398) |
| [`ray_budget_limit`](ForceLoop.lean#L3453) | [`spare_scale`](ForceLoop.lean#L3081) |

## Sharp force thresholds and a pointwise exclusion test

| Lean theorem | Direct inputs |
|---|---|
| [`uniform_budget`](ForceLoop.lean#L3490) | [`attain_ball`](ForceLoop.lean#L2492) |
| [`three_force_limits`](ForceLoop.lean#L3506) | [`budgets`](ForceLoop.lean#L3368) · [`uniform_budget`](ForceLoop.lean#L3490) |
| [`last_possible_force`](ForceLoop.lean#L3522) | [`some_direction`](ForceLoop.lean#L2749) · [`possible_iff`](ForceLoop.lean#L3325) |
| [`actual_exclusion`](ForceLoop.lean#L3530) | [`support_bound`](ForceLoop.lean#L2501) |
| [`local_possible_iff`](ForceLoop.lean#L3541) | [`feedback_size`](ForceLoop.lean#L2886) · [`possible_support`](ForceLoop.lean#L3348) · [`actual_exclusion`](ForceLoop.lean#L3530) |

## Force stopping criteria with a relative denominator

| Lean theorem | Direct inputs |
|---|---|
| [`relative_quotient`](ForceLoop.lean#L3563) | — |
| [`relative_square`](ForceLoop.lean#L3567) | — |
| [`relative_center`](ForceLoop.lean#L3575) | [`relative_square`](ForceLoop.lean#L3567) |
| [`relative_window`](ForceLoop.lean#L3583) | [`window_iff`](ForceLoop.lean#L2216) · [`relative_center`](ForceLoop.lean#L3575) |
| [`relative_cap`](ForceLoop.lean#L3592) | — |
| [`relative_floor`](ForceLoop.lean#L3603) | — |
| [`relative_ball`](ForceLoop.lean#L3610) | [`relative_cap`](ForceLoop.lean#L3592) |

## Force and trace iterations at fixed load

| Lean theorem | Direct inputs |
|---|---|
| [`force_sign`](ForceLoop.lean#L3635) | — |
| [`force_imbalance`](ForceLoop.lean#L3640) | [`force_sign`](ForceLoop.lean#L3635) |
| [`force_root`](ForceLoop.lean#L3645) | [`force_sign`](ForceLoop.lean#L3635) |
| [`trace_imbalance`](ForceLoop.lean#L3651) | — |
| [`trace_root`](ForceLoop.lean#L3657) | [`trace_imbalance`](ForceLoop.lean#L3651) |
| [`trace_tolerances`](ForceLoop.lean#L3663) | [`trace_imbalance`](ForceLoop.lean#L3651) |
| [`reaction_defect`](ForceLoop.lean#L3671) | — |
| [`mismatched_load`](ForceLoop.lean#L3677) | — |
| [`inexact_force`](ForceLoop.lean#L3681) | [`mismatched_load`](ForceLoop.lean#L3677) |
| [`compliance_step`](ForceLoop.lean#L3686) | — |
| [`compliance_bounds`](ForceLoop.lean#L3696) | [`compliance_step`](ForceLoop.lean#L3686) |
| [`wrong_normal`](ForceLoop.lean#L3710) | — |

## Virtual work, quadrature and dual transfer

| Lean theorem | Direct inputs |
|---|---|
| [`weak_work`](ForceLoop.lean#L3729) | — |
| [`weak_gain`](ForceLoop.lean#L3738) | [`weak_work`](ForceLoop.lean#L3729) |
| [`dual_unique`](ForceLoop.lean#L3770) | — |
| [`work_error`](ForceLoop.lean#L3777) | — |
| [`nondual_witness`](ForceLoop.lean#L3780) | [`work_error`](ForceLoop.lean#L3777) |
| [`mass_transfer`](ForceLoop.lean#L3790) | — |
| [`transferred_gain`](ForceLoop.lean#L3803) | — |
| [`assembly_chain`](ForceLoop.lean#L3813) | — |

## A nonlinear constitutive law

| Lean theorem | Direct inputs |
|---|---|
| [`cubic_work`](ForceLoop.lean#L3832) | — |
| [`cubic_coercive`](ForceLoop.lean#L3839) | [`cubic_work`](ForceLoop.lean#L3832) |
| [`squared_change`](ForceLoop.lean#L3845) | — |
| [`cubic_growth`](ForceLoop.lean#L3851) | [`squared_change`](ForceLoop.lean#L3845) |

## Assembly of the nonlinear volume response

| Lean theorem | Direct inputs |
|---|---|
| [`volume_difference`](ForceLoop.lean#L3884) | — |
| [`volume_monotone`](ForceLoop.lean#L3890) | [`weak_work`](ForceLoop.lean#L3729) · [`volume_difference`](ForceLoop.lean#L3884) |
| [`volume_growth`](ForceLoop.lean#L3903) | [`weak_gain`](ForceLoop.lean#L3738) · [`volume_difference`](ForceLoop.lean#L3884) |
| [`nonlinear_elements`](ForceLoop.lean#L3918) | [`cubic_coercive`](ForceLoop.lean#L3839) · [`cubic_growth`](ForceLoop.lean#L3851) · [`volume_monotone`](ForceLoop.lean#L3890) · [`volume_growth`](ForceLoop.lean#L3903) |

## Internal equilibrium and reactions

| Lean theorem | Direct inputs |
|---|---|
| [`harmonic_work`](ForceLoop.lean#L3940) | — |
| [`inexact_work`](ForceLoop.lean#L3947) | — |
| [`trace_strong`](ForceLoop.lean#L3957) | [`inexact_work`](ForceLoop.lean#L3947) |
| [`interior_growth`](ForceLoop.lean#L3964) | [`transferred_gain`](ForceLoop.lean#L3803) · [`harmonic_work`](ForceLoop.lean#L3940) |
| [`trace_growth`](ForceLoop.lean#L3981) | [`transferred_gain`](ForceLoop.lean#L3803) · [`interior_growth`](ForceLoop.lean#L3964) |
| [`interior_perturbation`](ForceLoop.lean#L3993) | — |

## Stability of the assembled response

| Lean theorem | Direct inputs |
|---|---|
| [`bounds_strong`](ForceLoop.lean#L4018) | [`inverse_bound`](ForceLoop.lean#L753) |
| [`two_sides`](ForceLoop.lean#L4021) | [`transferred_gain`](ForceLoop.lean#L3803) |
| [`residual_increment`](ForceLoop.lean#L4047) | — |
| [`step_interval`](ForceLoop.lean#L4065) | — |
| [`step_best`](ForceLoop.lean#L4070) | — |
| [`sector_step`](ForceLoop.lean#L4076) | — |
| [`strong_step`](ForceLoop.lean#L4084) | [`sector_step`](ForceLoop.lean#L4076) |
| [`strong_residual`](ForceLoop.lean#L4093) | [`strong_step`](ForceLoop.lean#L4084) |

## Physical residual checks and inexact fallback

| Lean theorem | Direct inputs |
|---|---|
| [`forcing_relative`](ForceLoop.lean#L4111) | — |
| [`signal_filter`](ForceLoop.lean#L4119) | — |
| [`certified_stop`](ForceLoop.lean#L4130) | [`root_distance`](ForceLoop.lean#L1885) |
| [`fallback_travel`](ForceLoop.lean#L4139) | — |
| [`fallback_decrease`](ForceLoop.lean#L4145) | [`strong_step`](ForceLoop.lean#L4084) |
| [`accepted_step`](ForceLoop.lean#L4167) | [`bounds_strong`](ForceLoop.lean#L4018) · [`signal_filter`](ForceLoop.lean#L4119) |
| [`guarded_convergence`](ForceLoop.lean#L4178) | [`interface_limit`](ForceLoop.lean#L1897) · [`bounds_strong`](ForceLoop.lean#L4018) · [`fallback_travel`](ForceLoop.lean#L4139) · [`fallback_decrease`](ForceLoop.lean#L4145) |

## Error in the inner solve and the change in reaction

| Lean theorem | Direct inputs |
|---|---|
| [`angle_pos`](ForceLoop.lean#L4226) | — |
| [`angle_identity`](ForceLoop.lean#L4230) | — |
| [`angle_sum`](ForceLoop.lean#L4233) | [`angle_identity`](ForceLoop.lean#L4230) |
| [`alignment_sign`](ForceLoop.lean#L4240) | [`angle_pos`](ForceLoop.lean#L4226) · [`angle_identity`](ForceLoop.lean#L4230) |
| [`forcing_norm`](ForceLoop.lean#L4248) | — |
| [`paired_upper`](ForceLoop.lean#L4254) | — |
| [`forcing_square`](ForceLoop.lean#L4261) | — |
| [`forcing_upper`](ForceLoop.lean#L4267) | [`forcing_square`](ForceLoop.lean#L4261) |
| [`paired_square`](ForceLoop.lean#L4272) | [`paired_upper`](ForceLoop.lean#L4254) · [`forcing_upper`](ForceLoop.lean#L4267) |

## Optimal damping for the two relative errors

| Lean theorem | Direct inputs |
|---|---|
| [`gain_sign`](ForceLoop.lean#L4287) | [`angle_pos`](ForceLoop.lean#L4226) |
| [`optimal_gain_lt`](ForceLoop.lean#L4291) | [`angle_sum`](ForceLoop.lean#L4233) · [`alignment_sign`](ForceLoop.lean#L4240) |
| [`optimal_step_pos`](ForceLoop.lean#L4296) | [`angle_pos`](ForceLoop.lean#L4226) · [`alignment_sign`](ForceLoop.lean#L4240) |
| [`optimal_identity`](ForceLoop.lean#L4300) | [`angle_identity`](ForceLoop.lean#L4230) · [`angle_sum`](ForceLoop.lean#L4233) |
| [`undamped_gain`](ForceLoop.lean#L4312) | [`forcing_norm`](ForceLoop.lean#L4248) · [`paired_upper`](ForceLoop.lean#L4254) |
| [`paired_optimum`](ForceLoop.lean#L4319) | [`angle_pos`](ForceLoop.lean#L4226) · [`paired_square`](ForceLoop.lean#L4272) · [`gain_sign`](ForceLoop.lean#L4287) · [`optimal_step_pos`](ForceLoop.lean#L4296) · [`optimal_identity`](ForceLoop.lean#L4300) · [`undamped_gain`](ForceLoop.lean#L4312) |

## An extremal pair of planar rotations

| Lean theorem | Direct inputs |
|---|---|
| [`turn_norm`](ForceLoop.lean#L4350) | [`angle_pos`](ForceLoop.lean#L4226) · [`angle_identity`](ForceLoop.lean#L4230) |
| [`turn_error`](ForceLoop.lean#L4357) | [`angle_identity`](ForceLoop.lean#L4230) |
| [`turn_action`](ForceLoop.lean#L4364) | [`turn_error`](ForceLoop.lean#L4357) |
| [`adverse_pair`](ForceLoop.lean#L4368) | [`turn_action`](ForceLoop.lean#L4364) |
| [`turn_product`](ForceLoop.lean#L4372) | — |
| [`adverse_square`](ForceLoop.lean#L4377) | [`angle_sum`](ForceLoop.lean#L4233) · [`turn_product`](ForceLoop.lean#L4372) |
| [`adverse_lower`](ForceLoop.lean#L4390) | [`adverse_pair`](ForceLoop.lean#L4368) · [`adverse_square`](ForceLoop.lean#L4377) |
| [`no_damping_rescue`](ForceLoop.lean#L4396) | [`angle_pos`](ForceLoop.lean#L4226) · [`angle_sum`](ForceLoop.lean#L4233) · [`alignment_sign`](ForceLoop.lean#L4240) · [`adverse_square`](ForceLoop.lean#L4377) |
| [`gain_exists_iff`](ForceLoop.lean#L4408) | [`gain_sign`](ForceLoop.lean#L4287) · [`optimal_gain_lt`](ForceLoop.lean#L4291) · [`optimal_step_pos`](ForceLoop.lean#L4296) · [`paired_optimum`](ForceLoop.lean#L4319) · [`adverse_pair`](ForceLoop.lean#L4368) · [`no_damping_rescue`](ForceLoop.lean#L4396) |
| [`unique_optimum`](ForceLoop.lean#L4420) | [`angle_pos`](ForceLoop.lean#L4226) · [`gain_sign`](ForceLoop.lean#L4287) · [`adverse_lower`](ForceLoop.lean#L4390) |

## The boundary step and its active direction

| Lean theorem | Direct inputs |
|---|---|
| [`edge_pos`](ForceLoop.lean#L4445) | — |
| [`edge_factor_left`](ForceLoop.lean#L4454) | — |
| [`edge_factor_right`](ForceLoop.lean#L4461) | — |
| [`edge_nonnegative`](ForceLoop.lean#L4470) | [`edge_factor_left`](ForceLoop.lean#L4454) · [`edge_factor_right`](ForceLoop.lean#L4461) |
| [`edge_contact`](ForceLoop.lean#L4486) | [`edge_factor_left`](ForceLoop.lean#L4454) · [`edge_factor_right`](ForceLoop.lean#L4461) |
| [`edge_room`](ForceLoop.lean#L4506) | [`edge_nonnegative`](ForceLoop.lean#L4470) |

## Uniform contraction below the boundary

| Lean theorem | Direct inputs |
|---|---|
| [`edge_gain`](ForceLoop.lean#L4531) | [`forcing_norm`](ForceLoop.lean#L4248) · [`paired_upper`](ForceLoop.lean#L4254) · [`forcing_upper`](ForceLoop.lean#L4267) · [`edge_pos`](ForceLoop.lean#L4445) · [`edge_nonnegative`](ForceLoop.lean#L4470) · [`edge_room`](ForceLoop.lean#L4506) |
| [`edge_lower_norm`](ForceLoop.lean#L4563) | [`forcing_norm`](ForceLoop.lean#L4248) |
| [`unit_drop`](ForceLoop.lean#L4569) | — |
| [`edge_strict`](ForceLoop.lean#L4575) | [`edge_pos`](ForceLoop.lean#L4445) · [`edge_gain`](ForceLoop.lean#L4531) · [`edge_lower_norm`](ForceLoop.lean#L4563) · [`unit_drop`](ForceLoop.lean#L4569) |

## Necessity at and above the boundary

| Lean theorem | Direct inputs |
|---|---|
| [`error_circle`](ForceLoop.lean#L4607) | — |
| [`contact_pair`](ForceLoop.lean#L4631) | [`forcing_square`](ForceLoop.lean#L4261) · [`edge_pos`](ForceLoop.lean#L4445) · [`edge_contact`](ForceLoop.lean#L4486) · [`edge_room`](ForceLoop.lean#L4506) · [`error_circle`](ForceLoop.lean#L4607) |
| [`beyond_edge`](ForceLoop.lean#L4668) | — |
| [`stable_interval`](ForceLoop.lean#L4682) | [`gain_exists_iff`](ForceLoop.lean#L4408) · [`edge_pos`](ForceLoop.lean#L4445) · [`edge_strict`](ForceLoop.lean#L4575) · [`contact_pair`](ForceLoop.lean#L4631) · [`beyond_edge`](ForceLoop.lean#L4668) |

## Recentering a learned response at a physical residual

| Lean theorem | Direct inputs |
|---|---|
| [`centered_offset`](ForceLoop.lean#L4713) | — |
| [`change_error`](ForceLoop.lean#L4718) | — |
| [`centered_two_errors`](ForceLoop.lean#L4725) | — |
| [`centered_decrease`](ForceLoop.lean#L4735) | [`centered_two_errors`](ForceLoop.lean#L4725) |
| [`centered_length`](ForceLoop.lean#L4740) | [`forcing_norm`](ForceLoop.lean#L4248) · [`centered_two_errors`](ForceLoop.lean#L4725) |
| [`centered_accept`](ForceLoop.lean#L4749) | [`centered_decrease`](ForceLoop.lean#L4735) · [`centered_length`](ForceLoop.lean#L4740) |
| [`centered_exact`](ForceLoop.lean#L4757) | — |
| [`recenter_run`](ForceLoop.lean#L4765) | [`interface_limit`](ForceLoop.lean#L1897) · [`centered_decrease`](ForceLoop.lean#L4735) · [`centered_length`](ForceLoop.lean#L4740) |

## Sharpness along an entire variable-step trajectory

| Lean theorem | Direct inputs |
|---|---|
| [`turning_change`](ForceLoop.lean#L4789) | [`angle_pos`](ForceLoop.lean#L4226) · [`turn_norm`](ForceLoop.lean#L4350) |
| [`turning_feedback`](ForceLoop.lean#L4795) | [`angle_pos`](ForceLoop.lean#L4226) · [`turn_norm`](ForceLoop.lean#L4350) · [`turn_action`](ForceLoop.lean#L4364) |
| [`turning_step_valid`](ForceLoop.lean#L4802) | [`turn_action`](ForceLoop.lean#L4364) · [`turning_change`](ForceLoop.lean#L4789) · [`turning_feedback`](ForceLoop.lean#L4795) |
| [`turning_run`](ForceLoop.lean#L4810) | [`no_damping_rescue`](ForceLoop.lean#L4396) · [`turning_step_valid`](ForceLoop.lean#L4802) |

## Physical potential and one inexact step

| Lean theorem | Direct inputs |
|---|---|
| [`drop_lower`](ForceLoop.lean#L4849) | — |
| [`drop_upper`](ForceLoop.lean#L4855) | — |
| [`energy_distance`](ForceLoop.lean#L4863) | [`drop_lower`](ForceLoop.lean#L4849) · [`drop_upper`](ForceLoop.lean#L4855) |
| [`trial_energy`](ForceLoop.lean#L4868) | — |
| [`trial_decrease`](ForceLoop.lean#L4875) | [`trial_energy`](ForceLoop.lean#L4868) |
| [`budget_square`](ForceLoop.lean#L4883) | — |

## Combined force errors at a candidate

| Lean theorem | Direct inputs |
|---|---|
| [`energy_factor_range`](ForceLoop.lean#L4897) | — |
| [`drop_step`](ForceLoop.lean#L4905) | [`drop_upper`](ForceLoop.lean#L4855) · [`trial_decrease`](ForceLoop.lean#L4875) · [`budget_square`](ForceLoop.lean#L4883) |
| [`physical_return`](ForceLoop.lean#L4916) | [`energy_distance`](ForceLoop.lean#L4863) |
| [`physical_certify`](ForceLoop.lean#L4925) | [`physical_return`](ForceLoop.lean#L4916) |
| [`measured_budget`](ForceLoop.lean#L4933) | — |

## A local energy sublevel invariant

| Lean theorem | Direct inputs |
|---|---|
| [`excess_decay`](ForceLoop.lean#L4963) | — |
| [`energy_bound`](ForceLoop.lean#L4976) | [`drop_lower`](ForceLoop.lean#L4849) · [`energy_factor_range`](ForceLoop.lean#L4897) · [`drop_step`](ForceLoop.lean#L4905) · [`excess_decay`](ForceLoop.lean#L4963) |
| [`eventual_size`](ForceLoop.lean#L4994) | [`energy_factor_range`](ForceLoop.lean#L4897) · [`energy_bound`](ForceLoop.lean#L4976) |
| [`exact_recovery`](ForceLoop.lean#L5010) | [`eventual_size`](ForceLoop.lean#L4994) |

## A pair of indistinguishable loads

| Lean theorem | Direct inputs |
|---|---|
| [`square_root`](ForceLoop.lean#L5028) | — |
| [`square_plane`](ForceLoop.lean#L5030) | — |
| [`square_lower`](ForceLoop.lean#L5036) | [`square_plane`](ForceLoop.lean#L5030) |
| [`square_upper`](ForceLoop.lean#L5041) | [`square_plane`](ForceLoop.lean#L5030) |
| [`hidden_load`](ForceLoop.lean#L5046) | — |
| [`radius_nonneg`](ForceLoop.lean#L5059) | — |
| [`radius_cost`](ForceLoop.lean#L5062) | — |
| [`shared_signal`](ForceLoop.lean#L5067) | [`hidden_load`](ForceLoop.lean#L5046) · [`radius_cost`](ForceLoop.lean#L5062) |
| [`shared_pair`](ForceLoop.lean#L5077) | [`radius_nonneg`](ForceLoop.lean#L5059) · [`shared_signal`](ForceLoop.lean#L5067) |
| [`two_centers`](ForceLoop.lean#L5085) | — |

## Exact radius for a solver using only predicted reactions

| Lean theorem | Direct inputs |
|---|---|
| [`oracle_attainable`](ForceLoop.lean#L5112) | [`eventual_size`](ForceLoop.lean#L4994) |
| [`oracle_lower`](ForceLoop.lean#L5122) | [`square_root`](ForceLoop.lean#L5028) · [`square_lower`](ForceLoop.lean#L5036) · [`square_upper`](ForceLoop.lean#L5041) · [`two_centers`](ForceLoop.lean#L5085) |
| [`oracle_necessary`](ForceLoop.lean#L5134) | [`radius_cost`](ForceLoop.lean#L5062) · [`shared_pair`](ForceLoop.lean#L5077) · [`oracle_lower`](ForceLoop.lean#L5122) |
| [`oracle_minimax`](ForceLoop.lean#L5148) | [`oracle_attainable`](ForceLoop.lean#L5112) · [`oracle_necessary`](ForceLoop.lean#L5134) |

## Exact radius at a nonzero stopping tolerance

| Lean theorem | Direct inputs |
|---|---|
| [`proxy_necessity`](ForceLoop.lean#L5167) | [`radius_nonneg`](ForceLoop.lean#L5059) · [`radius_cost`](ForceLoop.lean#L5062) · [`shared_pair`](ForceLoop.lean#L5077) |
| [`proxy_threshold`](ForceLoop.lean#L5181) | [`physical_certify`](ForceLoop.lean#L4925) · [`square_root`](ForceLoop.lean#L5028) · [`square_lower`](ForceLoop.lean#L5036) · [`proxy_necessity`](ForceLoop.lean#L5167) |

## Step sizes beyond the inverse smoothness bound

| Lean theorem | Direct inputs |
|---|---|
| [`scaled_estimate`](ForceLoop.lean#L5207) | — |
| [`short_path`](ForceLoop.lean#L5225) | — |
| [`scaled_path`](ForceLoop.lean#L5231) | [`scaled_estimate`](ForceLoop.lean#L5207) |
| [`scaled_range`](ForceLoop.lean#L5238) | — |
| [`long_path_bound`](ForceLoop.lean#L5243) | [`eventual_size`](ForceLoop.lean#L4994) · [`short_path`](ForceLoop.lean#L5225) · [`scaled_path`](ForceLoop.lean#L5231) · [`scaled_range`](ForceLoop.lean#L5238) |
| [`pure_relative`](ForceLoop.lean#L5254) | [`exact_recovery`](ForceLoop.lean#L5010) · [`short_path`](ForceLoop.lean#L5225) · [`long_path_bound`](ForceLoop.lean#L5243) |

## Exact interval for a pure relative force error

| Lean theorem | Direct inputs |
|---|---|
| [`sharp_step_test`](ForceLoop.lean#L5271) | [`square_root`](ForceLoop.lean#L5028) · [`square_lower`](ForceLoop.lean#L5036) · [`square_upper`](ForceLoop.lean#L5041) |
| [`pure_step_iff`](ForceLoop.lean#L5282) | [`square_root`](ForceLoop.lean#L5028) · [`square_lower`](ForceLoop.lean#L5036) · [`square_upper`](ForceLoop.lean#L5041) · [`pure_relative`](ForceLoop.lean#L5254) · [`sharp_step_test`](ForceLoop.lean#L5271) |

## Stored energy and quadrature

| Lean theorem | Direct inputs |
|---|---|
| [`density_identity`](ForceLoop.lean#L5317) | — |
| [`density_lower`](ForceLoop.lean#L5324) | [`density_identity`](ForceLoop.lean#L5317) |
| [`density_upper`](ForceLoop.lean#L5329) | [`squared_change`](ForceLoop.lean#L3845) · [`density_identity`](ForceLoop.lean#L5317) |
| [`integrate_work`](ForceLoop.lean#L5347) | [`weak_work`](ForceLoop.lean#L3729) |
| [`integrate_lower`](ForceLoop.lean#L5357) | [`integrate_work`](ForceLoop.lean#L5347) |
| [`integrate_upper`](ForceLoop.lean#L5369) | [`integrate_work`](ForceLoop.lean#L5347) |

## Two sides and elimination of free degrees of freedom

| Lean theorem | Direct inputs |
|---|---|
| [`condensed_lower`](ForceLoop.lean#L5392) | — |
| [`condensed_upper`](ForceLoop.lean#L5402) | — |
| [`equilibrium_minimal`](ForceLoop.lean#L5411) | — |
| [`joined_work`](ForceLoop.lean#L5427) | — |
| [`joined_lower`](ForceLoop.lean#L5436) | [`joined_work`](ForceLoop.lean#L5427) |
| [`joined_upper`](ForceLoop.lean#L5445) | [`joined_work`](ForceLoop.lean#L5427) |

## A local upper plane suffices

| Lean theorem | Direct inputs |
|---|---|
| [`edge_trial`](ForceLoop.lean#L5469) | — |
| [`level_gradient`](ForceLoop.lean#L5479) | [`drop_lower`](ForceLoop.lean#L4849) · [`edge_trial`](ForceLoop.lean#L5469) |
| [`step_in_ball`](ForceLoop.lean#L5495) | — |
| [`energy_run_of_local`](ForceLoop.lean#L5507) | [`level_gradient`](ForceLoop.lean#L5479) · [`step_in_ball`](ForceLoop.lean#L5495) |

## Condensation of heterogeneous nonlinear elements

| Lean theorem | Direct inputs |
|---|---|
| [`CubicMesh.loaded_work`](ForceLoop.lean#L5566) | [`integrate_work`](ForceLoop.lean#L5347) |
| [`CubicMesh.loaded_lower`](ForceLoop.lean#L5574) | [`density_lower`](ForceLoop.lean#L5324) · [`CubicMesh.loaded_work`](ForceLoop.lean#L5566) |
| [`CubicMesh.plane_lower`](ForceLoop.lean#L5582) | [`CubicMesh.loaded_lower`](ForceLoop.lean#L5574) |
| [`CubicMesh.physical_lower`](ForceLoop.lean#L5591) | [`CubicMesh.plane_lower`](ForceLoop.lean#L5582) |
| [`CubicMesh.minimum`](ForceLoop.lean#L5594) | [`CubicMesh.loaded_lower`](ForceLoop.lean#L5574) |

## Strain bounds on an invariant energy sublevel

| Lean theorem | Direct inputs |
|---|---|
| [`CubicMesh.state_strain`](ForceLoop.lean#L5619) | [`CubicMesh.plane_lower`](ForceLoop.lean#L5582) |
| [`CubicMesh.strain_pair`](ForceLoop.lean#L5644) | [`CubicMesh.state_strain`](ForceLoop.lean#L5619) |
| [`CubicMesh.physical_upper`](ForceLoop.lean#L5659) | [`density_upper`](ForceLoop.lean#L5329) · [`CubicMesh.loaded_work`](ForceLoop.lean#L5566) · [`CubicMesh.minimum`](ForceLoop.lean#L5594) · [`CubicMesh.strain_pair`](ForceLoop.lean#L5644) |

## From a learned stress field to convergence at equilibrium

| Lean theorem | Direct inputs |
|---|---|
| [`CubicMesh.stress_matches`](ForceLoop.lean#L5701) | — |
| [`CubicMesh.error_assembly`](ForceLoop.lean#L5704) | [`CubicMesh.stress_matches`](ForceLoop.lean#L5701) |
| [`CubicMesh.assembly_estimate`](ForceLoop.lean#L5712) | [`weak_gain`](ForceLoop.lean#L3738) · [`CubicMesh.error_assembly`](ForceLoop.lean#L5704) |
| [`CubicMesh.predicted_run`](ForceLoop.lean#L5728) | [`energy_run_of_local`](ForceLoop.lean#L5507) · [`CubicMesh.physical_lower`](ForceLoop.lean#L5591) · [`CubicMesh.physical_upper`](ForceLoop.lean#L5659) · [`CubicMesh.assembly_estimate`](ForceLoop.lean#L5712) |
| [`CubicMesh.stress_convergence`](ForceLoop.lean#L5741) | [`drop_lower`](ForceLoop.lean#L4849) · [`energy_bound`](ForceLoop.lean#L4976) · [`exact_recovery`](ForceLoop.lean#L5010) · [`CubicMesh.physical_lower`](ForceLoop.lean#L5591) · [`CubicMesh.predicted_run`](ForceLoop.lean#L5728) |

## All reactions in an error ball

| Lean theorem | Direct inputs |
|---|---|
| [`margin_pos`](ForceLoop.lean#L5765) | — |
| [`complete_ball`](ForceLoop.lean#L5777) | [`margin_pos`](ForceLoop.lean#L5765) |
| [`farthest`](ForceLoop.lean#L5787) | [`attain_ball`](ForceLoop.lean#L2492) |
| [`pass_sufficient`](ForceLoop.lean#L5805) | [`margin_pos`](ForceLoop.lean#L5765) · [`complete_ball`](ForceLoop.lean#L5777) |
| [`pass_exact`](ForceLoop.lean#L5815) | [`margin_pos`](ForceLoop.lean#L5765) · [`complete_ball`](ForceLoop.lean#L5777) · [`farthest`](ForceLoop.lean#L5787) · [`pass_sufficient`](ForceLoop.lean#L5805) |

## The scaled reference and the quadratic acceptance test

| Lean theorem | Direct inputs |
|---|---|
| [`centered_norm`](ForceLoop.lean#L5833) | [`margin_pos`](ForceLoop.lean#L5765) |
| [`center_pass`](ForceLoop.lean#L5837) | [`margin_pos`](ForceLoop.lean#L5765) · [`centered_norm`](ForceLoop.lean#L5833) |
| [`enough_data`](ForceLoop.lean#L5842) | [`margin_pos`](ForceLoop.lean#L5765) · [`centered_norm`](ForceLoop.lean#L5833) |
| [`enclosure_threshold`](ForceLoop.lean#L5851) | [`pass_sufficient`](ForceLoop.lean#L5805) · [`pass_exact`](ForceLoop.lean#L5815) · [`center_pass`](ForceLoop.lean#L5837) · [`enough_data`](ForceLoop.lean#L5842) |
| [`unscaled_threshold`](ForceLoop.lean#L5858) | [`pass_exact`](ForceLoop.lean#L5815) |
| [`share_quadratic`](ForceLoop.lean#L5872) | [`margin_pos`](ForceLoop.lean#L5765) |

## Largest admissible share of a proposal

| Lean theorem | Direct inputs |
|---|---|
| [`root_interval`](ForceLoop.lean#L5892) | — |
| [`stable_root`](ForceLoop.lean#L5904) | — |
| [`share_test`](ForceLoop.lean#L5917) | [`margin_pos`](ForceLoop.lean#L5765) · [`center_pass`](ForceLoop.lean#L5837) · [`share_quadratic`](ForceLoop.lean#L5872) · [`root_interval`](ForceLoop.lean#L5892) |
| [`safe_zero`](ForceLoop.lean#L5932) | [`center_pass`](ForceLoop.lean#L5837) · [`share_test`](ForceLoop.lean#L5917) |
| [`safe_maximum`](ForceLoop.lean#L5937) | [`pass_sufficient`](ForceLoop.lean#L5805) · [`pass_exact`](ForceLoop.lean#L5815) · [`share_test`](ForceLoop.lean#L5917) · [`safe_zero`](ForceLoop.lean#L5932) |
| [`applied_share`](ForceLoop.lean#L5947) | [`pass_sufficient`](ForceLoop.lean#L5805) · [`share_test`](ForceLoop.lean#L5917) · [`safe_zero`](ForceLoop.lean#L5932) |

## A physical safeguard independent of the proposal generator

| Lean theorem | Direct inputs |
|---|---|
| [`controlled_budget`](ForceLoop.lean#L5963) | [`applied_share`](ForceLoop.lean#L5947) |
| [`state_mix`](ForceLoop.lean#L5971) | — |
| [`controlled_run`](ForceLoop.lean#L5980) | [`drop_lower`](ForceLoop.lean#L4849) · [`energy_bound`](ForceLoop.lean#L4976) · [`exact_recovery`](ForceLoop.lean#L5010) · [`energy_run_of_local`](ForceLoop.lean#L5507) · [`controlled_budget`](ForceLoop.lean#L5963) |
| [`controlled_global`](ForceLoop.lean#L5999) | [`pure_relative`](ForceLoop.lean#L5254) · [`controlled_budget`](ForceLoop.lean#L5963) |

## Enclosures from interior residuals and secant estimates

| Lean theorem | Direct inputs |
|---|---|
| [`interior_enclosure`](ForceLoop.lean#L6024) | [`transferred_gain`](ForceLoop.lean#L3803) |
| [`refreshed_estimate`](ForceLoop.lean#L6041) | — |
| [`two_estimates`](ForceLoop.lean#L6048) | — |

## Convergence for a checked nonlinear hybrid iteration

| Lean theorem | Direct inputs |
|---|---|
| [`CubicMesh.controlled_coupling`](ForceLoop.lean#L6069) | [`CubicMesh.physical_lower`](ForceLoop.lean#L5591) · [`CubicMesh.physical_upper`](ForceLoop.lean#L5659) · [`controlled_run`](ForceLoop.lean#L5980) |

## Symmetric secants and bounds in the reference metric

| Lean theorem | Direct inputs |
|---|---|
| [`polarization_bound`](ForceLoop.lean#L6093) | — |
| [`quadratic_norm`](ForceLoop.lean#L6103) | [`polarization_bound`](ForceLoop.lean#L6093) |
| [`shifted_band`](ForceLoop.lean#L6116) | — |

## Sharp residual bounds for symmetric substructures

| Lean theorem | Direct inputs |
|---|---|
| [`sharp_sweep`](ForceLoop.lean#L6147) | [`quadratic_norm`](ForceLoop.lean#L6103) · [`shifted_band`](ForceLoop.lean#L6116) |
| [`secant_step`](ForceLoop.lean#L6161) | [`sharp_sweep`](ForceLoop.lean#L6147) |
| [`secant_residual`](ForceLoop.lean#L6168) | [`sharp_sweep`](ForceLoop.lean#L6147) |
| [`affine_remainder`](ForceLoop.lean#L6180) | — |
| [`reference_defect`](ForceLoop.lean#L6186) | [`quadratic_norm`](ForceLoop.lean#L6103) · [`shifted_band`](ForceLoop.lean#L6116) |
| [`reference_error`](ForceLoop.lean#L6193) | [`reference_defect`](ForceLoop.lean#L6186) |

## Choosing the anchor for a new proposal

| Lean theorem | Direct inputs |
|---|---|
| [`anchor_valid`](ForceLoop.lean#L6213) | — |
| [`reference_convergence`](ForceLoop.lean#L6227) | [`controlled_global`](ForceLoop.lean#L5999) · [`affine_remainder`](ForceLoop.lean#L6180) · [`reference_error`](ForceLoop.lean#L6193) · [`anchor_valid`](ForceLoop.lean#L6213) |

## Strict positive margins on the residual rows

| Lean theorem | Direct inputs |
|---|---|
| [`row_term`](ForceLoop.lean#L6260) | — |
| [`diagonal_margin`](ForceLoop.lean#L6267) | [`row_term`](ForceLoop.lean#L6260) |

## A rational certificate for positive definiteness

| Lean theorem | Direct inputs |
|---|---|
| [`factor_energy`](ForceLoop.lean#L6307) | — |
| [`rational_factor`](ForceLoop.lean#L6324) | [`diagonal_margin`](ForceLoop.lean#L6267) · [`factor_energy`](ForceLoop.lean#L6307) |

## Reference forms and pairwise tests

| Lean theorem | Direct inputs |
|---|---|
| [`ReferenceMix.cost_pos`](ForceLoop.lean#L6365) | — |
| [`ReferenceMix.cost_combo`](ForceLoop.lean#L6371) | — |
| [`ReferenceMix.strictly_negative`](ForceLoop.lean#L6379) | — |
| [`ReferenceMix.active_hull`](ForceLoop.lean#L6388) | [`ReferenceMix.strictly_negative`](ForceLoop.lean#L6379) |
| [`ReferenceMix.hull_bound`](ForceLoop.lean#L6397) | [`ReferenceMix.cost_combo`](ForceLoop.lean#L6371) |
| [`ReferenceMix.pair_necessary`](ForceLoop.lean#L6409) | [`ReferenceMix.cost_pos`](ForceLoop.lean#L6365) · [`ReferenceMix.cost_combo`](ForceLoop.lean#L6371) |

## Separation from the strictly negative orthant

| Lean theorem | Direct inputs |
|---|---|
| [`ReferenceMix.negative_convex`](ForceLoop.lean#L6436) | [`ReferenceMix.strictly_negative`](ForceLoop.lean#L6379) |
| [`ReferenceMix.negative_open`](ForceLoop.lean#L6441) | — |
| [`ReferenceMix.gap_convex`](ForceLoop.lean#L6446) | — |
| [`ReferenceMix.no_intersection`](ForceLoop.lean#L6456) | — |
| [`ReferenceMix.coefficients`](ForceLoop.lean#L6465) | — |
| [`ReferenceMix.separation_sign`](ForceLoop.lean#L6481) | — |

## Recovering the weights and step size

| Lean theorem | Direct inputs |
|---|---|
| [`ReferenceMix.support_weights`](ForceLoop.lean#L6518) | [`ReferenceMix.negative_convex`](ForceLoop.lean#L6436) · [`ReferenceMix.negative_open`](ForceLoop.lean#L6441) · [`ReferenceMix.gap_convex`](ForceLoop.lean#L6446) · [`ReferenceMix.no_intersection`](ForceLoop.lean#L6456) · [`ReferenceMix.coefficients`](ForceLoop.lean#L6465) · [`ReferenceMix.separation_sign`](ForceLoop.lean#L6481) |
| [`ReferenceMix.choose_step`](ForceLoop.lean#L6543) | [`ReferenceMix.cost_pos`](ForceLoop.lean#L6365) |
| [`ReferenceMix.blend_iff`](ForceLoop.lean#L6558) | [`ReferenceMix.active_hull`](ForceLoop.lean#L6388) · [`ReferenceMix.hull_bound`](ForceLoop.lean#L6397) · [`ReferenceMix.pair_necessary`](ForceLoop.lean#L6409) · [`ReferenceMix.support_weights`](ForceLoop.lean#L6518) · [`ReferenceMix.choose_step`](ForceLoop.lean#L6543) |

## Exact minimax bound for nonnegative mixtures

| Lean theorem | Direct inputs |
|---|---|
| [`ReferenceMix.pair_iff`](ForceLoop.lean#L6590) | — |
| [`ReferenceMix.prices_zero`](ForceLoop.lean#L6605) | — |
| [`ReferenceMix.prices_bounded`](ForceLoop.lean#L6611) | [`ReferenceMix.pair_iff`](ForceLoop.lean#L6590) |
| [`ReferenceMix.optimum_range`](ForceLoop.lean#L6617) | [`ReferenceMix.active_hull`](ForceLoop.lean#L6388) · [`ReferenceMix.prices_zero`](ForceLoop.lean#L6605) · [`ReferenceMix.prices_bounded`](ForceLoop.lean#L6611) |
| [`ReferenceMix.exact_criterion`](ForceLoop.lean#L6624) | [`ReferenceMix.active_hull`](ForceLoop.lean#L6388) · [`ReferenceMix.blend_iff`](ForceLoop.lean#L6558) · [`ReferenceMix.pair_iff`](ForceLoop.lean#L6590) · [`ReferenceMix.prices_zero`](ForceLoop.lean#L6605) · [`ReferenceMix.prices_bounded`](ForceLoop.lean#L6611) |
| [`ReferenceMix.best_mixture`](ForceLoop.lean#L6631) | [`ReferenceMix.exact_criterion`](ForceLoop.lean#L6624) |
| [`ReferenceMix.lower_pair`](ForceLoop.lean#L6638) | [`ReferenceMix.active_hull`](ForceLoop.lean#L6388) · [`ReferenceMix.prices_bounded`](ForceLoop.lean#L6611) |

## The best scale and its contraction factor

| Lean theorem | Direct inputs |
|---|---|
| [`ReferenceMix.rate_range`](ForceLoop.lean#L6663) | — |
| [`ReferenceMix.equal_peaks`](ForceLoop.lean#L6669) | — |
| [`ReferenceMix.best_scale`](ForceLoop.lean#L6675) | [`ReferenceMix.rate_range`](ForceLoop.lean#L6663) · [`ReferenceMix.equal_peaks`](ForceLoop.lean#L6669) |
| [`ReferenceMix.scale_necessary`](ForceLoop.lean#L6685) | — |
| [`ReferenceMix.two_sided`](ForceLoop.lean#L6693) | [`ReferenceMix.exact_criterion`](ForceLoop.lean#L6624) · [`ReferenceMix.lower_pair`](ForceLoop.lean#L6638) · [`ReferenceMix.rate_range`](ForceLoop.lean#L6663) · [`ReferenceMix.best_scale`](ForceLoop.lean#L6675) |
| [`ReferenceMix.sector_of_measurements`](ForceLoop.lean#L6707) | — |
| [`ReferenceMix.contraction`](ForceLoop.lean#L6722) | [`sharp_sweep`](ForceLoop.lean#L6147) · [`ReferenceMix.sector_of_measurements`](ForceLoop.lean#L6707) |

## Pairwise limits on interpolation

| Lean theorem | Direct inputs |
|---|---|
| [`ReferenceMix.cut_rule`](ForceLoop.lean#L6757) | — |
| [`ReferenceMix.segment_pos`](ForceLoop.lean#L6775) | — |
| [`ReferenceMix.cost_segment`](ForceLoop.lean#L6786) | — |
| [`ReferenceMix.cut_iff`](ForceLoop.lean#L6794) | [`ReferenceMix.cut_rule`](ForceLoop.lean#L6757) · [`ReferenceMix.cost_segment`](ForceLoop.lean#L6786) |
| [`ReferenceMix.blend_segment`](ForceLoop.lean#L6801) | [`ReferenceMix.choose_step`](ForceLoop.lean#L6543) · [`ReferenceMix.segment_pos`](ForceLoop.lean#L6775) · [`ReferenceMix.cut_iff`](ForceLoop.lean#L6794) |

## The admissible weight interval

| Lean theorem | Direct inputs |
|---|---|
| [`ReferenceMix.cut_bounds`](ForceLoop.lean#L6836) | [`ReferenceMix.blend_segment`](ForceLoop.lean#L6801) |
| [`ReferenceMix.weights_interval`](ForceLoop.lean#L6848) | [`ReferenceMix.blend_segment`](ForceLoop.lean#L6801) · [`ReferenceMix.cut_bounds`](ForceLoop.lean#L6836) |

## A three-state example where averaging matters

| Lean theorem | Direct inputs |
|---|---|
| [`ReferenceMix.both_cost`](ForceLoop.lean#L6886) | — |
| [`ReferenceMix.three_active`](ForceLoop.lean#L6891) | — |
| [`ReferenceMix.three_optimum`](ForceLoop.lean#L6901) | [`ReferenceMix.two_sided`](ForceLoop.lean#L6693) · [`ReferenceMix.both_cost`](ForceLoop.lean#L6886) · [`ReferenceMix.three_active`](ForceLoop.lean#L6891) |
| [`ReferenceMix.raw_pairs_insufficient`](ForceLoop.lean#L6927) | — |

## Two quadratic forms on a plane

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.linear_form`](ForceLoop.lean#L6950) | — |
| [`ScalarTest.combine_forms`](ForceLoop.lean#L6966) | — |
| [`ScalarTest.balance`](ForceLoop.lean#L6978) | — |
| [`ScalarTest.opposite_signs`](ForceLoop.lean#L6993) | [`ScalarTest.balance`](ForceLoop.lean#L6978) |

## Selection of a common weight

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.select_weight`](ForceLoop.lean#L7015) | [`ScalarTest.opposite_signs`](ForceLoop.lean#L6993) |
| [`ScalarTest.defect_eq`](ForceLoop.lean#L7056) | — |
| [`ScalarTest.defect_balanced`](ForceLoop.lean#L7061) | [`ScalarTest.defect_eq`](ForceLoop.lean#L7056) |
| [`ScalarTest.defect_sufficient`](ForceLoop.lean#L7072) | [`ScalarTest.defect_eq`](ForceLoop.lean#L7056) |

## The two quantifiers in a norm comparison

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.common_scalar`](ForceLoop.lean#L7090) | [`ScalarTest.combine_forms`](ForceLoop.lean#L6966) · [`ScalarTest.select_weight`](ForceLoop.lean#L7015) · [`ScalarTest.defect_balanced`](ForceLoop.lean#L7061) · [`ScalarTest.defect_sufficient`](ForceLoop.lean#L7072) |
| [`ScalarTest.every_scalar`](ForceLoop.lean#L7121) | [`ScalarTest.defect_eq`](ForceLoop.lean#L7056) |

## A scalar parameter in a matrix inequality

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.cost_iff`](ForceLoop.lean#L7179) | [`ScalarTest.linear_form`](ForceLoop.lean#L6950) · [`ScalarTest.common_scalar`](ForceLoop.lean#L7090) |
| [`ScalarTest.credit_iff`](ForceLoop.lean#L7194) | [`ScalarTest.every_scalar`](ForceLoop.lean#L7121) |
| [`ScalarTest.test_iff`](ForceLoop.lean#L7207) | [`ScalarTest.defect_sufficient`](ForceLoop.lean#L7072) · [`ScalarTest.cost_iff`](ForceLoop.lean#L7179) · [`ScalarTest.credit_iff`](ForceLoop.lean#L7194) |

## Matrix tests for the three field thresholds

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.field_test`](ForceLoop.lean#L7252) | [`budget_fields`](ForceLoop.lean#L3381) · [`ScalarTest.test_iff`](ForceLoop.lean#L7207) |
| [`ScalarTest.three_tests`](ForceLoop.lean#L7259) | [`budgets`](ForceLoop.lean#L3368) · [`ScalarTest.field_test`](ForceLoop.lean#L7252) |
| [`ScalarTest.two_witnesses`](ForceLoop.lean#L7274) | [`ScalarTest.linear_form`](ForceLoop.lean#L6950) · [`ScalarTest.combine_forms`](ForceLoop.lean#L6966) · [`ScalarTest.opposite_signs`](ForceLoop.lean#L6993) · [`ScalarTest.defect_balanced`](ForceLoop.lean#L7061) |

## Sine-squared nodes and crossing points

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.theta_pos`](ForceLoop.lean#L7331) | — |
| [`ScalarTest.end_angle`](ForceLoop.lean#L7335) | — |
| [`ScalarTest.cosine_pos`](ForceLoop.lean#L7339) | [`ScalarTest.theta_pos`](ForceLoop.lean#L7331) · [`ScalarTest.end_angle`](ForceLoop.lean#L7335) |
| [`ScalarTest.angle_mem`](ForceLoop.lean#L7347) | [`ScalarTest.theta_pos`](ForceLoop.lean#L7331) · [`ScalarTest.end_angle`](ForceLoop.lean#L7335) |
| [`ScalarTest.sin_sign`](ForceLoop.lean#L7353) | [`ScalarTest.theta_pos`](ForceLoop.lean#L7331) · [`ScalarTest.angle_mem`](ForceLoop.lean#L7347) |
| [`ScalarTest.node_lt`](ForceLoop.lean#L7358) | [`ScalarTest.theta_pos`](ForceLoop.lean#L7331) · [`ScalarTest.angle_mem`](ForceLoop.lean#L7347) · [`ScalarTest.sin_sign`](ForceLoop.lean#L7353) |
| [`ScalarTest.node_open`](ForceLoop.lean#L7364) | [`ScalarTest.end_angle`](ForceLoop.lean#L7335) · [`ScalarTest.node_lt`](ForceLoop.lean#L7358) |
| [`ScalarTest.crossing_other`](ForceLoop.lean#L7371) | [`ScalarTest.cosine_pos`](ForceLoop.lean#L7339) |
| [`ScalarTest.crossing_range`](ForceLoop.lean#L7381) | [`ScalarTest.cosine_pos`](ForceLoop.lean#L7339) · [`ScalarTest.angle_mem`](ForceLoop.lean#L7347) · [`ScalarTest.sin_sign`](ForceLoop.lean#L7353) · [`ScalarTest.crossing_other`](ForceLoop.lean#L7371) |
| [`ScalarTest.crossing_edges`](ForceLoop.lean#L7395) | [`ScalarTest.end_angle`](ForceLoop.lean#L7335) · [`ScalarTest.crossing_other`](ForceLoop.lean#L7371) |
| [`ScalarTest.crossing_identity`](ForceLoop.lean#L7402) | [`ScalarTest.cosine_pos`](ForceLoop.lean#L7339) · [`ScalarTest.crossing_other`](ForceLoop.lean#L7371) |

## Accuracy of a finite list of tests

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.first_cross`](ForceLoop.lean#L7427) | — |
| [`ScalarTest.inside`](ForceLoop.lean#L7443) | — |
| [`ScalarTest.certified_sample`](ForceLoop.lean#L7455) | — |
| [`ScalarTest.grid_cover`](ForceLoop.lean#L7474) | [`ScalarTest.crossing_edges`](ForceLoop.lean#L7395) · [`ScalarTest.crossing_identity`](ForceLoop.lean#L7402) · [`ScalarTest.first_cross`](ForceLoop.lean#L7427) · [`ScalarTest.inside`](ForceLoop.lean#L7443) |
| [`ScalarTest.split_nonnegative`](ForceLoop.lean#L7490) | — |
| [`ScalarTest.sample_upper`](ForceLoop.lean#L7498) | [`ScalarTest.node_open`](ForceLoop.lean#L7364) · [`ScalarTest.certified_sample`](ForceLoop.lean#L7455) · [`ScalarTest.grid_cover`](ForceLoop.lean#L7474) · [`ScalarTest.split_nonnegative`](ForceLoop.lean#L7490) |

## The best fixed list and a matching obstruction

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.missed_cell`](ForceLoop.lean#L7518) | [`ScalarTest.node_lt`](ForceLoop.lean#L7358) |
| [`ScalarTest.worst_triple`](ForceLoop.lean#L7542) | [`ScalarTest.cosine_pos`](ForceLoop.lean#L7339) · [`ScalarTest.crossing_range`](ForceLoop.lean#L7381) · [`ScalarTest.crossing_identity`](ForceLoop.lean#L7402) · [`ScalarTest.missed_cell`](ForceLoop.lean#L7518) |
| [`ScalarTest.optimal_grid`](ForceLoop.lean#L7555) | [`ScalarTest.cosine_pos`](ForceLoop.lean#L7339) · [`ScalarTest.node_open`](ForceLoop.lean#L7364) · [`ScalarTest.sample_upper`](ForceLoop.lean#L7498) · [`ScalarTest.worst_triple`](ForceLoop.lean#L7542) |

## A bound for the accepted field amplitude

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.finite_test`](ForceLoop.lean#L7584) | [`ScalarTest.test_iff`](ForceLoop.lean#L7207) · [`ScalarTest.cosine_pos`](ForceLoop.lean#L7339) · [`ScalarTest.node_open`](ForceLoop.lean#L7364) · [`ScalarTest.sample_upper`](ForceLoop.lean#L7498) |
| [`ScalarTest.finite_robust`](ForceLoop.lean#L7597) | [`ScalarTest.three_tests`](ForceLoop.lean#L7259) · [`ScalarTest.cosine_pos`](ForceLoop.lean#L7339) · [`ScalarTest.finite_test`](ForceLoop.lean#L7584) |
| [`ScalarTest.rate`](ForceLoop.lean#L7609) | — |
| [`ScalarTest.positive_triple`](ForceLoop.lean#L7617) | [`ScalarTest.cosine_pos`](ForceLoop.lean#L7339) · [`ScalarTest.worst_triple`](ForceLoop.lean#L7542) |

## An arithmetic check on rounded nodes

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.checked_grid`](ForceLoop.lean#L7657) | [`ScalarTest.first_cross`](ForceLoop.lean#L7427) · [`ScalarTest.inside`](ForceLoop.lean#L7443) · [`ScalarTest.certified_sample`](ForceLoop.lean#L7455) · [`ScalarTest.split_nonnegative`](ForceLoop.lean#L7490) |
| [`ScalarTest.checked_credit`](ForceLoop.lean#L7665) | [`ScalarTest.test_iff`](ForceLoop.lean#L7207) · [`ScalarTest.checked_grid`](ForceLoop.lean#L7657) |

## Existence of a nonlinear subdomain solve on a correction ball

| Lean theorem | Direct inputs |
|---|---|
| [`TraceBall.free_step`](ForceLoop.lean#L7695) | — |
| [`TraceBall.free_solution`](ForceLoop.lean#L7708) | [`unique_on`](ForceLoop.lean#L1878) · [`bounds_strong`](ForceLoop.lean#L4018) · [`strong_step`](ForceLoop.lean#L4084) · [`TraceBall.free_step`](ForceLoop.lean#L7695) |

## Implicit sensitivity and the effect of inexact elimination

| Lean theorem | Direct inputs |
|---|---|
| [`TraceBall.implicit_lift`](ForceLoop.lean#L7765) | [`TraceBall.free_solution`](ForceLoop.lean#L7708) |
| [`TraceBall.free_error`](ForceLoop.lean#L7780) | [`root_distance`](ForceLoop.lean#L1885) · [`bounds_strong`](ForceLoop.lean#L4018) |
| [`TraceBall.free_sensitivity`](ForceLoop.lean#L7789) | [`TraceBall.free_error`](ForceLoop.lean#L7780) |

## Contraction in an equivalent norm on the trace

| Lean theorem | Direct inputs |
|---|---|
| [`TraceBall.triangle`](ForceLoop.lean#L7825) | — |
| [`TraceBall.metric_continuous`](ForceLoop.lean#L7831) | [`TraceBall.triangle`](ForceLoop.lean#L7825) |
| [`TraceBall.radius`](ForceLoop.lean#L7837) | — |
| [`TraceBall.stable_of_secant`](ForceLoop.lean#L7840) | [`TraceBall.triangle`](ForceLoop.lean#L7825) · [`TraceBall.radius`](ForceLoop.lean#L7837) |
| [`TraceBall.invariant`](ForceLoop.lean#L7858) | [`TraceBall.triangle`](ForceLoop.lean#L7825) |
| [`TraceBall.orbit`](ForceLoop.lean#L7865) | [`TraceBall.invariant`](ForceLoop.lean#L7858) |
| [`TraceBall.shrink`](ForceLoop.lean#L7873) | [`TraceBall.orbit`](ForceLoop.lean#L7865) |

## Invariant trace ball and convergence to its unique fixed point

| Lean theorem | Direct inputs |
|---|---|
| [`TraceBall.continuous_step`](ForceLoop.lean#L7894) | — |
| [`TraceBall.fixed_bound`](ForceLoop.lean#L7908) | [`TraceBall.triangle`](ForceLoop.lean#L7825) |
| [`TraceBall.stable_convergence`](ForceLoop.lean#L7920) | [`TraceBall.metric_continuous`](ForceLoop.lean#L7831) · [`TraceBall.invariant`](ForceLoop.lean#L7858) · [`TraceBall.orbit`](ForceLoop.lean#L7865) · [`TraceBall.shrink`](ForceLoop.lean#L7873) · [`TraceBall.continuous_step`](ForceLoop.lean#L7894) · [`TraceBall.fixed_bound`](ForceLoop.lean#L7908) |

## Secant bounds through the lift and the learned response

| Lean theorem | Direct inputs |
|---|---|
| [`TraceBall.signal_bound`](ForceLoop.lean#L7990) | — |
| [`TraceBall.signal_sensitivity`](ForceLoop.lean#L7996) | [`TraceBall.free_sensitivity`](ForceLoop.lean#L7789) |
| [`TraceBall.map_bound`](ForceLoop.lean#L8006) | — |
| [`TraceBall.offset`](ForceLoop.lean#L8012) | [`TraceBall.free_sensitivity`](ForceLoop.lean#L7789) · [`TraceBall.signal_bound`](ForceLoop.lean#L7990) · [`TraceBall.map_bound`](ForceLoop.lean#L8006) |
| [`TraceBall.combined_secant`](ForceLoop.lean#L8028) | [`TraceBall.signal_bound`](ForceLoop.lean#L7990) · [`TraceBall.signal_sensitivity`](ForceLoop.lean#L7996) |

## Coupled convergence and a separate test of physical equilibrium

| Lean theorem | Direct inputs |
|---|---|
| [`TraceBall.full_exchange`](ForceLoop.lean#L8072) | [`TraceBall.implicit_lift`](ForceLoop.lean#L7765) · [`TraceBall.stable_of_secant`](ForceLoop.lean#L7840) · [`TraceBall.stable_convergence`](ForceLoop.lean#L7920) · [`TraceBall.offset`](ForceLoop.lean#L8012) · [`TraceBall.combined_secant`](ForceLoop.lean#L8028) |
| [`TraceBall.mismatch`](ForceLoop.lean#L8106) | — |
| [`TraceBall.checked_comparison`](ForceLoop.lean#L8117) | [`TraceBall.implicit_lift`](ForceLoop.lean#L7765) · [`TraceBall.free_error`](ForceLoop.lean#L7780) · [`TraceBall.mismatch`](ForceLoop.lean#L8106) |

## Paired nonlinear subdomain solves

| Lean theorem | Direct inputs |
|---|---|
| [`TraceBall.physical_side`](ForceLoop.lean#L8151) | [`TraceBall.implicit_lift`](ForceLoop.lean#L7765) · [`TraceBall.free_sensitivity`](ForceLoop.lean#L7789) · [`TraceBall.signal_sensitivity`](ForceLoop.lean#L7996) · [`TraceBall.map_bound`](ForceLoop.lean#L8006) |
| [`TraceBall.compose_sides`](ForceLoop.lean#L8178) | [`TraceBall.map_bound`](ForceLoop.lean#L8006) |
| [`TraceBall.paired_solution`](ForceLoop.lean#L8208) | [`TraceBall.stable_of_secant`](ForceLoop.lean#L7840) · [`TraceBall.stable_convergence`](ForceLoop.lean#L7920) · [`TraceBall.compose_sides`](ForceLoop.lean#L8178) |

## Root separation and perturbations of a stable exchange

| Lean theorem | Direct inputs |
|---|---|
| [`TraceBall.relative_distance`](ForceLoop.lean#L8243) | — |
| [`TraceBall.stay`](ForceLoop.lean#L8267) | [`TraceBall.triangle`](ForceLoop.lean#L7825) |
| [`TraceBall.forced_step`](ForceLoop.lean#L8281) | [`TraceBall.triangle`](ForceLoop.lean#L7825) |
| [`TraceBall.forced_path`](ForceLoop.lean#L8290) | [`propagation_le`](ForceLoop.lean#L1492) · [`TraceBall.forced_step`](ForceLoop.lean#L8281) |
| [`TraceBall.tail_bound`](ForceLoop.lean#L8298) | — |
| [`TraceBall.vanishing_tail`](ForceLoop.lean#L8309) | [`TraceBall.tail_bound`](ForceLoop.lean#L8298) |
| [`TraceBall.forced_convergence`](ForceLoop.lean#L8326) | [`TraceBall.stay`](ForceLoop.lean#L8267) · [`TraceBall.forced_step`](ForceLoop.lean#L8281) · [`TraceBall.vanishing_tail`](ForceLoop.lean#L8309) |

## Planar gradients and determinant control

| Lean theorem | Direct inputs |
|---|---|
| [`Plane.dot`](ForceLoop.lean#L8358) | — |
| [`Plane.cof_sq`](ForceLoop.lean#L8363) | [`Plane.dot`](ForceLoop.lean#L8358) |
| [`Plane.mixed`](ForceLoop.lean#L8371) | [`Plane.dot`](ForceLoop.lean#L8358) |
| [`Plane.self`](ForceLoop.lean#L8377) | [`Plane.mixed`](ForceLoop.lean#L8371) |
| [`Plane.minor_bound`](ForceLoop.lean#L8381) | [`Plane.cof_sq`](ForceLoop.lean#L8363) · [`Plane.self`](ForceLoop.lean#L8377) |
| [`Plane.cof_variation`](ForceLoop.lean#L8384) | — |
| [`Plane.determinant_line`](ForceLoop.lean#L8389) | [`Plane.mixed`](ForceLoop.lean#L8371) |
| [`Plane.determinant_shift`](ForceLoop.lean#L8395) | [`Plane.cof_sq`](ForceLoop.lean#L8363) · [`Plane.minor_bound`](ForceLoop.lean#L8381) · [`Plane.determinant_line`](ForceLoop.lean#L8389) |

## First and second variations of a compressible energy

| Lean theorem | Direct inputs |
|---|---|
| [`Plane.jacobian`](ForceLoop.lean#L8428) | [`Plane.self`](ForceLoop.lean#L8377) · [`Plane.cof_variation`](ForceLoop.lean#L8384) · [`Plane.determinant_line`](ForceLoop.lean#L8389) |
| [`Plane.quadratic_line`](ForceLoop.lean#L8438) | — |
| [`Plane.first_variation`](ForceLoop.lean#L8451) | [`Plane.jacobian`](ForceLoop.lean#L8428) · [`Plane.quadratic_line`](ForceLoop.lean#L8438) |
| [`Plane.pressure_derivative`](ForceLoop.lean#L8463) | — |
| [`Plane.second_variation`](ForceLoop.lean#L8473) | [`Plane.cof_variation`](ForceLoop.lean#L8384) · [`Plane.jacobian`](ForceLoop.lean#L8428) · [`Plane.pressure_derivative`](ForceLoop.lean#L8463) |

## Element coercivity and variation of the mixed tangent

| Lean theorem | Direct inputs |
|---|---|
| [`Plane.show_correction`](ForceLoop.lean#L8499) | — |
| [`Plane.minor_test`](ForceLoop.lean#L8505) | [`Plane.cof_sq`](ForceLoop.lean#L8363) |
| [`Plane.rank_test`](ForceLoop.lean#L8509) | [`Plane.minor_test`](ForceLoop.lean#L8505) |
| [`Plane.positive_test`](ForceLoop.lean#L8521) | [`Plane.show_correction`](ForceLoop.lean#L8499) · [`Plane.minor_test`](ForceLoop.lean#L8505) · [`Plane.rank_test`](ForceLoop.lean#L8509) |
| [`Plane.upper_test`](ForceLoop.lean#L8537) | [`Plane.show_correction`](ForceLoop.lean#L8499) · [`Plane.minor_test`](ForceLoop.lean#L8505) · [`Plane.rank_test`](ForceLoop.lean#L8509) |
| [`Plane.rank_change`](ForceLoop.lean#L8547) | [`Plane.mixed`](ForceLoop.lean#L8371) · [`Plane.minor_test`](ForceLoop.lean#L8505) |
| [`Plane.tangent_difference`](ForceLoop.lean#L8565) | [`Plane.show_correction`](ForceLoop.lean#L8499) · [`Plane.minor_test`](ForceLoop.lean#L8505) · [`Plane.rank_test`](ForceLoop.lean#L8509) · [`Plane.rank_change`](ForceLoop.lean#L8547) |

## Affine triangles and the cancellation of oriented edges

| Lean theorem | Direct inputs |
|---|---|
| [`Plane.shape_gradient`](ForceLoop.lean#L8603) | — |
| [`Plane.turn_bilinear`](ForceLoop.lean#L8607) | [`Plane.mixed`](ForceLoop.lean#L8371) |
| [`Plane.element_flux`](ForceLoop.lean#L8621) | [`Plane.shape_gradient`](ForceLoop.lean#L8603) · [`Plane.turn_bilinear`](ForceLoop.lean#L8607) |
| [`Plane.mesh_cancellation`](ForceLoop.lean#L8642) | [`Plane.element_flux`](ForceLoop.lean#L8621) |

## Patch tests and energy estimates for assembled tangents

| Lean theorem | Direct inputs |
|---|---|
| [`Plane.weighted_estimate`](ForceLoop.lean#L8684) | — |
| [`Plane.bounded_form`](ForceLoop.lean#L8702) | [`Plane.weighted_estimate`](ForceLoop.lean#L8684) |
| [`Plane.patch_factorization`](ForceLoop.lean#L8717) | — |
| [`Plane.patch_lower`](ForceLoop.lean#L8724) | [`Plane.positive_test`](ForceLoop.lean#L8521) |
| [`Plane.estimate_upper`](ForceLoop.lean#L8736) | [`Plane.upper_test`](ForceLoop.lean#L8537) · [`Plane.bounded_form`](ForceLoop.lean#L8702) |
| [`Plane.estimate_shift`](ForceLoop.lean#L8742) | [`Plane.tangent_difference`](ForceLoop.lean#L8565) · [`Plane.bounded_form`](ForceLoop.lean#L8702) |

## A mean value formula for the assembled weak residual

| Lean theorem | Direct inputs |
|---|---|
| [`Plane.cancel`](ForceLoop.lean#L8767) | — |
| [`Plane.virtual_secant`](ForceLoop.lean#L8774) | [`Plane.second_variation`](ForceLoop.lean#L8473) · [`Plane.cancel`](ForceLoop.lean#L8767) |
| [`Plane.weak_form`](ForceLoop.lean#L8824) | — |
| [`Plane.element_shift`](ForceLoop.lean#L8835) | — |
| [`Plane.chord`](ForceLoop.lean#L8842) | — |
| [`Plane.tested_secant`](ForceLoop.lean#L8852) | [`Plane.virtual_secant`](ForceLoop.lean#L8774) · [`Plane.weak_form`](ForceLoop.lean#L8824) · [`Plane.element_shift`](ForceLoop.lean#L8835) · [`Plane.chord`](ForceLoop.lean#L8842) |

## Coercivity on the full correction ball

| Lean theorem | Direct inputs |
|---|---|
| [`Plane.energy_norm`](ForceLoop.lean#L8897) | — |
| [`Plane.work_bounds`](ForceLoop.lean#L8901) | [`Plane.patch_lower`](ForceLoop.lean#L8724) · [`Plane.estimate_upper`](ForceLoop.lean#L8736) · [`Plane.estimate_shift`](ForceLoop.lean#L8742) · [`Plane.energy_norm`](ForceLoop.lean#L8897) |
| [`Plane.work_to_norm`](ForceLoop.lean#L8922) | — |
| [`Plane.free_operator`](ForceLoop.lean#L8928) | [`Plane.tested_secant`](ForceLoop.lean#L8852) · [`Plane.work_bounds`](ForceLoop.lean#L8901) · [`Plane.work_to_norm`](ForceLoop.lean#L8922) |

## Defect and variation of the prescribed lifting operator

| Lean theorem | Direct inputs |
|---|---|
| [`Plane.change_nonnegative`](ForceLoop.lean#L8975) | — |
| [`Plane.mixed_variation`](ForceLoop.lean#L8979) | [`Plane.tangent_difference`](ForceLoop.lean#L8565) · [`Plane.weighted_estimate`](ForceLoop.lean#L8684) · [`Plane.energy_norm`](ForceLoop.lean#L8897) · [`Plane.change_nonnegative`](ForceLoop.lean#L8975) |
| [`Plane.mixed_operator`](ForceLoop.lean#L8999) | [`Plane.tested_secant`](ForceLoop.lean#L8852) · [`Plane.work_to_norm`](ForceLoop.lean#L8922) · [`Plane.mixed_variation`](ForceLoop.lean#L8979) |
| [`Plane.free_certificate`](ForceLoop.lean#L9015) | [`Plane.free_operator`](ForceLoop.lean#L8928) · [`Plane.mixed_operator`](ForceLoop.lean#L8999) |

## Bounds for nodal observations along finite element paths

| Lean theorem | Direct inputs |
|---|---|
| [`Plane.pair_length`](ForceLoop.lean#L9039) | — |
| [`Plane.edge_work`](ForceLoop.lean#L9043) | [`Plane.dot`](ForceLoop.lean#L8358) · [`Plane.pair_length`](ForceLoop.lean#L9039) |
| [`Plane.path_sum`](ForceLoop.lean#L9050) | — |
| [`Plane.path_account`](ForceLoop.lean#L9070) | — |
| [`Plane.path_observation`](ForceLoop.lean#L9083) | [`Plane.edge_work`](ForceLoop.lean#L9043) · [`Plane.path_sum`](ForceLoop.lean#L9050) · [`Plane.path_account`](ForceLoop.lean#L9070) |

## Scalar activation and the slope of the hyperbolic tangent

| Lean theorem | Direct inputs |
|---|---|
| [`Layer.scalar_lipschitz`](ForceLoop.lean#L9121) | — |
| [`Layer.scalar_secant`](ForceLoop.lean#L9129) | — |
| [`Layer.tanh_derivative`](ForceLoop.lean#L9149) | — |
| [`Layer.tanh_bound`](ForceLoop.lean#L9157) | — |
| [`Layer.tanh_layer`](ForceLoop.lean#L9162) | [`Layer.scalar_lipschitz`](ForceLoop.lean#L9121) · [`Layer.tanh_derivative`](ForceLoop.lean#L9149) · [`Layer.tanh_bound`](ForceLoop.lean#L9157) |

## Activation estimates in the Euclidean norm

| Lean theorem | Direct inputs |
|---|---|
| [`Layer.coord`](ForceLoop.lean#L9194) | — |
| [`Layer.collect`](ForceLoop.lean#L9197) | — |
| [`Layer.apply_bound`](ForceLoop.lean#L9204) | [`Layer.scalar_lipschitz`](ForceLoop.lean#L9121) · [`Layer.collect`](ForceLoop.lean#L9197) |
| [`Layer.diagonal_bound`](ForceLoop.lean#L9208) | [`Layer.collect`](ForceLoop.lean#L9197) |
| [`Layer.activation_bound`](ForceLoop.lean#L9215) | [`Layer.scalar_secant`](ForceLoop.lean#L9129) · [`Layer.coord`](ForceLoop.lean#L9194) · [`Layer.collect`](ForceLoop.lean#L9197) |

## Nonlinear layers and fixed linear readouts

| Lean theorem | Direct inputs |
|---|---|
| [`Layer.input`](ForceLoop.lean#L9244) | — |
| [`Layer.affine`](ForceLoop.lean#L9250) | — |
| [`Layer.activate`](ForceLoop.lean#L9266) | [`Layer.apply_bound`](ForceLoop.lean#L9204) · [`Layer.diagonal_bound`](ForceLoop.lean#L9208) · [`Layer.activation_bound`](ForceLoop.lean#L9215) |
| [`Layer.tanh_step`](ForceLoop.lean#L9297) | [`Layer.tanh_layer`](ForceLoop.lean#L9162) · [`Layer.affine`](ForceLoop.lean#L9250) · [`Layer.activate`](ForceLoop.lean#L9266) |
| [`Layer.parallel`](ForceLoop.lean#L9304) | — |

## Lyapunov inequalities and Gram residuals

| Lean theorem | Direct inputs |
|---|---|
| [`TraceBall.metric_triangle`](ForceLoop.lean#L9328) | — |
| [`TraceBall.checked_metric`](ForceLoop.lean#L9351) | — |
| [`TraceBall.gram_check`](ForceLoop.lean#L9365) | — |
| [`TraceBall.transfer_gain`](ForceLoop.lean#L9375) | [`Plane.work_to_norm`](ForceLoop.lean#L8922) |

## Local equilibrium of a learned hyperelastic exchange

| Lean theorem | Direct inputs |
|---|---|
| [`Plane.learned_coupling`](ForceLoop.lean#L9406) | [`TraceBall.free_error`](ForceLoop.lean#L7780) · [`TraceBall.radius`](ForceLoop.lean#L7837) · [`TraceBall.full_exchange`](ForceLoop.lean#L8072) · [`Plane.free_certificate`](ForceLoop.lean#L9015) · [`TraceBall.checked_metric`](ForceLoop.lean#L9351) |

## A posteriori checks on a rational partition

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.corrected_test`](ForceLoop.lean#L9461) | — |
| [`ScalarTest.adaptive`](ForceLoop.lean#L9487) | [`ScalarTest.first_cross`](ForceLoop.lean#L7427) · [`ScalarTest.split_nonnegative`](ForceLoop.lean#L7490) · [`ScalarTest.corrected_test`](ForceLoop.lean#L9461) |
| [`ScalarTest.adaptive_credit`](ForceLoop.lean#L9496) | [`ScalarTest.test_iff`](ForceLoop.lean#L7207) · [`ScalarTest.adaptive`](ForceLoop.lean#L9487) |

## Spacing the tests for a known interval of gains

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.exists_angle`](ForceLoop.lean#L9527) | — |
| [`ScalarTest.weight_span`](ForceLoop.lean#L9547) | — |
| [`ScalarTest.phase_sin`](ForceLoop.lean#L9552) | [`ScalarTest.weight_span`](ForceLoop.lean#L9547) |
| [`ScalarTest.phase_bounds`](ForceLoop.lean#L9557) | [`ScalarTest.weight_span`](ForceLoop.lean#L9547) |
| [`ScalarTest.phase_mono`](ForceLoop.lean#L9566) | — |
| [`ScalarTest.phase_onto`](ForceLoop.lean#L9570) | — |
| [`ScalarTest.sample_open`](ForceLoop.lean#L9576) | — |

## Factorization of the scalar sampling loss

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.cosine_pair`](ForceLoop.lean#L9596) | — |
| [`ScalarTest.excess_identity`](ForceLoop.lean#L9607) | [`ScalarTest.phase_sin`](ForceLoop.lean#L9552) · [`ScalarTest.sample_open`](ForceLoop.lean#L9576) · [`ScalarTest.cosine_pair`](ForceLoop.lean#L9596) |
| [`ScalarTest.angle_sign`](ForceLoop.lean#L9614) | [`ScalarTest.phase_bounds`](ForceLoop.lean#L9557) · [`ScalarTest.sample_open`](ForceLoop.lean#L9576) |
| [`ScalarTest.covered`](ForceLoop.lean#L9626) | [`ScalarTest.excess_identity`](ForceLoop.lean#L9607) · [`ScalarTest.angle_sign`](ForceLoop.lean#L9614) |
| [`ScalarTest.uncovered`](ForceLoop.lean#L9634) | [`ScalarTest.excess_identity`](ForceLoop.lean#L9607) · [`ScalarTest.angle_sign`](ForceLoop.lean#L9614) |

## A covering list for a restricted range of splits

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.band_endpoint`](ForceLoop.lean#L9661) | — |
| [`ScalarTest.edge_next`](ForceLoop.lean#L9666) | — |
| [`ScalarTest.edge_sound`](ForceLoop.lean#L9671) | [`ScalarTest.band_endpoint`](ForceLoop.lean#L9661) |
| [`ScalarTest.band_node`](ForceLoop.lean#L9679) | [`ScalarTest.phase_bounds`](ForceLoop.lean#L9557) · [`ScalarTest.edge_next`](ForceLoop.lean#L9666) · [`ScalarTest.edge_sound`](ForceLoop.lean#L9671) |
| [`ScalarTest.band_quality`](ForceLoop.lean#L9708) | [`ScalarTest.first_cross`](ForceLoop.lean#L7427) · [`ScalarTest.certified_sample`](ForceLoop.lean#L7455) · [`ScalarTest.phase_mono`](ForceLoop.lean#L9566) · [`ScalarTest.covered`](ForceLoop.lean#L9626) · [`ScalarTest.band_endpoint`](ForceLoop.lean#L9661) · [`ScalarTest.edge_next`](ForceLoop.lean#L9666) · [`ScalarTest.band_node`](ForceLoop.lean#L9679) |

## Optimality for all triples in the interval

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.band_gap`](ForceLoop.lean#L9735) | — |
| [`ScalarTest.angle_cosine`](ForceLoop.lean#L9753) | — |
| [`ScalarTest.band_adversary`](ForceLoop.lean#L9756) | [`ScalarTest.phase_onto`](ForceLoop.lean#L9570) · [`ScalarTest.uncovered`](ForceLoop.lean#L9634) · [`ScalarTest.edge_sound`](ForceLoop.lean#L9671) · [`ScalarTest.band_gap`](ForceLoop.lean#L9735) · [`ScalarTest.angle_cosine`](ForceLoop.lean#L9753) |
| [`ScalarTest.spectral_grid`](ForceLoop.lean#L9768) | [`ScalarTest.band_node`](ForceLoop.lean#L9679) · [`ScalarTest.band_quality`](ForceLoop.lean#L9708) · [`ScalarTest.angle_cosine`](ForceLoop.lean#L9753) · [`ScalarTest.band_adversary`](ForceLoop.lean#L9756) |
| [`ScalarTest.unique_angle`](ForceLoop.lean#L9783) | [`ScalarTest.exists_angle`](ForceLoop.lean#L9527) · [`ScalarTest.spectral_grid`](ForceLoop.lean#L9768) |

## Strict improvement from spectral information

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.unrestricted_angle`](ForceLoop.lean#L9805) | [`ScalarTest.theta_pos`](ForceLoop.lean#L7331) · [`ScalarTest.end_angle`](ForceLoop.lean#L7335) |
| [`ScalarTest.band_improves`](ForceLoop.lean#L9815) | [`ScalarTest.end_angle`](ForceLoop.lean#L7335) · [`ScalarTest.weight_span`](ForceLoop.lean#L9547) · [`ScalarTest.phase_bounds`](ForceLoop.lean#L9557) · [`ScalarTest.phase_mono`](ForceLoop.lean#L9566) · [`ScalarTest.angle_cosine`](ForceLoop.lean#L9753) · [`ScalarTest.unrestricted_angle`](ForceLoop.lean#L9805) |
| [`ScalarTest.tight_split`](ForceLoop.lean#L9842) | — |
| [`ScalarTest.known_split`](ForceLoop.lean#L9850) | [`ScalarTest.tight_split`](ForceLoop.lean#L9842) |

## Consequences for the nonlinear compatibility threshold

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarTest.band_test`](ForceLoop.lean#L9891) | [`ScalarTest.test_iff`](ForceLoop.lean#L7207) · [`ScalarTest.band_node`](ForceLoop.lean#L9679) · [`ScalarTest.band_quality`](ForceLoop.lean#L9708) · [`ScalarTest.angle_cosine`](ForceLoop.lean#L9753) · [`ScalarTest.tight_split`](ForceLoop.lean#L9842) · [`ScalarTest.known_split`](ForceLoop.lean#L9850) |
| [`ScalarTest.band_robust`](ForceLoop.lean#L9915) | [`ScalarTest.three_tests`](ForceLoop.lean#L7259) · [`ScalarTest.angle_cosine`](ForceLoop.lean#L9753) · [`ScalarTest.band_test`](ForceLoop.lean#L9891) |
| [`ScalarTest.fixed_ratio`](ForceLoop.lean#L9929) | — |

## Two-sided tests for a stored reaction

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.measurement`](ForceLoop.lean#L9952) | — |
| [`Refresh.joint_test`](ForceLoop.lean#L9959) | [`Refresh.measurement`](ForceLoop.lean#L9952) |
| [`Refresh.reuse`](ForceLoop.lean#L9966) | — |
| [`Refresh.excluded`](ForceLoop.lean#L9976) | [`Refresh.measurement`](ForceLoop.lean#L9952) |
| [`Refresh.sharpen`](ForceLoop.lean#L9981) | — |

## A tangent estimate along one segment

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.segment_error`](ForceLoop.lean#L10005) | — |

## First-order reaction correction and secant histories

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.tangent_reuse`](ForceLoop.lean#L10056) | [`Refresh.sharpen`](ForceLoop.lean#L9981) · [`Refresh.segment_error`](ForceLoop.lean#L10005) |
| [`Refresh.retarget`](ForceLoop.lean#L10073) | — |
| [`Refresh.mixed_history`](ForceLoop.lean#L10079) | — |

## Largest admissible distance for a given residual allowance

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.positive_curvature`](ForceLoop.lean#L10098) | — |
| [`Refresh.distance_nonneg`](ForceLoop.lean#L10105) | [`Refresh.positive_curvature`](ForceLoop.lean#L10098) |
| [`Refresh.admissible`](ForceLoop.lean#L10111) | [`Refresh.positive_curvature`](ForceLoop.lean#L10098) |

## Aligned defects attain the force and displacement bounds

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.quadratic_derivative`](ForceLoop.lean#L10148) | — |
| [`Refresh.quadratic_tangent`](ForceLoop.lean#L10155) | — |
| [`Refresh.aligned`](ForceLoop.lean#L10162) | — |

## Error after one inner solve

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.compare`](ForceLoop.lean#L10199) | — |
| [`Refresh.step`](ForceLoop.lean#L10203) | [`Refresh.reuse`](ForceLoop.lean#L9966) · [`Refresh.compare`](ForceLoop.lean#L10199) |
| [`Refresh.tangent_step`](ForceLoop.lean#L10214) | [`Refresh.tangent_reuse`](ForceLoop.lean#L10056) · [`Refresh.retarget`](ForceLoop.lean#L10073) · [`Refresh.compare`](ForceLoop.lean#L10199) |

## Projection onto the region of validity

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.closest_exists`](ForceLoop.lean#L10242) | — |
| [`Refresh.centered_closest`](ForceLoop.lean#L10249) | — |
| [`Refresh.clip_change`](ForceLoop.lean#L10259) | [`best_change`](ForceLoop.lean#L2860) · [`Refresh.centered_closest`](ForceLoop.lean#L10249) |
| [`Refresh.normal_direction`](ForceLoop.lean#L10264) | — |

## The normal condition and the sharp center test

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.fixed_equation`](ForceLoop.lean#L10293) | [`Refresh.normal_direction`](ForceLoop.lean#L10264) |
| [`Refresh.missed_ball`](ForceLoop.lean#L10316) | — |

## Local solvability from an arbitrary inner start

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.projected_zero`](ForceLoop.lean#L10345) | [`unique_on`](ForceLoop.lean#L1878) · [`bounds_strong`](ForceLoop.lean#L4018) · [`strong_step`](ForceLoop.lean#L4084) · [`TraceBall.free_step`](ForceLoop.lean#L7695) · [`Refresh.closest_exists`](ForceLoop.lean#L10242) · [`Refresh.clip_change`](ForceLoop.lean#L10259) |
| [`Refresh.boundary_solve`](ForceLoop.lean#L10371) | [`Refresh.normal_direction`](ForceLoop.lean#L10264) · [`Refresh.projected_zero`](ForceLoop.lean#L10345) |
| [`Refresh.solve`](ForceLoop.lean#L10389) | [`Refresh.fixed_equation`](ForceLoop.lean#L10293) · [`Refresh.projected_zero`](ForceLoop.lean#L10345) |

## A common region for true and corrected equations

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.subtract`](ForceLoop.lean#L10410) | — |
| [`Refresh.translated`](ForceLoop.lean#L10426) | — |
| [`Refresh.physical`](ForceLoop.lean#L10431) | [`Refresh.solve`](ForceLoop.lean#L10389) · [`Refresh.subtract`](ForceLoop.lean#L10410) |
| [`Refresh.next`](ForceLoop.lean#L10441) | [`Refresh.reuse`](ForceLoop.lean#L9966) · [`Refresh.solve`](ForceLoop.lean#L10389) · [`Refresh.translated`](ForceLoop.lean#L10426) |

## Amplification under changing growth and defect bounds

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.progress`](ForceLoop.lean#L10479) | [`Refresh.step`](ForceLoop.lean#L10203) |
| [`Refresh.transport`](ForceLoop.lean#L10488) | [`propagation_le`](ForceLoop.lean#L1492) · [`Refresh.progress`](ForceLoop.lean#L10479) |
| [`Refresh.accuracy_limit`](ForceLoop.lean#L10496) | [`TraceBall.vanishing_tail`](ForceLoop.lean#L8309) · [`Refresh.progress`](ForceLoop.lean#L10479) |

## Error floors and finite reaction budgets

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.allowance`](ForceLoop.lean#L10523) | — |
| [`Refresh.error_floor`](ForceLoop.lean#L10530) | [`TraceBall.tail_bound`](ForceLoop.lean#L8298) · [`Refresh.progress`](ForceLoop.lean#L10479) · [`Refresh.allowance`](ForceLoop.lean#L10523) |
| [`Refresh.finite_budget`](ForceLoop.lean#L10546) | — |
| [`Refresh.call_budget`](ForceLoop.lean#L10554) | — |

## Repeated correction on an invariant ball

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.trajectory`](ForceLoop.lean#L10576) | [`Refresh.next`](ForceLoop.lean#L10441) |
| [`Refresh.repeated`](ForceLoop.lean#L10598) | [`bounds_strong`](ForceLoop.lean#L4018) · [`Refresh.physical`](ForceLoop.lean#L10431) · [`Refresh.accuracy_limit`](ForceLoop.lean#L10496) · [`Refresh.trajectory`](ForceLoop.lean#L10576) |

## Motion allowed by a prescribed reduction

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.radius_identity`](ForceLoop.lean#L10639) | — |
| [`Refresh.radius_pos`](ForceLoop.lean#L10642) | — |
| [`Refresh.variation_mono`](ForceLoop.lean#L10645) | — |
| [`Refresh.room`](ForceLoop.lean#L10652) | [`Refresh.radius_identity`](ForceLoop.lean#L10639) · [`Refresh.radius_pos`](ForceLoop.lean#L10642) |

## The boundary sign of a corrected response

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.secant_flip`](ForceLoop.lean#L10683) | — |
| [`Refresh.pass`](ForceLoop.lean#L10691) | [`Refresh.variation_mono`](ForceLoop.lean#L10645) |
| [`Refresh.boundary`](ForceLoop.lean#L10708) | — |

## A guarantee for every admitted inner residual

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.sufficient`](ForceLoop.lean#L10746) | [`Refresh.boundary_solve`](ForceLoop.lean#L10371) · [`Refresh.subtract`](ForceLoop.lean#L10410) · [`Refresh.translated`](ForceLoop.lean#L10426) · [`Refresh.radius_identity`](ForceLoop.lean#L10639) · [`Refresh.radius_pos`](ForceLoop.lean#L10642) · [`Refresh.room`](ForceLoop.lean#L10652) · [`Refresh.secant_flip`](ForceLoop.lean#L10683) · [`Refresh.pass`](ForceLoop.lean#L10691) · [`Refresh.boundary`](ForceLoop.lean#L10708) |
| [`Refresh.required_response`](ForceLoop.lean#L10763) | — |

## An opposing quadratic discrepancy

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.scalar_defect`](ForceLoop.lean#L10783) | — |
| [`Refresh.line_bound`](ForceLoop.lean#L10787) | — |
| [`Refresh.adverse_model`](ForceLoop.lean#L10795) | [`Refresh.scalar_defect`](ForceLoop.lean#L10783) · [`Refresh.line_bound`](ForceLoop.lean#L10787) |

## A necessary bound on the real line

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.scaled_variation`](ForceLoop.lean#L10832) | — |
| [`Refresh.adverse_necessary`](ForceLoop.lean#L10841) | [`Refresh.radius_identity`](ForceLoop.lean#L10639) · [`Refresh.radius_pos`](ForceLoop.lean#L10642) · [`Refresh.scaled_variation`](ForceLoop.lean#L10832) |

## Exact uniform condition from a measured center

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.exact_reduction`](ForceLoop.lean#L10884) | [`Refresh.sufficient`](ForceLoop.lean#L10746) · [`Refresh.required_response`](ForceLoop.lean#L10763) · [`Refresh.adverse_model`](ForceLoop.lean#L10795) · [`Refresh.adverse_necessary`](ForceLoop.lean#L10841) |

## Measurements of the physical residual

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.signal_bound`](ForceLoop.lean#L10919) | — |
| [`Refresh.radius_restrict`](ForceLoop.lean#L10923) | — |
| [`Refresh.adverse_data`](ForceLoop.lean#L10929) | [`Refresh.adverse_model`](ForceLoop.lean#L10795) |

## From a local derivative estimate to radial and secant bounds

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.corrected_shift`](ForceLoop.lean#L10952) | — |
| [`Refresh.shifted_value`](ForceLoop.lean#L10958) | — |
| [`Refresh.tangent_bounds`](ForceLoop.lean#L10965) | [`Refresh.segment_error`](ForceLoop.lean#L10005) · [`Refresh.corrected_shift`](ForceLoop.lean#L10952) |

## Projected solutions for a prescribed residual

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.checked_center`](ForceLoop.lean#L11010) | — |
| [`Refresh.residual_level`](ForceLoop.lean#L11014) | [`Refresh.variation_mono`](ForceLoop.lean#L10645) |
| [`Refresh.in_ball`](ForceLoop.lean#L11022) | [`Refresh.boundary_solve`](ForceLoop.lean#L10371) · [`Refresh.subtract`](ForceLoop.lean#L10410) · [`Refresh.translated`](ForceLoop.lean#L10426) · [`Refresh.secant_flip`](ForceLoop.lean#L10683) · [`Refresh.boundary`](ForceLoop.lean#L10708) · [`Refresh.signal_bound`](ForceLoop.lean#L10919) · [`Refresh.checked_center`](ForceLoop.lean#L11010) |
| [`Refresh.certified_physical`](ForceLoop.lean#L11034) | [`Refresh.radius_identity`](ForceLoop.lean#L10639) · [`Refresh.radius_pos`](ForceLoop.lean#L10642) · [`Refresh.room`](ForceLoop.lean#L10652) · [`Refresh.residual_level`](ForceLoop.lean#L11014) · [`Refresh.in_ball`](ForceLoop.lean#L11022) |

## Scaling a discrepancy to split two tolerances

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.blend_defect`](ForceLoop.lean#L11066) | — |
| [`Refresh.blend_norm`](ForceLoop.lean#L11070) | [`Refresh.blend_defect`](ForceLoop.lean#L11066) |
| [`Refresh.scaled`](ForceLoop.lean#L11075) | [`Refresh.blend_defect`](ForceLoop.lean#L11066) · [`Refresh.blend_norm`](ForceLoop.lean#L11070) |
| [`Refresh.root_levels`](ForceLoop.lean#L11089) | — |

## A collinear construction before equilibrium

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.near_target`](ForceLoop.lean#L11122) | [`Refresh.solve`](ForceLoop.lean#L10389) · [`Refresh.translated`](ForceLoop.lean#L10426) · [`Refresh.residual_level`](ForceLoop.lean#L11014) |

## A scaled equation beyond equilibrium

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.far_target`](ForceLoop.lean#L11157) | [`Refresh.residual_level`](ForceLoop.lean#L11014) · [`Refresh.in_ball`](ForceLoop.lean#L11022) · [`Refresh.scaled`](ForceLoop.lean#L11075) · [`Refresh.root_levels`](ForceLoop.lean#L11089) |

## Existence and attainment of every residual direction

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.feasible_point`](ForceLoop.lean#L11207) | [`Refresh.radius_restrict`](ForceLoop.lean#L10923) · [`Refresh.near_target`](ForceLoop.lean#L11122) · [`Refresh.far_target`](ForceLoop.lean#L11157) |
| [`Refresh.no_point`](ForceLoop.lean#L11223) | — |
| [`Refresh.exact_feasibility`](ForceLoop.lean#L11238) | [`Refresh.adverse_data`](ForceLoop.lean#L10929) · [`Refresh.feasible_point`](ForceLoop.lean#L11207) · [`Refresh.no_point`](ForceLoop.lean#L11223) |
| [`Refresh.exact_direction`](ForceLoop.lean#L11252) | [`Refresh.required_response`](ForceLoop.lean#L10763) · [`Refresh.adverse_necessary`](ForceLoop.lean#L10841) · [`Refresh.adverse_data`](ForceLoop.lean#L10929) · [`Refresh.certified_physical`](ForceLoop.lean#L11034) |

## Evaluation at the constrained maximum

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.best_mem`](ForceLoop.lean#L11286) | — |
| [`Refresh.better`](ForceLoop.lean#L11295) | — |
| [`Refresh.feasible_iff`](ForceLoop.lean#L11329) | [`Refresh.best_mem`](ForceLoop.lean#L11286) · [`Refresh.better`](ForceLoop.lean#L11295) |

## The smallest and largest admissible tolerances

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.test_budget`](ForceLoop.lean#L11363) | — |
| [`Refresh.feasible_minimum`](ForceLoop.lean#L11367) | [`Refresh.feasible_iff`](ForceLoop.lean#L11329) |
| [`Refresh.same_at_zero`](ForceLoop.lean#L11373) | [`Refresh.radius_identity`](ForceLoop.lean#L10639) · [`Refresh.adverse_necessary`](ForceLoop.lean#L10841) · [`Refresh.adverse_data`](ForceLoop.lean#L10929) · [`Refresh.feasible_point`](ForceLoop.lean#L11207) |
| [`Refresh.alternatives`](ForceLoop.lean#L11389) | [`Refresh.test_budget`](ForceLoop.lean#L11363) · [`Refresh.feasible_minimum`](ForceLoop.lean#L11367) · [`Refresh.same_at_zero`](ForceLoop.lean#L11373) |

## Uncertain physical measurements

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.variation_convex`](ForceLoop.lean#L11408) | — |
| [`Refresh.feasible_convex`](ForceLoop.lean#L11414) | [`Refresh.variation_convex`](ForceLoop.lean#L11408) |
| [`Refresh.test_convex`](ForceLoop.lean#L11426) | [`Refresh.variation_convex`](ForceLoop.lean#L11408) |
| [`Refresh.endpoints`](ForceLoop.lean#L11437) | — |
| [`Refresh.endpoint_tests`](ForceLoop.lean#L11455) | [`Refresh.feasible_convex`](ForceLoop.lean#L11414) · [`Refresh.test_convex`](ForceLoop.lean#L11426) · [`Refresh.endpoints`](ForceLoop.lean#L11437) |

## The signal interval at positive curvature

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.polynomial`](ForceLoop.lean#L11479) | — |
| [`Refresh.window_iff`](ForceLoop.lean#L11490) | — |
| [`Refresh.window`](ForceLoop.lean#L11510) | [`Refresh.polynomial`](ForceLoop.lean#L11479) · [`Refresh.window_iff`](ForceLoop.lean#L11490) |
| [`Refresh.flat`](ForceLoop.lean#L11519) | [`Refresh.polynomial`](ForceLoop.lean#L11479) |

## A reduction test using only measured data and local constants

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.data_from_derivative`](ForceLoop.lean#L11537) | [`Refresh.shifted_value`](ForceLoop.lean#L10958) · [`Refresh.tangent_bounds`](ForceLoop.lean#L10965) |
| [`Refresh.measured_reduction`](ForceLoop.lean#L11548) | [`Refresh.radius_pos`](ForceLoop.lean#L10642) · [`Refresh.sufficient`](ForceLoop.lean#L10746) · [`Refresh.shifted_value`](ForceLoop.lean#L10958) · [`Refresh.tangent_bounds`](ForceLoop.lean#L10965) |

## Certified reuse, calibrated solves and physical fallback

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.switch`](ForceLoop.lean#L11587) | [`accepted_step`](ForceLoop.lean#L4167) |
| [`Refresh.policy_convergence`](ForceLoop.lean#L11599) | [`guarded_convergence`](ForceLoop.lean#L4178) · [`Refresh.switch`](ForceLoop.lean#L11587) |

## Quadratic decrease with variable accuracy

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.prefactor_pos`](ForceLoop.lean#L11628) | — |
| [`Refresh.radius_le`](ForceLoop.lean#L11632) | — |
| [`Refresh.quadratic_test`](ForceLoop.lean#L11637) | [`Refresh.radius_pos`](ForceLoop.lean#L10642) · [`Refresh.prefactor_pos`](ForceLoop.lean#L11628) · [`Refresh.radius_le`](ForceLoop.lean#L11632) |
| [`Refresh.quadratic_certified`](ForceLoop.lean#L11652) | [`Refresh.certified_physical`](ForceLoop.lean#L11034) · [`Refresh.prefactor_pos`](ForceLoop.lean#L11628) · [`Refresh.quadratic_test`](ForceLoop.lean#L11637) |

## Finite stopping of the projected inner iteration

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.finite_inner`](ForceLoop.lean#L11680) | — |
| [`Refresh.finite_corrected`](ForceLoop.lean#L11695) | [`Refresh.subtract`](ForceLoop.lean#L10410) · [`Refresh.secant_flip`](ForceLoop.lean#L10683) · [`Refresh.finite_inner`](ForceLoop.lean#L11680) |

## A remaining travel allowance

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.covers`](ForceLoop.lean#L11728) | — |
| [`Refresh.maintain`](ForceLoop.lean#L11739) | — |
| [`Refresh.double_power`](ForceLoop.lean#L11753) | — |

## Tracking all admissible returns

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.return_bounds`](ForceLoop.lean#L11785) | [`Refresh.radius_le`](ForceLoop.lean#L11632) |
| [`Refresh.controlled`](ForceLoop.lean#L11793) | [`Refresh.maintain`](ForceLoop.lean#L11739) · [`Refresh.return_bounds`](ForceLoop.lean#L11785) |
| [`Refresh.quadratic_path`](ForceLoop.lean#L11812) | [`interface_limit`](ForceLoop.lean#L1897) · [`bounds_strong`](ForceLoop.lean#L4018) · [`Refresh.double_power`](ForceLoop.lean#L11753) · [`Refresh.controlled`](ForceLoop.lean#L11793) |

## Certification at every visited center

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.local_calibration`](ForceLoop.lean#L11865) | [`Refresh.radius_pos`](ForceLoop.lean#L10642) · [`Refresh.data_from_derivative`](ForceLoop.lean#L11537) · [`Refresh.prefactor_pos`](ForceLoop.lean#L11628) · [`Refresh.radius_le`](ForceLoop.lean#L11632) · [`Refresh.quadratic_certified`](ForceLoop.lean#L11652) · [`Refresh.covers`](ForceLoop.lean#L11728) |

## Existence of an acceptable next step

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.step_return`](ForceLoop.lean#L11910) | [`Refresh.local_calibration`](ForceLoop.lean#L11865) |
| [`Refresh.step_available`](ForceLoop.lean#L11921) | [`Refresh.finite_corrected`](ForceLoop.lean#L11695) · [`Refresh.local_calibration`](ForceLoop.lean#L11865) |

## A physical limit and quadratic residual convergence

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.run_exists`](ForceLoop.lean#L11957) | [`Refresh.prefactor_pos`](ForceLoop.lean#L11628) · [`Refresh.maintain`](ForceLoop.lean#L11739) · [`Refresh.return_bounds`](ForceLoop.lean#L11785) · [`Refresh.step_return`](ForceLoop.lean#L11910) · [`Refresh.step_available`](ForceLoop.lean#L11921) |
| [`Refresh.adaptive_convergence`](ForceLoop.lean#L11982) | [`Refresh.prefactor_pos`](ForceLoop.lean#L11628) · [`Refresh.quadratic_path`](ForceLoop.lean#L11812) · [`Refresh.step_return`](ForceLoop.lean#L11910) · [`Refresh.run_exists`](ForceLoop.lean#L11957) |

## Two nonlinear bar elements

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.Bar.expression`](ForceLoop.lean#L12016) | — |
| [`Refresh.Bar.interface`](ForceLoop.lean#L12022) | [`Refresh.Bar.expression`](ForceLoop.lean#L12016) |
| [`Refresh.Bar.parameters`](ForceLoop.lean#L12029) | — |
| [`Refresh.Bar.response`](ForceLoop.lean#L12035) | [`cubic_coercive`](ForceLoop.lean#L3839) · [`cubic_growth`](ForceLoop.lean#L3851) |

## Tangent calibration from symmetric samples

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.Bar.discrepancy`](ForceLoop.lean#L12061) | — |
| [`Refresh.Bar.symmetric`](ForceLoop.lean#L12066) | — |
| [`Refresh.Bar.slope_bound`](ForceLoop.lean#L12072) | — |
| [`Refresh.Bar.cancels`](ForceLoop.lean#L12080) | — |

## A convergent family with unrestricted affine bias

| Lean theorem | Direct inputs |
|---|---|
| [`Refresh.Bar.setting`](ForceLoop.lean#L12099) | [`Refresh.quadratic_derivative`](ForceLoop.lean#L10148) · [`Refresh.Bar.response`](ForceLoop.lean#L12035) · [`Refresh.Bar.discrepancy`](ForceLoop.lean#L12061) · [`Refresh.Bar.slope_bound`](ForceLoop.lean#L12072) |
| [`Refresh.Bar.bar_cost`](ForceLoop.lean#L12119) | — |
| [`Refresh.Bar.physical_path`](ForceLoop.lean#L12122) | [`Refresh.adaptive_convergence`](ForceLoop.lean#L11982) · [`Refresh.Bar.expression`](ForceLoop.lean#L12016) · [`Refresh.Bar.setting`](ForceLoop.lean#L12099) · [`Refresh.Bar.bar_cost`](ForceLoop.lean#L12119) |

## Stored reaction discrepancies and their derivatives

| Lean theorem | Direct inputs |
|---|---|
| [`History.taylor`](ForceLoop.lean#L12159) | [`Refresh.segment_error`](ForceLoop.lean#L10005) |
| [`History.combine`](ForceLoop.lean#L12176) | — |
| [`History.estimate`](ForceLoop.lean#L12181) | — |
| [`History.blend_sub`](ForceLoop.lean#L12189) | — |

## Signed weights and imperfect reproduction

| Lean theorem | Direct inputs |
|---|---|
| [`History.at_center`](ForceLoop.lean#L12212) | [`History.taylor`](ForceLoop.lean#L12159) · [`History.combine`](ForceLoop.lean#L12176) · [`History.estimate`](ForceLoop.lean#L12181) · [`History.blend_sub`](ForceLoop.lean#L12189) |
| [`History.signed`](ForceLoop.lean#L12223) | [`History.taylor`](ForceLoop.lean#L12159) · [`History.at_center`](ForceLoop.lean#L12212) |
| [`History.affine_error`](ForceLoop.lean#L12235) | [`History.signed`](ForceLoop.lean#L12223) |

## Derivative of the squared distance

| Lean theorem | Direct inputs |
|---|---|
| [`History.half_derivative`](ForceLoop.lean#L12256) | — |

## Smooth extremal vector functions

| Lean theorem | Direct inputs |
|---|---|
| [`History.slope_bound`](ForceLoop.lean#L12283) | — |
| [`History.smooth_bowl`](ForceLoop.lean#L12296) | [`History.half_derivative`](ForceLoop.lean#L12256) · [`History.slope_bound`](ForceLoop.lean#L12283) |

## Interpolating fixed data within the noise allowances

| Lean theorem | Direct inputs |
|---|---|
| [`History.exact_blend`](ForceLoop.lean#L12330) | [`History.combine`](ForceLoop.lean#L12176) |
| [`History.blend_shift`](ForceLoop.lean#L12336) | — |
| [`History.spread_nonneg`](ForceLoop.lean#L12341) | — |
| [`History.interpolation_witness`](ForceLoop.lean#L12348) | [`History.smooth_bowl`](ForceLoop.lean#L12296) · [`History.exact_blend`](ForceLoop.lean#L12330) · [`History.blend_shift`](ForceLoop.lean#L12336) |

## The exact set of physical residuals

| Lean theorem | Direct inputs |
|---|---|
| [`History.radial_representation`](ForceLoop.lean#L12386) | — |
| [`History.data_ball`](ForceLoop.lean#L12396) | [`History.affine_error`](ForceLoop.lean#L12235) · [`History.spread_nonneg`](ForceLoop.lean#L12341) · [`History.interpolation_witness`](ForceLoop.lean#L12348) · [`History.radial_representation`](ForceLoop.lean#L12386) |
| [`History.corrected_ball`](ForceLoop.lean#L12407) | [`History.data_ball`](ForceLoop.lean#L12396) |

## Admitting a step after several measurements

| Lean theorem | Direct inputs |
|---|---|
| [`History.reliable_iff`](ForceLoop.lean#L12437) | [`History.corrected_ball`](ForceLoop.lean#L12407) |
| [`History.possible_repair`](ForceLoop.lean#L12451) | [`enclosure_threshold`](ForceLoop.lean#L5851) · [`History.spread_nonneg`](ForceLoop.lean#L12341) · [`History.reliable_iff`](ForceLoop.lean#L12437) |
| [`History.best_share`](ForceLoop.lean#L12458) | [`safe_maximum`](ForceLoop.lean#L5937) · [`History.spread_nonneg`](ForceLoop.lean#L12341) · [`History.reliable_iff`](ForceLoop.lean#L12437) |
| [`History.worst_residual`](ForceLoop.lean#L12468) | [`farthest`](ForceLoop.lean#L5787) · [`History.spread_nonneg`](ForceLoop.lean#L12341) · [`History.corrected_ball`](ForceLoop.lean#L12407) |

## A missed displacement direction

| Lean theorem | Direct inputs |
|---|---|
| [`History.invisible_direction`](ForceLoop.lean#L12501) | — |

## The center of a signed Taylor estimate

| Lean theorem | Direct inputs |
|---|---|
| [`History.moment`](ForceLoop.lean#L12539) | — |
| [`History.expand_cost`](ForceLoop.lean#L12544) | — |
| [`History.unique_center`](ForceLoop.lean#L12557) | [`History.moment`](ForceLoop.lean#L12539) · [`History.expand_cost`](ForceLoop.lean#L12544) |
| [`History.minimize_cost`](ForceLoop.lean#L12565) | [`History.unique_center`](ForceLoop.lean#L12557) |

## Projection and extension of smooth responses

| Lean theorem | Direct inputs |
|---|---|
| [`History.compose`](ForceLoop.lean#L12590) | — |
| [`History.scalar_lift`](ForceLoop.lean#L12600) | — |
| [`History.norming`](ForceLoop.lean#L12615) | — |

## Individually bounded observation noise

| Lean theorem | Direct inputs |
|---|---|
| [`History.orient_product`](ForceLoop.lean#L12647) | — |
| [`History.orient_size`](ForceLoop.lean#L12653) | — |
| [`History.project`](ForceLoop.lean#L12660) | [`History.estimate`](ForceLoop.lean#L12181) · [`History.blend_sub`](ForceLoop.lean#L12189) · [`History.compose`](ForceLoop.lean#L12590) |
| [`History.lift_data`](ForceLoop.lean#L12677) | [`History.exact_blend`](ForceLoop.lean#L12330) · [`History.blend_shift`](ForceLoop.lean#L12336) · [`History.scalar_lift`](ForceLoop.lean#L12600) · [`History.orient_product`](ForceLoop.lean#L12647) · [`History.orient_size`](ForceLoop.lean#L12653) |

## Reduction to scalar interpolation for every sign pattern

| Lean theorem | Direct inputs |
|---|---|
| [`History.scalar_criterion`](ForceLoop.lean#L12713) | [`History.radial_representation`](ForceLoop.lean#L12386) · [`History.norming`](ForceLoop.lean#L12615) · [`History.project`](ForceLoop.lean#L12660) · [`History.lift_data`](ForceLoop.lean#L12677) |
| [`History.outer_bound`](ForceLoop.lean#L12728) | [`History.affine_error`](ForceLoop.lean#L12235) |
| [`History.sign_curvature`](ForceLoop.lean#L12737) | [`History.smooth_bowl`](ForceLoop.lean#L12296) |

## Sharp extrapolation with one positive coefficient

| Lean theorem | Direct inputs |
|---|---|
| [`History.attained_cost`](ForceLoop.lean#L12759) | [`History.radial_representation`](ForceLoop.lean#L12386) · [`History.lift_data`](ForceLoop.lean#L12677) · [`History.outer_bound`](ForceLoop.lean#L12728) |
| [`History.cone_error`](ForceLoop.lean#L12772) | [`History.sign_curvature`](ForceLoop.lean#L12737) · [`History.attained_cost`](ForceLoop.lean#L12759) |
| [`History.inside_error`](ForceLoop.lean#L12789) | [`History.data_ball`](ForceLoop.lean#L12396) |

## Two distinct states along a line

| Lean theorem | Direct inputs |
|---|---|
| [`History.distinct_fit`](ForceLoop.lean#L12815) | — |
| [`History.line_sum`](ForceLoop.lean#L12834) | — |
| [`History.left_distance`](ForceLoop.lean#L12837) | — |
| [`History.right_distance`](ForceLoop.lean#L12844) | — |
| [`History.secant_radius`](ForceLoop.lean#L12855) | [`History.left_distance`](ForceLoop.lean#L12837) · [`History.right_distance`](ForceLoop.lean#L12844) |

## The exact two-state error at every signed parameter

| Lean theorem | Direct inputs |
|---|---|
| [`History.secant_ball`](ForceLoop.lean#L12878) | [`History.cone_error`](ForceLoop.lean#L12772) · [`History.inside_error`](ForceLoop.lean#L12789) · [`History.distinct_fit`](ForceLoop.lean#L12815) · [`History.line_sum`](ForceLoop.lean#L12834) · [`History.left_distance`](ForceLoop.lean#L12837) · [`History.right_distance`](ForceLoop.lean#L12844) · [`History.secant_radius`](ForceLoop.lean#L12855) |

## Calibration from a secant of the reaction discrepancy

| Lean theorem | Direct inputs |
|---|---|
| [`Secant.distinct`](ForceLoop.lean#L12954) | — |
| [`Secant.correction_error`](ForceLoop.lean#L12958) | [`History.secant_ball`](ForceLoop.lean#L12878) |
| [`Secant.regular`](ForceLoop.lean#L12980) | — |

## Residual estimates in a prescribed interval

| Lean theorem | Direct inputs |
|---|---|
| [`Secant.lower_gain`](ForceLoop.lean#L13003) | — |
| [`Secant.factor_nonneg`](ForceLoop.lean#L13011) | — |
| [`Secant.refund`](ForceLoop.lean#L13019) | — |
| [`Secant.local_gap`](ForceLoop.lean#L13027) | [`Secant.distinct`](ForceLoop.lean#L12954) · [`Secant.correction_error`](ForceLoop.lean#L12958) · [`Secant.lower_gain`](ForceLoop.lean#L13003) |
| [`Secant.local_reduction`](ForceLoop.lean#L13039) | [`Secant.refund`](ForceLoop.lean#L13019) |
| [`Secant.endpoint`](ForceLoop.lean#L13050) | [`Secant.refund`](ForceLoop.lean#L13019) |

## Existence and accuracy of all local returns

| Lean theorem | Direct inputs |
|---|---|
| [`Secant.bracket`](ForceLoop.lean#L13080) | [`Secant.local_gap`](ForceLoop.lean#L13027) · [`Secant.endpoint`](ForceLoop.lean#L13050) |
| [`Secant.guarantee`](ForceLoop.lean#L13101) | [`Secant.regular`](ForceLoop.lean#L12980) · [`Secant.local_gap`](ForceLoop.lean#L13027) · [`Secant.local_reduction`](ForceLoop.lean#L13039) · [`Secant.bracket`](ForceLoop.lean#L13080) |

## A contact law with excess compression stiffness

| Lean theorem | Direct inputs |
|---|---|
| [`Secant.physical`](ForceLoop.lean#L13134) | — |
| [`Secant.bent_model`](ForceLoop.lean#L13145) | [`History.sign_curvature`](ForceLoop.lean#L12737) |
| [`Secant.corrected_bend`](ForceLoop.lean#L13151) | — |
| [`Secant.old_reading`](ForceLoop.lean#L13157) | — |
| [`Secant.left_reading`](ForceLoop.lean#L13162) | [`Secant.corrected_bend`](ForceLoop.lean#L13151) |

## Sharpness under two fixed reaction magnitudes

| Lean theorem | Direct inputs |
|---|---|
| [`Secant.rejected`](ForceLoop.lean#L13186) | [`Secant.physical`](ForceLoop.lean#L13134) · [`Secant.bent_model`](ForceLoop.lean#L13145) · [`Secant.old_reading`](ForceLoop.lean#L13157) · [`Secant.left_reading`](ForceLoop.lean#L13162) |
| [`Secant.exact_budget`](ForceLoop.lean#L13206) | [`Secant.guarantee`](ForceLoop.lean#L13101) · [`Secant.rejected`](ForceLoop.lean#L13186) |

## The critical derivative variation and nested intervals

| Lean theorem | Direct inputs |
|---|---|
| [`Secant.sharp_curvature`](ForceLoop.lean#L13231) | [`Secant.exact_budget`](ForceLoop.lean#L13206) |
| [`Secant.nested`](ForceLoop.lean#L13245) | — |

## Finite recovery by bisection

| Lean theorem | Direct inputs |
|---|---|
| [`Secant.finite`](ForceLoop.lean#L13277) | [`Secant.nested`](ForceLoop.lean#L13245) |
| [`Secant.bisection`](ForceLoop.lean#L13295) | [`Secant.regular`](ForceLoop.lean#L12980) · [`Secant.bracket`](ForceLoop.lean#L13080) · [`Secant.guarantee`](ForceLoop.lean#L13101) · [`Secant.finite`](ForceLoop.lean#L13277) |

## Product of successive physical residuals

| Lean theorem | Direct inputs |
|---|---|
| [`Secant.productive`](ForceLoop.lean#L13329) | [`Secant.factor_nonneg`](ForceLoop.lean#L13011) |
| [`Secant.affordable`](ForceLoop.lean#L13340) | [`Secant.productive`](ForceLoop.lean#L13329) |
| [`Secant.product_return`](ForceLoop.lean#L13346) | [`Secant.factor_nonneg`](ForceLoop.lean#L13011) · [`Secant.local_gap`](ForceLoop.lean#L13027) · [`Secant.local_reduction`](ForceLoop.lean#L13039) · [`Secant.productive`](ForceLoop.lean#L13329) · [`Secant.affordable`](ForceLoop.lean#L13340) |

## One new physical evaluation per accepted step

| Lean theorem | Direct inputs |
|---|---|
| [`Secant.rate_pos`](ForceLoop.lean#L13395) | — |
| [`Secant.step_data`](ForceLoop.lean#L13403) | — |
| [`Secant.step_exists`](ForceLoop.lean#L13412) | [`Secant.bisection`](ForceLoop.lean#L13295) · [`Secant.affordable`](ForceLoop.lean#L13340) · [`Secant.step_data`](ForceLoop.lean#L13403) |
| [`Secant.next`](ForceLoop.lean#L13422) | [`Secant.product_return`](ForceLoop.lean#L13346) · [`Secant.rate_pos`](ForceLoop.lean#L13395) · [`Secant.step_data`](ForceLoop.lean#L13403) |

## Existence and invariance of the calibrated path

| Lean theorem | Direct inputs |
|---|---|
| [`Secant.path_exists`](ForceLoop.lean#L13455) | [`Secant.step_exists`](ForceLoop.lean#L13412) · [`Secant.next`](ForceLoop.lean#L13422) |
| [`Secant.trajectory`](ForceLoop.lean#L13479) | [`Secant.next`](ForceLoop.lean#L13422) |
| [`Secant.decay`](ForceLoop.lean#L13488) | [`Secant.trajectory`](ForceLoop.lean#L13479) |

## Convergence to the unique physical root

| Lean theorem | Direct inputs |
|---|---|
| [`Secant.unique_equilibrium`](ForceLoop.lean#L13512) | [`Secant.lower_gain`](ForceLoop.lean#L13003) |
| [`Secant.solution`](ForceLoop.lean#L13530) | [`Secant.lower_gain`](ForceLoop.lean#L13003) · [`Secant.decay`](ForceLoop.lean#L13488) |

## A Fibonacci exponent for successive accepted states

| Lean theorem | Direct inputs |
|---|---|
| [`Secant.fibonacci`](ForceLoop.lean#L13562) | [`Secant.rate_pos`](ForceLoop.lean#L13395) · [`Secant.trajectory`](ForceLoop.lean#L13479) |
| [`Secant.calibrated_convergence`](ForceLoop.lean#L13581) | [`Secant.lower_gain`](ForceLoop.lean#L13003) · [`Secant.rate_pos`](ForceLoop.lean#L13395) · [`Secant.path_exists`](ForceLoop.lean#L13455) · [`Secant.unique_equilibrium`](ForceLoop.lean#L13512) · [`Secant.solution`](ForceLoop.lean#L13530) · [`Secant.fibonacci`](ForceLoop.lean#L13562) |

## Virtual work and equilibrium in two elements in series

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.virtual_work`](ForceLoop.lean#L13617) | — |
| [`SeriesBar.trace_strong`](ForceLoop.lean#L13629) | — |
| [`SeriesBar.trace_increases`](ForceLoop.lean#L13637) | [`SeriesBar.trace_strong`](ForceLoop.lean#L13629) |
| [`SeriesBar.prescribed`](ForceLoop.lean#L13641) | [`Secant.unique_equilibrium`](ForceLoop.lean#L13512) · [`SeriesBar.trace_strong`](ForceLoop.lean#L13629) |
| [`SeriesBar.solve_trace`](ForceLoop.lean#L13651) | [`SeriesBar.prescribed`](ForceLoop.lean#L13641) |
| [`SeriesBar.solve_value`](ForceLoop.lean#L13653) | [`SeriesBar.trace_increases`](ForceLoop.lean#L13637) · [`SeriesBar.solve_trace`](ForceLoop.lean#L13651) |
| [`SeriesBar.solve_order`](ForceLoop.lean#L13655) | [`SeriesBar.trace_increases`](ForceLoop.lean#L13637) · [`SeriesBar.solve_trace`](ForceLoop.lean#L13651) |
| [`SeriesBar.solve_lip`](ForceLoop.lean#L13658) | [`Secant.lower_gain`](ForceLoop.lean#L13003) · [`SeriesBar.trace_strong`](ForceLoop.lean#L13629) · [`SeriesBar.solve_trace`](ForceLoop.lean#L13651) |
| [`SeriesBar.solve_continuous`](ForceLoop.lean#L13661) | [`SeriesBar.solve_lip`](ForceLoop.lean#L13658) |

## Condensation and the minimum of the full energy

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.physical_strong`](ForceLoop.lean#L13682) | [`SeriesBar.solve_lip`](ForceLoop.lean#L13658) · [`SeriesBar.solve_continuous`](ForceLoop.lean#L13661) |
| [`SeriesBar.physical_upper`](ForceLoop.lean#L13693) | [`SeriesBar.solve_order`](ForceLoop.lean#L13655) · [`SeriesBar.physical_strong`](ForceLoop.lean#L13682) |
| [`SeriesBar.equilibrium`](ForceLoop.lean#L13706) | [`SeriesBar.solve_value`](ForceLoop.lean#L13653) |
| [`SeriesBar.only_pair`](ForceLoop.lean#L13712) | [`Secant.lower_gain`](ForceLoop.lean#L13003) · [`SeriesBar.trace_increases`](ForceLoop.lean#L13637) · [`SeriesBar.solve_trace`](ForceLoop.lean#L13651) · [`SeriesBar.solve_value`](ForceLoop.lean#L13653) · [`SeriesBar.physical_strong`](ForceLoop.lean#L13682) · [`SeriesBar.equilibrium`](ForceLoop.lean#L13706) |
| [`SeriesBar.energy_gap`](ForceLoop.lean#L13728) | — |
| [`SeriesBar.only_minimizer`](ForceLoop.lean#L13735) | [`SeriesBar.energy_gap`](ForceLoop.lean#L13728) |

## A supervised local operator with a square feature

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.trace_factored`](ForceLoop.lean#L13779) | — |
| [`SeriesBar.trace_zero`](ForceLoop.lean#L13781) | — |
| [`SeriesBar.chord_identity`](ForceLoop.lean#L13783) | — |
| [`SeriesBar.output_square`](ForceLoop.lean#L13787) | — |
| [`SeriesBar.b_positive`](ForceLoop.lean#L13793) | — |
| [`SeriesBar.chord_pos`](ForceLoop.lean#L13795) | [`SeriesBar.b_positive`](ForceLoop.lean#L13793) |
| [`SeriesBar.size_pos`](ForceLoop.lean#L13801) | [`SeriesBar.chord_pos`](ForceLoop.lean#L13795) |
| [`SeriesBar.curve_pos`](ForceLoop.lean#L13806) | [`SeriesBar.b_positive`](ForceLoop.lean#L13793) · [`SeriesBar.size_pos`](ForceLoop.lean#L13801) |
| [`SeriesBar.slope_pos`](ForceLoop.lean#L13809) | [`SeriesBar.trace_increases`](ForceLoop.lean#L13637) · [`SeriesBar.trace_zero`](ForceLoop.lean#L13781) · [`SeriesBar.curve_pos`](ForceLoop.lean#L13806) |
| [`SeriesBar.slope_small`](ForceLoop.lean#L13813) | [`SeriesBar.trace_factored`](ForceLoop.lean#L13779) · [`SeriesBar.chord_pos`](ForceLoop.lean#L13795) |
| [`SeriesBar.second_slope`](ForceLoop.lean#L13825) | [`SeriesBar.chord_identity`](ForceLoop.lean#L13783) · [`SeriesBar.chord_pos`](ForceLoop.lean#L13795) |

## The unique minimum of the training loss

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.at_sample`](ForceLoop.lean#L13847) | [`SeriesBar.trace_factored`](ForceLoop.lean#L13779) |
| [`SeriesBar.training_values`](ForceLoop.lean#L13854) | [`SeriesBar.trace_zero`](ForceLoop.lean#L13781) · [`SeriesBar.second_slope`](ForceLoop.lean#L13825) · [`SeriesBar.at_sample`](ForceLoop.lean#L13847) |
| [`SeriesBar.fit_unique`](ForceLoop.lean#L13859) | [`SeriesBar.trace_increases`](ForceLoop.lean#L13637) · [`SeriesBar.trace_zero`](ForceLoop.lean#L13781) · [`SeriesBar.training_values`](ForceLoop.lean#L13854) |
| [`SeriesBar.unique_fit`](ForceLoop.lean#L13877) | [`SeriesBar.training_values`](ForceLoop.lean#L13854) · [`SeriesBar.fit_unique`](ForceLoop.lean#L13859) |

## Assembly and factorization of the error

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.assembly`](ForceLoop.lean#L13911) | — |
| [`SeriesBar.proxy_form`](ForceLoop.lean#L13915) | — |
| [`SeriesBar.defect_product`](ForceLoop.lean#L13920) | [`SeriesBar.solve_value`](ForceLoop.lean#L13653) · [`SeriesBar.size_pos`](ForceLoop.lean#L13801) |
| [`SeriesBar.alignment`](ForceLoop.lean#L13933) | [`SeriesBar.equilibrium`](ForceLoop.lean#L13706) · [`SeriesBar.size_pos`](ForceLoop.lean#L13801) · [`SeriesBar.assembly`](ForceLoop.lean#L13911) · [`SeriesBar.defect_product`](ForceLoop.lean#L13920) |
| [`SeriesBar.root_error`](ForceLoop.lean#L13939) | [`SeriesBar.equilibrium`](ForceLoop.lean#L13706) · [`SeriesBar.assembly`](ForceLoop.lean#L13911) · [`SeriesBar.proxy_form`](ForceLoop.lean#L13915) |

## A zero away from the training sites

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.extra_strict`](ForceLoop.lean#L13958) | [`SeriesBar.b_positive`](ForceLoop.lean#L13793) · [`SeriesBar.chord_pos`](ForceLoop.lean#L13795) |
| [`SeriesBar.extra_root`](ForceLoop.lean#L13968) | [`SeriesBar.b_positive`](ForceLoop.lean#L13793) · [`SeriesBar.chord_pos`](ForceLoop.lean#L13795) · [`SeriesBar.extra_strict`](ForceLoop.lean#L13958) |
| [`SeriesBar.unseen_sample`](ForceLoop.lean#L13996) | [`SeriesBar.alignment`](ForceLoop.lean#L13933) |

## The physical and learned tangents

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.tangent_pos`](ForceLoop.lean#L14031) | — |
| [`SeriesBar.trace_deriv`](ForceLoop.lean#L14033) | — |
| [`SeriesBar.inverse_deriv`](ForceLoop.lean#L14039) | [`SeriesBar.solve_trace`](ForceLoop.lean#L13651) · [`SeriesBar.solve_continuous`](ForceLoop.lean#L13661) · [`SeriesBar.tangent_pos`](ForceLoop.lean#L14031) · [`SeriesBar.trace_deriv`](ForceLoop.lean#L14033) |
| [`SeriesBar.learned_deriv`](ForceLoop.lean#L14043) | — |
| [`SeriesBar.defect_deriv`](ForceLoop.lean#L14050) | [`SeriesBar.inverse_deriv`](ForceLoop.lean#L14039) · [`SeriesBar.learned_deriv`](ForceLoop.lean#L14043) |
| [`SeriesBar.second_deriv`](ForceLoop.lean#L14053) | [`SeriesBar.tangent_pos`](ForceLoop.lean#L14031) · [`SeriesBar.inverse_deriv`](ForceLoop.lean#L14039) |

## Extremal variation of the difference of tangents

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.curvature_identity`](ForceLoop.lean#L14076) | — |
| [`SeriesBar.curvature_sq`](ForceLoop.lean#L14081) | — |
| [`SeriesBar.curvature_upper`](ForceLoop.lean#L14086) | [`SeriesBar.tangent_pos`](ForceLoop.lean#L14031) · [`SeriesBar.curvature_identity`](ForceLoop.lean#L14076) · [`SeriesBar.curvature_sq`](ForceLoop.lean#L14081) |
| [`SeriesBar.curvature_attained`](ForceLoop.lean#L14096) | — |
| [`SeriesBar.curvature_best`](ForceLoop.lean#L14109) | [`SeriesBar.solve_value`](ForceLoop.lean#L13653) · [`SeriesBar.curve_pos`](ForceLoop.lean#L13806) · [`SeriesBar.curvature_upper`](ForceLoop.lean#L14086) · [`SeriesBar.curvature_attained`](ForceLoop.lean#L14096) |

## Secant calibration with the sharp curvature constant

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.first_bound`](ForceLoop.lean#L14135) | [`SeriesBar.second_deriv`](ForceLoop.lean#L14053) · [`SeriesBar.curvature_best`](ForceLoop.lean#L14109) |
| [`SeriesBar.critical_constant`](ForceLoop.lean#L14145) | [`SeriesBar.second_deriv`](ForceLoop.lean#L14053) · [`SeriesBar.curvature_best`](ForceLoop.lean#L14109) · [`SeriesBar.first_bound`](ForceLoop.lean#L14135) |
| [`SeriesBar.admissible`](ForceLoop.lean#L14159) | [`SeriesBar.curve_pos`](ForceLoop.lean#L13806) · [`SeriesBar.defect_deriv`](ForceLoop.lean#L14050) · [`SeriesBar.first_bound`](ForceLoop.lean#L14135) |
| [`SeriesBar.recovery`](ForceLoop.lean#L14172) | [`Secant.calibrated_convergence`](ForceLoop.lean#L13581) · [`SeriesBar.physical_strong`](ForceLoop.lean#L13682) · [`SeriesBar.equilibrium`](ForceLoop.lean#L13706) · [`SeriesBar.curve_pos`](ForceLoop.lean#L13806) · [`SeriesBar.admissible`](ForceLoop.lean#L14159) |

## Reaching the calibrated regime

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.increment_between`](ForceLoop.lean#L14202) | [`SeriesBar.physical_strong`](ForceLoop.lean#L13682) · [`SeriesBar.physical_upper`](ForceLoop.lean#L13693) |
| [`SeriesBar.prepare_gain`](ForceLoop.lean#L14209) | [`SeriesBar.increment_between`](ForceLoop.lean#L14202) |
| [`SeriesBar.prepare_bound`](ForceLoop.lean#L14219) | [`SeriesBar.prepare_gain`](ForceLoop.lean#L14209) |
| [`SeriesBar.prepare_ready`](ForceLoop.lean#L14227) | [`SeriesBar.curve_pos`](ForceLoop.lean#L13806) · [`SeriesBar.prepare_gain`](ForceLoop.lean#L14209) · [`SeriesBar.prepare_bound`](ForceLoop.lean#L14219) |
| [`SeriesBar.start`](ForceLoop.lean#L14241) | [`SeriesBar.prepare_ready`](ForceLoop.lean#L14227) |

## Recovery for every dead load from arbitrary initial data

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.cached`](ForceLoop.lean#L14266) | [`SeriesBar.assembly`](ForceLoop.lean#L13911) |
| [`SeriesBar.any_load`](ForceLoop.lean#L14273) | [`Secant.unique_equilibrium`](ForceLoop.lean#L13512) · [`SeriesBar.solve_trace`](ForceLoop.lean#L13651) · [`SeriesBar.physical_strong`](ForceLoop.lean#L13682) · [`SeriesBar.equilibrium`](ForceLoop.lean#L13706) · [`SeriesBar.only_minimizer`](ForceLoop.lean#L13735) · [`SeriesBar.recovery`](ForceLoop.lean#L14172) · [`SeriesBar.start`](ForceLoop.lean#L14241) |

## Exact comparison of boundary and tangent assembly

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.cross_pos`](ForceLoop.lean#L14316) | — |
| [`SeriesBar.internal_residual`](ForceLoop.lean#L14320) | — |
| [`SeriesBar.force_error`](ForceLoop.lean#L14325) | [`SeriesBar.solve_value`](ForceLoop.lean#L13653) · [`SeriesBar.internal_residual`](ForceLoop.lean#L14320) |
| [`SeriesBar.improves`](ForceLoop.lean#L14332) | [`SeriesBar.solve_value`](ForceLoop.lean#L13653) · [`SeriesBar.force_error`](ForceLoop.lean#L14325) |
| [`SeriesBar.hurts`](ForceLoop.lean#L14344) | [`SeriesBar.solve_value`](ForceLoop.lean#L13653) · [`SeriesBar.force_error`](ForceLoop.lean#L14325) |
| [`SeriesBar.ideal_lift`](ForceLoop.lean#L14356) | [`SeriesBar.tangent_pos`](ForceLoop.lean#L14031) · [`SeriesBar.force_error`](ForceLoop.lean#L14325) |

## Slope reversal inside a training interval

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.sample_tangent`](ForceLoop.lean#L14377) | [`SeriesBar.trace_factored`](ForceLoop.lean#L13779) · [`SeriesBar.chord_pos`](ForceLoop.lean#L13795) · [`SeriesBar.second_slope`](ForceLoop.lean#L13825) |
| [`SeriesBar.wide_design`](ForceLoop.lean#L14384) | [`SeriesBar.chord_pos`](ForceLoop.lean#L13795) · [`SeriesBar.curve_pos`](ForceLoop.lean#L13806) · [`SeriesBar.sample_tangent`](ForceLoop.lean#L14377) |
| [`SeriesBar.near_fit`](ForceLoop.lean#L14408) | [`SeriesBar.training_values`](ForceLoop.lean#L13854) |

## A test trace just below the last training input

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.test_location`](ForceLoop.lean#L14433) | [`SeriesBar.trace_strong`](ForceLoop.lean#L13629) · [`SeriesBar.trace_increases`](ForceLoop.lean#L13637) · [`SeriesBar.solve_trace`](ForceLoop.lean#L13651) |
| [`SeriesBar.test_field`](ForceLoop.lean#L14453) | [`SeriesBar.wide_design`](ForceLoop.lean#L14384) · [`SeriesBar.near_fit`](ForceLoop.lean#L14408) |

## An absolute error comparison across training designs

| Lean theorem | Direct inputs |
|---|---|
| [`SeriesBar.amplification`](ForceLoop.lean#L14486) | [`SeriesBar.solve_trace`](ForceLoop.lean#L13651) · [`SeriesBar.assembly`](ForceLoop.lean#L13911) · [`SeriesBar.cross_pos`](ForceLoop.lean#L14316) · [`SeriesBar.force_error`](ForceLoop.lean#L14325) · [`SeriesBar.test_location`](ForceLoop.lean#L14433) · [`SeriesBar.test_field`](ForceLoop.lean#L14453) |

## Finite sums of rectified linear functions

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.spacing`](ForceLoop.lean#L14542) | — |
| [`Hinge.grid_mono`](ForceLoop.lean#L14547) | — |
| [`Hinge.rise_zero`](ForceLoop.lean#L14553) | [`Hinge.spacing`](ForceLoop.lean#L14542) |
| [`Hinge.rise_one`](ForceLoop.lean#L14557) | [`Hinge.spacing`](ForceLoop.lean#L14542) |
| [`Hinge.base_full`](ForceLoop.lean#L14563) | [`SeriesBar.solve_value`](ForceLoop.lean#L13653) · [`SeriesBar.trace_zero`](ForceLoop.lean#L13781) · [`Hinge.spacing`](ForceLoop.lean#L14542) · [`Hinge.rise_one`](ForceLoop.lean#L14557) |
| [`Hinge.on_cell`](ForceLoop.lean#L14573) | [`Hinge.grid_mono`](ForceLoop.lean#L14547) · [`Hinge.rise_zero`](ForceLoop.lean#L14553) · [`Hinge.base_full`](ForceLoop.lean#L14563) |

## A learned field on a prescribed set of states

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.slope_bounds`](ForceLoop.lean#L14601) | [`SeriesBar.solve_order`](ForceLoop.lean#L13655) · [`SeriesBar.solve_lip`](ForceLoop.lean#L13658) · [`Hinge.spacing`](ForceLoop.lean#L14542) · [`Hinge.grid_mono`](ForceLoop.lean#L14547) |
| [`Hinge.covers`](ForceLoop.lean#L14611) | — |
| [`Hinge.nodal`](ForceLoop.lean#L14624) | [`Hinge.grid_mono`](ForceLoop.lean#L14547) · [`Hinge.base_full`](ForceLoop.lean#L14563) · [`Hinge.on_cell`](ForceLoop.lean#L14573) |
| [`Hinge.local_error`](ForceLoop.lean#L14631) | [`SeriesBar.solve_order`](ForceLoop.lean#L13655) · [`SeriesBar.solve_lip`](ForceLoop.lean#L13658) · [`Hinge.on_cell`](ForceLoop.lean#L14573) · [`Hinge.slope_bounds`](ForceLoop.lean#L14601) |
| [`Hinge.global_error`](ForceLoop.lean#L14641) | [`Hinge.spacing`](ForceLoop.lean#L14542) · [`Hinge.covers`](ForceLoop.lean#L14611) · [`Hinge.local_error`](ForceLoop.lean#L14631) |

## Refined inputs on one fixed interval

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.grids`](ForceLoop.lean#L14668) | — |
| [`Hinge.small_grid`](ForceLoop.lean#L14675) | [`Hinge.grids`](ForceLoop.lean#L14668) |
| [`Hinge.size_mid`](ForceLoop.lean#L14685) | — |
| [`Hinge.last_node`](ForceLoop.lean#L14690) | — |
| [`Hinge.middle`](ForceLoop.lean#L14695) | [`Hinge.spacing`](ForceLoop.lean#L14542) |
| [`Hinge.avoids`](ForceLoop.lean#L14702) | [`Hinge.grid_mono`](ForceLoop.lean#L14547) · [`Hinge.middle`](ForceLoop.lean#L14695) |
| [`Hinge.midpoint`](ForceLoop.lean#L14707) | [`SeriesBar.solve_value`](ForceLoop.lean#L13653) · [`Hinge.local_error`](ForceLoop.lean#L14631) · [`Hinge.size_mid`](ForceLoop.lean#L14685) · [`Hinge.middle`](ForceLoop.lean#L14695) |
| [`Hinge.baseline`](ForceLoop.lean#L14717) | [`Hinge.on_cell`](ForceLoop.lean#L14573) · [`Hinge.size_mid`](ForceLoop.lean#L14685) · [`Hinge.middle`](ForceLoop.lean#L14695) |

## ReLU features that vanish at the training sites

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.pulse_left`](ForceLoop.lean#L14740) | — |
| [`Hinge.pulse_right`](ForceLoop.lean#L14746) | — |
| [`Hinge.pulse_middle`](ForceLoop.lean#L14752) | — |
| [`Hinge.pulse_bound`](ForceLoop.lean#L14761) | [`Hinge.pulse_left`](ForceLoop.lean#L14740) · [`Hinge.pulse_right`](ForceLoop.lean#L14746) · [`Hinge.pulse_middle`](ForceLoop.lean#L14752) |
| [`Hinge.narrow`](ForceLoop.lean#L14775) | — |
| [`Hinge.pulse_misses`](ForceLoop.lean#L14779) | [`Hinge.pulse_left`](ForceLoop.lean#L14740) · [`Hinge.pulse_right`](ForceLoop.lean#L14746) · [`Hinge.narrow`](ForceLoop.lean#L14775) |

## Uniform prediction accuracy and exact nodal data

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.weight_budget`](ForceLoop.lean#L14813) | — |
| [`Hinge.bias_bound`](ForceLoop.lean#L14828) | [`Hinge.midpoint`](ForceLoop.lean#L14707) |
| [`Hinge.agrees_outside`](ForceLoop.lean#L14833) | [`Hinge.pulse_misses`](ForceLoop.lean#L14779) |
| [`Hinge.exact_data`](ForceLoop.lean#L14839) | [`Hinge.nodal`](ForceLoop.lean#L14624) · [`Hinge.avoids`](ForceLoop.lean#L14702) · [`Hinge.agrees_outside`](ForceLoop.lean#L14833) |
| [`Hinge.uniform`](ForceLoop.lean#L14845) | [`Hinge.global_error`](ForceLoop.lean#L14641) · [`Hinge.last_node`](ForceLoop.lean#L14690) · [`Hinge.pulse_bound`](ForceLoop.lean#L14761) · [`Hinge.weight_budget`](ForceLoop.lean#L14813) · [`Hinge.bias_bound`](ForceLoop.lean#L14828) |

## The unconstrained slope between two observations

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.center_segment`](ForceLoop.lean#L14875) | [`Hinge.baseline`](ForceLoop.lean#L14717) · [`Hinge.pulse_middle`](ForceLoop.lean#L14752) · [`Hinge.narrow`](ForceLoop.lean#L14775) |
| [`Hinge.value_at_three`](ForceLoop.lean#L14887) | [`Hinge.center_segment`](ForceLoop.lean#L14875) |
| [`Hinge.slope_at_three`](ForceLoop.lean#L14891) | [`Hinge.center_segment`](ForceLoop.lean#L14875) |
| [`Hinge.model_continuous`](ForceLoop.lean#L14902) | — |

## The attainable set of pulled reactions

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.true_three`](ForceLoop.lean#L14929) | [`SeriesBar.solve_value`](ForceLoop.lean#L13653) |
| [`Hinge.interior_size`](ForceLoop.lean#L14934) | — |
| [`Hinge.mismatch_pos`](ForceLoop.lean#L14938) | [`Hinge.interior_size`](ForceLoop.lean#L14934) |
| [`Hinge.mismatch_cap`](ForceLoop.lean#L14942) | [`Hinge.interior_size`](ForceLoop.lean#L14934) |
| [`Hinge.direct_value`](ForceLoop.lean#L14950) | [`Hinge.value_at_three`](ForceLoop.lean#L14887) |
| [`Hinge.measured`](ForceLoop.lean#L14955) | [`Hinge.value_at_three`](ForceLoop.lean#L14887) · [`Hinge.slope_at_three`](ForceLoop.lean#L14891) |
| [`Hinge.reachable`](ForceLoop.lean#L14960) | [`Hinge.mismatch_pos`](ForceLoop.lean#L14938) · [`Hinge.measured`](ForceLoop.lean#L14955) |

## Any prescribed pulled reaction with arbitrarily accurate predictions

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.interval_size`](ForceLoop.lean#L14990) | [`Hinge.mismatch_pos`](ForceLoop.lean#L14938) |
| [`Hinge.force_range`](ForceLoop.lean#L14994) | [`Hinge.slope_bounds`](ForceLoop.lean#L14601) · [`Hinge.mismatch_pos`](ForceLoop.lean#L14938) · [`Hinge.mismatch_cap`](ForceLoop.lean#L14942) · [`Hinge.reachable`](ForceLoop.lean#L14960) · [`Hinge.interval_size`](ForceLoop.lean#L14990) |
| [`Hinge.arbitrary_force`](ForceLoop.lean#L15011) | [`Hinge.small_grid`](ForceLoop.lean#L14675) · [`Hinge.exact_data`](ForceLoop.lean#L14839) · [`Hinge.uniform`](ForceLoop.lean#L14845) · [`Hinge.slope_at_three`](ForceLoop.lean#L14891) · [`Hinge.true_three`](ForceLoop.lean#L14929) · [`Hinge.direct_value`](ForceLoop.lean#L14950) · [`Hinge.force_range`](ForceLoop.lean#L14994) |
| [`Hinge.strong_error`](ForceLoop.lean#L15026) | [`Hinge.slope_bounds`](ForceLoop.lean#L14601) · [`Hinge.true_three`](ForceLoop.lean#L14929) · [`Hinge.mismatch_pos`](ForceLoop.lean#L14938) · [`Hinge.measured`](ForceLoop.lean#L14955) |

## Local convergence for a scalar response

| Lean theorem | Direct inputs |
|---|---|
| [`ScalarDynamics.geometric`](ForceLoop.lean#L15054) | — |
| [`ScalarDynamics.attract`](ForceLoop.lean#L15068) | [`ScalarDynamics.geometric`](ForceLoop.lean#L15054) |
| [`ScalarDynamics.relaxed_attract`](ForceLoop.lean#L15086) | [`ScalarDynamics.attract`](ForceLoop.lean#L15068) |

## Tangent of the projected residual on an active interval

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.stiffness_pos`](ForceLoop.lean#L15108) | — |
| [`Hinge.active_deriv`](ForceLoop.lean#L15112) | [`Hinge.center_segment`](ForceLoop.lean#L14875) |
| [`Hinge.pull_deriv`](ForceLoop.lean#L15122) | [`SeriesBar.trace_deriv`](ForceLoop.lean#L14033) · [`Hinge.value_at_three`](ForceLoop.lean#L14887) · [`Hinge.slope_at_three`](ForceLoop.lean#L14891) · [`Hinge.active_deriv`](ForceLoop.lean#L15112) |

## A locally attractive false equilibrium at a fixed load

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.false_equilibrium`](ForceLoop.lean#L15156) | [`Secant.unique_equilibrium`](ForceLoop.lean#L13512) · [`SeriesBar.physical_strong`](ForceLoop.lean#L13682) · [`SeriesBar.physical_upper`](ForceLoop.lean#L13693) · [`Hinge.true_three`](ForceLoop.lean#L14929) · [`Hinge.arbitrary_force`](ForceLoop.lean#L15011) · [`ScalarDynamics.relaxed_attract`](ForceLoop.lean#L15086) · [`Hinge.stiffness_pos`](ForceLoop.lean#L15108) · [`Hinge.pull_deriv`](ForceLoop.lean#L15122) |

## A correct but repelling root for direct assembly

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.feedback_pos`](ForceLoop.lean#L15201) | [`Hinge.slope_bounds`](ForceLoop.lean#L14601) |
| [`Hinge.feedback`](ForceLoop.lean#L15209) | [`Hinge.center_segment`](ForceLoop.lean#L14875) |
| [`Hinge.center_fixed`](ForceLoop.lean#L15214) | [`Hinge.true_three`](ForceLoop.lean#L14929) · [`Hinge.feedback`](ForceLoop.lean#L15209) |
| [`Hinge.positive_step`](ForceLoop.lean#L15220) | [`Hinge.feedback_pos`](ForceLoop.lean#L15201) · [`Hinge.feedback`](ForceLoop.lean#L15209) |
| [`Hinge.leave_cell`](ForceLoop.lean#L15228) | [`expansion_diverges`](ForceLoop.lean#L1779) · [`Hinge.feedback_pos`](ForceLoop.lean#L15201) · [`Hinge.positive_step`](ForceLoop.lean#L15220) |

## Removing the unstable mode with scalar secants

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.difference`](ForceLoop.lean#L15257) | [`Hinge.feedback`](ForceLoop.lean#L15209) |
| [`Hinge.multisecant`](ForceLoop.lean#L15262) | [`row_positive`](ForceLoop.lean#L1012) · [`scalar_iqn_collinear`](ForceLoop.lean#L1129) · [`Hinge.feedback_pos`](ForceLoop.lean#L15201) · [`Hinge.feedback`](ForceLoop.lean#L15209) · [`Hinge.difference`](ForceLoop.lean#L15257) |
| [`Hinge.dynamic`](ForceLoop.lean#L15277) | [`aitken_secant`](ForceLoop.lean#L1113) · [`Hinge.feedback_pos`](ForceLoop.lean#L15201) · [`Hinge.feedback`](ForceLoop.lean#L15209) · [`Hinge.difference`](ForceLoop.lean#L15257) |

## Two spurious equilibria near an unstable physical root

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.seen_root_sign`](ForceLoop.lean#L15308) | [`SeriesBar.physical_strong`](ForceLoop.lean#L13682) · [`Hinge.size_mid`](ForceLoop.lean#L14685) · [`Hinge.middle`](ForceLoop.lean#L14695) · [`Hinge.exact_data`](ForceLoop.lean#L14839) · [`Hinge.center_fixed`](ForceLoop.lean#L15214) |
| [`Hinge.extra_equilibria`](ForceLoop.lean#L15324) | [`Hinge.narrow`](ForceLoop.lean#L14775) · [`Hinge.model_continuous`](ForceLoop.lean#L14902) · [`Hinge.feedback_pos`](ForceLoop.lean#L15201) · [`Hinge.feedback`](ForceLoop.lean#L15209) · [`Hinge.seen_root_sign`](ForceLoop.lean#L15308) |

## A correction using the physical tangent

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.weight`](ForceLoop.lean#L15364) | — |
| [`Hinge.repair`](ForceLoop.lean#L15369) | [`SeriesBar.solve_trace`](ForceLoop.lean#L13651) · [`SeriesBar.solve_value`](ForceLoop.lean#L13653) · [`SeriesBar.solve_lip`](ForceLoop.lean#L13658) · [`SeriesBar.trace_zero`](ForceLoop.lean#L13781) · [`SeriesBar.tangent_pos`](ForceLoop.lean#L14031) · [`SeriesBar.ideal_lift`](ForceLoop.lean#L14356) · [`Hinge.weight`](ForceLoop.lean#L15364) |
| [`Hinge.repaired_trace`](ForceLoop.lean#L15384) | [`Secant.lower_gain`](ForceLoop.lean#L13003) · [`SeriesBar.physical_strong`](ForceLoop.lean#L13682) · [`Hinge.repair`](ForceLoop.lean#L15369) |
| [`Hinge.correction_continuous`](ForceLoop.lean#L15394) | [`SeriesBar.tangent_pos`](ForceLoop.lean#L14031) |

## Reachability by bracketing after correction

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.endpoints`](ForceLoop.lean#L15416) | [`SeriesBar.solve_trace`](ForceLoop.lean#L13651) · [`SeriesBar.solve_value`](ForceLoop.lean#L13653) · [`SeriesBar.solve_lip`](ForceLoop.lean#L13658) · [`SeriesBar.trace_zero`](ForceLoop.lean#L13781) · [`Hinge.last_node`](ForceLoop.lean#L14690) |
| [`Hinge.reachable_repair`](ForceLoop.lean#L15429) | [`Secant.finite`](ForceLoop.lean#L13277) · [`Hinge.repaired_trace`](ForceLoop.lean#L15384) · [`Hinge.correction_continuous`](ForceLoop.lean#L15394) · [`Hinge.endpoints`](ForceLoop.lean#L15416) |

## Failure and recovery on the same learned field

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.failure_and_repair`](ForceLoop.lean#L15458) | [`Hinge.model_continuous`](ForceLoop.lean#L14902) · [`Hinge.false_equilibrium`](ForceLoop.lean#L15156) · [`Hinge.repaired_trace`](ForceLoop.lean#L15384) · [`Hinge.reachable_repair`](ForceLoop.lean#L15429) |

## Supervised minima and the uniform error in the full field

| Lean theorem | Direct inputs |
|---|---|
| [`Hinge.minimum_loss`](ForceLoop.lean#L15504) | [`Hinge.exact_data`](ForceLoop.lean#L14839) |
| [`Hinge.prescribed_faces`](ForceLoop.lean#L15517) | — |
| [`Hinge.field_error`](ForceLoop.lean#L15520) | — |
| [`Hinge.uniform_field`](ForceLoop.lean#L15531) | [`Hinge.uniform`](ForceLoop.lean#L14845) · [`Hinge.field_error`](ForceLoop.lean#L15520) |

## Majorant radii for a frozen local correction

| Lean theorem | Direct inputs |
|---|---|
| [`Correction.upper_formula`](ForceLoop.lean#L15572) | — |
| [`Correction.lower_formula`](ForceLoop.lean#L15590) | — |
| [`Correction.radii`](ForceLoop.lean#L15610) | [`Correction.upper_formula`](ForceLoop.lean#L15572) · [`Correction.lower_formula`](ForceLoop.lean#L15590) |

## Comparison sequence at the critical radius

| Lean theorem | Direct inputs |
|---|---|
| [`Correction.allowance_mono`](ForceLoop.lean#L15627) | — |
| [`Correction.allowance_nn`](ForceLoop.lean#L15632) | — |
| [`Correction.Radii.between`](ForceLoop.lean#L15637) | [`Correction.allowance_nn`](ForceLoop.lean#L15632) |
| [`Correction.Radii.lower`](ForceLoop.lean#L15642) | [`Correction.allowance_mono`](ForceLoop.lean#L15627) |
| [`Correction.Radii.diff`](ForceLoop.lean#L15647) | — |
| [`Correction.Radii.rise`](ForceLoop.lean#L15655) | [`Correction.Radii.diff`](ForceLoop.lean#L15647) |
| [`Correction.next_rung`](ForceLoop.lean#L15665) | — |
| [`Correction.Radii.track`](ForceLoop.lean#L15669) | [`Correction.allowance_mono`](ForceLoop.lean#L15627) · [`Correction.allowance_nn`](ForceLoop.lean#L15632) · [`Correction.next_rung`](ForceLoop.lean#L15665) |
| [`Correction.Radii.limit`](ForceLoop.lean#L15678) | [`Correction.Radii.rise`](ForceLoop.lean#L15655) · [`Correction.next_rung`](ForceLoop.lean#L15665) · [`Correction.Radii.track`](ForceLoop.lean#L15669) |

## Averaging the derivative bound on a chord

| Lean theorem | Direct inputs |
|---|---|
| [`Correction.on_line`](ForceLoop.lean#L15721) | — |
| [`Correction.Within.chord`](ForceLoop.lean#L15731) | [`Correction.on_line`](ForceLoop.lean#L15721) |

## Convergence from the entire ball including the double root

| Lean theorem | Direct inputs |
|---|---|
| [`Correction.Chord.shift`](ForceLoop.lean#L15783) | — |
| [`Correction.Chord.step`](ForceLoop.lean#L15790) | [`Correction.Chord.shift`](ForceLoop.lean#L15783) |
| [`Correction.Radii.stay`](ForceLoop.lean#L15795) | [`Correction.allowance_mono`](ForceLoop.lean#L15627) · [`Correction.Chord.step`](ForceLoop.lean#L15790) |
| [`Correction.Radii.start`](ForceLoop.lean#L15804) | [`Correction.allowance_mono`](ForceLoop.lean#L15627) · [`Correction.next_rung`](ForceLoop.lean#L15665) · [`Correction.Radii.track`](ForceLoop.lean#L15669) · [`Correction.Chord.step`](ForceLoop.lean#L15790) |
| [`Correction.Radii.enclose`](ForceLoop.lean#L15813) | [`Correction.Radii.diff`](ForceLoop.lean#L15647) · [`Correction.next_rung`](ForceLoop.lean#L15665) · [`Correction.Radii.track`](ForceLoop.lean#L15669) · [`Correction.Radii.stay`](ForceLoop.lean#L15795) · [`Correction.Radii.start`](ForceLoop.lean#L15804) |
| [`Correction.Radii.converge`](ForceLoop.lean#L15832) | [`Correction.Radii.track`](ForceLoop.lean#L15669) · [`Correction.Radii.limit`](ForceLoop.lean#L15678) · [`Correction.Radii.start`](ForceLoop.lean#L15804) · [`Correction.Radii.enclose`](ForceLoop.lean#L15813) |

## A nonlinear witness for every point in the root region

| Lean theorem | Direct inputs |
|---|---|
| [`Correction.test_valid`](ForceLoop.lean#L15893) | [`History.half_derivative`](ForceLoop.lean#L12256) |
| [`Correction.attainable`](ForceLoop.lean#L15930) | [`attain_ball`](ForceLoop.lean#L2492) · [`History.radial_representation`](ForceLoop.lean#L12386) · [`Correction.allowance_nn`](ForceLoop.lean#L15632) · [`Correction.Within.chord`](ForceLoop.lean#L15731) · [`Correction.Chord.shift`](ForceLoop.lean#L15783) · [`Correction.test_valid`](ForceLoop.lean#L15893) |

## The radius comparison in squared distance

| Lean theorem | Direct inputs |
|---|---|
| [`Correction.plane_gap`](ForceLoop.lean#L15962) | — |
| [`Correction.Radii.flat`](ForceLoop.lean#L15970) | [`Correction.plane_gap`](ForceLoop.lean#L15962) |
| [`Correction.Radii.improvement`](ForceLoop.lean#L15998) | — |

## An enclosing ball fixed by two attainable roots

| Lean theorem | Direct inputs |
|---|---|
| [`Correction.Radii.singleton`](ForceLoop.lean#L16033) | [`Correction.Radii.between`](ForceLoop.lean#L15637) · [`Correction.Radii.rise`](ForceLoop.lean#L15655) |
| [`Correction.Radii.midpoint_bound`](ForceLoop.lean#L16041) | [`Correction.Radii.lower`](ForceLoop.lean#L15642) · [`Correction.Radii.flat`](ForceLoop.lean#L15970) · [`Correction.Radii.singleton`](ForceLoop.lean#L16033) |
| [`Correction.Radii.endpoints`](ForceLoop.lean#L16068) | [`Correction.Radii.between`](ForceLoop.lean#L15637) · [`Correction.attainable`](ForceLoop.lean#L15930) · [`Correction.Radii.singleton`](ForceLoop.lean#L16033) |

## The unique minimax estimate after one evaluation

| Lean theorem | Direct inputs |
|---|---|
| [`Correction.Radii.risk`](ForceLoop.lean#L16116) | [`Correction.Radii.endpoints`](ForceLoop.lean#L16068) |
| [`Correction.Radii.optimal`](ForceLoop.lean#L16130) | [`Correction.allowance_mono`](ForceLoop.lean#L15627) · [`Correction.attainable`](ForceLoop.lean#L15930) · [`Correction.Radii.midpoint_bound`](ForceLoop.lean#L16041) · [`Correction.Radii.endpoints`](ForceLoop.lean#L16068) · [`Correction.Radii.risk`](ForceLoop.lean#L16116) |
| [`Correction.too_large`](ForceLoop.lean#L16155) | — |

## The variance term for unequal output radii

| Lean theorem | Direct inputs |
|---|---|
| [`Output.square`](ForceLoop.lean#L16184) | — |
| [`Output.pair_le`](ForceLoop.lean#L16189) | — |
| [`Output.dual_gap`](ForceLoop.lean#L16206) | — |

## Simultaneous coverage of all sections

| Lean theorem | Direct inputs |
|---|---|
| [`Output.diagonal`](ForceLoop.lean#L16234) | — |
| [`Output.disjoint_test`](ForceLoop.lean#L16240) | [`Output.dual_gap`](ForceLoop.lean#L16206) |
| [`Output.Test.enclose`](ForceLoop.lean#L16262) | [`Output.diagonal`](ForceLoop.lean#L16234) · [`Output.disjoint_test`](ForceLoop.lean#L16240) |
| [`Output.centers`](ForceLoop.lean#L16280) | [`Output.pair_le`](ForceLoop.lean#L16189) · [`Output.Test.enclose`](ForceLoop.lean#L16262) |

## Opposite transverse directions in the root region

| Lean theorem | Direct inputs |
|---|---|
| [`Output.projection`](ForceLoop.lean#L16306) | — |
| [`Output.depth_range`](ForceLoop.lean#L16319) | [`Correction.allowance_mono`](ForceLoop.lean#L15627) · [`Correction.allowance_nn`](ForceLoop.lean#L15632) · [`Correction.Radii.rise`](ForceLoop.lean#L15655) |
| [`Output.norm_pair`](ForceLoop.lean#L16339) | — |
| [`Output.symmetric_pair`](ForceLoop.lean#L16349) | [`Correction.allowance_nn`](ForceLoop.lean#L15632) · [`Correction.attainable`](ForceLoop.lean#L15930) · [`Output.projection`](ForceLoop.lean#L16306) · [`Output.depth_range`](ForceLoop.lean#L16319) · [`Output.norm_pair`](ForceLoop.lean#L16339) |

## Projection of the estimate onto the correction axis

| Lean theorem | Direct inputs |
|---|---|
| [`Output.upper`](ForceLoop.lean#L16392) | [`Correction.Radii.lower`](ForceLoop.lean#L15642) · [`Correction.attainable`](ForceLoop.lean#L15930) · [`Output.projection`](ForceLoop.lean#L16306) |
| [`Output.opposed`](ForceLoop.lean#L16412) | — |

## The exact threshold for a family of output balls

| Lean theorem | Direct inputs |
|---|---|
| [`Output.exact_test`](ForceLoop.lean#L16457) | [`Correction.Radii.between`](ForceLoop.lean#L15637) · [`Output.pair_le`](ForceLoop.lean#L16189) · [`Output.Test.enclose`](ForceLoop.lean#L16262) · [`Output.depth_range`](ForceLoop.lean#L16319) · [`Output.symmetric_pair`](ForceLoop.lean#L16349) · [`Output.upper`](ForceLoop.lean#L16392) · [`Output.opposed`](ForceLoop.lean#L16412) |
| [`Output.sharp_threshold`](ForceLoop.lean#L16482) | [`Correction.Radii.between`](ForceLoop.lean#L15637) · [`Correction.Radii.lower`](ForceLoop.lean#L15642) · [`Correction.attainable`](ForceLoop.lean#L15930) · [`Output.exact_test`](ForceLoop.lean#L16457) |

## Realization by outputs with Lipschitz derivative

| Lean theorem | Direct inputs |
|---|---|
| [`Output.Smooth.remainder`](ForceLoop.lean#L16532) | [`Refresh.segment_error`](ForceLoop.lean#L10005) · [`Correction.on_line`](ForceLoop.lean#L15721) |
| [`Output.response_valid`](ForceLoop.lean#L16551) | [`Correction.test_valid`](ForceLoop.lean#L15893) |
| [`Output.exact_output`](ForceLoop.lean#L16570) | [`Output.Smooth.remainder`](ForceLoop.lean#L16532) · [`Output.response_valid`](ForceLoop.lean#L16551) |

## Optimal radius for a scaled identity and transfer to other outputs

| Lean theorem | Direct inputs |
|---|---|
| [`Output.optimal_output`](ForceLoop.lean#L16621) | [`Output.sharp_threshold`](ForceLoop.lean#L16482) · [`Output.exact_output`](ForceLoop.lean#L16570) |
| [`Output.transfer`](ForceLoop.lean#L16635) | [`Correction.attainable`](ForceLoop.lean#L15930) · [`Output.Smooth.remainder`](ForceLoop.lean#L16532) |

## A spherical root region and its nonlinear image

| Lean theorem | Direct inputs |
|---|---|
| [`Output.linear_lens`](ForceLoop.lean#L16670) | [`Correction.attainable`](ForceLoop.lean#L15930) |
| [`Output.radial_bound`](ForceLoop.lean#L16695) | — |

## Off-axis witnesses for the output bound

| Lean theorem | Direct inputs |
|---|---|
| [`Output.linear_worst`](ForceLoop.lean#L16746) | [`Output.norm_pair`](ForceLoop.lean#L16339) · [`Output.opposed`](ForceLoop.lean#L16412) · [`Output.linear_lens`](ForceLoop.lean#L16670) |

## A closed formula when the correction map has constant derivative

| Lean theorem | Direct inputs |
|---|---|
| [`Output.zero_gain`](ForceLoop.lean#L16811) | [`Correction.attainable`](ForceLoop.lean#L15930) · [`Correction.Radii.endpoints`](ForceLoop.lean#L16068) |
| [`Output.closed_price`](ForceLoop.lean#L16843) | [`Output.linear_lens`](ForceLoop.lean#L16670) · [`Output.radial_bound`](ForceLoop.lean#L16695) · [`Output.linear_worst`](ForceLoop.lean#L16746) |

## Interior residuals and the defect in a test lifting

| Lean theorem | Direct inputs |
|---|---|
| [`Lift.Along.bound`](ForceLoop.lean#L16891) | [`Refresh.segment_error`](ForceLoop.lean#L10005) |
| [`Lift.remainder`](ForceLoop.lean#L16903) | [`Lift.Along.bound`](ForceLoop.lean#L16891) |
| [`Lift.output_error`](ForceLoop.lean#L16916) | [`Lift.remainder`](ForceLoop.lean#L16903) |
| [`Lift.residual_bound`](ForceLoop.lean#L16927) | [`Lift.output_error`](ForceLoop.lean#L16916) |
| [`Lift.physical`](ForceLoop.lean#L16933) | [`Lift.residual_bound`](ForceLoop.lean#L16927) |

## The exact test for improving every force in a ball

| Lean theorem | Direct inputs |
|---|---|
| [`Lift.contrast`](ForceLoop.lean#L16951) | — |
| [`Lift.farthest`](ForceLoop.lean#L16956) | [`attain_ball`](ForceLoop.lean#L2492) · [`Lift.contrast`](ForceLoop.lean#L16951) |
| [`Lift.worst`](ForceLoop.lean#L16962) | [`Lift.contrast`](ForceLoop.lean#L16951) |
| [`Lift.prefer`](ForceLoop.lean#L16968) | [`Lift.farthest`](ForceLoop.lean#L16956) · [`Lift.worst`](ForceLoop.lean#L16962) |
| [`Lift.strict`](ForceLoop.lean#L16977) | [`Lift.farthest`](ForceLoop.lean#L16956) · [`Lift.worst`](ForceLoop.lean#L16962) |

## A frozen inverse for the physical interior equation

| Lean theorem | Direct inputs |
|---|---|
| [`Lift.exact_root`](ForceLoop.lean#L17006) | — |
| [`Lift.derivative`](ForceLoop.lean#L17010) | — |
| [`Lift.bounds`](ForceLoop.lean#L17018) | [`Lift.derivative`](ForceLoop.lean#L17010) |
| [`Lift.solve`](ForceLoop.lean#L17031) | [`Correction.Within.chord`](ForceLoop.lean#L15731) · [`Correction.Radii.converge`](ForceLoop.lean#L15832) · [`Lift.exact_root`](ForceLoop.lean#L17006) · [`Lift.bounds`](ForceLoop.lean#L17018) |

## The recovered nonlinear force and its certified accuracy

| Lean theorem | Direct inputs |
|---|---|
| [`Lift.component`](ForceLoop.lean#L17058) | [`Correction.Within.chord`](ForceLoop.lean#L15731) · [`Correction.Chord.shift`](ForceLoop.lean#L15783) · [`Correction.Radii.midpoint_bound`](ForceLoop.lean#L16041) · [`Lift.bounds`](ForceLoop.lean#L17018) |
| [`Lift.recovered`](ForceLoop.lean#L17072) | [`Correction.Radii.between`](ForceLoop.lean#L15637) · [`Output.Test.enclose`](ForceLoop.lean#L16262) · [`Output.depth_range`](ForceLoop.lean#L16319) · [`Output.upper`](ForceLoop.lean#L16392) · [`Output.transfer`](ForceLoop.lean#L16635) · [`Lift.solve`](ForceLoop.lean#L17031) · [`Lift.component`](ForceLoop.lean#L17058) |

## Worst relative loss on an unobserved reaction block

| Lean theorem | Direct inputs |
|---|---|
| [`Query.expand`](ForceLoop.lean#L17124) | — |
| [`Query.hostile`](ForceLoop.lean#L17132) | [`farthest`](ForceLoop.lean#L5787) |
| [`Query.quadratic`](ForceLoop.lean#L17142) | — |
| [`Query.free_lower`](ForceLoop.lean#L17148) | [`Query.expand`](ForceLoop.lean#L17124) · [`Query.hostile`](ForceLoop.lean#L17132) · [`Query.quadratic`](ForceLoop.lean#L17142) |
| [`Query.scalar_norm`](ForceLoop.lean#L17158) | — |
| [`Query.free_upper`](ForceLoop.lean#L17172) | [`Query.expand`](ForceLoop.lean#L17124) · [`Query.scalar_norm`](ForceLoop.lean#L17158) |

## The guaranteed value of reading one block

| Lean theorem | Direct inputs |
|---|---|
| [`Query.norm_closest`](ForceLoop.lean#L17206) | [`Query.scalar_norm`](ForceLoop.lean#L17158) |
| [`Query.admissible`](ForceLoop.lean#L17209) | — |
| [`Query.read_lower`](ForceLoop.lean#L17221) | [`Query.norm_closest`](ForceLoop.lean#L17206) |
| [`Query.read_upper`](ForceLoop.lean#L17227) | — |
| [`Query.benefits`](ForceLoop.lean#L17235) | — |
| [`Query.nonnegative`](ForceLoop.lean#L17246) | [`Query.benefits`](ForceLoop.lean#L17235) |

## Sharp stopping after partial observations

| Lean theorem | Direct inputs |
|---|---|
| [`Query.force_iff`](ForceLoop.lean#L17285) | — |
| [`Query.partial_bound`](ForceLoop.lean#L17288) | [`Query.free_upper`](ForceLoop.lean#L17172) |
| [`Query.worst_answers`](ForceLoop.lean#L17298) | [`Query.read_upper`](ForceLoop.lean#L17227) |
| [`Query.identical`](ForceLoop.lean#L17307) | — |
| [`Query.completion`](ForceLoop.lean#L17314) | [`Query.free_lower`](ForceLoop.lean#L17148) |
| [`Query.online`](ForceLoop.lean#L17334) | [`Query.force_iff`](ForceLoop.lean#L17285) · [`Query.partial_bound`](ForceLoop.lean#L17288) · [`Query.identical`](ForceLoop.lean#L17307) · [`Query.completion`](ForceLoop.lean#L17314) |

## The worst-case cost of adaptive observation

| Lean theorem | Direct inputs |
|---|---|
| [`Query.fixed`](ForceLoop.lean#L17373) | [`Query.force_iff`](ForceLoop.lean#L17285) · [`Query.partial_bound`](ForceLoop.lean#L17288) · [`Query.worst_answers`](ForceLoop.lean#L17298) · [`Query.identical`](ForceLoop.lean#L17307) |
| [`Query.cheapest`](ForceLoop.lean#L17379) | [`Query.norm_closest`](ForceLoop.lean#L17206) |
| [`Query.exact_policy`](ForceLoop.lean#L17385) | [`Query.admissible`](ForceLoop.lean#L17209) · [`Query.online`](ForceLoop.lean#L17334) · [`Query.fixed`](ForceLoop.lean#L17373) · [`Query.cheapest`](ForceLoop.lean#L17379) |
| [`Query.saving`](ForceLoop.lean#L17399) | — |
| [`Query.plan`](ForceLoop.lean#L17410) | [`Query.exact_policy`](ForceLoop.lean#L17385) · [`Query.saving`](ForceLoop.lean#L17399) |

## Ordering blocks by guaranteed benefit

| Lean theorem | Direct inputs |
|---|---|
| [`Query.Ranked.gain`](ForceLoop.lean#L17432) | — |
| [`Query.ranked_set`](ForceLoop.lean#L17461) | — |
| [`Query.greedy`](ForceLoop.lean#L17480) | [`Query.nonnegative`](ForceLoop.lean#L17246) · [`Query.fixed`](ForceLoop.lean#L17373) · [`Query.saving`](ForceLoop.lean#L17399) · [`Query.plan`](ForceLoop.lean#L17410) · [`Query.Ranked.gain`](ForceLoop.lean#L17432) |

## A unique crossing for a fixed observation set

| Lean theorem | Direct inputs |
|---|---|
| [`Query.slack_anti`](ForceLoop.lean#L17504) | — |
| [`Query.strict_gap`](ForceLoop.lean#L17513) | [`Query.slack_anti`](ForceLoop.lean#L17504) |
| [`Query.gap_zero`](ForceLoop.lean#L17520) | [`Query.slack_anti`](ForceLoop.lean#L17504) |
| [`Query.gap_iff`](ForceLoop.lean#L17536) | [`Query.strict_gap`](ForceLoop.lean#L17513) |

## A stable formula on the active quadratic piece

| Lean theorem | Direct inputs |
|---|---|
| [`Query.rationalized`](ForceLoop.lean#L17567) | — |
| [`Query.polynomial`](ForceLoop.lean#L17581) | — |
| [`Query.active_root`](ForceLoop.lean#L17604) | [`Query.rationalized`](ForceLoop.lean#L17567) · [`Query.polynomial`](ForceLoop.lean#L17581) |

## The observed and missing blocks at a crossing

| Lean theorem | Direct inputs |
|---|---|
| [`Query.scaled`](ForceLoop.lean#L17663) | — |
| [`Query.signs`](ForceLoop.lean#L17675) | — |
| [`Query.uncovered`](ForceLoop.lean#L17689) | — |
| [`Query.exhaustive`](ForceLoop.lean#L17698) | — |
| [`Query.arbitrary_scale`](ForceLoop.lean#L17708) | [`Query.scaled`](ForceLoop.lean#L17663) · [`Query.signs`](ForceLoop.lean#L17675) · [`Query.exhaustive`](ForceLoop.lean#L17698) |
| [`Query.root_value`](ForceLoop.lean#L17717) | [`Query.gap_zero`](ForceLoop.lean#L17520) · [`Query.gap_iff`](ForceLoop.lean#L17536) · [`Query.active_root`](ForceLoop.lean#L17604) · [`Query.scaled`](ForceLoop.lean#L17663) · [`Query.signs`](ForceLoop.lean#L17675) · [`Query.uncovered`](ForceLoop.lean#L17689) |

## The largest admissible error amplitude under a query budget

| Lean theorem | Direct inputs |
|---|---|
| [`Query.amplitude_limit`](ForceLoop.lean#L17751) | [`Query.exact_policy`](ForceLoop.lean#L17385) · [`Query.root_value`](ForceLoop.lean#L17717) |
| [`Query.unlimited`](ForceLoop.lean#L17772) | [`Query.fixed`](ForceLoop.lean#L17373) · [`Query.arbitrary_scale`](ForceLoop.lean#L17708) · [`Query.amplitude_limit`](ForceLoop.lean#L17751) |
| [`Query.largest_fails`](ForceLoop.lean#L17785) | — |

## A relative test after physical assembly

| Lean theorem | Direct inputs |
|---|---|
| [`Query.support_bound`](ForceLoop.lean#L17811) | [`weak_work`](ForceLoop.lean#L3729) |
| [`Query.support_hit`](ForceLoop.lean#L17822) | [`attain_ball`](ForceLoop.lean#L2492) · [`weak_work`](ForceLoop.lean#L3729) |
| [`Query.support_test`](ForceLoop.lean#L17834) | [`attain_ball`](ForceLoop.lean#L2492) · [`Query.support_bound`](ForceLoop.lean#L17811) · [`Query.support_hit`](ForceLoop.lean#L17822) |
| [`Query.physical_force`](ForceLoop.lean#L17850) | [`margin_pos`](ForceLoop.lean#L5765) · [`complete_ball`](ForceLoop.lean#L5777) · [`Query.support_test`](ForceLoop.lean#L17834) |

## Worst-case absolute error under partial assembly

| Lean theorem | Direct inputs |
|---|---|
| [`Query.split`](ForceLoop.lean#L17886) | — |
| [`Query.opposite`](ForceLoop.lean#L17895) | — |
| [`Query.absolute_queries`](ForceLoop.lean#L17899) | [`Query.support_test`](ForceLoop.lean#L17834) · [`Query.split`](ForceLoop.lean#L17886) · [`Query.opposite`](ForceLoop.lean#L17895) |

## One shared reaction and two terminal forces

| Lean theorem | Direct inputs |
|---|---|
| [`Joint.mirror`](ForceLoop.lean#L17977) | — |
| [`Joint.up`](ForceLoop.lean#L17979) | — |
| [`Joint.reflect`](ForceLoop.lean#L17982) | — |
| [`Joint.cross_symm`](ForceLoop.lean#L17986) | [`Joint.mirror`](ForceLoop.lean#L17977) · [`Joint.reflect`](ForceLoop.lean#L17982) |
| [`Joint.one_unknown`](ForceLoop.lean#L17993) | — |
| [`Joint.obstruct`](ForceLoop.lean#L18001) | [`Query.free_lower`](ForceLoop.lean#L17148) |
| [`Joint.cross_limit`](ForceLoop.lean#L18015) | — |

## Fixed and sequential thresholds for three components

| Lean theorem | Direct inputs |
|---|---|
| [`Joint.levels`](ForceLoop.lean#L18034) | — |
| [`Joint.level_eq`](ForceLoop.lean#L18050) | — |
| [`Joint.fixed_ok`](ForceLoop.lean#L18062) | [`Joint.one_unknown`](ForceLoop.lean#L17993) · [`Joint.levels`](ForceLoop.lean#L18034) |
| [`Joint.adaptive_ok`](ForceLoop.lean#L18084) | [`Joint.one_unknown`](ForceLoop.lean#L17993) · [`Joint.levels`](ForceLoop.lean#L18034) · [`Joint.level_eq`](ForceLoop.lean#L18050) |

## Adverse replies for each first observation

| Lean theorem | Direct inputs |
|---|---|
| [`Joint.middle_limit`](ForceLoop.lean#L18110) | [`Joint.obstruct`](ForceLoop.lean#L18001) · [`Joint.levels`](ForceLoop.lean#L18034) · [`Joint.level_eq`](ForceLoop.lean#L18050) |
| [`Joint.terminal_limit`](ForceLoop.lean#L18116) | [`Joint.obstruct`](ForceLoop.lean#L18001) |
| [`Joint.both_terminals`](ForceLoop.lean#L18138) | [`Joint.cross_limit`](ForceLoop.lean#L18015) |

## A strict separation with two observations

| Lean theorem | Direct inputs |
|---|---|
| [`Joint.Side.up`](ForceLoop.lean#L18180) | [`Joint.up`](ForceLoop.lean#L17979) |
| [`Joint.signs`](ForceLoop.lean#L18184) | [`Joint.mirror`](ForceLoop.lean#L17977) · [`Joint.cross_symm`](ForceLoop.lean#L17986) |
| [`Joint.right_iff`](ForceLoop.lean#L18197) | [`Joint.fixed_ok`](ForceLoop.lean#L18062) · [`Joint.terminal_limit`](ForceLoop.lean#L18116) · [`Joint.both_terminals`](ForceLoop.lean#L18138) · [`Joint.Side.up`](ForceLoop.lean#L18180) |
| [`Joint.fixed_iff`](ForceLoop.lean#L18206) | [`Joint.fixed_ok`](ForceLoop.lean#L18062) · [`Joint.Side.up`](ForceLoop.lean#L18180) · [`Joint.signs`](ForceLoop.lean#L18184) · [`Joint.right_iff`](ForceLoop.lean#L18197) |
| [`Joint.first_iff`](ForceLoop.lean#L18214) | [`Joint.adaptive_ok`](ForceLoop.lean#L18084) · [`Joint.middle_limit`](ForceLoop.lean#L18110) · [`Joint.Side.up`](ForceLoop.lean#L18180) |
| [`Joint.adaptive_iff`](ForceLoop.lean#L18228) | [`Joint.levels`](ForceLoop.lean#L18034) · [`Joint.signs`](ForceLoop.lean#L18184) · [`Joint.right_iff`](ForceLoop.lean#L18197) · [`Joint.first_iff`](ForceLoop.lean#L18214) |
| [`Joint.strict_value`](ForceLoop.lean#L18233) | [`Joint.fixed_iff`](ForceLoop.lean#L18206) · [`Joint.adaptive_iff`](ForceLoop.lean#L18228) |
| [`Joint.simple_choice`](ForceLoop.lean#L18237) | [`Joint.strict_value`](ForceLoop.lean#L18233) |

## An unequal uncertainty radius for the shared force

| Lean theorem | Direct inputs |
|---|---|
| [`Joint.flip`](ForceLoop.lean#L18288) | — |
| [`Joint.swap`](ForceLoop.lean#L18290) | [`Joint.reflect`](ForceLoop.lean#L17982) · [`Joint.flip`](ForceLoop.lean#L18288) |
| [`Joint.shrink`](ForceLoop.lean#L18295) | — |
| [`Joint.ends_valid`](ForceLoop.lean#L18300) | [`Joint.up`](ForceLoop.lean#L17979) |
| [`Joint.ends_limit`](ForceLoop.lean#L18320) | — |

## The exact two-observation tradeoff for arbitrary radius

| Lean theorem | Direct inputs |
|---|---|
| [`Joint.small_middle`](ForceLoop.lean#L18345) | — |
| [`Joint.side_budget`](ForceLoop.lean#L18360) | [`Joint.obstruct`](ForceLoop.lean#L18001) · [`Joint.middle_limit`](ForceLoop.lean#L18110) · [`Joint.small_middle`](ForceLoop.lean#L18345) |
| [`Joint.end_first`](ForceLoop.lean#L18386) | [`Joint.ends_limit`](ForceLoop.lean#L18320) · [`Joint.side_budget`](ForceLoop.lean#L18360) |
| [`Joint.given_pair`](ForceLoop.lean#L18393) | [`Joint.fixed_ok`](ForceLoop.lean#L18062) · [`Joint.Side.up`](ForceLoop.lean#L18180) · [`Joint.flip`](ForceLoop.lean#L18288) · [`Joint.ends_valid`](ForceLoop.lean#L18300) · [`Joint.end_first`](ForceLoop.lean#L18386) |
| [`Joint.middle_first`](ForceLoop.lean#L18409) | [`Joint.adaptive_ok`](ForceLoop.lean#L18084) · [`Joint.middle_limit`](ForceLoop.lean#L18110) · [`Joint.Side.up`](ForceLoop.lean#L18180) |
| [`Joint.sequential_pair`](ForceLoop.lean#L18424) | [`Joint.levels`](ForceLoop.lean#L18034) · [`Joint.flip`](ForceLoop.lean#L18288) · [`Joint.swap`](ForceLoop.lean#L18290) · [`Joint.ends_valid`](ForceLoop.lean#L18300) · [`Joint.end_first`](ForceLoop.lean#L18386) · [`Joint.middle_first`](ForceLoop.lean#L18409) |

## When adapting the second observation matters

| Lean theorem | Direct inputs |
|---|---|
| [`Joint.switch_fixed`](ForceLoop.lean#L18458) | — |
| [`Joint.strict_adapt`](ForceLoop.lean#L18468) | [`Joint.levels`](ForceLoop.lean#L18034) · [`Joint.given_pair`](ForceLoop.lean#L18393) · [`Joint.sequential_pair`](ForceLoop.lean#L18424) |
| [`Joint.known_shared`](ForceLoop.lean#L18499) | [`Query.free_lower`](ForceLoop.lean#L17148) |
| [`Joint.one_query`](ForceLoop.lean#L18528) | [`Joint.up`](ForceLoop.lean#L17979) · [`Joint.shrink`](ForceLoop.lean#L18295) · [`Joint.ends_limit`](ForceLoop.lean#L18320) · [`Joint.known_shared`](ForceLoop.lean#L18499) |

## Reduction to the extreme force configurations

| Lean theorem | Direct inputs |
|---|---|
| [`Joint.symmetry`](ForceLoop.lean#L18577) | [`Joint.flip`](ForceLoop.lean#L18288) |
| [`Joint.segment`](ForceLoop.lean#L18601) | — |
| [`Joint.no_reads`](ForceLoop.lean#L18610) | [`Joint.segment`](ForceLoop.lean#L18601) |

## The two endpoint solutions without observations

| Lean theorem | Direct inputs |
|---|---|
| [`Joint.no_limit`](ForceLoop.lean#L18650) | — |
| [`Joint.third`](ForceLoop.lean#L18657) | — |
| [`Joint.near`](ForceLoop.lean#L18662) | [`Joint.third`](ForceLoop.lean#L18657) |
| [`Joint.far`](ForceLoop.lean#L18678) | [`Joint.third`](ForceLoop.lean#L18657) |

## A three-branch formula for the initial accuracy

| Lean theorem | Direct inputs |
|---|---|
| [`Joint.balance`](ForceLoop.lean#L18715) | [`Joint.third`](ForceLoop.lean#L18657) |
| [`Joint.initial_iff`](ForceLoop.lean#L18766) | [`Joint.up`](ForceLoop.lean#L17979) · [`Joint.symmetry`](ForceLoop.lean#L18577) · [`Joint.no_reads`](ForceLoop.lean#L18610) · [`Joint.no_limit`](ForceLoop.lean#L18650) · [`Joint.near`](ForceLoop.lean#L18662) · [`Joint.far`](ForceLoop.lean#L18678) · [`Joint.balance`](ForceLoop.lean#L18715) |

## Geometry after one terminal observation

| Lean theorem | Direct inputs |
|---|---|
| [`Joint.mixed`](ForceLoop.lean#L18815) | — |
| [`Joint.geometry`](ForceLoop.lean#L18819) | [`Joint.mixed`](ForceLoop.lean#L18815) |
| [`Joint.small_range`](ForceLoop.lean#L18835) | [`Joint.mixed`](ForceLoop.lean#L18815) · [`Joint.geometry`](ForceLoop.lean#L18819) |
| [`Joint.touch`](ForceLoop.lean#L18846) | [`Joint.geometry`](ForceLoop.lean#L18819) |

## Two consistent completions of a terminal reply

| Lean theorem | Direct inputs |
|---|---|
| [`Joint.two_values`](ForceLoop.lean#L18869) | — |
| [`Joint.after_lower`](ForceLoop.lean#L18891) | [`Joint.flip`](ForceLoop.lean#L18288) · [`Joint.mixed`](ForceLoop.lean#L18815) · [`Joint.geometry`](ForceLoop.lean#L18819) · [`Joint.two_values`](ForceLoop.lean#L18869) |

## Attaining the two-completion bound

| Lean theorem | Direct inputs |
|---|---|
| [`Joint.cover`](ForceLoop.lean#L18929) | — |
| [`Joint.edge`](ForceLoop.lean#L18934) | — |
| [`Joint.after_upper`](ForceLoop.lean#L18945) | [`Joint.up`](ForceLoop.lean#L17979) · [`Joint.geometry`](ForceLoop.lean#L18819) · [`Joint.small_range`](ForceLoop.lean#L18835) · [`Joint.touch`](ForceLoop.lean#L18846) · [`Joint.cover`](ForceLoop.lean#L18929) · [`Joint.edge`](ForceLoop.lean#L18934) |
| [`Joint.equal_radii`](ForceLoop.lean#L18970) | [`Joint.mixed`](ForceLoop.lean#L18815) · [`Joint.geometry`](ForceLoop.lean#L18819) |

## Sharp relative accuracy at every observation budget

| Lean theorem | Direct inputs |
|---|---|
| [`Joint.limit_end`](ForceLoop.lean#L18998) | [`Joint.after_lower`](ForceLoop.lean#L18891) |
| [`Joint.read_center`](ForceLoop.lean#L19007) | [`Joint.up`](ForceLoop.lean#L17979) · [`Joint.shrink`](ForceLoop.lean#L18295) |
| [`Joint.any_first`](ForceLoop.lean#L19017) | [`Joint.reflect`](ForceLoop.lean#L17982) · [`Joint.flip`](ForceLoop.lean#L18288) · [`Joint.known_shared`](ForceLoop.lean#L18499) · [`Joint.after_upper`](ForceLoop.lean#L18945) · [`Joint.equal_radii`](ForceLoop.lean#L18970) · [`Joint.limit_end`](ForceLoop.lean#L18998) · [`Joint.read_center`](ForceLoop.lean#L19007) |
| [`Joint.three_reads`](ForceLoop.lean#L19039) | — |
| [`Joint.cost_curve`](ForceLoop.lean#L19042) | [`Joint.given_pair`](ForceLoop.lean#L18393) · [`Joint.sequential_pair`](ForceLoop.lean#L18424) · [`Joint.initial_iff`](ForceLoop.lean#L18766) · [`Joint.any_first`](ForceLoop.lean#L19017) · [`Joint.three_reads`](ForceLoop.lean#L19039) |

## The limiting constant at the majorant boundary

| Lean theorem | Direct inputs |
|---|---|
| [`QuadraticRun.increments`](ForceLoop.lean#L19062) | — |
| [`QuadraticRun.critical_radii`](ForceLoop.lean#L19069) | [`Correction.Radii.diff`](ForceLoop.lean#L15647) · [`Correction.next_rung`](ForceLoop.lean#L15665) · [`Correction.Radii.track`](ForceLoop.lean#L15669) · [`Correction.Radii.limit`](ForceLoop.lean#L15678) · [`QuadraticRun.increments`](ForceLoop.lean#L19062) |

## The fitted residual as a quadratic iteration

| Lean theorem | Direct inputs |
|---|---|
| [`QuadraticRun.iterate_step`](ForceLoop.lean#L19130) | — |
| [`QuadraticRun.moved`](ForceLoop.lean#L19133) | — |
| [`QuadraticRun.factor`](ForceLoop.lean#L19136) | — |
| [`QuadraticRun.identity`](ForceLoop.lean#L19140) | — |
| [`QuadraticRun.top`](ForceLoop.lean#L19143) | — |
| [`QuadraticRun.span`](ForceLoop.lean#L19147) | — |
| [`QuadraticRun.invariant`](ForceLoop.lean#L19152) | [`QuadraticRun.span`](ForceLoop.lean#L19147) |
| [`QuadraticRun.admissible`](ForceLoop.lean#L19160) | [`QuadraticRun.iterate_step`](ForceLoop.lean#L19130) · [`QuadraticRun.top`](ForceLoop.lean#L19143) · [`QuadraticRun.invariant`](ForceLoop.lean#L19152) |
| [`QuadraticRun.reverse_bound`](ForceLoop.lean#L19174) | [`QuadraticRun.span`](ForceLoop.lean#L19147) |

## Two-step contraction and the critical endpoint

| Lean theorem | Direct inputs |
|---|---|
| [`QuadraticRun.two_step`](ForceLoop.lean#L19204) | [`QuadraticRun.factor`](ForceLoop.lean#L19136) · [`QuadraticRun.identity`](ForceLoop.lean#L19140) · [`QuadraticRun.span`](ForceLoop.lean#L19147) · [`QuadraticRun.reverse_bound`](ForceLoop.lean#L19174) |
| [`QuadraticRun.envelope`](ForceLoop.lean#L19236) | [`QuadraticRun.iterate_step`](ForceLoop.lean#L19130) · [`QuadraticRun.admissible`](ForceLoop.lean#L19160) · [`QuadraticRun.two_step`](ForceLoop.lean#L19204) |
| [`QuadraticRun.vanishing`](ForceLoop.lean#L19248) | — |
| [`QuadraticRun.attracts`](ForceLoop.lean#L19270) | [`QuadraticRun.envelope`](ForceLoop.lean#L19236) · [`QuadraticRun.vanishing`](ForceLoop.lean#L19248) |

## Exact basin and escape of the scalar field update

| Lean theorem | Direct inputs |
|---|---|
| [`QuadraticRun.negative`](ForceLoop.lean#L19290) | [`QuadraticRun.iterate_step`](ForceLoop.lean#L19130) |
| [`QuadraticRun.from_next`](ForceLoop.lean#L19303) | — |
| [`QuadraticRun.outside`](ForceLoop.lean#L19306) | [`QuadraticRun.negative`](ForceLoop.lean#L19290) · [`QuadraticRun.from_next`](ForceLoop.lean#L19303) |
| [`QuadraticRun.endpoint`](ForceLoop.lean#L19315) | [`QuadraticRun.from_next`](ForceLoop.lean#L19303) |
| [`QuadraticRun.basin`](ForceLoop.lean#L19326) | [`QuadraticRun.attracts`](ForceLoop.lean#L19270) · [`QuadraticRun.outside`](ForceLoop.lean#L19306) · [`QuadraticRun.endpoint`](ForceLoop.lean#L19315) |

## Critical slowing at a period doubling

| Lean theorem | Direct inputs |
|---|---|
| [`QuadraticRun.critical_rate`](ForceLoop.lean#L19351) | [`QuadraticRun.increments`](ForceLoop.lean#L19062) |

## An attracting orbit of period two

| Lean theorem | Direct inputs |
|---|---|
| [`QuadraticRun.pair_cycle`](ForceLoop.lean#L19420) | — |
| [`QuadraticRun.err_deriv`](ForceLoop.lean#L19429) | — |
| [`QuadraticRun.pair_attracts`](ForceLoop.lean#L19435) | [`ScalarDynamics.relaxed_attract`](ForceLoop.lean#L15086) · [`QuadraticRun.pair_cycle`](ForceLoop.lean#L19420) · [`QuadraticRun.err_deriv`](ForceLoop.lean#L19429) |
| [`QuadraticRun.expands`](ForceLoop.lean#L19457) | — |
| [`QuadraticRun.unstable`](ForceLoop.lean#L19463) | [`QuadraticRun.expands`](ForceLoop.lean#L19457) |

## From fitted weights to the relaxation boundary

| Lean theorem | Direct inputs |
|---|---|
| [`QuadraticRun.positive_step`](ForceLoop.lean#L19516) | [`SeriesBar.curve_pos`](ForceLoop.lean#L13806) · [`SeriesBar.slope_small`](ForceLoop.lean#L13813) |
| [`QuadraticRun.physical_change`](ForceLoop.lean#L19521) | [`SeriesBar.proxy_form`](ForceLoop.lean#L13915) |
| [`QuadraticRun.evolution`](ForceLoop.lean#L19531) | [`QuadraticRun.iterate_step`](ForceLoop.lean#L19130) · [`QuadraticRun.moved`](ForceLoop.lean#L19133) · [`QuadraticRun.physical_change`](ForceLoop.lean#L19521) |
| [`QuadraticRun.training_basin`](ForceLoop.lean#L19541) | [`QuadraticRun.basin`](ForceLoop.lean#L19326) · [`QuadraticRun.positive_step`](ForceLoop.lean#L19516) · [`QuadraticRun.evolution`](ForceLoop.lean#L19531) |
| [`QuadraticRun.training_rate`](ForceLoop.lean#L19565) | [`SeriesBar.curve_pos`](ForceLoop.lean#L13806) · [`QuadraticRun.critical_rate`](ForceLoop.lean#L19351) · [`QuadraticRun.positive_step`](ForceLoop.lean#L19516) · [`QuadraticRun.physical_change`](ForceLoop.lean#L19521) · [`QuadraticRun.training_basin`](ForceLoop.lean#L19541) |

## Rate and loss of convergence of the fitted model

| Lean theorem | Direct inputs |
|---|---|
| [`QuadraticRun.no_hit`](ForceLoop.lean#L19604) | — |
| [`QuadraticRun.from_zero`](ForceLoop.lean#L19609) | [`SeriesBar.curve_pos`](ForceLoop.lean#L13806) · [`SeriesBar.slope_small`](ForceLoop.lean#L13813) · [`QuadraticRun.physical_change`](ForceLoop.lean#L19521) · [`QuadraticRun.training_rate`](ForceLoop.lean#L19565) · [`QuadraticRun.no_hit`](ForceLoop.lean#L19604) |
| [`QuadraticRun.beyond`](ForceLoop.lean#L19633) | [`QuadraticRun.unstable`](ForceLoop.lean#L19463) · [`QuadraticRun.positive_step`](ForceLoop.lean#L19516) · [`QuadraticRun.physical_change`](ForceLoop.lean#L19521) |

## Scalar least squares as an average of secants

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.aitken_chord`](ForceLoop.lean#L19675) | [`aitken_secant`](ForceLoop.lean#L1113) |
| [`CurrentRow.mean_identity`](ForceLoop.lean#L19678) | [`scalar_iqn_cancel`](ForceLoop.lean#L1121) |
| [`CurrentRow.mean_bracket`](ForceLoop.lean#L19696) | [`CurrentRow.mean_identity`](ForceLoop.lean#L19678) |

## One-sided shape and two-sided slope bounds

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.of_convex`](ForceLoop.lean#L19750) | — |
| [`CurrentRow.Sector.radial`](ForceLoop.lean#L19758) | — |
| [`CurrentRow.Sector.lines`](ForceLoop.lean#L19762) | — |
| [`CurrentRow.no_cross`](ForceLoop.lean#L19773) | — |

## An asymmetric interval for a secant

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.Sector.factor_lt`](ForceLoop.lean#L19804) | — |
| [`CurrentRow.one_side`](ForceLoop.lean#L19809) | — |
| [`CurrentRow.upper`](ForceLoop.lean#L19820) | [`CurrentRow.one_side`](ForceLoop.lean#L19809) |
| [`CurrentRow.lower`](ForceLoop.lean#L19841) | [`CurrentRow.one_side`](ForceLoop.lean#L19809) |
| [`CurrentRow.shrink_chord`](ForceLoop.lean#L19851) | [`CurrentRow.Sector.radial`](ForceLoop.lean#L19758) · [`CurrentRow.Sector.lines`](ForceLoop.lean#L19762) · [`CurrentRow.no_cross`](ForceLoop.lean#L19773) · [`CurrentRow.Sector.factor_lt`](ForceLoop.lean#L19804) · [`CurrentRow.upper`](ForceLoop.lean#L19820) · [`CurrentRow.lower`](ForceLoop.lean#L19841) |

## Invariant intervals for scalar multisecant steps

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.shrink_iqn`](ForceLoop.lean#L19879) | [`CurrentRow.mean_bracket`](ForceLoop.lean#L19696) · [`CurrentRow.shrink_chord`](ForceLoop.lean#L19851) |
| [`CurrentRow.shrink_step`](ForceLoop.lean#L19898) | [`CurrentRow.Sector.factor_lt`](ForceLoop.lean#L19804) · [`CurrentRow.shrink_iqn`](ForceLoop.lean#L19879) |
| [`CurrentRow.preserve`](ForceLoop.lean#L19912) | [`CurrentRow.Sector.factor_lt`](ForceLoop.lean#L19804) · [`CurrentRow.shrink_step`](ForceLoop.lean#L19898) |

## Convergence when old states expire

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.epochs`](ForceLoop.lean#L19950) | [`CurrentRow.Sector.factor_lt`](ForceLoop.lean#L19804) · [`CurrentRow.shrink_step`](ForceLoop.lean#L19898) |
| [`CurrentRow.forget_old`](ForceLoop.lean#L19969) | [`CurrentRow.Sector.factor_lt`](ForceLoop.lean#L19804) · [`CurrentRow.epochs`](ForceLoop.lean#L19950) |
| [`CurrentRow.bounded_age`](ForceLoop.lean#L19986) | [`CurrentRow.epochs`](ForceLoop.lean#L19950) · [`CurrentRow.forget_old`](ForceLoop.lean#L19969) |

## Upper crossings with an arbitrary anchor

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.gauge_pos`](ForceLoop.lean#L20019) | — |
| [`CurrentRow.gauge_below`](ForceLoop.lean#L20026) | — |
| [`CurrentRow.gauge_above`](ForceLoop.lean#L20033) | — |
| [`CurrentRow.single_drop`](ForceLoop.lean#L20038) | — |
| [`CurrentRow.cross_drop`](ForceLoop.lean#L20048) | [`CurrentRow.Sector.radial`](ForceLoop.lean#L19758) · [`CurrentRow.no_cross`](ForceLoop.lean#L19773) |

## Loss of a one-sided quadratic potential

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.progress`](ForceLoop.lean#L20084) | — |
| [`CurrentRow.chord_drop`](ForceLoop.lean#L20111) | [`CurrentRow.Sector.radial`](ForceLoop.lean#L19758) · [`CurrentRow.Sector.lines`](ForceLoop.lean#L19762) · [`CurrentRow.single_drop`](ForceLoop.lean#L20038) · [`CurrentRow.cross_drop`](ForceLoop.lean#L20048) · [`CurrentRow.progress`](ForceLoop.lean#L20084) |
| [`CurrentRow.iqn_drop`](ForceLoop.lean#L20127) | [`CurrentRow.mean_bracket`](ForceLoop.lean#L19696) · [`CurrentRow.gauge_below`](ForceLoop.lean#L20026) · [`CurrentRow.gauge_above`](ForceLoop.lean#L20033) · [`CurrentRow.chord_drop`](ForceLoop.lean#L20111) |

## A uniform rate without a bound on history age

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.gauge_size`](ForceLoop.lean#L20154) | — |
| [`CurrentRow.riccati`](ForceLoop.lean#L20165) | — |
| [`CurrentRow.stale_rate`](ForceLoop.lean#L20184) | [`CurrentRow.gauge_pos`](ForceLoop.lean#L20019) · [`CurrentRow.iqn_drop`](ForceLoop.lean#L20127) · [`CurrentRow.gauge_size`](ForceLoop.lean#L20154) · [`CurrentRow.riccati`](ForceLoop.lean#L20165) |
| [`CurrentRow.stale`](ForceLoop.lean#L20219) | [`CurrentRow.stale_rate`](ForceLoop.lean#L20184) |

## A convex force law with two slopes

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.single`](ForceLoop.lean#L20246) | [`row_positive`](ForceLoop.lean#L1012) · [`CurrentRow.mean_bracket`](ForceLoop.lean#L19696) |
| [`CurrentRow.reuse`](ForceLoop.lean#L20253) | [`row_positive`](ForceLoop.lean#L1012) · [`CurrentRow.single`](ForceLoop.lean#L20246) |
| [`CurrentRow.ramp_bounds`](ForceLoop.lean#L20263) | — |
| [`CurrentRow.ramp_slope`](ForceLoop.lean#L20272) | [`CurrentRow.ramp_bounds`](ForceLoop.lean#L20263) |
| [`CurrentRow.ramp_sector`](ForceLoop.lean#L20285) | [`CurrentRow.ramp_slope`](ForceLoop.lean#L20272) |

## Reuse of one fixed residual

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.Anchor.first`](ForceLoop.lean#L20326) | — |
| [`CurrentRow.Anchor.step`](ForceLoop.lean#L20331) | [`CurrentRow.Anchor.first`](ForceLoop.lean#L20326) |
| [`CurrentRow.Anchor.norm_le`](ForceLoop.lean#L20361) | — |
| [`CurrentRow.Anchor.domain`](ForceLoop.lean#L20366) | [`CurrentRow.Anchor.norm_le`](ForceLoop.lean#L20361) |
| [`CurrentRow.Anchor.method`](ForceLoop.lean#L20375) | [`CurrentRow.reuse`](ForceLoop.lean#L20253) · [`CurrentRow.Anchor.first`](ForceLoop.lean#L20326) · [`CurrentRow.Anchor.step`](ForceLoop.lean#L20331) · [`CurrentRow.Anchor.norm_le`](ForceLoop.lean#L20361) |

## Sharp slope ratio and worst-case order

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.Anchor.error`](ForceLoop.lean#L20409) | [`CurrentRow.Anchor.norm_le`](ForceLoop.lean#L20361) |
| [`CurrentRow.anchored_cycle`](ForceLoop.lean#L20422) | [`CurrentRow.Anchor.error`](ForceLoop.lean#L20409) |
| [`CurrentRow.memory_threshold`](ForceLoop.lean#L20457) | [`CurrentRow.stale`](ForceLoop.lean#L20219) · [`CurrentRow.ramp_sector`](ForceLoop.lean#L20285) · [`CurrentRow.Anchor.domain`](ForceLoop.lean#L20366) · [`CurrentRow.Anchor.method`](ForceLoop.lean#L20375) · [`CurrentRow.anchored_cycle`](ForceLoop.lean#L20422) |
| [`CurrentRow.anchored_slow`](ForceLoop.lean#L20467) | [`CurrentRow.Anchor.error`](ForceLoop.lean#L20409) |

## Projective coordinates at the two quadratic roots

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.Quadratic.positive`](ForceLoop.lean#L20518) | — |
| [`CurrentRow.Quadratic.root`](ForceLoop.lean#L20521) | — |
| [`CurrentRow.Quadratic.start`](ForceLoop.lean#L20524) | [`CurrentRow.Quadratic.positive`](ForceLoop.lean#L20518) |
| [`CurrentRow.Quadratic.small`](ForceLoop.lean#L20532) | [`CurrentRow.Quadratic.positive`](ForceLoop.lean#L20518) |
| [`CurrentRow.transform`](ForceLoop.lean#L20538) | [`CurrentRow.Quadratic.positive`](ForceLoop.lean#L20518) |
| [`CurrentRow.coord_le`](ForceLoop.lean#L20562) | — |
| [`CurrentRow.coord_between`](ForceLoop.lean#L20567) | [`CurrentRow.coord_le`](ForceLoop.lean#L20562) |

## Convergence for any nonzero row of the fitted quadratic

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.accelerated`](ForceLoop.lean#L20595) | [`CurrentRow.mean_bracket`](ForceLoop.lean#L19696) · [`CurrentRow.Quadratic.positive`](ForceLoop.lean#L20518) · [`CurrentRow.Quadratic.small`](ForceLoop.lean#L20532) · [`CurrentRow.transform`](ForceLoop.lean#L20538) · [`CurrentRow.coord_between`](ForceLoop.lean#L20567) |
| [`CurrentRow.powers`](ForceLoop.lean#L20609) | [`CurrentRow.accelerated`](ForceLoop.lean#L20595) |
| [`CurrentRow.projective_limit`](ForceLoop.lean#L20637) | [`CurrentRow.Quadratic.positive`](ForceLoop.lean#L20518) · [`CurrentRow.Quadratic.small`](ForceLoop.lean#L20532) · [`CurrentRow.powers`](ForceLoop.lean#L20609) |

## Availability of the last column before convergence

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.Quadratic.inject`](ForceLoop.lean#L20680) | — |
| [`CurrentRow.different`](ForceLoop.lean#L20687) | [`CurrentRow.mean_bracket`](ForceLoop.lean#L19696) · [`CurrentRow.Quadratic.root`](ForceLoop.lean#L20521) · [`CurrentRow.transform`](ForceLoop.lean#L20538) · [`CurrentRow.Quadratic.inject`](ForceLoop.lean#L20680) |
| [`CurrentRow.valid`](ForceLoop.lean#L20722) | [`row_positive`](ForceLoop.lean#L1012) · [`CurrentRow.mean_bracket`](ForceLoop.lean#L19696) · [`CurrentRow.Quadratic.start`](ForceLoop.lean#L20524) · [`CurrentRow.transform`](ForceLoop.lean#L20538) · [`CurrentRow.Quadratic.inject`](ForceLoop.lean#L20680) · [`CurrentRow.different`](ForceLoop.lean#L20687) |

## Fibonacci powers and the true displacement

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.Iteration.converge`](ForceLoop.lean#L20786) | [`CurrentRow.projective_limit`](ForceLoop.lean#L20637) · [`CurrentRow.valid`](ForceLoop.lean#L20722) |
| [`CurrentRow.Dynamic.next`](ForceLoop.lean#L20802) | [`CurrentRow.aitken_chord`](ForceLoop.lean#L19675) |
| [`CurrentRow.Dynamic.rows`](ForceLoop.lean#L20807) | [`CurrentRow.single`](ForceLoop.lean#L20246) · [`CurrentRow.Dynamic.next`](ForceLoop.lean#L20802) |
| [`CurrentRow.Dynamic.product`](ForceLoop.lean#L20816) | [`CurrentRow.Quadratic.root`](ForceLoop.lean#L20521) · [`CurrentRow.transform`](ForceLoop.lean#L20538) · [`CurrentRow.valid`](ForceLoop.lean#L20722) · [`CurrentRow.Dynamic.next`](ForceLoop.lean#L20802) · [`CurrentRow.Dynamic.rows`](ForceLoop.lean#L20807) |
| [`CurrentRow.Dynamic.fibonacci`](ForceLoop.lean#L20826) | [`CurrentRow.Dynamic.product`](ForceLoop.lean#L20816) |
| [`CurrentRow.fitted`](ForceLoop.lean#L20848) | [`SeriesBar.curve_pos`](ForceLoop.lean#L13806) · [`SeriesBar.slope_small`](ForceLoop.lean#L13813) |
| [`CurrentRow.IQN_and_FE`](ForceLoop.lean#L20857) | [`SeriesBar.alignment`](ForceLoop.lean#L13933) · [`CurrentRow.Quadratic.inject`](ForceLoop.lean#L20680) · [`CurrentRow.Iteration.converge`](ForceLoop.lean#L20786) · [`CurrentRow.fitted`](ForceLoop.lean#L20848) |

## Executions for prescribed memory and dynamic relaxation

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.recurrence`](ForceLoop.lean#L20910) | — |
| [`CurrentRow.fixed`](ForceLoop.lean#L20917) | — |
| [`CurrentRow.sliding`](ForceLoop.lean#L20921) | [`CurrentRow.recurrence`](ForceLoop.lean#L20910) · [`CurrentRow.fixed`](ForceLoop.lean#L20917) |
| [`CurrentRow.dynamic_exists`](ForceLoop.lean#L20930) | — |
| [`CurrentRow.fitted_root`](ForceLoop.lean#L20946) | [`SeriesBar.curve_pos`](ForceLoop.lean#L13806) · [`SeriesBar.slope_small`](ForceLoop.lean#L13813) |

## Training loads and convergence to the physical interface

| Lean theorem | Direct inputs |
|---|---|
| [`CurrentRow.trained_limit`](ForceLoop.lean#L20984) | [`CurrentRow.valid`](ForceLoop.lean#L20722) · [`CurrentRow.fitted`](ForceLoop.lean#L20848) · [`CurrentRow.IQN_and_FE`](ForceLoop.lean#L20857) · [`CurrentRow.sliding`](ForceLoop.lean#L20921) · [`CurrentRow.fitted_root`](ForceLoop.lean#L20946) |
| [`CurrentRow.dynamic_limit`](ForceLoop.lean#L20999) | [`CurrentRow.valid`](ForceLoop.lean#L20722) · [`CurrentRow.Dynamic.rows`](ForceLoop.lean#L20807) · [`CurrentRow.Dynamic.fibonacci`](ForceLoop.lean#L20826) · [`CurrentRow.fitted`](ForceLoop.lean#L20848) · [`CurrentRow.IQN_and_FE`](ForceLoop.lean#L20857) · [`CurrentRow.fitted_root`](ForceLoop.lean#L20946) |

## A two-point sector in harmonic and free coordinates

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Bounds.upper`](ForceLoop.lean#L21036) | — |
| [`Condensed.Bounds.prod`](ForceLoop.lean#L21038) | [`Condensed.Bounds.upper`](ForceLoop.lean#L21036) |
| [`Condensed.shift`](ForceLoop.lean#L21040) | — |
| [`Condensed.symmetric`](ForceLoop.lean#L21057) | — |
| [`Condensed.linear`](ForceLoop.lean#L21065) | — |

## Sharpness with one symmetric rank-one update

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.rank_one`](ForceLoop.lean#L21088) | [`Condensed.shift`](ForceLoop.lean#L21040) · [`Condensed.linear`](ForceLoop.lean#L21065) |
| [`Condensed.match_one`](ForceLoop.lean#L21106) | [`Condensed.shift`](ForceLoop.lean#L21040) · [`Condensed.rank_one`](ForceLoop.lean#L21088) |
| [`Condensed.stiffness_zero`](ForceLoop.lean#L21125) | — |
| [`Condensed.project`](ForceLoop.lean#L21131) | [`Condensed.match_one`](ForceLoop.lean#L21106) · [`Condensed.stiffness_zero`](ForceLoop.lean#L21125) |

## Possible trace errors before local equilibrium

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.total_square`](ForceLoop.lean#L21159) | — |
| [`Condensed.Bounds.parts`](ForceLoop.lean#L21162) | [`Condensed.Bounds.upper`](ForceLoop.lean#L21036) |
| [`Condensed.Bounds.width`](ForceLoop.lean#L21168) | [`Condensed.Bounds.parts`](ForceLoop.lean#L21162) |
| [`Condensed.Bounds.product`](ForceLoop.lean#L21171) | [`Condensed.Bounds.upper`](ForceLoop.lean#L21036) |
| [`Condensed.Bounds.center`](ForceLoop.lean#L21179) | [`Condensed.Bounds.upper`](ForceLoop.lean#L21036) |
| [`Condensed.ball`](ForceLoop.lean#L21185) | [`Condensed.Bounds.prod`](ForceLoop.lean#L21038) · [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Bounds.product`](ForceLoop.lean#L21171) · [`Condensed.Bounds.center`](ForceLoop.lean#L21179) |
| [`Condensed.error_ball`](ForceLoop.lean#L21196) | [`Condensed.project`](ForceLoop.lean#L21131) · [`Condensed.Bounds.width`](ForceLoop.lean#L21168) · [`Condensed.ball`](ForceLoop.lean#L21185) |
| [`Condensed.Bounds.center_norm`](ForceLoop.lean#L21208) | [`Condensed.Bounds.parts`](ForceLoop.lean#L21162) |

## A posteriori tests for arbitrary interface steps

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.reach`](ForceLoop.lean#L21225) | [`farthest`](ForceLoop.lean#L5787) |
| [`Condensed.absolute`](ForceLoop.lean#L21239) | [`Condensed.Bounds.width`](ForceLoop.lean#L21168) · [`Condensed.error_ball`](ForceLoop.lean#L21196) · [`Condensed.reach`](ForceLoop.lean#L21225) |
| [`Condensed.tolerance`](ForceLoop.lean#L21245) | [`Condensed.Bounds.center_norm`](ForceLoop.lean#L21208) · [`Condensed.absolute`](ForceLoop.lean#L21239) |
| [`Condensed.test`](ForceLoop.lean#L21253) | [`complete_ball`](ForceLoop.lean#L5777) · [`Condensed.Bounds.width`](ForceLoop.lean#L21168) · [`Condensed.error_ball`](ForceLoop.lean#L21196) · [`Condensed.reach`](ForceLoop.lean#L21225) |
| [`Condensed.fallback`](ForceLoop.lean#L21263) | [`Condensed.Bounds.center_norm`](ForceLoop.lean#L21208) |
| [`Condensed.best`](ForceLoop.lean#L21271) | [`Condensed.Bounds.center_norm`](ForceLoop.lean#L21208) · [`Condensed.fallback`](ForceLoop.lean#L21263) |
| [`Condensed.reduction`](ForceLoop.lean#L21287) | [`Condensed.test`](ForceLoop.lean#L21253) · [`Condensed.best`](ForceLoop.lean#L21271) |

## Exact critical ratio for a guaranteed improvement

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Bounds.gain_eq`](ForceLoop.lean#L21310) | [`Condensed.Bounds.prod`](ForceLoop.lean#L21038) |
| [`Condensed.Bounds.gain_pos`](ForceLoop.lean#L21318) | [`Condensed.Bounds.parts`](ForceLoop.lean#L21162) |
| [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) | [`Condensed.Bounds.upper`](ForceLoop.lean#L21036) |
| [`Condensed.Bounds.rate_eq`](ForceLoop.lean#L21325) | [`Condensed.Bounds.upper`](ForceLoop.lean#L21036) |
| [`Condensed.difference`](ForceLoop.lean#L21332) | [`Condensed.Bounds.prod`](ForceLoop.lean#L21038) · [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Bounds.product`](ForceLoop.lean#L21171) |
| [`Condensed.gap`](ForceLoop.lean#L21339) | [`Condensed.Bounds.prod`](ForceLoop.lean#L21038) · [`Condensed.Bounds.parts`](ForceLoop.lean#L21162) · [`Condensed.Bounds.width`](ForceLoop.lean#L21168) · [`Condensed.Bounds.gain_pos`](ForceLoop.lean#L21318) · [`Condensed.difference`](ForceLoop.lean#L21332) |
| [`Condensed.reaction`](ForceLoop.lean#L21348) | [`Condensed.error_ball`](ForceLoop.lean#L21196) · [`Condensed.Bounds.center_norm`](ForceLoop.lean#L21208) · [`Condensed.gap`](ForceLoop.lean#L21339) |
| [`Condensed.any_improvement`](ForceLoop.lean#L21352) | [`Condensed.Bounds.parts`](ForceLoop.lean#L21162) · [`Condensed.Bounds.width`](ForceLoop.lean#L21168) · [`Condensed.reduction`](ForceLoop.lean#L21287) · [`Condensed.gap`](ForceLoop.lean#L21339) |
| [`Condensed.sharp_rate`](ForceLoop.lean#L21365) | [`Condensed.Bounds.parts`](ForceLoop.lean#L21162) · [`Condensed.reduction`](ForceLoop.lean#L21287) · [`Condensed.Bounds.rate_eq`](ForceLoop.lean#L21325) |

## True condensed forces and relative force accuracy

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.force_set`](ForceLoop.lean#L21388) | [`Condensed.match_one`](ForceLoop.lean#L21106) · [`Condensed.stiffness_zero`](ForceLoop.lean#L21125) · [`Condensed.project`](ForceLoop.lean#L21131) · [`Condensed.reaction`](ForceLoop.lean#L21348) |
| [`Condensed.relative_force`](ForceLoop.lean#L21404) | [`complete_ball`](ForceLoop.lean#L5777) · [`Condensed.reach`](ForceLoop.lean#L21225) · [`Condensed.Bounds.gain_pos`](ForceLoop.lean#L21318) · [`Condensed.force_set`](ForceLoop.lean#L21388) |
| [`Condensed.direction_error`](ForceLoop.lean#L21420) | [`Condensed.project`](ForceLoop.lean#L21131) · [`Condensed.test`](ForceLoop.lean#L21253) |

## Free-field errors at prescribed trace accuracy

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.mixed`](ForceLoop.lean#L21442) | [`Condensed.Bounds.upper`](ForceLoop.lean#L21036) · [`Condensed.Bounds.prod`](ForceLoop.lean#L21038) · [`Condensed.Bounds.product`](ForceLoop.lean#L21171) · [`Condensed.Bounds.center`](ForceLoop.lean#L21179) · [`Condensed.Bounds.gain_eq`](ForceLoop.lean#L21310) |

## The crossover between stopping and taking a step

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.rest_pos`](ForceLoop.lean#L21487) | — |
| [`Condensed.insufficient`](ForceLoop.lean#L21490) | [`Condensed.Bounds.parts`](ForceLoop.lean#L21162) · [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Bounds.rate_eq`](ForceLoop.lean#L21325) · [`Condensed.rest_pos`](ForceLoop.lean#L21487) |
| [`Condensed.peak`](ForceLoop.lean#L21505) | [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Bounds.rate_eq`](ForceLoop.lean#L21325) · [`Condensed.rest_pos`](ForceLoop.lean#L21487) |
| [`Condensed.growing`](ForceLoop.lean#L21525) | [`Condensed.Bounds.parts`](ForceLoop.lean#L21162) |

## Sharp residual budget for free corrections

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.free_enough`](ForceLoop.lean#L21547) | [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.rest_pos`](ForceLoop.lean#L21487) · [`Condensed.insufficient`](ForceLoop.lean#L21490) · [`Condensed.peak`](ForceLoop.lean#L21505) · [`Condensed.growing`](ForceLoop.lean#L21525) |
| [`Condensed.free_iff`](ForceLoop.lean#L21560) | [`farthest`](ForceLoop.lean#L5787) · [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Bounds.rate_eq`](ForceLoop.lean#L21325) · [`Condensed.rest_pos`](ForceLoop.lean#L21487) · [`Condensed.insufficient`](ForceLoop.lean#L21490) · [`Condensed.peak`](ForceLoop.lean#L21505) · [`Condensed.free_enough`](ForceLoop.lean#L21547) |

## Interior relaxation and a finite call bound

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Bounds.identity`](ForceLoop.lean#L21614) | [`Condensed.Bounds.upper`](ForceLoop.lean#L21036) |
| [`Condensed.Bounds.weight_mul`](ForceLoop.lean#L21621) | [`Condensed.Bounds.upper`](ForceLoop.lean#L21036) |
| [`Condensed.smooth`](ForceLoop.lean#L21624) | [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Bounds.identity`](ForceLoop.lean#L21614) · [`Condensed.Bounds.weight_mul`](ForceLoop.lean#L21621) |
| [`Condensed.current`](ForceLoop.lean#L21645) | — |
| [`Condensed.cost`](ForceLoop.lean#L21649) | [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.smooth`](ForceLoop.lean#L21624) |
| [`Condensed.finite_cost`](ForceLoop.lean#L21662) | [`Condensed.Bounds.parts`](ForceLoop.lean#L21162) · [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.free_enough`](ForceLoop.lean#L21547) · [`Condensed.cost`](ForceLoop.lean#L21649) |
| [`Condensed.first_ready`](ForceLoop.lean#L21671) | [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.rest_pos`](ForceLoop.lean#L21487) · [`Condensed.finite_cost`](ForceLoop.lean#L21662) |

## Acceptance, correction and an outer step limit

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.certified`](ForceLoop.lean#L21704) | [`Condensed.fallback`](ForceLoop.lean#L21263) |
| [`Condensed.close_enough`](ForceLoop.lean#L21713) | [`Condensed.tolerance`](ForceLoop.lean#L21245) · [`Condensed.test`](ForceLoop.lean#L21253) |
| [`Condensed.geometric`](ForceLoop.lean#L21730) | [`Condensed.test`](ForceLoop.lean#L21253) · [`Condensed.certified`](ForceLoop.lean#L21704) |
| [`Condensed.outer_cost`](ForceLoop.lean#L21744) | [`Condensed.tolerance`](ForceLoop.lean#L21245) · [`Condensed.certified`](ForceLoop.lean#L21704) · [`Condensed.close_enough`](ForceLoop.lean#L21713) · [`Condensed.geometric`](ForceLoop.lean#L21730) |

## The first admissible field observation

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.correcting`](ForceLoop.lean#L21794) | — |
| [`Condensed.measured`](ForceLoop.lean#L21798) | [`Condensed.finite_cost`](ForceLoop.lean#L21662) · [`Condensed.first_ready`](ForceLoop.lean#L21671) · [`Condensed.correcting`](ForceLoop.lean#L21794) |
| [`Condensed.whole`](ForceLoop.lean#L21818) | [`Condensed.current`](ForceLoop.lean#L21645) |
| [`Condensed.selected`](ForceLoop.lean#L21825) | [`Condensed.project`](ForceLoop.lean#L21131) · [`Condensed.measured`](ForceLoop.lean#L21798) |

## Termination inside a sector neighborhood

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.stable`](ForceLoop.lean#L21865) | [`Condensed.test`](ForceLoop.lean#L21253) · [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.certified`](ForceLoop.lean#L21704) · [`Condensed.selected`](ForceLoop.lean#L21825) |
| [`Condensed.stopped`](ForceLoop.lean#L21885) | [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.outer_cost`](ForceLoop.lean#L21744) · [`Condensed.selected`](ForceLoop.lean#L21825) · [`Condensed.stable`](ForceLoop.lean#L21865) |
| [`Condensed.algorithm`](ForceLoop.lean#L21901) | [`Condensed.selected`](ForceLoop.lean#L21825) · [`Condensed.stable`](ForceLoop.lean#L21865) · [`Condensed.stopped`](ForceLoop.lean#L21885) |

## Element secants for cubic shear

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.aligned`](ForceLoop.lean#L21936) | — |
| [`Condensed.bounded`](ForceLoop.lean#L21941) | [`Condensed.aligned`](ForceLoop.lean#L21936) |
| [`Condensed.representation`](ForceLoop.lean#L21950) | — |
| [`Condensed.nonlinear_slope`](ForceLoop.lean#L21957) | [`Condensed.aligned`](ForceLoop.lean#L21936) · [`Condensed.bounded`](ForceLoop.lean#L21941) · [`Condensed.representation`](ForceLoop.lean#L21950) |
| [`Condensed.cubic_band`](ForceLoop.lean#L21968) | [`Condensed.aligned`](ForceLoop.lean#L21936) · [`Condensed.representation`](ForceLoop.lean#L21950) · [`Condensed.nonlinear_slope`](ForceLoop.lean#L21957) |

## Harmonic lifting and weak stress assembly

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.displacement`](ForceLoop.lean#L22030) | — |
| [`Condensed.Patch.work`](ForceLoop.lean#L22035) | [`weak_work`](ForceLoop.lean#L3729) |
| [`Condensed.Patch.projected_norm`](ForceLoop.lean#L22041) | [`Condensed.Patch.work`](ForceLoop.lean#L22035) |
| [`Condensed.Patch.assembled`](ForceLoop.lean#L22062) | — |

## The assembled sector and global lower stiffness

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.element_band`](ForceLoop.lean#L22095) | [`Condensed.cubic_band`](ForceLoop.lean#L21968) · [`Condensed.Patch.displacement`](ForceLoop.lean#L22030) · [`Condensed.Patch.work`](ForceLoop.lean#L22035) · [`Condensed.Patch.projected_norm`](ForceLoop.lean#L22041) · [`Condensed.Patch.assembled`](ForceLoop.lean#L22062) |
| [`Condensed.Patch.positive`](ForceLoop.lean#L22109) | [`cubic_coercive`](ForceLoop.lean#L3839) · [`Condensed.Patch.displacement`](ForceLoop.lean#L22030) · [`Condensed.Patch.work`](ForceLoop.lean#L22035) · [`Condensed.Patch.assembled`](ForceLoop.lean#L22062) |
| [`Condensed.Patch.initial_bound`](ForceLoop.lean#L22120) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Patch.positive`](ForceLoop.lean#L22109) |
| [`Condensed.Patch.unique`](ForceLoop.lean#L22130) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Patch.initial_bound`](ForceLoop.lean#L22120) |

## Strain bounds from one field evaluation

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.crude`](ForceLoop.lean#L22165) | [`Condensed.total_square`](ForceLoop.lean#L21159) |
| [`Condensed.Patch.covers`](ForceLoop.lean#L22181) | [`Condensed.Patch.displacement`](ForceLoop.lean#L22030) |
| [`Condensed.Patch.interior_point`](ForceLoop.lean#L22194) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Patch.covers`](ForceLoop.lean#L22181) |
| [`Condensed.Patch.travel`](ForceLoop.lean#L22200) | — |
| [`Condensed.Patch.next_inside`](ForceLoop.lean#L22206) | [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Patch.interior_point`](ForceLoop.lean#L22194) · [`Condensed.Patch.travel`](ForceLoop.lean#L22200) |

## Coverage of every interior correction

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.path`](ForceLoop.lean#L22249) | [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.smooth`](ForceLoop.lean#L21624) · [`Condensed.correcting`](ForceLoop.lean#L21794) · [`Condensed.Patch.element_band`](ForceLoop.lean#L22095) · [`Condensed.Patch.interior_point`](ForceLoop.lean#L22194) · [`Condensed.Patch.next_inside`](ForceLoop.lean#L22206) |
| [`Condensed.Patch.section_of_bound`](ForceLoop.lean#L22274) | [`Condensed.Patch.element_band`](ForceLoop.lean#L22095) · [`Condensed.Patch.initial_bound`](ForceLoop.lean#L22120) · [`Condensed.Patch.covers`](ForceLoop.lean#L22181) · [`Condensed.Patch.path`](ForceLoop.lean#L22249) |
| [`Condensed.Patch.solve`](ForceLoop.lean#L22287) | [`Condensed.algorithm`](ForceLoop.lean#L21901) · [`Condensed.Patch.crude`](ForceLoop.lean#L22165) · [`Condensed.Patch.section_of_bound`](ForceLoop.lean#L22274) |

## Coupled residual decay in the reference metric

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.total_pos`](ForceLoop.lean#L22318) | — |
| [`Condensed.components`](ForceLoop.lean#L22321) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.total_pos`](ForceLoop.lean#L22318) |
| [`Condensed.triangle`](ForceLoop.lean#L22326) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.total_pos`](ForceLoop.lean#L22318) |
| [`Condensed.scale_total`](ForceLoop.lean#L22337) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.total_pos`](ForceLoop.lean#L22318) |
| [`Condensed.all_smooth`](ForceLoop.lean#L22342) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Bounds.identity`](ForceLoop.lean#L21614) · [`Condensed.Bounds.weight_mul`](ForceLoop.lean#L21621) · [`Condensed.total_pos`](ForceLoop.lean#L22318) |

## Full corrections within a computed strain bound

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.full_move`](ForceLoop.lean#L22385) | — |
| [`Condensed.Patch.full_bounds`](ForceLoop.lean#L22395) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Patch.element_band`](ForceLoop.lean#L22095) · [`Condensed.Patch.covers`](ForceLoop.lean#L22181) · [`Condensed.Patch.interior_point`](ForceLoop.lean#L22194) · [`Condensed.Patch.travel`](ForceLoop.lean#L22200) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.triangle`](ForceLoop.lean#L22326) · [`Condensed.scale_total`](ForceLoop.lean#L22337) · [`Condensed.all_smooth`](ForceLoop.lean#L22342) · [`Condensed.Patch.full_move`](ForceLoop.lean#L22385) |

## Passing to the limit in a bounded strain region

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.bounded_change`](ForceLoop.lean#L22458) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.total_pos`](ForceLoop.lean#L22318) |
| [`Condensed.Patch.total_limit`](ForceLoop.lean#L22469) | — |
| [`Condensed.Patch.norm_total_rev`](ForceLoop.lean#L22475) | — |
| [`Condensed.Patch.equilibrium`](ForceLoop.lean#L22478) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Patch.element_band`](ForceLoop.lean#L22095) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.triangle`](ForceLoop.lean#L22326) · [`Condensed.Patch.bounded_change`](ForceLoop.lean#L22458) · [`Condensed.Patch.total_limit`](ForceLoop.lean#L22469) · [`Condensed.Patch.norm_total_rev`](ForceLoop.lean#L22475) |

## Existence and uniqueness by full residual iteration

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.full_convergence`](ForceLoop.lean#L22529) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Patch.covers`](ForceLoop.lean#L22181) · [`Condensed.Patch.travel`](ForceLoop.lean#L22200) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.components`](ForceLoop.lean#L22321) · [`Condensed.scale_total`](ForceLoop.lean#L22337) · [`Condensed.Patch.full_move`](ForceLoop.lean#L22385) · [`Condensed.Patch.full_bounds`](ForceLoop.lean#L22395) · [`Condensed.Patch.total_limit`](ForceLoop.lean#L22469) · [`Condensed.Patch.equilibrium`](ForceLoop.lean#L22478) |
| [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) | — |
| [`Condensed.Patch.solution`](ForceLoop.lean#L22580) | [`Condensed.Patch.unique`](ForceLoop.lean#L22130) · [`Condensed.Patch.crude`](ForceLoop.lean#L22165) · [`Condensed.Patch.full_convergence`](ForceLoop.lean#L22529) · [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) |

## Trial-dependent stiffness and a variable contraction factor

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.goal_bounds`](ForceLoop.lean#L22618) | — |
| [`Condensed.Patch.goal_mono`](ForceLoop.lean#L22624) | — |
| [`Condensed.Patch.range`](ForceLoop.lean#L22646) | [`Condensed.measured`](ForceLoop.lean#L21798) · [`Condensed.Patch.element_band`](ForceLoop.lean#L22095) · [`Condensed.Patch.path`](ForceLoop.lean#L22249) · [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) · [`Condensed.Patch.goal_bounds`](ForceLoop.lean#L22618) |
| [`Condensed.Patch.report`](ForceLoop.lean#L22664) | [`Condensed.tolerance`](ForceLoop.lean#L21245) · [`Condensed.selected`](ForceLoop.lean#L21825) · [`Condensed.Patch.section_of_bound`](ForceLoop.lean#L22274) · [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) · [`Condensed.Patch.goal_bounds`](ForceLoop.lean#L22618) |
| [`Condensed.Patch.advance`](ForceLoop.lean#L22671) | [`Condensed.test`](ForceLoop.lean#L21253) · [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.certified`](ForceLoop.lean#L21704) · [`Condensed.close_enough`](ForceLoop.lean#L21713) · [`Condensed.selected`](ForceLoop.lean#L21825) · [`Condensed.Patch.section_of_bound`](ForceLoop.lean#L22274) · [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) · [`Condensed.Patch.goal_bounds`](ForceLoop.lean#L22618) |

## Geometric decrease on all accepted steps

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.accepted`](ForceLoop.lean#L22712) | [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) · [`Condensed.Patch.goal_bounds`](ForceLoop.lean#L22618) · [`Condensed.Patch.advance`](ForceLoop.lean#L22671) |
| [`Condensed.Patch.run_budget`](ForceLoop.lean#L22728) | [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) · [`Condensed.Patch.goal_bounds`](ForceLoop.lean#L22618) · [`Condensed.Patch.report`](ForceLoop.lean#L22664) · [`Condensed.Patch.advance`](ForceLoop.lean#L22671) · [`Condensed.Patch.accepted`](ForceLoop.lean#L22712) |
| [`Condensed.Patch.feasible`](ForceLoop.lean#L22746) | [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) · [`Condensed.Patch.goal_bounds`](ForceLoop.lean#L22618) · [`Condensed.Patch.run_budget`](ForceLoop.lean#L22728) |

## A uniform margin on a finite dimensional trace ball

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.strain_cont`](ForceLoop.lean#L22786) | — |
| [`Condensed.Patch.residual_cont`](ForceLoop.lean#L22793) | [`Condensed.Patch.strain_cont`](ForceLoop.lean#L22786) |
| [`Condensed.Patch.over_cont`](ForceLoop.lean#L22811) | [`Condensed.Patch.strain_cont`](ForceLoop.lean#L22786) · [`Condensed.Patch.residual_cont`](ForceLoop.lean#L22793) |
| [`Condensed.Patch.below`](ForceLoop.lean#L22819) | — |
| [`Condensed.Patch.uniform_goal`](ForceLoop.lean#L22833) | [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) · [`Condensed.Patch.goal_bounds`](ForceLoop.lean#L22618) · [`Condensed.Patch.goal_mono`](ForceLoop.lean#L22624) · [`Condensed.Patch.over_cont`](ForceLoop.lean#L22811) · [`Condensed.Patch.below`](ForceLoop.lean#L22819) |

## Reconstruction of the free component at a trace stop

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.recover_bound`](ForceLoop.lean#L22878) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Bounds.width`](ForceLoop.lean#L21168) · [`Condensed.ball`](ForceLoop.lean#L21185) · [`Condensed.Patch.element_band`](ForceLoop.lean#L22095) · [`Condensed.Patch.initial_bound`](ForceLoop.lean#L22120) · [`Condensed.Patch.covers`](ForceLoop.lean#L22181) · [`Condensed.Patch.path`](ForceLoop.lean#L22249) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) |
| [`Condensed.Patch.recover_stop`](ForceLoop.lean#L22900) | [`Condensed.Bounds.parts`](ForceLoop.lean#L21162) · [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) · [`Condensed.Patch.recover_bound`](ForceLoop.lean#L22878) |
| [`Condensed.Patch.return_same`](ForceLoop.lean#L22910) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.components`](ForceLoop.lean#L22321) · [`Condensed.Patch.report`](ForceLoop.lean#L22664) · [`Condensed.Patch.recover_stop`](ForceLoop.lean#L22900) |

## Convergence of the protected learned subdomain solver

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.termination`](ForceLoop.lean#L22955) | [`Condensed.Patch.report`](ForceLoop.lean#L22664) · [`Condensed.Patch.feasible`](ForceLoop.lean#L22746) · [`Condensed.Patch.uniform_goal`](ForceLoop.lean#L22833) · [`Condensed.Patch.recover_stop`](ForceLoop.lean#L22900) |
| [`Condensed.Patch.limit`](ForceLoop.lean#L22976) | [`Condensed.components`](ForceLoop.lean#L22321) · [`Condensed.Patch.termination`](ForceLoop.lean#L22955) |
| [`Condensed.Patch.neural_solve`](ForceLoop.lean#L22992) | [`Condensed.Patch.crude`](ForceLoop.lean#L22165) · [`Condensed.Patch.solution`](ForceLoop.lean#L22580) · [`Condensed.Patch.termination`](ForceLoop.lean#L22955) · [`Condensed.Patch.limit`](ForceLoop.lean#L22976) |

## Training in a fixed nonlinear feature space

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Fit.regular`](ForceLoop.lean#L23039) | — |
| [`Condensed.Fit.cancel`](ForceLoop.lean#L23061) | — |
| [`Condensed.Fit.loss_change`](ForceLoop.lean#L23072) | [`Condensed.Fit.cancel`](ForceLoop.lean#L23061) |
| [`Condensed.Fit.minimum`](ForceLoop.lean#L23082) | [`Condensed.Fit.loss_change`](ForceLoop.lean#L23072) |

## Termination with a hyperbolic tangent readout

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Fit.application`](ForceLoop.lean#L23124) | [`Condensed.Patch.neural_solve`](ForceLoop.lean#L22992) · [`Condensed.Fit.regular`](ForceLoop.lean#L23039) |

## Choosing between adjacent lengths of a correction block

| Lean theorem | Direct inputs |
|---|---|
| [`Carry.Data.qp`](ForceLoop.lean#L23156) | — |
| [`Carry.Data.bc`](ForceLoop.lean#L23158) | — |
| [`Carry.cutoff`](ForceLoop.lean#L23164) | [`Carry.Data.qp`](ForceLoop.lean#L23156) · [`Carry.Data.bc`](ForceLoop.lean#L23158) |
| [`Carry.two_checks`](ForceLoop.lean#L23183) | — |
| [`Carry.radical`](ForceLoop.lean#L23211) | — |
| [`Carry.formula`](ForceLoop.lean#L23217) | [`Carry.Data.qp`](ForceLoop.lean#L23156) · [`Carry.Data.bc`](ForceLoop.lean#L23158) · [`Carry.two_checks`](ForceLoop.lean#L23183) · [`Carry.radical`](ForceLoop.lean#L23211) |
| [`Carry.threshold`](ForceLoop.lean#L23227) | [`Carry.Data.qp`](ForceLoop.lean#L23156) · [`Carry.Data.bc`](ForceLoop.lean#L23158) · [`Carry.formula`](ForceLoop.lean#L23217) |

## An error bound charged to each residual evaluation

| Lean theorem | Direct inputs |
|---|---|
| [`Carry.start`](ForceLoop.lean#L23262) | — |
| [`Carry.advance`](ForceLoop.lean#L23281) | — |

## Achieving the extremal blocks by periodic resets

| Lean theorem | Direct inputs |
|---|---|
| [`Carry.travel`](ForceLoop.lean#L23331) | [`Carry.advance`](ForceLoop.lean#L23281) |
| [`Carry.append`](ForceLoop.lean#L23344) | — |
| [`Carry.run_free`](ForceLoop.lean#L23355) | — |
| [`Carry.block_pos`](ForceLoop.lean#L23365) | [`Carry.Data.qp`](ForceLoop.lean#L23156) · [`Carry.Data.bc`](ForceLoop.lean#L23158) |
| [`Carry.one_block`](ForceLoop.lean#L23369) | [`Carry.Data.bc`](ForceLoop.lean#L23158) · [`Carry.append`](ForceLoop.lean#L23344) · [`Carry.run_free`](ForceLoop.lean#L23355) · [`Carry.block_pos`](ForceLoop.lean#L23365) |
| [`Carry.periodic`](ForceLoop.lean#L23383) | [`Carry.append`](ForceLoop.lean#L23344) · [`Carry.block_pos`](ForceLoop.lean#L23365) · [`Carry.one_block`](ForceLoop.lean#L23369) |

## The exact worst rate for two scalar error records

| Lean theorem | Direct inputs |
|---|---|
| [`Carry.suffices_rate`](ForceLoop.lean#L23409) | [`Carry.start`](ForceLoop.lean#L23262) · [`Carry.travel`](ForceLoop.lean#L23331) |
| [`Carry.terminal_nonneg`](ForceLoop.lean#L23433) | — |
| [`Carry.needs_rate`](ForceLoop.lean#L23440) | [`Carry.Data.bc`](ForceLoop.lean#L23158) · [`Carry.block_pos`](ForceLoop.lean#L23365) · [`Carry.periodic`](ForceLoop.lean#L23383) · [`Carry.terminal_nonneg`](ForceLoop.lean#L23433) |
| [`Carry.optimal`](ForceLoop.lean#L23461) | [`Carry.formula`](ForceLoop.lean#L23217) · [`Carry.suffices_rate`](ForceLoop.lean#L23409) · [`Carry.needs_rate`](ForceLoop.lean#L23440) |

## Deciding between trace motion and interior correction

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.total_le`](ForceLoop.lean#L23491) | [`Condensed.total_square`](ForceLoop.lean#L21159) |
| [`Condensed.Patch.choose_sufficient`](ForceLoop.lean#L23503) | [`Condensed.Bounds.parts`](ForceLoop.lean#L21162) · [`Condensed.Patch.total_le`](ForceLoop.lean#L23491) |
| [`Condensed.Patch.choose_magnitude`](ForceLoop.lean#L23513) | [`Condensed.error_ball`](ForceLoop.lean#L21196) · [`Condensed.Bounds.center_norm`](ForceLoop.lean#L21208) |
| [`Condensed.Patch.choose_step`](ForceLoop.lean#L23531) | [`Condensed.test`](ForceLoop.lean#L21253) · [`Condensed.fallback`](ForceLoop.lean#L21263) · [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Patch.goal_bounds`](ForceLoop.lean#L22618) |
| [`Condensed.Patch.choose_free`](ForceLoop.lean#L23545) | [`Condensed.Patch.total_le`](ForceLoop.lean#L23491) · [`Condensed.Patch.choose_sufficient`](ForceLoop.lean#L23503) |
| [`Condensed.Patch.free_contraction`](ForceLoop.lean#L23550) | [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Bounds.identity`](ForceLoop.lean#L21614) · [`Condensed.Bounds.weight_mul`](ForceLoop.lean#L21621) |

## Element bounds for the free update and the zero free field

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.covered`](ForceLoop.lean#L23597) | [`Condensed.Patch.total_le`](ForceLoop.lean#L23491) |
| [`Condensed.Patch.cap_mono`](ForceLoop.lean#L23604) | [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) |
| [`Condensed.Patch.local_bounds`](ForceLoop.lean#L23617) | [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) |
| [`Condensed.Patch.origin_secant`](ForceLoop.lean#L23623) | [`Condensed.Patch.element_band`](ForceLoop.lean#L22095) · [`Condensed.Patch.interior_point`](ForceLoop.lean#L22194) · [`Condensed.Patch.local_bounds`](ForceLoop.lean#L23617) |
| [`Condensed.Patch.free_stays`](ForceLoop.lean#L23641) | [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Patch.travel`](ForceLoop.lean#L22200) · [`Condensed.Patch.free_contraction`](ForceLoop.lean#L23550) · [`Condensed.Patch.local_bounds`](ForceLoop.lean#L23617) · [`Condensed.Patch.origin_secant`](ForceLoop.lean#L23623) |

## Upper slope in the reference energy

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.sector_gain`](ForceLoop.lean#L23690) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.triangle`](ForceLoop.lean#L22326) |
| [`Condensed.Patch.box_lip`](ForceLoop.lean#L23714) | [`Condensed.Patch.element_band`](ForceLoop.lean#L22095) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) · [`Condensed.Patch.total_le`](ForceLoop.lean#L23491) · [`Condensed.Patch.covered`](ForceLoop.lean#L23597) · [`Condensed.Patch.sector_gain`](ForceLoop.lean#L23690) |
| [`Condensed.Patch.size_le`](ForceLoop.lean#L23726) | [`Condensed.triangle`](ForceLoop.lean#L22326) · [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) · [`Condensed.Patch.box_lip`](ForceLoop.lean#L23714) |
| [`Condensed.Patch.local_le`](ForceLoop.lean#L23745) | [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.Patch.covered`](ForceLoop.lean#L23597) · [`Condensed.Patch.cap_mono`](ForceLoop.lean#L23604) · [`Condensed.Patch.size_le`](ForceLoop.lean#L23726) |

## A computable invariant box

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.origin_norm`](ForceLoop.lean#L23799) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Patch.initial_bound`](ForceLoop.lean#L22120) · [`Condensed.total_pos`](ForceLoop.lean#L22318) |
| [`Condensed.Patch.bounds`](ForceLoop.lean#L23806) | [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.components`](ForceLoop.lean#L22321) · [`Condensed.Patch.cap_valid`](ForceLoop.lean#L22573) · [`Condensed.Patch.size_le`](ForceLoop.lean#L23726) · [`Condensed.Patch.origin_norm`](ForceLoop.lean#L23799) |
| [`Condensed.Patch.Box.ceilingAt`](ForceLoop.lean#L23830) | [`Condensed.Patch.local_le`](ForceLoop.lean#L23745) |
| [`Condensed.Patch.Box.transport`](ForceLoop.lean#L23834) | [`Condensed.components`](ForceLoop.lean#L22321) · [`Condensed.Patch.box_lip`](ForceLoop.lean#L23714) |

## Transporting a learned increment with the previous correction

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.kept`](ForceLoop.lean#L23873) | — |
| [`Condensed.Patch.local_input`](ForceLoop.lean#L23901) | [`Condensed.project`](ForceLoop.lean#L21131) · [`Condensed.Patch.section_of_bound`](ForceLoop.lean#L22274) · [`Condensed.Patch.local_bounds`](ForceLoop.lean#L23617) |
| [`Condensed.Patch.local_drop`](ForceLoop.lean#L23908) | [`Condensed.Patch.path`](ForceLoop.lean#L22249) · [`Condensed.Patch.local_bounds`](ForceLoop.lean#L23617) |
| [`Condensed.Patch.local_trace`](ForceLoop.lean#L23918) | [`Condensed.Patch.goal_bounds`](ForceLoop.lean#L22618) · [`Condensed.Patch.choose_magnitude`](ForceLoop.lean#L23513) · [`Condensed.Patch.choose_step`](ForceLoop.lean#L23531) · [`Condensed.Patch.local_bounds`](ForceLoop.lean#L23617) · [`Condensed.Patch.local_input`](ForceLoop.lean#L23901) |

## Trace steps, reaction growth and interior relaxation

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.carry_data`](ForceLoop.lean#L23964) | [`Condensed.Patch.goal_bounds`](ForceLoop.lean#L22618) |
| [`Condensed.Patch.trace_transfer`](ForceLoop.lean#L23970) | [`Condensed.Patch.goal_bounds`](ForceLoop.lean#L22618) · [`Condensed.Patch.goal_mono`](ForceLoop.lean#L22624) · [`Condensed.Patch.local_bounds`](ForceLoop.lean#L23617) · [`Condensed.Patch.Box.ceilingAt`](ForceLoop.lean#L23830) · [`Condensed.Patch.Box.transport`](ForceLoop.lean#L23834) · [`Condensed.Patch.kept`](ForceLoop.lean#L23873) · [`Condensed.Patch.local_trace`](ForceLoop.lean#L23918) |
| [`Condensed.Patch.free_transfer`](ForceLoop.lean#L23996) | [`Condensed.Patch.initial_bound`](ForceLoop.lean#L22120) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.Patch.goal_bounds`](ForceLoop.lean#L22618) · [`Condensed.Patch.goal_mono`](ForceLoop.lean#L22624) · [`Condensed.Patch.choose_free`](ForceLoop.lean#L23545) · [`Condensed.Patch.local_bounds`](ForceLoop.lean#L23617) · [`Condensed.Patch.free_stays`](ForceLoop.lean#L23641) · [`Condensed.Patch.Box.ceilingAt`](ForceLoop.lean#L23830) · [`Condensed.Patch.local_drop`](ForceLoop.lean#L23908) |

## Charging each residual evaluation to the scalar estimate

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.recorded`](ForceLoop.lean#L24044) | [`Condensed.Patch.goal_bounds`](ForceLoop.lean#L22618) · [`Condensed.Patch.trace_transfer`](ForceLoop.lean#L23970) · [`Condensed.Patch.free_transfer`](ForceLoop.lean#L23996) |
| [`Condensed.Patch.record_path`](ForceLoop.lean#L24067) | [`Condensed.Patch.recorded`](ForceLoop.lean#L24044) |

## The free residual and the error of the entire field

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.free_lower`](ForceLoop.lean#L24109) | [`Condensed.Patch.positive`](ForceLoop.lean#L22109) |
| [`Condensed.Patch.state_bound`](ForceLoop.lean#L24121) | [`Condensed.components`](ForceLoop.lean#L22321) · [`Condensed.Patch.total_le`](ForceLoop.lean#L23491) · [`Condensed.Patch.box_lip`](ForceLoop.lean#L23714) · [`Condensed.Patch.origin_norm`](ForceLoop.lean#L23799) · [`Condensed.Patch.Box.transport`](ForceLoop.lean#L23834) · [`Condensed.Patch.free_lower`](ForceLoop.lean#L24109) |
| [`Condensed.Patch.size_bounds`](ForceLoop.lean#L24142) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Patch.initial_bound`](ForceLoop.lean#L22120) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.components`](ForceLoop.lean#L22321) |
| [`Condensed.Patch.observed_stop`](ForceLoop.lean#L24152) | [`Condensed.Bounds.parts`](ForceLoop.lean#L21162) · [`Condensed.components`](ForceLoop.lean#L22321) |

## A uniform work bound on a fixed mesh

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.certified_rate`](ForceLoop.lean#L24198) | [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.components`](ForceLoop.lean#L22321) · [`Carry.start`](ForceLoop.lean#L23262) · [`Carry.travel`](ForceLoop.lean#L23331) · [`Condensed.Patch.carry_data`](ForceLoop.lean#L23964) · [`Condensed.Patch.record_path`](ForceLoop.lean#L24067) · [`Condensed.Patch.state_bound`](ForceLoop.lean#L24121) · [`Condensed.Patch.size_bounds`](ForceLoop.lean#L24142) |
| [`Condensed.Patch.uniform_calls`](ForceLoop.lean#L24235) | [`Carry.cutoff`](ForceLoop.lean#L23164) · [`Carry.threshold`](ForceLoop.lean#L23227) · [`Condensed.Patch.bounds`](ForceLoop.lean#L23806) · [`Condensed.Patch.carry_data`](ForceLoop.lean#L23964) · [`Condensed.Patch.certified_rate`](ForceLoop.lean#L24198) |

## Convergence and finite stopping for a changing predictor

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.field_accuracy`](ForceLoop.lean#L24281) | [`Condensed.Patch.size_bounds`](ForceLoop.lean#L24142) |
| [`Condensed.Patch.field_limit`](ForceLoop.lean#L24287) | [`Condensed.components`](ForceLoop.lean#L22321) · [`Condensed.Patch.field_accuracy`](ForceLoop.lean#L24281) |
| [`Condensed.Patch.budget`](ForceLoop.lean#L24303) | [`Condensed.Patch.field_accuracy`](ForceLoop.lean#L24281) |
| [`Condensed.Patch.safeguarded`](ForceLoop.lean#L24316) | [`Condensed.Patch.crude`](ForceLoop.lean#L22165) · [`Condensed.Patch.solution`](ForceLoop.lean#L22580) · [`Condensed.Patch.uniform_calls`](ForceLoop.lean#L24235) · [`Condensed.Patch.field_limit`](ForceLoop.lean#L24287) · [`Condensed.Patch.budget`](ForceLoop.lean#L24303) |

## Cold starts and carried fields on a diagonal problem

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.DiagonalExample.valid`](ForceLoop.lean#L24348) | — |
| [`Condensed.DiagonalExample.trigger`](ForceLoop.lean#L24353) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.total_pos`](ForceLoop.lean#L22318) |
| [`Condensed.DiagonalExample.trace_halves`](ForceLoop.lean#L24366) | — |
| [`Condensed.DiagonalExample.free_halves`](ForceLoop.lean#L24375) | — |
| [`Condensed.DiagonalExample.shrink_pos`](ForceLoop.lean#L24380) | — |
| [`Condensed.DiagonalExample.shrink_next`](ForceLoop.lean#L24382) | — |
| [`Condensed.DiagonalExample.interior`](ForceLoop.lean#L24389) | [`Condensed.DiagonalExample.shrink_next`](ForceLoop.lean#L24382) |
| [`Condensed.DiagonalExample.response`](ForceLoop.lean#L24395) | [`Condensed.DiagonalExample.trigger`](ForceLoop.lean#L24353) · [`Condensed.DiagonalExample.shrink_pos`](ForceLoop.lean#L24380) · [`Condensed.DiagonalExample.interior`](ForceLoop.lean#L24389) |
| [`Condensed.DiagonalExample.first_trace`](ForceLoop.lean#L24403) | [`Condensed.DiagonalExample.interior`](ForceLoop.lean#L24389) · [`Condensed.DiagonalExample.response`](ForceLoop.lean#L24395) |
| [`Condensed.DiagonalExample.used_eq`](ForceLoop.lean#L24421) | [`Condensed.DiagonalExample.first_trace`](ForceLoop.lean#L24403) |
| [`Condensed.DiagonalExample.cold_count`](ForceLoop.lean#L24432) | [`Condensed.DiagonalExample.used_eq`](ForceLoop.lean#L24421) |
| [`Condensed.DiagonalExample.carried_count`](ForceLoop.lean#L24439) | [`Condensed.DiagonalExample.used_eq`](ForceLoop.lean#L24421) |

## A posteriori enclosure of the learned root

| Lean theorem | Direct inputs |
|---|---|
| [`Proxy.from_derivatives`](ForceLoop.lean#L24467) | — |
| [`Proxy.Check.image`](ForceLoop.lean#L24478) | — |
| [`Proxy.Check.localize`](ForceLoop.lean#L24486) | — |
| [`Proxy.Check.unique`](ForceLoop.lean#L24497) | — |

## Entry from a remote initial trace

| Lean theorem | Direct inputs |
|---|---|
| [`Proxy.Check.entry`](ForceLoop.lean#L24516) | [`Proxy.Check.image`](ForceLoop.lean#L24478) · [`Proxy.Check.localize`](ForceLoop.lean#L24486) · [`Proxy.Check.unique`](ForceLoop.lean#L24497) |
| [`Proxy.target_cover`](ForceLoop.lean#L24548) | — |
| [`Proxy.Check.distance`](ForceLoop.lean#L24559) | [`TraceBall.relative_distance`](ForceLoop.lean#L8243) · [`Proxy.Check.localize`](ForceLoop.lean#L24486) |
| [`Proxy.no_return`](ForceLoop.lean#L24567) | [`Proxy.target_cover`](ForceLoop.lean#L24548) · [`Proxy.Check.distance`](ForceLoop.lean#L24559) |

## From interface force to displacement precision

| Lean theorem | Direct inputs |
|---|---|
| [`Proxy.roots`](ForceLoop.lean#L24593) | — |
| [`Proxy.budget`](ForceLoop.lean#L24598) | — |
| [`Proxy.force_limit`](ForceLoop.lean#L24604) | [`Proxy.no_return`](ForceLoop.lean#L24567) · [`Proxy.budget`](ForceLoop.lean#L24598) |
| [`Proxy.local_acceptance`](ForceLoop.lean#L24613) | [`Proxy.Check.distance`](ForceLoop.lean#L24559) · [`Proxy.budget`](ForceLoop.lean#L24598) |
| [`Proxy.frozen_run`](ForceLoop.lean#L24621) | [`TraceBall.relative_distance`](ForceLoop.lean#L8243) · [`Proxy.Check.entry`](ForceLoop.lean#L24516) · [`Proxy.roots`](ForceLoop.lean#L24593) |

## The exact accuracy range for scalar budgets

| Lean theorem | Direct inputs |
|---|---|
| [`Proxy.divide`](ForceLoop.lean#L24645) | — |
| [`Proxy.all_points`](ForceLoop.lean#L24665) | [`Proxy.Check.localize`](ForceLoop.lean#L24486) · [`Proxy.divide`](ForceLoop.lean#L24645) |
| [`Proxy.simultaneous`](ForceLoop.lean#L24686) | [`Proxy.divide`](ForceLoop.lean#L24645) · [`Proxy.all_points`](ForceLoop.lean#L24665) |
| [`Proxy.all_returns`](ForceLoop.lean#L24704) | [`Condensed.reach`](ForceLoop.lean#L21225) · [`Proxy.all_points`](ForceLoop.lean#L24665) |

## A regularized projection of a shifted measurement

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.line`](ForceLoop.lean#L24739) | — |
| [`ProbePoint.line_condition`](ForceLoop.lean#L24747) | [`ProbePoint.line`](ForceLoop.lean#L24739) |
| [`ProbePoint.minimizer`](ForceLoop.lean#L24760) | [`ProbePoint.line_condition`](ForceLoop.lean#L24747) |

## The proximal response as the penalty varies

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.sensitivity`](ForceLoop.lean#L24788) | — |
| [`ProbePoint.balance_exists`](ForceLoop.lean#L24812) | [`ProbePoint.minimizer`](ForceLoop.lean#L24760) · [`ProbePoint.sensitivity`](ForceLoop.lean#L24788) |
| [`ProbePoint.balance_change`](ForceLoop.lean#L24834) | [`ProbePoint.sensitivity`](ForceLoop.lean#L24788) |

## Selecting the response by a scalar intermediate value

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.stationary`](ForceLoop.lean#L24854) | [`ProbePoint.balance_exists`](ForceLoop.lean#L24812) · [`ProbePoint.balance_change`](ForceLoop.lean#L24834) |
| [`ProbePoint.reach_all`](ForceLoop.lean#L24886) | [`ProbePoint.stationary`](ForceLoop.lean#L24854) |

## Directional tests for attainable responses

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.restrict`](ForceLoop.lean#L24927) | — |
| [`ProbePoint.ray_gain`](ForceLoop.lean#L24932) | — |
| [`ProbePoint.ray_value`](ForceLoop.lean#L24937) | [`ProbePoint.ray_gain`](ForceLoop.lean#L24932) |
| [`ProbePoint.robust`](ForceLoop.lean#L24949) | [`ProbePoint.reach_all`](ForceLoop.lean#L24886) · [`ProbePoint.restrict`](ForceLoop.lean#L24927) · [`ProbePoint.ray_gain`](ForceLoop.lean#L24932) |
| [`ProbePoint.possible`](ForceLoop.lean#L24964) | [`Proxy.divide`](ForceLoop.lean#L24645) · [`ProbePoint.restrict`](ForceLoop.lean#L24927) · [`ProbePoint.ray_value`](ForceLoop.lean#L24937) |
| [`ProbePoint.accurate`](ForceLoop.lean#L24978) | [`farthest`](ForceLoop.lean#L5787) · [`ProbePoint.restrict`](ForceLoop.lean#L24927) · [`ProbePoint.ray_value`](ForceLoop.lean#L24937) |

## Inverting a family of shifted contractions

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.everywhere`](ForceLoop.lean#L25014) | — |
| [`ProbePoint.inject`](ForceLoop.lean#L25018) | — |
| [`ProbePoint.fiber_exists`](ForceLoop.lean#L25027) | [`Proxy.Check.entry`](ForceLoop.lean#L24516) |
| [`ProbePoint.paired`](ForceLoop.lean#L25038) | [`complete_ball`](ForceLoop.lean#L5777) |
| [`ProbePoint.response`](ForceLoop.lean#L25047) | [`ProbePoint.fiber_exists`](ForceLoop.lean#L25027) · [`ProbePoint.paired`](ForceLoop.lean#L25038) |

## Realizing the adversarial response

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.inverse_point`](ForceLoop.lean#L25073) | — |
| [`ProbePoint.realize`](ForceLoop.lean#L25084) | [`complete_ball`](ForceLoop.lean#L5777) · [`ProbePoint.inverse_point`](ForceLoop.lean#L25073) |
| [`ProbePoint.shift`](ForceLoop.lean#L25109) | [`margin_pos`](ForceLoop.lean#L5765) |

## Three sharp tests away from the physical solution

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.robust_iff`](ForceLoop.lean#L25135) | [`margin_pos`](ForceLoop.lean#L5765) · [`ProbePoint.reach_all`](ForceLoop.lean#L24886) · [`ProbePoint.robust`](ForceLoop.lean#L24949) · [`ProbePoint.everywhere`](ForceLoop.lean#L25014) · [`ProbePoint.response`](ForceLoop.lean#L25047) · [`ProbePoint.realize`](ForceLoop.lean#L25084) · [`ProbePoint.shift`](ForceLoop.lean#L25109) |
| [`ProbePoint.possible_iff`](ForceLoop.lean#L25155) | [`margin_pos`](ForceLoop.lean#L5765) · [`complete_ball`](ForceLoop.lean#L5777) · [`ProbePoint.possible`](ForceLoop.lean#L24964) · [`ProbePoint.everywhere`](ForceLoop.lean#L25014) · [`ProbePoint.fiber_exists`](ForceLoop.lean#L25027) · [`ProbePoint.realize`](ForceLoop.lean#L25084) · [`ProbePoint.shift`](ForceLoop.lean#L25109) |
| [`ProbePoint.safe_iff`](ForceLoop.lean#L25181) | [`ProbePoint.accurate`](ForceLoop.lean#L24978) · [`ProbePoint.everywhere`](ForceLoop.lean#L25014) · [`ProbePoint.inject`](ForceLoop.lean#L25018) · [`ProbePoint.fiber_exists`](ForceLoop.lean#L25027) · [`ProbePoint.response`](ForceLoop.lean#L25047) · [`ProbePoint.realize`](ForceLoop.lean#L25084) · [`ProbePoint.shift`](ForceLoop.lean#L25109) |

## Projecting along a ray

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.scaled_projection`](ForceLoop.lean#L25214) | [`ProbePoint.minimizer`](ForceLoop.lean#L24760) · [`ProbePoint.sensitivity`](ForceLoop.lean#L24788) |

## A minimax test with two directions

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.linear_minorant`](ForceLoop.lean#L25252) | [`ProbePoint.scaled_projection`](ForceLoop.lean#L25214) |
| [`ProbePoint.lower_test_iff`](ForceLoop.lean#L25282) | [`ProbePoint.linear_minorant`](ForceLoop.lean#L25252) |

## Safety in all directions

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.unit_support`](ForceLoop.lean#L25322) | — |
| [`ProbePoint.upper_test_iff`](ForceLoop.lean#L25337) | [`attain_ball`](ForceLoop.lean#L2492) · [`ProbePoint.unit_support`](ForceLoop.lean#L25322) |
| [`ProbePoint.tilt_gain`](ForceLoop.lean#L25356) | — |
| [`ProbePoint.tilt_support`](ForceLoop.lean#L25362) | — |

## Reduction to a linear rank-one perturbation

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.adversary_identity`](ForceLoop.lean#L25387) | — |
| [`ProbePoint.adversary_law`](ForceLoop.lean#L25404) | [`complete_ball`](ForceLoop.lean#L5777) · [`ProbePoint.tilt_gain`](ForceLoop.lean#L25356) · [`ProbePoint.adversary_identity`](ForceLoop.lean#L25387) |
| [`ProbePoint.rank_one_iff`](ForceLoop.lean#L25419) | [`ProbePoint.everywhere`](ForceLoop.lean#L25014) · [`ProbePoint.shift`](ForceLoop.lean#L25109) · [`ProbePoint.robust_iff`](ForceLoop.lean#L25135) · [`ProbePoint.lower_test_iff`](ForceLoop.lean#L25282) · [`ProbePoint.tilt_support`](ForceLoop.lean#L25362) · [`ProbePoint.adversary_identity`](ForceLoop.lean#L25387) · [`ProbePoint.adversary_law`](ForceLoop.lean#L25404) |

## Support planes of the residual ellipsoid

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.in_heights`](ForceLoop.lean#L25454) | — |
| [`ProbePoint.admissible`](ForceLoop.lean#L25457) | [`ProbePoint.in_heights`](ForceLoop.lean#L25454) |
| [`ProbePoint.height_range`](ForceLoop.lean#L25464) | [`ProbePoint.in_heights`](ForceLoop.lean#L25454) |
| [`ProbePoint.height_low`](ForceLoop.lean#L25470) | [`attain_ball`](ForceLoop.lean#L2492) · [`ProbePoint.in_heights`](ForceLoop.lean#L25454) · [`ProbePoint.height_range`](ForceLoop.lean#L25464) |
| [`ProbePoint.height_high`](ForceLoop.lean#L25480) | [`attain_ball`](ForceLoop.lean#L2492) · [`ProbePoint.in_heights`](ForceLoop.lean#L25454) · [`ProbePoint.height_range`](ForceLoop.lean#L25464) |

## Reach and safety in force coordinates

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.force_reach`](ForceLoop.lean#L25506) | [`ProbePoint.robust_iff`](ForceLoop.lean#L25135) · [`ProbePoint.lower_test_iff`](ForceLoop.lean#L25282) · [`ProbePoint.admissible`](ForceLoop.lean#L25457) · [`ProbePoint.height_low`](ForceLoop.lean#L25470) |
| [`ProbePoint.force_safe`](ForceLoop.lean#L25517) | [`ProbePoint.safe_iff`](ForceLoop.lean#L25181) · [`ProbePoint.upper_test_iff`](ForceLoop.lean#L25337) · [`ProbePoint.height_high`](ForceLoop.lean#L25480) |
| [`ProbePoint.force_invariance`](ForceLoop.lean#L25527) | [`ProbePoint.unit_support`](ForceLoop.lean#L25322) · [`ProbePoint.height_high`](ForceLoop.lean#L25480) |
| [`ProbePoint.measured_force`](ForceLoop.lean#L25544) | [`ProbePoint.in_heights`](ForceLoop.lean#L25454) |

## Measuring at the target trace

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.height_norm`](ForceLoop.lean#L25571) | — |
| [`ProbePoint.radial`](ForceLoop.lean#L25579) | — |
| [`ProbePoint.radial_hit`](ForceLoop.lean#L25584) | — |
| [`ProbePoint.centered_possible`](ForceLoop.lean#L25595) | [`ProbePoint.height_norm`](ForceLoop.lean#L25571) · [`ProbePoint.radial`](ForceLoop.lean#L25579) · [`ProbePoint.radial_hit`](ForceLoop.lean#L25584) |
| [`ProbePoint.centered_robust`](ForceLoop.lean#L25610) | [`ProbePoint.fiber_exists`](ForceLoop.lean#L25027) · [`ProbePoint.radial`](ForceLoop.lean#L25579) |

## The excluded shell for a local contraction

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.annulus_witness`](ForceLoop.lean#L25640) | [`ProbePoint.radial`](ForceLoop.lean#L25579) · [`ProbePoint.radial_hit`](ForceLoop.lean#L25584) |
| [`ProbePoint.shell`](ForceLoop.lean#L25660) | [`ProbePoint.height_norm`](ForceLoop.lean#L25571) · [`ProbePoint.annulus_witness`](ForceLoop.lean#L25640) |
| [`ProbePoint.shell_convex`](ForceLoop.lean#L25675) | [`ProbePoint.shell`](ForceLoop.lean#L25660) |

## A physical ball inside the measured region

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.extend_law`](ForceLoop.lean#L25701) | [`ProbePoint.minimizer`](ForceLoop.lean#L24760) · [`ProbePoint.sensitivity`](ForceLoop.lean#L24788) |
| [`ProbePoint.extended_radius`](ForceLoop.lean#L25720) | — |
| [`ProbePoint.lift_hit`](ForceLoop.lean#L25730) | — |
| [`ProbePoint.local_test`](ForceLoop.lean#L25739) | [`ProbePoint.everywhere`](ForceLoop.lean#L25014) · [`ProbePoint.robust_iff`](ForceLoop.lean#L25135) · [`ProbePoint.extend_law`](ForceLoop.lean#L25701) · [`ProbePoint.extended_radius`](ForceLoop.lean#L25720) · [`ProbePoint.lift_hit`](ForceLoop.lean#L25730) |

## All residual functions with a prescribed observation

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.realize_force`](ForceLoop.lean#L25773) | — |
| [`ProbePoint.measured_universal`](ForceLoop.lean#L25786) | [`ProbePoint.measured_force`](ForceLoop.lean#L25544) · [`ProbePoint.realize_force`](ForceLoop.lean#L25773) |
| [`ProbePoint.local_force_iff`](ForceLoop.lean#L25803) | [`ProbePoint.lower_test_iff`](ForceLoop.lean#L25282) · [`ProbePoint.admissible`](ForceLoop.lean#L25457) · [`ProbePoint.height_low`](ForceLoop.lean#L25470) · [`ProbePoint.local_test`](ForceLoop.lean#L25739) · [`ProbePoint.measured_universal`](ForceLoop.lean#L25786) |

## All possible returns of a measured solver

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.through_one`](ForceLoop.lean#L25830) | — |
| [`ProbePoint.one_force`](ForceLoop.lean#L25852) | [`ProbePoint.everywhere`](ForceLoop.lean#L25014) · [`ProbePoint.in_heights`](ForceLoop.lean#L25454) · [`ProbePoint.measured_force`](ForceLoop.lean#L25544) · [`ProbePoint.realize_force`](ForceLoop.lean#L25773) · [`ProbePoint.through_one`](ForceLoop.lean#L25830) |
| [`ProbePoint.every_force_iff`](ForceLoop.lean#L25873) | [`reach_dual_finite`](ForceLoop.lean#L2540) · [`ProbePoint.one_force`](ForceLoop.lean#L25852) |

## Three distinct requirements at the target

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.favorable`](ForceLoop.lean#L25909) | [`ProbePoint.in_heights`](ForceLoop.lean#L25454) · [`ProbePoint.measured_force`](ForceLoop.lean#L25544) · [`ProbePoint.centered_possible`](ForceLoop.lean#L25595) · [`ProbePoint.realize_force`](ForceLoop.lean#L25773) |
| [`ProbePoint.guaranteed`](ForceLoop.lean#L25935) | [`ProbePoint.in_heights`](ForceLoop.lean#L25454) · [`ProbePoint.centered_robust`](ForceLoop.lean#L25610) · [`ProbePoint.measured_universal`](ForceLoop.lean#L25786) |
| [`ProbePoint.uniform`](ForceLoop.lean#L25950) | [`ProbePoint.in_heights`](ForceLoop.lean#L25454) · [`ProbePoint.admissible`](ForceLoop.lean#L25457) · [`ProbePoint.measured_force`](ForceLoop.lean#L25544) · [`ProbePoint.height_norm`](ForceLoop.lean#L25571) · [`ProbePoint.shell_convex`](ForceLoop.lean#L25675) · [`ProbePoint.realize_force`](ForceLoop.lean#L25773) · [`ProbePoint.guaranteed`](ForceLoop.lean#L25935) |

## The cost of a nonzero tolerance

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.signed_direction`](ForceLoop.lean#L25996) | [`price_exists`](ForceLoop.lean#L2560) |
| [`ProbePoint.upper_amplitude`](ForceLoop.lean#L26022) | [`ProbePoint.unit_support`](ForceLoop.lean#L25322) · [`ProbePoint.height_high`](ForceLoop.lean#L25480) · [`ProbePoint.signed_direction`](ForceLoop.lean#L25996) |

## Critical amplitudes of directional error

| Lean theorem | Direct inputs |
|---|---|
| [`ProbePoint.three_amplitudes`](ForceLoop.lean#L26072) | [`direction_iff`](ForceLoop.lean#L2575) · [`ProbePoint.favorable`](ForceLoop.lean#L25909) · [`ProbePoint.guaranteed`](ForceLoop.lean#L25935) · [`ProbePoint.uniform`](ForceLoop.lean#L25950) · [`ProbePoint.upper_amplitude`](ForceLoop.lean#L26022) |
| [`ProbePoint.zero_tolerance`](ForceLoop.lean#L26090) | [`limit_nonneg`](ForceLoop.lean#L2571) · [`ProbePoint.signed_direction`](ForceLoop.lean#L25996) |

## The error factor after a prescribed number of inner steps

| Lean theorem | Direct inputs |
|---|---|
| [`Restart.first_nonneg`](ForceLoop.lean#L26130) | — |
| [`Restart.factor_nonneg`](ForceLoop.lean#L26133) | — |
| [`Restart.growing`](ForceLoop.lean#L26140) | — |
| [`Restart.factor_formula`](ForceLoop.lean#L26152) | — |
| [`Restart.factor_limit`](ForceLoop.lean#L26165) | [`Restart.factor_formula`](ForceLoop.lean#L26152) |
| [`Restart.all_lengths`](ForceLoop.lean#L26172) | [`Restart.factor_limit`](ForceLoop.lean#L26165) |
| [`Restart.force_budget`](ForceLoop.lean#L26189) | [`Restart.first_nonneg`](ForceLoop.lean#L26130) · [`Restart.all_lengths`](ForceLoop.lean#L26172) |

## A restart from one inexact physical observation

| Lean theorem | Direct inputs |
|---|---|
| [`Restart.first_move`](ForceLoop.lean#L26225) | — |
| [`Restart.inner_bound`](ForceLoop.lean#L26236) | [`Restart.first_nonneg`](ForceLoop.lean#L26130) · [`Restart.growing`](ForceLoop.lean#L26140) · [`Restart.first_move`](ForceLoop.lean#L26225) |
| [`Restart.after_refresh`](ForceLoop.lean#L26258) | [`Restart.force_budget`](ForceLoop.lean#L26189) · [`Restart.inner_bound`](ForceLoop.lean#L26236) |

## Invariance and convergence to the physical trace

| Lean theorem | Direct inputs |
|---|---|
| [`Restart.trajectory`](ForceLoop.lean#L26283) | [`Restart.first_nonneg`](ForceLoop.lean#L26130) · [`Restart.force_budget`](ForceLoop.lean#L26189) · [`Restart.after_refresh`](ForceLoop.lean#L26258) |
| [`Restart.true_limit`](ForceLoop.lean#L26298) | [`Restart.first_nonneg`](ForceLoop.lean#L26130) · [`Restart.force_budget`](ForceLoop.lean#L26189) · [`Restart.trajectory`](ForceLoop.lean#L26283) |
| [`Restart.rate_exists`](ForceLoop.lean#L26308) | [`Restart.first_nonneg`](ForceLoop.lean#L26130) · [`Restart.all_lengths`](ForceLoop.lean#L26172) |
| [`Restart.finite_refresh`](ForceLoop.lean#L26322) | [`Restart.after_refresh`](ForceLoop.lean#L26258) |

## An exact threshold for the measurement error

| Lean theorem | Direct inputs |
|---|---|
| [`Restart.family`](ForceLoop.lean#L26347) | — |
| [`Restart.price_identity`](ForceLoop.lean#L26356) | — |
| [`Restart.extreme`](ForceLoop.lean#L26363) | [`Restart.price_identity`](ForceLoop.lean#L26356) |
| [`Restart.equality`](ForceLoop.lean#L26369) | — |
| [`Restart.sharp`](ForceLoop.lean#L26377) | [`Restart.first_nonneg`](ForceLoop.lean#L26130) · [`Restart.factor_nonneg`](ForceLoop.lean#L26133) · [`Restart.family`](ForceLoop.lean#L26347) · [`Restart.extreme`](ForceLoop.lean#L26363) · [`Restart.equality`](ForceLoop.lean#L26369) |
| [`Restart.critical_observation`](ForceLoop.lean#L26390) | [`Restart.force_budget`](ForceLoop.lean#L26189) · [`Restart.after_refresh`](ForceLoop.lean#L26258) · [`Restart.sharp`](ForceLoop.lean#L26377) |
| [`Restart.sample_iff`](ForceLoop.lean#L26403) | [`Restart.critical_observation`](ForceLoop.lean#L26390) |

## An unbounded inner budget at the critical parameter

| Lean theorem | Direct inputs |
|---|---|
| [`Restart.legal`](ForceLoop.lean#L26426) | [`Restart.extreme`](ForceLoop.lean#L26363) · [`Restart.equality`](ForceLoop.lean#L26369) |
| [`Restart.persistent`](ForceLoop.lean#L26430) | [`Restart.factor_limit`](ForceLoop.lean#L26165) |
| [`Restart.schedule_iff`](ForceLoop.lean#L26459) | [`Restart.force_budget`](ForceLoop.lean#L26189) · [`Restart.true_limit`](ForceLoop.lean#L26298) · [`Restart.rate_exists`](ForceLoop.lean#L26308) · [`Restart.family`](ForceLoop.lean#L26347) · [`Restart.legal`](ForceLoop.lean#L26426) · [`Restart.persistent`](ForceLoop.lean#L26430) |
| [`Restart.constant_blowup`](ForceLoop.lean#L26472) | [`Restart.factor_limit`](ForceLoop.lean#L26165) |

## Nonlinear elimination with the trace held fixed

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.section_force`](ForceLoop.lean#L26521) | — |
| [`Condensed.Patch.free_root`](ForceLoop.lean#L26532) | [`Condensed.Patch.solution`](ForceLoop.lean#L22580) · [`Condensed.Patch.section_force`](ForceLoop.lean#L26521) |
| [`Condensed.Patch.free_distance`](ForceLoop.lean#L26541) | [`Condensed.Patch.positive`](ForceLoop.lean#L22109) |
| [`Condensed.Patch.free_force`](ForceLoop.lean#L26548) | [`Condensed.project`](ForceLoop.lean#L21131) · [`Condensed.reaction`](ForceLoop.lean#L21348) · [`Condensed.Patch.element_band`](ForceLoop.lean#L22095) |

## The differential of the cubic material law

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.remainder_identity`](ForceLoop.lean#L26574) | — |
| [`Condensed.Patch.mixed_term`](ForceLoop.lean#L26580) | — |
| [`Condensed.Patch.remainder_bound`](ForceLoop.lean#L26586) | [`Condensed.Patch.remainder_identity`](ForceLoop.lean#L26574) · [`Condensed.Patch.mixed_term`](ForceLoop.lean#L26580) |
| [`Condensed.Patch.tangent_identity`](ForceLoop.lean#L26597) | — |
| [`Condensed.Patch.tangent_change`](ForceLoop.lean#L26603) | [`Condensed.Patch.mixed_term`](ForceLoop.lean#L26580) · [`Condensed.Patch.tangent_identity`](ForceLoop.lean#L26597) |

## Incremental stress at a trial field

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.local_remainder`](ForceLoop.lean#L26634) | [`Condensed.Patch.remainder_bound`](ForceLoop.lean#L26586) · [`Condensed.Patch.tangent_change`](ForceLoop.lean#L26603) |
| [`Condensed.Patch.load_sub`](ForceLoop.lean#L26662) | — |
| [`Condensed.Patch.remainder_load`](ForceLoop.lean#L26667) | [`Condensed.Patch.assembled`](ForceLoop.lean#L22062) · [`Condensed.Patch.load_sub`](ForceLoop.lean#L26662) |

## Localizing the assembled tangent remainder

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.center_deviation`](ForceLoop.lean#L26706) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Patch.displacement`](ForceLoop.lean#L22030) · [`Condensed.Patch.initial_bound`](ForceLoop.lean#L22120) · [`Condensed.total_pos`](ForceLoop.lean#L22318) |
| [`Condensed.Patch.Lift.bend`](ForceLoop.lean#L26716) | [`Condensed.Patch.displacement`](ForceLoop.lean#L22030) · [`Condensed.Patch.local_remainder`](ForceLoop.lean#L26634) · [`Condensed.Patch.center_deviation`](ForceLoop.lean#L26706) |
| [`Condensed.Patch.Lift.both`](ForceLoop.lean#L26728) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Patch.projected_norm`](ForceLoop.lean#L22041) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.Patch.remainder_load`](ForceLoop.lean#L26667) · [`Condensed.Patch.Lift.bend`](ForceLoop.lean#L26716) |

## The Schur remainder without a differentiated equilibrium solve

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.Lift.cover`](ForceLoop.lean#L26760) | [`Condensed.Patch.displacement`](ForceLoop.lean#L22030) · [`Condensed.Patch.initial_bound`](ForceLoop.lean#L22120) · [`Condensed.Patch.covers`](ForceLoop.lean#L22181) |
| [`Condensed.Patch.force_multiplier`](ForceLoop.lean#L26785) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.total_pos`](ForceLoop.lean#L22318) |
| [`Condensed.Patch.Lift.condensation`](ForceLoop.lean#L26795) | [`Condensed.components`](ForceLoop.lean#L22321) · [`Condensed.Patch.free_distance`](ForceLoop.lean#L26541) · [`Condensed.Patch.free_force`](ForceLoop.lean#L26548) · [`Condensed.Patch.Lift.both`](ForceLoop.lean#L26728) · [`Condensed.Patch.Lift.cover`](ForceLoop.lean#L26760) · [`Condensed.Patch.force_multiplier`](ForceLoop.lean#L26785) |

## Physical bounds from one trial and a lifted tangent

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.freeState_eq`](ForceLoop.lean#L26830) | [`Condensed.Patch.free_root`](ForceLoop.lean#L26532) |
| [`Condensed.Patch.at_solution`](ForceLoop.lean#L26837) | [`Condensed.Patch.free_root`](ForceLoop.lean#L26532) · [`Condensed.Patch.freeState_eq`](ForceLoop.lean#L26830) |
| [`Condensed.Patch.near_center`](ForceLoop.lean#L26857) | [`Condensed.Patch.initial_bound`](ForceLoop.lean#L22120) · [`Condensed.total_pos`](ForceLoop.lean#L22318) |
| [`Condensed.Patch.Test.valid`](ForceLoop.lean#L26862) | [`Condensed.Patch.Lift.condensation`](ForceLoop.lean#L26795) · [`Condensed.Patch.freeState_eq`](ForceLoop.lean#L26830) · [`Condensed.Patch.at_solution`](ForceLoop.lean#L26837) · [`Condensed.Patch.near_center`](ForceLoop.lean#L26857) |

## A checkable stopping test for the local solve

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.Read.valid`](ForceLoop.lean#L26916) | [`Condensed.Patch.interior_point`](ForceLoop.lean#L22194) · [`Condensed.Patch.free_distance`](ForceLoop.lean#L26541) · [`Condensed.Patch.free_force`](ForceLoop.lean#L26548) · [`Condensed.Patch.freeState_eq`](ForceLoop.lean#L26830) |
| [`Condensed.Patch.Visit.valid`](ForceLoop.lean#L26930) | [`Condensed.Patch.Read.valid`](ForceLoop.lean#L26916) |
| [`Condensed.Patch.Read.exact`](ForceLoop.lean#L26935) | [`Condensed.Patch.crude`](ForceLoop.lean#L22165) · [`Condensed.Patch.local_bounds`](ForceLoop.lean#L23617) · [`Condensed.Patch.freeState_eq`](ForceLoop.lean#L26830) |
| [`Condensed.Patch.Visit.exists_next`](ForceLoop.lean#L26944) | [`Condensed.Patch.Read.exact`](ForceLoop.lean#L26935) |

## Physical convergence from successive measurements

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.entry`](ForceLoop.lean#L26967) | [`Condensed.Patch.near_center`](ForceLoop.lean#L26857) |
| [`Condensed.Patch.Test.restarts`](ForceLoop.lean#L26979) | [`Restart.first_nonneg`](ForceLoop.lean#L26130) · [`Restart.force_budget`](ForceLoop.lean#L26189) · [`Restart.trajectory`](ForceLoop.lean#L26283) · [`Restart.true_limit`](ForceLoop.lean#L26298) · [`Condensed.Patch.Test.valid`](ForceLoop.lean#L26862) · [`Condensed.Patch.Visit.valid`](ForceLoop.lean#L26930) · [`Condensed.Patch.entry`](ForceLoop.lean#L26967) |
| [`Condensed.Patch.Test.one_read`](ForceLoop.lean#L26994) | [`Restart.finite_refresh`](ForceLoop.lean#L26322) · [`Condensed.Patch.Test.valid`](ForceLoop.lean#L26862) · [`Condensed.Patch.Visit.valid`](ForceLoop.lean#L26930) · [`Condensed.Patch.entry`](ForceLoop.lean#L26967) |
| [`Condensed.Patch.Test.physical_limit`](ForceLoop.lean#L27004) | [`Condensed.Patch.solution`](ForceLoop.lean#L22580) · [`Condensed.Patch.Test.restarts`](ForceLoop.lean#L26979) · [`Condensed.Patch.Test.one_read`](ForceLoop.lean#L26994) |

## Fréchet derivatives as actions on directions

| Lean theorem | Direct inputs |
|---|---|
| [`ResponseJet.same`](ForceLoop.lean#L27035) | — |
| [`ResponseJet.constant`](ForceLoop.lean#L27038) | — |
| [`ResponseJet.At.post`](ForceLoop.lean#L27041) | — |
| [`ResponseJet.At.add`](ForceLoop.lean#L27049) | — |
| [`ResponseJet.At.sub`](ForceLoop.lean#L27055) | — |
| [`ResponseJet.At.scale`](ForceLoop.lean#L27061) | — |
| [`ResponseJet.At.mul_vector`](ForceLoop.lean#L27066) | — |
| [`ResponseJet.sum`](ForceLoop.lean#L27073) | — |
| [`ResponseJet.At.estimated`](ForceLoop.lean#L27082) | — |

## Tanh features and the derivative of the cubic stress

| Lean theorem | Direct inputs |
|---|---|
| [`ResponseJet.tanh_at`](ForceLoop.lean#L27104) | — |
| [`ResponseJet.feature`](ForceLoop.lean#L27116) | [`ResponseJet.tanh_at`](ForceLoop.lean#L27104) |
| [`ResponseJet.strain_square`](ForceLoop.lean#L27124) | — |
| [`ResponseJet.cubic`](ForceLoop.lean#L27137) | [`ResponseJet.At.scale`](ForceLoop.lean#L27061) · [`ResponseJet.strain_square`](ForceLoop.lean#L27124) |

## Differentiating the assembled learned reaction

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.prediction`](ForceLoop.lean#L27174) | [`ResponseJet.same`](ForceLoop.lean#L27035) · [`ResponseJet.At.post`](ForceLoop.lean#L27041) · [`ResponseJet.At.mul_vector`](ForceLoop.lean#L27066) · [`ResponseJet.sum`](ForceLoop.lean#L27073) · [`ResponseJet.feature`](ForceLoop.lean#L27116) |
| [`Condensed.Patch.section_derivative`](ForceLoop.lean#L27180) | [`ResponseJet.same`](ForceLoop.lean#L27035) · [`ResponseJet.constant`](ForceLoop.lean#L27038) · [`ResponseJet.At.post`](ForceLoop.lean#L27041) · [`ResponseJet.At.add`](ForceLoop.lean#L27049) · [`ResponseJet.cubic`](ForceLoop.lean#L27137) |
| [`Condensed.Patch.weak_derivative`](ForceLoop.lean#L27189) | [`ResponseJet.At.post`](ForceLoop.lean#L27041) · [`ResponseJet.At.scale`](ForceLoop.lean#L27061) · [`ResponseJet.sum`](ForceLoop.lean#L27073) |
| [`Condensed.Patch.learned_derivative`](ForceLoop.lean#L27212) | [`ResponseJet.same`](ForceLoop.lean#L27035) · [`ResponseJet.constant`](ForceLoop.lean#L27038) · [`ResponseJet.At.post`](ForceLoop.lean#L27041) · [`ResponseJet.At.sub`](ForceLoop.lean#L27055) · [`Condensed.Patch.section_derivative`](ForceLoop.lean#L27180) · [`Condensed.Patch.weak_derivative`](ForceLoop.lean#L27189) |

## A restart theorem for the fitted nonlinear patch

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.Slopes.derivative`](ForceLoop.lean#L27254) | [`ResponseJet.At.estimated`](ForceLoop.lean#L27082) · [`Condensed.Patch.prediction`](ForceLoop.lean#L27174) · [`Condensed.Patch.learned_derivative`](ForceLoop.lean#L27212) |
| [`Condensed.Patch.Slopes.check`](ForceLoop.lean#L27260) | [`Proxy.from_derivatives`](ForceLoop.lean#L24467) · [`Condensed.Patch.Slopes.derivative`](ForceLoop.lean#L27254) |
| [`Condensed.Patch.Slopes.local_error`](ForceLoop.lean#L27269) | [`Proxy.Check.localize`](ForceLoop.lean#L24486) · [`Proxy.budget`](ForceLoop.lean#L24598) · [`Condensed.Patch.Slopes.check`](ForceLoop.lean#L27260) |
| [`Condensed.Patch.fitted_restart`](ForceLoop.lean#L27280) | [`Condensed.Patch.Test.physical_limit`](ForceLoop.lean#L27004) · [`Condensed.Patch.Slopes.derivative`](ForceLoop.lean#L27254) · [`Condensed.Patch.Slopes.local_error`](ForceLoop.lean#L27269) |

## From a trace limit to a full field

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.recovered`](ForceLoop.lean#L27316) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Patch.initial_bound`](ForceLoop.lean#L22120) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.Patch.freeState_eq`](ForceLoop.lean#L26830) |
| [`Condensed.Patch.candidate`](ForceLoop.lean#L27330) | [`Condensed.triangle`](ForceLoop.lean#L22326) · [`Condensed.Patch.free_distance`](ForceLoop.lean#L26541) · [`Condensed.Patch.freeState_eq`](ForceLoop.lean#L26830) · [`Condensed.Patch.recovered`](ForceLoop.lean#L27316) |
| [`Condensed.Patch.Test.full_limit`](ForceLoop.lean#L27340) | [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Restart.trajectory`](ForceLoop.lean#L26283) · [`Restart.true_limit`](ForceLoop.lean#L26298) · [`Condensed.Patch.Test.valid`](ForceLoop.lean#L26862) · [`Condensed.Patch.Visit.valid`](ForceLoop.lean#L26930) · [`Condensed.Patch.entry`](ForceLoop.lean#L26967) · [`Condensed.Patch.candidate`](ForceLoop.lean#L27330) |

## Stopping on the measured reaction

| Lean theorem | Direct inputs |
|---|---|
| [`Restart.stop`](ForceLoop.lean#L27371) | — |
| [`Restart.relative_accept`](ForceLoop.lean#L27382) | [`Restart.stop`](ForceLoop.lean#L27371) |
| [`Restart.magnitude`](ForceLoop.lean#L27392) | [`Restart.first_move`](ForceLoop.lean#L26225) |
| [`Restart.reaches_stop`](ForceLoop.lean#L27399) | [`Restart.trajectory`](ForceLoop.lean#L26283) · [`Restart.true_limit`](ForceLoop.lean#L26298) · [`Restart.magnitude`](ForceLoop.lean#L27392) |

## Cubic cell stresses along a search direction

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.stress_along`](ForceLoop.lean#L27429) | — |
| [`Condensed.Patch.load_add`](ForceLoop.lean#L27436) | — |
| [`Condensed.Patch.load_smul`](ForceLoop.lean#L27441) | — |
| [`Condensed.Patch.along_line`](ForceLoop.lean#L27455) | [`Condensed.Patch.stress_along`](ForceLoop.lean#L27429) · [`Condensed.Patch.load_add`](ForceLoop.lean#L27436) · [`Condensed.Patch.load_smul`](ForceLoop.lean#L27441) |

## A degree-six test for the assembled error

| Lean theorem | Direct inputs |
|---|---|
| [`LineStep.expansion`](ForceLoop.lean#L27500) | — |
| [`LineStep.combined`](ForceLoop.lean#L27510) | — |
| [`LineStep.stricter`](ForceLoop.lean#L27517) | — |
| [`Condensed.Patch.line_identity`](ForceLoop.lean#L27540) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Patch.along_line`](ForceLoop.lean#L27455) · [`LineStep.expansion`](ForceLoop.lean#L27500) · [`LineStep.combined`](ForceLoop.lean#L27510) |

## A curvature bound from four higher coefficients

| Lean theorem | Direct inputs |
|---|---|
| [`LineStep.triangle_bound`](ForceLoop.lean#L27561) | — |
| [`LineStep.signed_term`](ForceLoop.lean#L27575) | — |
| [`LineStep.support`](ForceLoop.lean#L27580) | [`LineStep.triangle_bound`](ForceLoop.lean#L27561) · [`LineStep.signed_term`](ForceLoop.lean#L27575) |
| [`LineStep.chord`](ForceLoop.lean#L27596) | [`LineStep.support`](ForceLoop.lean#L27580) |

## Common steps on a compact interval

| Lean theorem | Direct inputs |
|---|---|
| [`LineStep.interval_mem`](ForceLoop.lean#L27617) | — |
| [`LineStep.compact_interval`](ForceLoop.lean#L27621) | — |
| [`LineStep.convex_interval`](ForceLoop.lean#L27626) | [`LineStep.chord`](ForceLoop.lean#L27596) · [`LineStep.interval_mem`](ForceLoop.lean#L27617) |
| [`LineStep.strict_pair`](ForceLoop.lean#L27639) | [`LineStep.chord`](ForceLoop.lean#L27596) · [`LineStep.interval_mem`](ForceLoop.lean#L27617) |
| [`LineStep.pairwise_iff`](ForceLoop.lean#L27649) | [`LineStep.compact_interval`](ForceLoop.lean#L27621) · [`LineStep.convex_interval`](ForceLoop.lean#L27626) |

## Two loads determine the worst normalized residual

| Lean theorem | Direct inputs |
|---|---|
| [`LineStep.Sweep.joint`](ForceLoop.lean#L27702) | [`LineStep.interval_mem`](ForceLoop.lean#L27617) · [`LineStep.pairwise_iff`](ForceLoop.lean#L27649) |
| [`LineStep.Sweep.strict_middle`](ForceLoop.lean#L27720) | [`LineStep.interval_mem`](ForceLoop.lean#L27617) · [`LineStep.strict_pair`](ForceLoop.lean#L27639) |
| [`LineStep.Sweep.worst_pair`](ForceLoop.lean#L27732) | [`LineStep.Sweep.joint`](ForceLoop.lean#L27702) · [`LineStep.Sweep.strict_middle`](ForceLoop.lean#L27720) |

## From distinct meshes to a common correction

| Lean theorem | Direct inputs |
|---|---|
| [`LineStep.Scenario.numerator`](ForceLoop.lean#L27787) | — |
| [`Condensed.Patch.line_valid`](ForceLoop.lean#L27833) | [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.Patch.line_identity`](ForceLoop.lean#L27540) |

## Relative error and a bounded search for the step

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.line_errors`](ForceLoop.lean#L27855) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Patch.initial_bound`](ForceLoop.lean#L22120) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.Patch.line_valid`](ForceLoop.lean#L27833) |
| [`Condensed.Patch.joint_triangle`](ForceLoop.lean#L27874) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.total_pos`](ForceLoop.lean#L22318) |
| [`Condensed.Patch.inverse_total`](ForceLoop.lean#L27885) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Patch.positive`](ForceLoop.lean#L22109) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.Patch.joint_triangle`](ForceLoop.lean#L27874) |
| [`Condensed.Patch.line_radius`](ForceLoop.lean#L27897) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.Patch.line_valid`](ForceLoop.lean#L27833) · [`Condensed.Patch.inverse_total`](ForceLoop.lean#L27885) |

## A directional exclusion from a single test

| Lean theorem | Direct inputs |
|---|---|
| [`LineStep.forbidden`](ForceLoop.lean#L27928) | [`LineStep.support`](ForceLoop.lean#L27580) |
| [`LineStep.Sweep.between`](ForceLoop.lean#L27936) | [`LineStep.interval_mem`](ForceLoop.lean#L27617) · [`LineStep.convex_interval`](ForceLoop.lean#L27626) |
| [`LineStep.Sweep.half_line`](ForceLoop.lean#L27944) | [`LineStep.support`](ForceLoop.lean#L27580) |

## Identification of the two active cases

| Lean theorem | Direct inputs |
|---|---|
| [`LineStep.Sweep.crossing`](ForceLoop.lean#L27981) | [`LineStep.Sweep.between`](ForceLoop.lean#L27936) · [`LineStep.Sweep.half_line`](ForceLoop.lean#L27944) |

## Computable exclusions and the relative scale

| Lean theorem | Direct inputs |
|---|---|
| [`LineStep.Sweep.no_pair`](ForceLoop.lean#L28036) | [`LineStep.forbidden`](ForceLoop.lean#L27928) |
| [`Condensed.Patch.line_localization`](ForceLoop.lean#L28062) | [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.Patch.line_radius`](ForceLoop.lean#L27897) |
| [`Condensed.Patch.level_transform`](ForceLoop.lean#L28071) | — |

## Physical and learned forces at a fixed load

| Lean theorem | Direct inputs |
|---|---|
| [`ForcePath.balance`](ForceLoop.lean#L28099) | — |
| [`ForcePath.mix_lip`](ForceLoop.lean#L28109) | — |
| [`ForcePath.rate_band`](ForceLoop.lean#L28120) | — |
| [`ForcePath.cone`](ForceLoop.lean#L28129) | — |
| [`ForcePath.angle`](ForceLoop.lean#L28135) | [`ForcePath.cone`](ForceLoop.lean#L28129) |
| [`ForcePath.identity`](ForceLoop.lean#L28141) | — |

## Angle control for two changes in the force amplitude

| Lean theorem | Direct inputs |
|---|---|
| [`ForcePath.displacement`](ForceLoop.lean#L28162) | [`ForcePath.mix_lip`](ForceLoop.lean#L28109) · [`ForcePath.angle`](ForceLoop.lean#L28135) · [`ForcePath.identity`](ForceLoop.lean#L28141) |
| [`ForcePath.outward`](ForceLoop.lean#L28178) | — |
| [`ForcePath.directed`](ForceLoop.lean#L28184) | [`ForcePath.rate_band`](ForceLoop.lean#L28120) · [`ForcePath.displacement`](ForceLoop.lean#L28162) · [`ForcePath.outward`](ForceLoop.lean#L28178) |

## An affine physical response and a nonlinear learned response

| Lean theorem | Direct inputs |
|---|---|
| [`ForcePath.linear_lip`](ForceLoop.lean#L28218) | — |
| [`ForcePath.affine_displacement`](ForceLoop.lean#L28224) | [`ForcePath.angle`](ForceLoop.lean#L28135) · [`ForcePath.identity`](ForceLoop.lean#L28141) |
| [`ForcePath.affine_directed`](ForceLoop.lean#L28252) | [`ForcePath.outward`](ForceLoop.lean#L28178) · [`ForcePath.linear_lip`](ForceLoop.lean#L28218) · [`ForcePath.affine_displacement`](ForceLoop.lean#L28224) |

## Rank-one contractions and an obtuse angle

| Lean theorem | Direct inputs |
|---|---|
| [`ForcePath.slope_spec`](ForceLoop.lean#L28287) | — |
| [`ForcePath.slopes_obtuse`](ForceLoop.lean#L28296) | [`ForcePath.slope_spec`](ForceLoop.lean#L28287) |
| [`ForcePath.dot`](ForceLoop.lean#L28318) | — |
| [`ForcePath.length_sq`](ForceLoop.lean#L28324) | [`ForcePath.dot`](ForceLoop.lean#L28318) |
| [`ForcePath.at_tilt`](ForceLoop.lean#L28330) | [`ForcePath.dot`](ForceLoop.lean#L28318) |
| [`ForcePath.at_same`](ForceLoop.lean#L28335) | [`ForcePath.at_tilt`](ForceLoop.lean#L28330) |
| [`ForcePath.line_lip`](ForceLoop.lean#L28339) | [`ForcePath.length_sq`](ForceLoop.lean#L28324) |
| [`ForcePath.at_rank`](ForceLoop.lean#L28353) | [`ForcePath.at_same`](ForceLoop.lean#L28335) |
| [`ForcePath.rank_lip`](ForceLoop.lean#L28357) | [`ForcePath.line_lip`](ForceLoop.lean#L28339) |

## Reversal along an affine mixture

| Lean theorem | Direct inputs |
|---|---|
| [`ForcePath.early`](ForceLoop.lean#L28381) | — |
| [`ForcePath.inward`](ForceLoop.lean#L28395) | [`ForcePath.dot`](ForceLoop.lean#L28318) · [`ForcePath.length_sq`](ForceLoop.lean#L28324) |
| [`ForcePath.affine_failure`](ForceLoop.lean#L28403) | [`ForcePath.slope_spec`](ForceLoop.lean#L28287) · [`ForcePath.slopes_obtuse`](ForceLoop.lean#L28296) · [`ForcePath.at_rank`](ForceLoop.lean#L28353) · [`ForcePath.rank_lip`](ForceLoop.lean#L28357) · [`ForcePath.early`](ForceLoop.lean#L28381) · [`ForcePath.inward`](ForceLoop.lean#L28395) |

## A continuous change of the physical slope

| Lean theorem | Direct inputs |
|---|---|
| [`ForcePath.interior_slope`](ForceLoop.lean#L28448) | [`ForcePath.slope_spec`](ForceLoop.lean#L28287) · [`ForcePath.slopes_obtuse`](ForceLoop.lean#L28296) |
| [`ForcePath.switched_lip`](ForceLoop.lean#L28479) | [`ForcePath.line_lip`](ForceLoop.lean#L28339) |
| [`ForcePath.switched_zero`](ForceLoop.lean#L28494) | [`ForcePath.at_tilt`](ForceLoop.lean#L28330) |
| [`ForcePath.switched_first`](ForceLoop.lean#L28503) | [`ForcePath.at_same`](ForceLoop.lean#L28335) |
| [`ForcePath.switched_second`](ForceLoop.lean#L28508) | [`ForcePath.at_tilt`](ForceLoop.lean#L28330) · [`ForcePath.at_same`](ForceLoop.lean#L28335) |

## Sharp conditions for ordered displacement errors

| Lean theorem | Direct inputs |
|---|---|
| [`ForcePath.nonlinear_failure`](ForceLoop.lean#L28540) | [`ForcePath.early`](ForceLoop.lean#L28381) · [`ForcePath.inward`](ForceLoop.lean#L28395) · [`ForcePath.interior_slope`](ForceLoop.lean#L28448) · [`ForcePath.switched_lip`](ForceLoop.lean#L28479) · [`ForcePath.switched_zero`](ForceLoop.lean#L28494) · [`ForcePath.switched_first`](ForceLoop.lean#L28503) · [`ForcePath.switched_second`](ForceLoop.lean#L28508) |
| [`ForcePath.ordered_iff`](ForceLoop.lean#L28571) | [`ForcePath.directed`](ForceLoop.lean#L28184) · [`ForcePath.linear_lip`](ForceLoop.lean#L28218) · [`ForcePath.affine_failure`](ForceLoop.lean#L28403) · [`ForcePath.nonlinear_failure`](ForceLoop.lean#L28540) |
| [`ForcePath.affine_ordered_iff`](ForceLoop.lean#L28590) | [`ForcePath.linear_lip`](ForceLoop.lean#L28218) · [`ForcePath.affine_directed`](ForceLoop.lean#L28252) · [`ForcePath.affine_failure`](ForceLoop.lean#L28403) |

## Fixed points of all force mixtures on one region

| Lean theorem | Direct inputs |
|---|---|
| [`ForcePath.rate_strict`](ForceLoop.lean#L28615) | [`ForcePath.rate_band`](ForceLoop.lean#L28120) |
| [`ForcePath.trial_error`](ForceLoop.lean#L28620) | — |
| [`ForcePath.unique`](ForceLoop.lean#L28627) | [`ForcePath.trial_error`](ForceLoop.lean#L28620) |
| [`ForcePath.branch`](ForceLoop.lean#L28634) | [`ForcePath.mix_lip`](ForceLoop.lean#L28109) · [`ForcePath.rate_band`](ForceLoop.lean#L28120) · [`ForcePath.rate_strict`](ForceLoop.lean#L28615) · [`ForcePath.unique`](ForceLoop.lean#L28627) |
| [`ForcePath.ball_map`](ForceLoop.lean#L28661) | — |

## Continuity and distinctness along the branch

| Lean theorem | Direct inputs |
|---|---|
| [`ForcePath.mix_gap`](ForceLoop.lean#L28694) | — |
| [`ForcePath.root_displacement`](ForceLoop.lean#L28699) | [`ForcePath.mix_lip`](ForceLoop.lean#L28109) · [`ForcePath.trial_error`](ForceLoop.lean#L28620) · [`ForcePath.mix_gap`](ForceLoop.lean#L28694) |
| [`ForcePath.branch_continuous`](ForceLoop.lean#L28708) | [`ForcePath.rate_band`](ForceLoop.lean#L28120) · [`ForcePath.root_displacement`](ForceLoop.lean#L28699) |
| [`ForcePath.first`](ForceLoop.lean#L28728) | — |
| [`ForcePath.shared`](ForceLoop.lean#L28731) | [`ForcePath.mix_lip`](ForceLoop.lean#L28109) · [`ForcePath.rate_strict`](ForceLoop.lean#L28615) · [`ForcePath.unique`](ForceLoop.lean#L28627) · [`ForcePath.first`](ForceLoop.lean#L28728) |
| [`ForcePath.distinct`](ForceLoop.lean#L28738) | [`ForcePath.unique`](ForceLoop.lean#L28627) · [`ForcePath.mix_gap`](ForceLoop.lean#L28694) · [`ForcePath.first`](ForceLoop.lean#L28728) |

## The unique crossing of a prescribed tolerance

| Lean theorem | Direct inputs |
|---|---|
| [`ForcePath.Ordered.physical`](ForceLoop.lean#L28770) | [`ForcePath.linear_lip`](ForceLoop.lean#L28218) |
| [`ForcePath.error_strict`](ForceLoop.lean#L28775) | [`ForcePath.directed`](ForceLoop.lean#L28184) · [`ForcePath.affine_directed`](ForceLoop.lean#L28252) · [`ForcePath.first`](ForceLoop.lean#L28728) · [`ForcePath.distinct`](ForceLoop.lean#L28738) · [`ForcePath.Ordered.physical`](ForceLoop.lean#L28770) |
| [`ForcePath.exact_cut`](ForceLoop.lean#L28790) | [`ForcePath.branch_continuous`](ForceLoop.lean#L28708) · [`ForcePath.Ordered.physical`](ForceLoop.lean#L28770) · [`ForcePath.error_strict`](ForceLoop.lean#L28775) |
| [`ForcePath.beyond`](ForceLoop.lean#L28807) | [`ForcePath.shared`](ForceLoop.lean#L28731) · [`ForcePath.Ordered.physical`](ForceLoop.lean#L28770) · [`ForcePath.error_strict`](ForceLoop.lean#L28775) |
| [`ForcePath.distances`](ForceLoop.lean#L28814) | [`ForcePath.mix_lip`](ForceLoop.lean#L28109) · [`ForcePath.rate_strict`](ForceLoop.lean#L28615) · [`ForcePath.trial_error`](ForceLoop.lean#L28620) · [`ForcePath.first`](ForceLoop.lean#L28728) |

## Scalar order and approximate solves

| Lean theorem | Direct inputs |
|---|---|
| [`ForcePath.scalar_order`](ForceLoop.lean#L28842) | [`ForcePath.mix_lip`](ForceLoop.lean#L28109) · [`ForcePath.identity`](ForceLoop.lean#L28141) · [`ForcePath.rate_strict`](ForceLoop.lean#L28615) · [`ForcePath.first`](ForceLoop.lean#L28728) · [`ForcePath.distinct`](ForceLoop.lean#L28738) |
| [`ForcePath.brackets`](ForceLoop.lean#L28891) | [`ForcePath.Ordered.physical`](ForceLoop.lean#L28770) · [`ForcePath.error_strict`](ForceLoop.lean#L28775) · [`ForcePath.distances`](ForceLoop.lean#L28814) |

## A contraction after nonlinear interior elimination

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.Lift.free_interior`](ForceLoop.lean#L28932) | [`Condensed.components`](ForceLoop.lean#L22321) · [`Condensed.Patch.free_distance`](ForceLoop.lean#L26541) · [`Condensed.Patch.Lift.both`](ForceLoop.lean#L26728) · [`Condensed.Patch.Lift.cover`](ForceLoop.lean#L26760) · [`Condensed.Patch.freeState_eq`](ForceLoop.lean#L26830) |
| [`Condensed.Patch.Lift.condensed_lip`](ForceLoop.lean#L28946) | [`Condensed.Patch.element_band`](ForceLoop.lean#L22095) · [`Condensed.Patch.free_contraction`](ForceLoop.lean#L23550) · [`Condensed.Patch.freeState_eq`](ForceLoop.lean#L26830) · [`Condensed.Patch.Lift.free_interior`](ForceLoop.lean#L28932) |
| [`Condensed.Patch.trace_fixed`](ForceLoop.lean#L28964) | [`Condensed.Patch.free_root`](ForceLoop.lean#L26532) · [`Condensed.Patch.freeState_eq`](ForceLoop.lean#L26830) |

## Enclosing the learned response in a larger ball

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.Slopes.variation`](ForceLoop.lean#L28995) | [`Condensed.Patch.Slopes.derivative`](ForceLoop.lean#L27254) |
| [`Condensed.Patch.Lift.path_order`](ForceLoop.lean#L29002) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Bounds.rate_lt`](ForceLoop.lean#L21321) · [`Condensed.Patch.initial_bound`](ForceLoop.lean#L22120) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.components`](ForceLoop.lean#L22321) · [`Condensed.Patch.Lift.condensed_lip`](ForceLoop.lean#L28946) · [`Condensed.Patch.Slopes.variation`](ForceLoop.lean#L28995) |
| [`Condensed.Patch.drift_budget`](ForceLoop.lean#L29022) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Patch.initial_bound`](ForceLoop.lean#L22120) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.components`](ForceLoop.lean#L22321) |

## A family of fitted interface problems

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.Lift.family`](ForceLoop.lean#L29070) | [`ForcePath.unique`](ForceLoop.lean#L28627) · [`ForcePath.branch`](ForceLoop.lean#L28634) · [`ForcePath.ball_map`](ForceLoop.lean#L28661) · [`ForcePath.first`](ForceLoop.lean#L28728) · [`ForcePath.Ordered.physical`](ForceLoop.lean#L28770) · [`ForcePath.error_strict`](ForceLoop.lean#L28775) · [`ForcePath.exact_cut`](ForceLoop.lean#L28790) · [`Condensed.Patch.trace_fixed`](ForceLoop.lean#L28964) · [`Condensed.Patch.Slopes.variation`](ForceLoop.lean#L28995) · [`Condensed.Patch.Lift.path_order`](ForceLoop.lean#L29002) · [`Condensed.Patch.drift_budget`](ForceLoop.lean#L29022) |

## Finite residuals on either side of the crossing

| Lean theorem | Direct inputs |
|---|---|
| [`ForcePath.residual_distance`](ForceLoop.lean#L29127) | [`ForcePath.trial_error`](ForceLoop.lean#L28620) |
| [`ForcePath.below`](ForceLoop.lean#L29141) | [`ForcePath.mix_lip`](ForceLoop.lean#L28109) · [`ForcePath.rate_band`](ForceLoop.lean#L28120) · [`ForcePath.trial_error`](ForceLoop.lean#L28620) · [`ForcePath.Ordered.physical`](ForceLoop.lean#L28770) · [`ForcePath.error_strict`](ForceLoop.lean#L28775) |
| [`ForcePath.above`](ForceLoop.lean#L29162) | [`ForcePath.mix_lip`](ForceLoop.lean#L28109) · [`ForcePath.rate_band`](ForceLoop.lean#L28120) · [`ForcePath.trial_error`](ForceLoop.lean#L28620) · [`ForcePath.Ordered.physical`](ForceLoop.lean#L28770) · [`ForcePath.error_strict`](ForceLoop.lean#L28775) |

## Checking the force mixture before exact free relaxation

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.computed_blend`](ForceLoop.lean#L29209) | [`Condensed.Patch.free_force`](ForceLoop.lean#L26548) · [`Condensed.Patch.freeState_eq`](ForceLoop.lean#L26830) |
| [`Condensed.Patch.mixed_balance`](ForceLoop.lean#L29227) | — |

## A minimax force at an unequilibrated trial

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Bounds.gain_nn`](ForceLoop.lean#L29250) | [`Condensed.Bounds.gain_eq`](ForceLoop.lean#L21310) |
| [`Condensed.output_ball`](ForceLoop.lean#L29254) | [`Condensed.reaction`](ForceLoop.lean#L21348) |
| [`Condensed.estimator_upper`](ForceLoop.lean#L29258) | [`Condensed.reaction`](ForceLoop.lean#L21348) |
| [`Condensed.estimator_cost`](ForceLoop.lean#L29264) | [`farthest`](ForceLoop.lean#L5787) · [`Condensed.reaction`](ForceLoop.lean#L21348) · [`Condensed.Bounds.gain_nn`](ForceLoop.lean#L29250) · [`Condensed.estimator_upper`](ForceLoop.lean#L29258) |
| [`Condensed.unique_output`](ForceLoop.lean#L29275) | [`Condensed.reaction`](ForceLoop.lean#L21348) · [`Condensed.estimator_cost`](ForceLoop.lean#L29264) |
| [`Condensed.nodal_cost`](ForceLoop.lean#L29284) | [`Condensed.estimator_cost`](ForceLoop.lean#L29264) |
| [`Condensed.mixed_response`](ForceLoop.lean#L29291) | [`Condensed.estimator_upper`](ForceLoop.lean#L29258) · [`Condensed.estimator_cost`](ForceLoop.lean#L29264) |

## The sector of the assembled tangent

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.jacobian_band`](ForceLoop.lean#L29320) | — |
| [`Condensed.Patch.free_jet_band`](ForceLoop.lean#L29354) | [`Condensed.Patch.work`](ForceLoop.lean#L22035) · [`Condensed.Patch.projected_norm`](ForceLoop.lean#L22041) · [`Condensed.Patch.jacobian_band`](ForceLoop.lean#L29320) |

## The free block and the condensed Newton load

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.node_injective`](ForceLoop.lean#L29384) | [`Condensed.Patch.free_jet_band`](ForceLoop.lean#L29354) |
| [`Condensed.Patch.unique_transfer`](ForceLoop.lean#L29401) | [`Condensed.Patch.node_injective`](ForceLoop.lean#L29384) |
| [`Condensed.Patch.transfer_norm`](ForceLoop.lean#L29417) | [`Condensed.project`](ForceLoop.lean#L21131) · [`Condensed.reaction`](ForceLoop.lean#L21348) · [`Condensed.Patch.free_jet_band`](ForceLoop.lean#L29354) · [`Condensed.Patch.node_injective`](ForceLoop.lean#L29384) |
| [`Condensed.Patch.newton_equivalence`](ForceLoop.lean#L29427) | [`Condensed.Patch.node_injective`](ForceLoop.lean#L29384) |

## Reaction error after tangent elimination

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.tangent_estimate`](ForceLoop.lean#L29456) | [`Condensed.Patch.force_multiplier`](ForceLoop.lean#L26785) · [`Condensed.Patch.transfer_norm`](ForceLoop.lean#L29417) |
| [`Condensed.Patch.remainder_cells`](ForceLoop.lean#L29477) | [`Condensed.Patch.assembled`](ForceLoop.lean#L22062) · [`Condensed.Patch.load_sub`](ForceLoop.lean#L26662) |
| [`Condensed.Patch.single_cell`](ForceLoop.lean#L29482) | [`Condensed.Patch.remainder_bound`](ForceLoop.lean#L26586) |
| [`Condensed.Patch.scaled_cell`](ForceLoop.lean#L29491) | [`Condensed.Patch.free_distance`](ForceLoop.lean#L26541) · [`Condensed.Patch.single_cell`](ForceLoop.lean#L29482) |

## A quadratic bound in the computable free residual

| Lean theorem | Direct inputs |
|---|---|
| [`Condensed.Patch.free_remainder`](ForceLoop.lean#L29520) | [`Condensed.total_square`](ForceLoop.lean#L21159) · [`Condensed.Patch.projected_norm`](ForceLoop.lean#L22041) · [`Condensed.total_pos`](ForceLoop.lean#L22318) · [`Condensed.Patch.free_distance`](ForceLoop.lean#L26541) · [`Condensed.Patch.remainder_cells`](ForceLoop.lean#L29477) · [`Condensed.Patch.scaled_cell`](ForceLoop.lean#L29491) |
| [`Condensed.Patch.tangent_quadratic`](ForceLoop.lean#L29539) | [`Condensed.Patch.tangent_estimate`](ForceLoop.lean#L29456) · [`Condensed.Patch.free_remainder`](ForceLoop.lean#L29520) |
| [`Condensed.Patch.mixed_estimate`](ForceLoop.lean#L29550) | — |

## Comparing independently fitted interface maps

| Lean theorem | Direct inputs |
|---|---|
| [`CompareModels.unique_root`](ForceLoop.lean#L29588) | [`ProbePoint.inject`](ForceLoop.lean#L25018) · [`ProbePoint.fiber_exists`](ForceLoop.lean#L25027) |
| [`CompareModels.derivative_law`](ForceLoop.lean#L29594) | — |
| [`CompareModels.stop_interval`](ForceLoop.lean#L29603) | [`ProbePoint.height_norm`](ForceLoop.lean#L25571) |
| [`CompareModels.finite_stop`](ForceLoop.lean#L29616) | [`ProbePoint.height_norm`](ForceLoop.lean#L25571) |
| [`CompareModels.strict_iff`](ForceLoop.lean#L29637) | [`ProbePoint.radial`](ForceLoop.lean#L25579) · [`ProbePoint.radial_hit`](ForceLoop.lean#L25584) · [`CompareModels.finite_stop`](ForceLoop.lean#L29616) |
| [`CompareModels.offset_ray`](ForceLoop.lean#L29661) | — |
| [`CompareModels.ray_return`](ForceLoop.lean#L29670) | [`ProbePoint.radial`](ForceLoop.lean#L25579) · [`CompareModels.offset_ray`](ForceLoop.lean#L29661) |
| [`CompareModels.stop_min`](ForceLoop.lean#L29682) | [`CompareModels.ray_return`](ForceLoop.lean#L29670) |
| [`CompareModels.stop_max`](ForceLoop.lean#L29695) | [`CompareModels.ray_return`](ForceLoop.lean#L29670) |
| [`CompareModels.finite_iff`](ForceLoop.lean#L29709) | [`CompareModels.finite_stop`](ForceLoop.lean#L29616) · [`CompareModels.stop_min`](ForceLoop.lean#L29682) · [`CompareModels.stop_max`](ForceLoop.lean#L29695) |
| [`CompareModels.slope_iff`](ForceLoop.lean#L29730) | [`CompareModels.strict_iff`](ForceLoop.lean#L29637) |
| [`CompareModels.no_strict_gain`](ForceLoop.lean#L29743) | [`CompareModels.strict_iff`](ForceLoop.lean#L29637) |
| [`CompareModels.offset_iff`](ForceLoop.lean#L29749) | [`CompareModels.strict_iff`](ForceLoop.lean#L29637) |
| [`CompareModels.worst_iff`](ForceLoop.lean#L29755) | — |
| [`CompareModels.budget_iff`](ForceLoop.lean#L29762) | [`CompareModels.stop_interval`](ForceLoop.lean#L29603) · [`CompareModels.stop_max`](ForceLoop.lean#L29695) |
| [`CompareModels.admissible_stops`](ForceLoop.lean#L29775) | [`CompareModels.budget_iff`](ForceLoop.lean#L29762) |
| [`CompareModels.feasible_iff`](ForceLoop.lean#L29782) | [`CompareModels.admissible_stops`](ForceLoop.lean#L29775) |
| [`CompareModels.half_offset`](ForceLoop.lean#L29789) | [`ProbePoint.radial`](ForceLoop.lean#L25579) |
