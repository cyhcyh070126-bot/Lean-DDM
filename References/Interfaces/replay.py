"""Run the projection and reflected P1 calculations with the same imports as the core."""
from pathlib import Path
import argparse
import csv
import io
import os
import re
import subprocess
import sys
import tempfile
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check_field import export


def inventory(code, graph):
    named, prefix = {}, "DualPrimal."
    for line, text in enumerate(code.splitlines(), 1):
        if text.startswith("theorem "):
            name = prefix + text.split()[1]
            named[name] = line
    records = {r["declaration"]: r for r in csv.DictReader(io.StringIO(graph))}
    assert len(named) == 1445 and named.keys() <= records.keys()
    edges = {k: set(records[k]["body_inputs"].split()) & named.keys() for k in named}
    for target, required in {
        "reference_curvature_sharp": ("reference_curvature_spectrum","reference_curvature_ray"),
        "reference_curvature_spectrum": ("reference_curvature_lower","phase_spectrum"),
        "reference_curvature_lower": ("reference_curvature_component",),
        "reference_curvature_component": ("reference_curvature_test",),
        "reflection_minimax_gap": ("reflection_space","reflection_target","reflection_per_jump","reflection_fixed_floor"),
        "trace_two_blocks": ("trace_fixed","trace_full","trace_fewer"),
        "trace_fixed": ("trace_axis","trace_diagonal","trace_identity"),
        "trace_fewer": ("trace_axis","trace_annihilator"),
        "trace_full": ("trace_identity","trace_diagonal"),
        "phase_physical_extrema": ("phase_two_sharp_bounds","phase_best_spectrum","phase_peak_greatest"),
        "phase_best_spectrum": ("phase_spectrum_iff","phase_fixed_least","phase_fixed_unique"),
        "phase_two_sharp_bounds": ("phase_physical_core","phase_relative_three","phase_open_iff"),
        "phase_open_iff": ("phase_no_gain","phase_slack","clip_lower"),
        "phase_fixed_least": ("phase_fixed_unique","phase_bound_best"),
        "phase_peak_greatest": ("jump_fold","phase_fold","clip_attained"),
        "phase_gap_peak": ("phase_saturation_iff","phase_open_iff","phase_first_before_last"),
        "phase_mid_solution": ("phase_contact","phase_middle_root"),
        "phase_no_continuous_selection": ("phase_selection_limit",),
        "phase_selection_limit": ("phase_fan","phase_path_limit"),
        "phase_fan": ("phase_contact","phase_path_signs"),
        "phase_quarter_limit": ("phase_finite_rate_limit",),
        "phase_finite_rate_limit": ("phase_rate_formula","phase_root_continuous"),
        "phase_rate_formula": ("phase_rate_balance",),
        "phase_rate_balance": ("phase_mid_solution","phase_before_axis"),
        "growth_reference": ("growth_spectral_sharp",),
        "growth_spectral_sharp": ("growth_ray","growth_lower","phase_spectrum"),
        "growth_ray": ("growth_square",),
        "growth_lower": ("growth_component",),
        "reference_pair_moment": ("phase_mixed_pair",),
        "second_shift_limit": ("finite_peak_limit","displacement_remainder"),
        "scaled_shift_above": ("peak_displacement","displacement_remainder"),
        "finite_peak_limit": ("peak_displacement",),
        "peak_displacement": ("finite_peak_characterization","small_ratio_bounds"),
        "finite_peak_moves": ("factor_order","finite_peak_characterization"),
        "finite_peak_characterization": ("finite_peak_root","finite_strict_peak"),
        "finite_strict_peak": ("finite_profile_eq","peak_slack_pos","peak_cross"),
        "bounded_thresholds": ("box_fixed_optimum","box_fitted_optimum","opening_threshold",
                               "fixed_threshold","saturation_threshold","window_order"),
        "bounded_bddc": ("box_fixed_optimum","window_top_iff"),
        "window_top_iff": ("residual_minimum","assembled_criterion","face_peak"),
        "plateau_directions": ("active_ratio_iff","saturation_threshold"),
        "active_ratio_iff": ("max_of_ray_minima","all_peak_directions","ray_test_iff"),
        "gap_growth": ("fixed_threshold","fitted_value_drop"),
        "sharp_excess": ("excess_before","excess_approach","excess_ceiling"),
        "excess_active_iff": ("excess_before","excess_scaled"),
        "not_uniform": ("pointwise_exact","excess_approach"),
        "excess_limit": ("excess_axis","excess_aligned"),
        "cone_maximum": ("distance_order","excess_zero_iff"),
        "profile_side": ("profile_all",),
        "sharp_profile_limit": ("sharp_profile_bracket","correction_uniform","correction_peak"),
        "correction_uniform": ("correction_identity","profile_side"),
        "profile_uniform": ("correction_uniform","correction_peak"),
        "filter_identity": ("excess_aligned","soft_residual"),
        "two_weight_gap": ("fixed_pair_minimum","single_test_maximum"),
        "fixed_pair_minimum": ("all_active","mix_lower"),
        "mix_lower": ("mix_identity",),
        "single_test_maximum": ("tailor_pair","jointMin_pos"),
        "tailor_pair": ("diagCost_formula",),
        "diagCost_formula": ("jointMin_split",),
        "optimal_links": ("link_spectrum","unique_link_choice"),
        "unique_link_choice": ("isolated_min","reflect_peak","crossing_min"),
        "crossing_min": ("crossing_data","gain_fall"),
        "crossing_data": ("imbalance_pos","cost_difference"),
        "middle_example": ("equal_link_gap",),
        "equal_link_gap": ("link_deluxe","equal_link_minimum"),
        "link_spectrum": ("peak_spectrum","link_criterion","spectrum_iff_jumps"),
        "link_deluxe": ("completion_invariant","link_spectrum","half_peak","link_blocks"),
        "completion_invariant": ("crossed_reciprocal","reciprocal_spectrum"),
        "reciprocal_spectrum": ("proportional_spectra","reciprocal_cost","deluxe_minimum"),
        "proportional_spectra": ("residual_minimum",),
        "twin_common_deluxe": ("same_blocks",),
        "twin_deluxe": ("optimal_twin_value","deluxe_minimum","twin_equal_value","half_against_matrix"),
        "minimax_matrices": ("half_against_matrix","minimax_completions","against_scalars"),
        "half_against_matrix": ("price_envelope","scalar_to_matrix_ratio"),
        "scalar_to_matrix_ratio": ("face_top_stable","scalar_from_matrix","mode_bounds"),
        "deluxe_minimum": ("face_peak","face_top_stable","deluxe_stable"),
        "face_peak": ("stable_peak","face_unit"),
        "deluxe_stable": ("faceAverage_criterion","deluxe_identity"),
        "deluxe_identity": ("parallel_identity",),
        "minimax_completions": ("half_spectrum","guarantee_on_twins","price_lower"),
        "half_spectrum": ("spectrum_iff_jumps","half_bound"),
        "spectral_obstruction": ("unbounded_price","twin_spectrum","optimal_twin_value","same_blocks"),
        "unbounded_price": ("common_factor","same_blocks","price_lower","informed_optimum"),
        "price_lower": ("price_identity",),
        "sharp_block_price": ("price_lower","common_factor"),
        "twin_spectrum": ("twin_criterion","extreme_modes","peak_jump","spectrum_iff_jumps"),
        "twin_criterion": ("twin_cost","twin_parallel"),
        "no_restricted_rule": ("connected_best","disconnected_best","hidden_wire","optimum_unique"),
        "restriction_price": ("competitive_iff","spectrum_iff_jumps","peak_spectrum"),
        "optimal_grid": ("spectral_saddle","active_edge","proper_edge"),
        "spectral_saddle": ("peak_jump","exists_best","exact_direction","relative_gap",
                            "maximin_identity","extreme_modes","peak_spectrum"),
        "inverse_test": ("spectrum_iff_jumps",),
        "single_jump": ("zero_slope_between","active_sum"),
        "optimum_bracket": ("active_toward","optimum_interior"),
        "active_toward": ("violating_test","chart_parallel","chart_energy"),
        "minimax_grid": ("sharp_ceiling","minimax_weight"),
        "sharp_ceiling": ("weighted_bounds","endpoint_witness"),
        "jump_mode": ("swap_attained","jump_energy","bddc_unit"),
        "energy_iff_jumps": ("stable_iff","reduce_jump"),
        "stiffness_eq": ("leg_sum","right_triangle"),
        "mirror_bddc": ("solve_and_average","mesh_ratio"),
        "refinement_invariant": ("mirror_bddc","ratio_unique"),
        "mesh_ratio": ("attained","fine_dimension","coarse_dimension"),
        "average_solution": ("partial_unique","partial_solve"),
        "primal_dual": ("algebraic_multiplicity","dual_adjoint","adjoint_dimension"),
        "equal_multiplicity": ("zero_space","nonzero_multiplicity"),
        "unit_exception": ("unit_balance","semisimple"),
        "equal_norms": ("complementary_bound",),
        "algebraic_multiplicity": ("equal_multiplicity","semisimple"),
        "dual_bounds": ("eigen_bounds", "dual_reduced"),
        "attenuation_value": ("attenuation_equation", "moment_scaled_minimum"),
        "reserve_optimum": ("frame_realization", "level_attains"),
        "floor_optimum": ("floor_attains", "floor_bound"),
        "frontier_constrained": ("frontier_exact", "frontier_clamp", "frontier_start"),
        "joint_profile_iff": ("joint_necessary", "scale_sufficient"),
        "joint_scalar_iff": ("joint_profile_iff", "joint_clip_exists", "joint_from_clip"),
        "triple_frontier": ("triple_base", "triple_shared", "triple_free", "triple_floor"),
        "joint_all_designs": ("joint_rigidity", "joint_factor", "joint_scalar_pooled"),
        "joint_tangent": ("price_square", "price_line", "joint_scalar_iff"),
        "tangent_certificate": ("price_variation", "price_variation_certificate"),
        "joint_corner_iff": ("tangent_certificate", "threshold_necessary", "joint_corner_criterion"),
        "joint_corner_finite_test": ("joint_corner_iff", "threshold_finite"),
        "joint_corner_sharp_redundant": ("redundant_explicit", "redundant_profile"),
        "step_bound_iff": ("step_forward", "step_reverse"),
        "step_six_iff": ("step_bound_iff", "joint_six_ceiling"),
        "six_probe_witness": ("six_probe_sample", "step_rank_gain", "step_rank_loss"),
        "passive_reaction_iff": ("step_work_sub", "step_work_scale", "step_work_self"),
        "step_reciprocal_gain": ("step_polarization", "step_work_self", "step_work_scale"),
        "passive_gain_upper": ("reaction_floor_action", "step_reciprocal_gain", "passive_work_bound"),
        "passive_rank_test": ("passive_rank", "step_rank_loss", "step_rank_gain"),
        "passive_floor_failure": ("passive_sample_bound",),
        "passive_gain_lower": ("passive_floor_failure",),
        "passive_minimax": ("passive_gain_upper", "passive_gain_lower"),
        "passive_six_minimax": ("passive_minimax", "joint_six_ceiling"),
        "passive_six_contraction": ("passive_six_formula",),
        "passive_six_design": ("passive_six_radius", "passive_design_iff"),
        "passive_trace_reduction": ("passive_six_design",),
        "passive_trace_jump": ("passive_trace_outside", "passive_trace_top"),
        "passive_trace_discontinuous": ("passive_trace_jump",),
        "passive_corner_transfer": ("passive_support_extend", "passive_support_restrict"),
        "passive_five_corners": ("passive_corner_transfer", "joint_six_levels"),
        "passive_rate_minimax": ("passive_minimax", "joint_six_ceiling"),
        "passive_optimal_relaxation": ("passive_balance",),
        "shear_positive_work": ("shear_action",),
        "shear_not_reciprocal": ("shear_action",),
        "shear_counterexample": ("shear_loss", "six_probe_sample", "passive_six_formula"),
        "polar_critical": ("polar_root_exists", "polar_root_unique", "polar_threshold"),
        "polar_threshold": ("polar_attain", "polar_work", "polar_cap", "polar_cost", "polar_minimum"),
        "polar_attain": ("polar_work", "polar_attained_gain"),
        "return_threshold": ("returns_require_gain", "transpose_pair",),
        "exchange_sharp": ("exchange_envelope", "exchange_repeat",),
        "exchange_optimal_horizon": ("exchange_optimal_gain",),
        "measured_spectral_threshold": ("compression_spectral", "compression_flip_lift", "compression_rotation_lift",),
        "measured_gain_threshold": ("measured_gain_iff", "gain_threshold",),
        "uniform_exchange_sharp": ("uniform_exchange_attained", "uniform_exchange_envelope",),
        "uniform_exchange_decay_iff": ("uniform_exchange_sharp", "exchange_decay_iff",),
        "allocation_crossing": ("allocation_strict", "allocation_continuous",),
        "allocation_rigidity": ("allocation_test_gain",),
        "allocation_comparison": ("allocation_polar_endpoint", "allocation_polar_frontier", "allocation_test_spectral", "allocation_rigidity",),
        "allocation_optimal": ("allocation_frame_sum", "allocation_frame_floors", "allocation_comparison",),
        "switch_columns": ("switch_diagonal",),
        "switch_weighted_window": ("switch_periodic", "spectral_critical",),
        "switch_projected": ("switch_first_row", "switch_second_row", "switch_combine", "switch_columns", "switch_angle",),
        "switch_stability_iff": ("switch_geometric", "switch_flip",),
        "switch_dimensional_step": ("switch_projected", "switch_two_planes", "switch_axis_energy",),
        "switch_dimensional_iff": ("switch_dimensional_flip", "switch_dimensional_bound",),
        "schedule_attained": ("uniform_exchange_attained", "schedule_transport",),
        "schedule_saddle": ("schedule_support",),
        "schedule_sharp": ("schedule_attained",),
        "schedule_minimax": ("schedule_envelope",),
        "redundant_thresholds": ("redundant_diagonal", "measured_gain_threshold", "measured_spectral_threshold",),
        "redundant_suboptimal": ("redundant_thresholds", "redundant_strict", "redundant_longest",),
        "reflection_gap": ("spectral_critical", "reflection_obstruction",),
        "reflection_obstruction": ("reflection_budget", "reflection_cycle",),
        "drift_product": ("drift_compare", "drift_step",),
        "drift_step": ("switch_dimensional_step",),
        "schedule_penalty": ("schedule_quadratic", "schedule_support", "schedule_penalty_bound",),
        "spectral_relaxation": ("spectral_critical",),
        "spectral_critical": ("spectral_budget", "spectral_rotation", "spectral_flip"),
        "spectral_budget": ("spectral_crossing", "scaled_lower", "polar_work"),
        "gain_window_exists": ("gain_window", "gain_gap", "gain_root"),
        "gain_window": ("gain_threshold", "spectral_critical"),
        "gain_threshold": ("gain_attain", "general_cap", "gain_minimum", "polar_cost"),
        "completion_counterexample": ("completion_real_minimum", "completion_minimum", "completion_equal_iff"),
        "completion_family_minimum": ("completion_family_witness", "completion_family_bound"),
        "polar_cost_bracket": ("polar_root_bracket",),
        "nested_limit_iff": ("nested_defect_limit", "nested_fixed_unique"),
        "nested_counterexample": ("nested_path_exact", "nested_exact_bias"),
        "nested_pair_iff": ("nested_pair_outer", "nested_pair_inner", "nested_limit_iff", "nested_decay_suffices"),
    }.items():
        assert {"DualPrimal."+r for r in required} <= edges["DualPrimal."+target], target
    order = list(TopologicalSorter(edges).static_order())
    assert len(order) == len(named)
    text = ["# Direct proof references for interface operators and probe design", "",
            "Each row links to its Lean statement. Inputs are direct uses of other named theorems in the same file, extracted from proof terms. The [declaration table](spectral_graph.csv) also lists type references, definitions and imported names.", "",
            "| Lean theorem | Direct inputs |", "|---|---|"]
    def link(k):
        return f"[`{k.removeprefix('DualPrimal.')}`](DualPrimal.lean#L{named[k]})"
    for k in named:
        sources = " · ".join(link(j) for j in sorted(edges[k], key=named.get)) or "—"
        text.append(f"| {link(k)} | {sources} |")
    print(len(records), "declarations,", len(named), "named theorems,",
          sum(map(len,edges.values())), "direct theorem references")
    return "\n".join(text) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__ or not os.environ.get("LEAN_PATH"):
        raise SystemExit("Run lake env python References/Interfaces/replay.py with assertions")
    version = (HERE.parents[1]/"lean-toolchain").read_text().strip().split(":v")[-1]
    assert "version " + version + "," in subprocess.check_output(["lean","--version"], text=True)
    out = Path(tempfile.mkdtemp(prefix="ddm-dual-"))
    src = (HERE/"DualPrimal.lean").read_text(encoding="utf8")
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b", src.replace("Unexpected axiom", ""))
    (out/"DualPrimal.lean").write_bytes(src.encode())
    deps = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *deps]))
    cmd = ["lean","-DautoImplicit=false","-DwarningAsError=true","-o","DualPrimal.olean","DualPrimal.lean"]
    run = subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,encoding="utf8")
    for line in run.stdout.splitlines():
        if not line.startswith("DUAL "):
            print(line,flush=True)
    run.check_returncode()
    subprocess.run(["leanchecker","-v","DualPrimal"],cwd=out,env=env,check=True)
    table = export(run.stdout, "DUAL", "DualPrimal", ("primal_dual","unit_exception","equal_norms"),
                   "DualPrimal.algebraic_multiplicity")
    records = {r["declaration"]: r["body_inputs"].split() for r in csv.DictReader(io.StringIO(table))}
    reports = re.findall(r"^#print axioms (DualPrimal\.\w+)$", src, re.M)
    named = re.findall(r"^theorem (\w+)", src, re.M)
    assert sorted(reports) == sorted("DualPrimal." + name for name in named)
    # Lean lifts the structure-field proofs into generated declarations.
    assert any("DualPrimal.cross_mode" in records[ref]
               for ref in records["DualPrimal.crossEquiv"]
               if ref.startswith("DualPrimal.crossEquiv._proof_"))
    for dst, premise in [("pairEquiv","crossEquiv"),
                     ("nonzero_multiplicity","pairEquiv")]:
        assert "DualPrimal."+premise in records["DualPrimal."+dst]
    for name, text in [("spectral_graph.csv",table),("Proofs.md",inventory(src,table))]:
        path = HERE/name
        if args.write:
            path.write_bytes(text.encode())
        assert path.read_text(encoding="utf8") == text, name
    print("Proof checked and replayed in",out)


if __name__ == "__main__":
    main()
