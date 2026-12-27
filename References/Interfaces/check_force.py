"""Compile and replay the nonlinear interface proofs and check their exact inputs."""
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


def theorem_lines(code):
    stack = []
    for line, text in enumerate(code.splitlines(), 1):
        if text.startswith("namespace "):
            stack.append(text.split()[1])
        elif text.startswith("end ") and stack and text.split()[1] == stack[-1]:
            stack.pop()
        elif text.startswith("theorem "):
            yield ".".join([*stack, text.split()[1]]), line


def inventory(code, graph):
    named = dict(theorem_lines(code))
    records = {r["declaration"]: r for r in csv.DictReader(io.StringIO(graph))}
    assert len(named) == 1821 and named.keys() <= records.keys()
    edges = {k: set(records[k]["body_inputs"].split()) & named.keys() for k in named}
    for target, required in {
        "three_force_limits": ("budgets", "uniform_budget"),
        "three_field_limits": ("budgets", "field_budget_limit", "critical_field"),
        "accuracy_iff": ("pointwise_accuracy", "exact_large", "tilt_inner"),
        "possible_iff": ("best_on_boundary", "reduce_to_tolerance", "realize_at"),
        "robust_iff": ("feedback_necessary", "feedback_sufficient"),
        "feedback_sufficient": ("projected_solution", "feedback_support"),
        "critical_field": ("field_robust_iff", "spare_scale"),
        "field_budget_limit": ("budget_fields", "spare_scale"),
        "last_amplitude": ("endpoint_included", "endpoint_dominates"),
        "interval_gap": ("two_intervals",),
        "iqn_solve_cutoff": ("iqn_solve", "iqn_length"),
        "iqn_solve": ("iqn_local", "interface_limit"),
        "iqn_local": ("iqn_remainder", "iqn_directional", "iqn_step_length"),
        "affine_limit_iff": ("memory_iff", "affine_run"),
        "biased_iqn": ("scalar_iqn_collinear",),
        "drift_iqn_run": ("drift_iqn_jump",),
        "propagated_exit": ("propagated_direction",),
        "every_direction": ("reach_dual", "direction_upper"),
        "some_direction": ("high_attained", "reach_cap"),
        "limit_inverse": ("direction_iff", "exact_inverse"),
        "relative_window": ("window_iff", "relative_center"),
        "weak_gain": ("weak_work",),
        "nonlinear_elements": ("cubic_coercive", "cubic_growth", "volume_growth", "volume_monotone"),
        "trace_growth": ("interior_growth",),
        "two_sides": ("transferred_gain",),
        "guarded_convergence": ("interface_limit", "fallback_decrease", "fallback_travel"),
        "stable_interval": ("contact_pair", "gain_exists_iff", "edge_strict", "beyond_edge"),
        "turning_run": ("no_damping_rescue", "turning_step_valid"),
        "recenter_run": ("centered_length", "centered_decrease", "interface_limit"),
        "paired_optimum": ("optimal_identity", "paired_square"),
        "unique_optimum": ("adverse_lower",),

        "oracle_minimax": ("oracle_necessary", "oracle_attainable"),
        "oracle_necessary": ("oracle_lower", "shared_pair"),
        "oracle_attainable": ("eventual_size",),
        "proxy_threshold": ("physical_certify", "proxy_necessity"),
        "pure_step_iff": ("pure_relative", "sharp_step_test"),
        "safe_maximum": ("share_test", "pass_exact", "safe_zero"),
        "share_test": ("share_quadratic", "root_interval"),
        "controlled_run": ("energy_run_of_local", "controlled_budget", "energy_bound", "exact_recovery"),
        "CubicMesh.physical_upper": ("CubicMesh.minimum", "CubicMesh.strain_pair", "density_upper"),
        "CubicMesh.controlled_coupling": ("CubicMesh.physical_lower", "CubicMesh.physical_upper", "controlled_run"),
        "CubicMesh.stress_convergence": ("CubicMesh.predicted_run", "exact_recovery"),
        "CubicMesh.predicted_run": ("CubicMesh.assembly_estimate", "CubicMesh.physical_upper"),
        "CubicMesh.assembly_estimate": ("weak_gain", "CubicMesh.error_assembly"),
        "reference_convergence": ("controlled_global", "reference_error", "anchor_valid", "affine_remainder"),
        "rational_factor": ("factor_energy", "diagonal_margin"),
        "reference_defect": ("shifted_band", "quadratic_norm"),
        "secant_residual": ("sharp_sweep",),
        "ReferenceMix.exact_criterion": ("ReferenceMix.blend_iff", "ReferenceMix.pair_iff"),
        "ReferenceMix.blend_iff": ("ReferenceMix.support_weights", "ReferenceMix.choose_step", "ReferenceMix.pair_necessary"),
        "ReferenceMix.weights_interval": ("ReferenceMix.cut_bounds", "ReferenceMix.blend_segment"),
        "ReferenceMix.three_optimum": ("ReferenceMix.two_sided",),
        "ReferenceMix.contraction": ("ReferenceMix.sector_of_measurements", "sharp_sweep"),
        "ScalarTest.common_scalar": ("ScalarTest.select_weight", "ScalarTest.defect_balanced"),
        "ScalarTest.three_tests": ("ScalarTest.field_test", "budgets"),
        "ScalarTest.two_witnesses": ("ScalarTest.opposite_signs",),
        "ScalarTest.optimal_grid": ("ScalarTest.worst_triple","ScalarTest.sample_upper"),
        "ScalarTest.finite_robust": ("ScalarTest.three_tests","ScalarTest.finite_test"),
        "ScalarTest.checked_credit": ("ScalarTest.checked_grid","ScalarTest.test_iff"),
        "TraceBall.free_solution": ("TraceBall.free_step","strong_step","unique_on"),
        "TraceBall.full_exchange": ("TraceBall.implicit_lift","TraceBall.combined_secant","TraceBall.stable_convergence"),
        "TraceBall.paired_solution": ("TraceBall.compose_sides","TraceBall.stable_convergence"),
        "TraceBall.checked_comparison": ("TraceBall.free_error","TraceBall.mismatch"),
        "TraceBall.forced_convergence": ("TraceBall.stay","TraceBall.vanishing_tail"),
        "Plane.determinant_shift": ("Plane.determinant_line","Plane.minor_bound"),
        "Plane.first_variation": ("Plane.jacobian","Plane.quadratic_line"),
        "Plane.second_variation": ("Plane.jacobian","Plane.pressure_derivative"),
        "Plane.mesh_cancellation": ("Plane.element_flux",),
        "Plane.path_observation": ("Plane.path_account","Plane.path_sum","Plane.edge_work"),
        "Plane.work_bounds": ("Plane.estimate_shift","Plane.estimate_upper","Plane.patch_lower"),
        "Plane.tested_secant": ("Plane.virtual_secant","Plane.weak_form"),
        "Plane.free_certificate": ("Plane.free_operator","Plane.mixed_operator"),
        "Layer.tanh_step": ("Layer.tanh_layer","Layer.activate","Layer.affine"),
        "Layer.activate": ("Layer.activation_bound","Layer.diagonal_bound","Layer.apply_bound"),
        "Plane.learned_coupling": ("Plane.free_certificate","TraceBall.checked_metric","TraceBall.full_exchange","TraceBall.free_error"),
        "ScalarTest.adaptive_credit": ("ScalarTest.adaptive","ScalarTest.test_iff"),
        "ScalarTest.spectral_grid": ("ScalarTest.band_adversary","ScalarTest.band_quality"),
        "ScalarTest.unique_angle": ("ScalarTest.exists_angle","ScalarTest.spectral_grid"),
        "ScalarTest.band_robust": ("ScalarTest.three_tests","ScalarTest.band_test"),

        "Refresh.joint_test": ("Refresh.measurement",),
        "Refresh.tangent_reuse": ("Refresh.segment_error","Refresh.sharpen"),
        "Refresh.admissible": ("Refresh.positive_curvature",),
        "Refresh.tangent_step": ("Refresh.retarget","Refresh.compare","Refresh.tangent_reuse"),
        "Refresh.projected_zero": ("Refresh.closest_exists","Refresh.clip_change","TraceBall.free_step","strong_step"),
        "Refresh.solve": ("Refresh.projected_zero","Refresh.fixed_equation"),
        "Refresh.next": ("Refresh.solve","Refresh.reuse","Refresh.translated"),
        "Refresh.transport": ("Refresh.progress","propagation_le"),
        "Refresh.error_floor": ("Refresh.progress","TraceBall.tail_bound","Refresh.allowance"),
        "Refresh.repeated": ("Refresh.physical","Refresh.trajectory","Refresh.accuracy_limit"),
        "Refresh.sufficient": ("Refresh.boundary_solve","Refresh.pass","Refresh.boundary","Refresh.room"),
        "Refresh.adverse_necessary": ("Refresh.scaled_variation",),
        "Refresh.exact_reduction": ("Refresh.adverse_model","Refresh.adverse_necessary","Refresh.sufficient"),
        "Refresh.tangent_bounds": ("Refresh.corrected_shift","Refresh.segment_error"),
        "Refresh.far_target": ("Refresh.scaled","Refresh.in_ball","Refresh.root_levels"),
        "Refresh.feasible_point": ("Refresh.near_target","Refresh.far_target"),
        "Refresh.exact_feasibility": ("Refresh.adverse_data","Refresh.feasible_point","Refresh.no_point"),
        "Refresh.exact_direction": ("Refresh.adverse_data","Refresh.adverse_necessary","Refresh.certified_physical"),
        "Refresh.feasible_iff": ("Refresh.best_mem","Refresh.better"),
        "Refresh.alternatives": ("Refresh.feasible_minimum","Refresh.same_at_zero","Refresh.test_budget"),
        "Refresh.endpoint_tests": ("Refresh.endpoints","Refresh.feasible_convex","Refresh.test_convex"),
        "Refresh.window": ("Refresh.polynomial","Refresh.window_iff"),
        "Refresh.measured_reduction": ("Refresh.tangent_bounds","Refresh.sufficient"),
        "Refresh.policy_convergence": ("guarded_convergence","Refresh.switch"),
        "Refresh.quadratic_certified": ("Refresh.quadratic_test","Refresh.certified_physical"),
        "Refresh.finite_corrected": ("Refresh.finite_inner",),
        "Refresh.quadratic_path": ("Refresh.controlled","interface_limit","Refresh.double_power"),
        "Refresh.local_calibration": ("Refresh.data_from_derivative","Refresh.quadratic_certified","Refresh.covers"),
        "Refresh.step_available": ("Refresh.local_calibration","Refresh.finite_corrected"),
        "Refresh.run_exists": ("Refresh.step_available","Refresh.step_return","Refresh.maintain"),
        "Refresh.adaptive_convergence": ("Refresh.run_exists","Refresh.quadratic_path","Refresh.step_return"),
        "Refresh.Bar.response": ("cubic_coercive","cubic_growth"),
        "Refresh.Bar.setting": ("Refresh.Bar.response","Refresh.quadratic_derivative","Refresh.Bar.slope_bound"),
        "Refresh.Bar.physical_path": ("Refresh.Bar.setting","Refresh.adaptive_convergence"),
        "History.taylor": ("Refresh.segment_error",),
        "History.signed": ("History.at_center","History.taylor"),
        "History.data_ball": ("History.interpolation_witness","History.affine_error"),
        "History.corrected_ball": ("History.data_ball",),
        "History.best_share": ("History.reliable_iff","safe_maximum"),
        "History.possible_repair": ("History.reliable_iff","enclosure_threshold"),
        "History.scalar_criterion": ("History.norming","History.project","History.lift_data"),
        "History.secant_ball": ("History.inside_error","History.cone_error","History.distinct_fit"),
        "Secant.correction_error": ("History.secant_ball",),
        "Secant.exact_budget": ("Secant.guarantee","Secant.rejected"),
        "Secant.sharp_curvature": ("Secant.exact_budget",),
        "Secant.bisection": ("Secant.guarantee","Secant.bracket","Secant.finite"),
        "Secant.next": ("Secant.product_return","Secant.step_data"),
        "Secant.solution": ("Secant.lower_gain","Secant.decay"),
        "Secant.calibrated_convergence": ("Secant.fibonacci","Secant.solution","Secant.path_exists"),
        "SeriesBar.unique_fit": ("SeriesBar.fit_unique","SeriesBar.training_values"),
        "SeriesBar.alignment": ("SeriesBar.defect_product","SeriesBar.equilibrium"),
        "SeriesBar.curvature_best": ("SeriesBar.curvature_upper","SeriesBar.curvature_attained"),
        "SeriesBar.recovery": ("Secant.calibrated_convergence","SeriesBar.physical_strong","SeriesBar.admissible"),
        "SeriesBar.any_load": ("SeriesBar.start","SeriesBar.only_minimizer","SeriesBar.recovery"),
        "SeriesBar.amplification": ("SeriesBar.force_error","SeriesBar.test_field","SeriesBar.test_location"),
        "Hinge.arbitrary_force": ("Hinge.force_range","Hinge.uniform","Hinge.exact_data","Hinge.slope_at_three"),
        "Hinge.false_equilibrium": ("Hinge.arbitrary_force","ScalarDynamics.relaxed_attract","Hinge.pull_deriv"),
        "Hinge.leave_cell": ("expansion_diverges","Hinge.feedback_pos","Hinge.positive_step"),
        "Hinge.multisecant": ("scalar_iqn_collinear","Hinge.difference"),
        "Hinge.dynamic": ("aitken_secant","Hinge.difference"),
        "Hinge.repair": ("SeriesBar.ideal_lift","Hinge.weight"),
        "Hinge.reachable_repair": ("Secant.finite","Hinge.repaired_trace"),
        "Hinge.failure_and_repair": ("Hinge.false_equilibrium","Hinge.reachable_repair"),
        "Hinge.uniform_field": ("Hinge.field_error","Hinge.uniform"),
        "Correction.radii": ("Correction.upper_formula","Correction.lower_formula"),
        "Correction.Radii.converge": ("Correction.Radii.enclose","Correction.Radii.limit"),
        "Correction.attainable": ("Correction.test_valid","Correction.Within.chord","History.radial_representation"),
        "Correction.Radii.optimal": ("Correction.Radii.risk","Correction.Radii.midpoint_bound","Correction.attainable"),
        "Output.Test.enclose": ("Output.disjoint_test","Output.diagonal"),
        "Output.exact_test": ("Output.upper","Output.opposed","Output.Test.enclose","Output.symmetric_pair"),
        "Output.optimal_output": ("Output.sharp_threshold","Output.exact_output"),
        "Output.transfer": ("Output.Smooth.remainder","Correction.attainable"),
        "Output.closed_price": ("Output.radial_bound","Output.linear_worst","Output.linear_lens"),
        "Lift.physical": ("Lift.residual_bound",),
        "Lift.recovered": ("Lift.solve","Lift.component","Output.upper","Output.transfer"),
        "Query.online": ("Query.completion","Query.partial_bound","Query.identical"),
        "Query.exact_policy": ("Query.fixed","Query.cheapest","Query.online"),
        "Query.greedy": ("Query.plan","Query.Ranked.gain"),
        "Query.root_value": ("Query.gap_zero","Query.active_root","Query.gap_iff"),
        "Query.amplitude_limit": ("Query.root_value","Query.exact_policy"),
        "Query.physical_force": ("Query.support_test","complete_ball"),
        "Query.absolute_queries": ("Query.support_test","Query.split","Query.opposite"),
        "Joint.obstruct": ("Query.free_lower",),
        "Joint.strict_value": ("Joint.adaptive_iff","Joint.fixed_iff"),
        "Joint.strict_adapt": ("Joint.sequential_pair","Joint.given_pair"),
        "Joint.any_first": ("Joint.limit_end","Joint.after_upper","Joint.read_center"),
        "Joint.cost_curve": ("Joint.initial_iff","Joint.any_first","Joint.given_pair","Joint.sequential_pair","Joint.three_reads"),
        "QuadraticRun.training_rate": ("QuadraticRun.critical_rate","QuadraticRun.physical_change"),
        "QuadraticRun.from_zero": ("QuadraticRun.no_hit","QuadraticRun.training_rate"),
        "CurrentRow.mean_bracket": ("CurrentRow.mean_identity",),
        "CurrentRow.shrink_iqn": ("CurrentRow.mean_bracket","CurrentRow.shrink_chord"),
        "CurrentRow.bounded_age": ("CurrentRow.epochs","CurrentRow.forget_old"),
        "CurrentRow.stale_rate": ("CurrentRow.iqn_drop","CurrentRow.riccati","CurrentRow.gauge_size"),
        "CurrentRow.memory_threshold": ("CurrentRow.stale","CurrentRow.anchored_cycle","CurrentRow.ramp_sector"),
        "CurrentRow.anchored_slow": ("CurrentRow.Anchor.error",),
        "CurrentRow.projective_limit": ("CurrentRow.powers",),
        "CurrentRow.IQN_and_FE": ("CurrentRow.Iteration.converge","SeriesBar.alignment"),
        "CurrentRow.trained_limit": ("CurrentRow.sliding","CurrentRow.valid","CurrentRow.IQN_and_FE"),
        "CurrentRow.dynamic_limit": ("CurrentRow.Dynamic.fibonacci","CurrentRow.Dynamic.rows","CurrentRow.IQN_and_FE"),
        "Condensed.project": ("Condensed.match_one","Condensed.stiffness_zero"),
        "Condensed.error_ball": ("Condensed.project","Condensed.ball"),
        "Condensed.test": ("Condensed.reach","Condensed.error_ball","complete_ball"),
        "Condensed.reduction": ("Condensed.test","Condensed.best"),
        "Condensed.any_improvement": ("Condensed.reduction","Condensed.gap"),
        "Condensed.sharp_rate": ("Condensed.reduction","Condensed.Bounds.rate_eq"),
        "Condensed.relative_force": ("Condensed.force_set","Condensed.reach"),
        "Condensed.free_iff": ("Condensed.insufficient","Condensed.peak","Condensed.free_enough"),
        "Condensed.finite_cost": ("Condensed.cost","Condensed.free_enough"),
        "Condensed.outer_cost": ("Condensed.close_enough","Condensed.geometric"),
        "Condensed.measured": ("Condensed.first_ready","Condensed.finite_cost"),
        "Condensed.algorithm": ("Condensed.stopped","Condensed.stable"),
        "Condensed.Patch.element_band": ("Condensed.Patch.work","Condensed.Patch.projected_norm","Condensed.cubic_band"),
        "Condensed.Patch.section_of_bound": ("Condensed.Patch.initial_bound","Condensed.Patch.path","Condensed.Patch.element_band"),
        "Condensed.Patch.full_convergence": ("Condensed.Patch.equilibrium","Condensed.Patch.full_bounds"),
        "Condensed.Patch.solution": ("Condensed.Patch.unique","Condensed.Patch.full_convergence"),
        "Condensed.Patch.advance": ("Condensed.close_enough","Condensed.Patch.section_of_bound"),
        "Condensed.Patch.run_budget": ("Condensed.Patch.advance","Condensed.Patch.accepted"),
        "Condensed.Patch.termination": ("Condensed.Patch.feasible","Condensed.Patch.uniform_goal","Condensed.Patch.recover_stop"),
        "Condensed.Patch.neural_solve": ("Condensed.Patch.solution","Condensed.Patch.termination","Condensed.Patch.limit"),
        "Condensed.Fit.application": ("Condensed.Patch.neural_solve","Condensed.Fit.regular"),
        "Condensed.Fit.minimum": ("Condensed.Fit.loss_change",),
        "Carry.optimal": ("Carry.needs_rate","Carry.suffices_rate","Carry.formula"),
        "Carry.advance": (),
        "Carry.needs_rate": ("Carry.periodic",),
        "Condensed.Patch.recorded": ("Condensed.Patch.trace_transfer","Condensed.Patch.free_transfer"),
        "Condensed.Patch.certified_rate": ("Carry.travel","Condensed.Patch.state_bound","Condensed.Patch.record_path"),
        "Condensed.Patch.uniform_calls": ("Carry.cutoff","Carry.threshold","Condensed.Patch.certified_rate"),
        "Condensed.Patch.safeguarded": ("Condensed.Patch.solution","Condensed.Patch.uniform_calls","Condensed.Patch.field_limit","Condensed.Patch.budget"),
        "Condensed.DiagonalExample.carried_count": ("Condensed.DiagonalExample.used_eq",),
        "Proxy.force_limit": ("Proxy.no_return","Proxy.budget"),
        "ProbePoint.robust_iff": ("ProbePoint.realize","ProbePoint.response","ProbePoint.reach_all","ProbePoint.robust"),
        "ProbePoint.three_amplitudes": ("ProbePoint.uniform","ProbePoint.guaranteed","ProbePoint.favorable","ProbePoint.upper_amplitude","direction_iff"),
        "ProbePoint.local_force_iff": ("ProbePoint.local_test","ProbePoint.lower_test_iff","ProbePoint.measured_universal"),
        "ProbePoint.rank_one_iff": ("ProbePoint.adversary_identity","ProbePoint.robust_iff","ProbePoint.lower_test_iff"),
        "ProbePoint.every_force_iff": ("ProbePoint.one_force","reach_dual_finite"),
        "Restart.schedule_iff": ("Restart.persistent","Restart.rate_exists","Restart.true_limit"),
        "Restart.critical_observation": ("Restart.sharp","Restart.after_refresh","Restart.force_budget"),
        "Condensed.Patch.fitted_restart": ("Condensed.Patch.Test.physical_limit","Condensed.Patch.Slopes.local_error","Condensed.Patch.Slopes.derivative"),
        "Condensed.Patch.Test.physical_limit": ("Condensed.Patch.Test.one_read","Condensed.Patch.Test.restarts"),
        "Condensed.Patch.Test.valid": ("Condensed.Patch.Lift.condensation","Condensed.Patch.at_solution"),
        "Condensed.Patch.Test.full_limit": ("Condensed.Patch.candidate","Restart.true_limit"),

        "Condensed.Patch.along_line": ("Condensed.Patch.stress_along","Condensed.Patch.load_add","Condensed.Patch.load_smul"),
        "Condensed.Patch.line_identity": ("Condensed.Patch.along_line","LineStep.combined","LineStep.expansion"),
        "LineStep.Sweep.worst_pair": ("LineStep.Sweep.joint","LineStep.Sweep.strict_middle"),
        "LineStep.Sweep.crossing": ("LineStep.Sweep.between","LineStep.Sweep.half_line"),
        "Condensed.Patch.line_errors": ("Condensed.Patch.line_valid","Condensed.Patch.initial_bound"),
        "Condensed.Patch.line_radius": ("Condensed.Patch.line_valid","Condensed.Patch.inverse_total"),
        "ForcePath.ordered_iff": ("ForcePath.directed","ForcePath.nonlinear_failure","ForcePath.affine_failure"),
        "ForcePath.affine_ordered_iff": ("ForcePath.affine_directed","ForcePath.affine_failure"),
        "ForcePath.exact_cut": ("ForcePath.error_strict","ForcePath.branch_continuous"),
        "Condensed.Patch.Lift.condensed_lip": ("Condensed.Patch.Lift.free_interior","Condensed.Patch.element_band","Condensed.Patch.free_contraction"),
        "Condensed.Patch.Lift.family": ("Condensed.Patch.Lift.path_order","ForcePath.exact_cut","ForcePath.branch","Condensed.Patch.drift_budget"),
        "Condensed.Patch.computed_blend": ("Condensed.Patch.free_force",),
        "Condensed.estimator_cost": ("Condensed.reaction","Condensed.estimator_upper","farthest"),
        "Condensed.unique_output": ("Condensed.estimator_cost","Condensed.reaction"),
        "Condensed.Patch.tangent_quadratic": ("Condensed.Patch.tangent_estimate","Condensed.Patch.free_remainder"),
        "Condensed.Patch.transfer_norm": ("Condensed.Patch.node_injective","Condensed.reaction","Condensed.project"),
        "Condensed.Patch.free_jet_band": ("Condensed.Patch.jacobian_band","Condensed.Patch.projected_norm"),
        "CompareModels.unique_root": ("ProbePoint.fiber_exists", "ProbePoint.inject"),
        "CompareModels.strict_iff": ("ProbePoint.radial_hit", "CompareModels.finite_stop"),
        "CompareModels.stop_interval": ("ProbePoint.height_norm",),
        "CompareModels.ray_return": ("CompareModels.offset_ray", "ProbePoint.radial"),
        "CompareModels.finite_iff": ("CompareModels.stop_min", "CompareModels.stop_max", "CompareModels.finite_stop"),
        "CompareModels.stop_min": ("CompareModels.ray_return",),
        "CompareModels.stop_max": ("CompareModels.ray_return",),
        "CompareModels.budget_iff": ("CompareModels.stop_interval", "CompareModels.stop_max"),
        "CompareModels.admissible_stops": ("CompareModels.budget_iff",),
        "CompareModels.feasible_iff": ("CompareModels.admissible_stops",),
        "CompareModels.slope_iff": ("CompareModels.strict_iff",),
        "CompareModels.no_strict_gain": ("CompareModels.strict_iff",),
        "CompareModels.offset_iff": ("CompareModels.strict_iff",),
        "CompareModels.half_offset": ("ProbePoint.radial",),
    }.items():
        assert {"ForceLoop."+r for r in required} <= edges["ForceLoop."+target], target
    order = list(TopologicalSorter(edges).static_order())
    assert len(order) == len(named)
    text = ["# Direct proof references for nonlinear interface solvers", "",
            "Each row links to its Lean statement. Inputs are direct uses of other named theorems in the same file, extracted from proof terms. The [declaration table](force_graph.csv) also lists type references, definitions and imported names.", "",
            "| Lean theorem | Direct inputs |", "|---|---|"]
    sections = {i: line[7:-3] for i, line in enumerate(code.splitlines(), 1)
                if line.startswith('/-! ## ')}
    text = text[:3]
    def link(k):
        return f"[`{k.removeprefix('ForceLoop.')}`](ForceLoop.lean#L{named[k]})"
    section = None
    for k in named:
        heading = sections[max(i for i in sections if i < named[k])]
        if heading != section:
            text.extend(["", "## " + heading.strip(), "",
                         "| Lean theorem | Direct inputs |", "|---|---|"])
            section = heading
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
        raise SystemExit("Run lake env python References/Interfaces/check_force.py with assertions")
    version = (HERE.parents[1]/"lean-toolchain").read_text().strip().split(":v")[-1]
    assert "version " + version + "," in subprocess.check_output(["lean","--version"], text=True)
    out = Path(tempfile.mkdtemp(prefix="ddm-force-"))
    src = (HERE/"ForceLoop.lean").read_text(encoding="utf8")
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b", src.replace("Unexpected axiom", ""))
    (out/"ForceLoop.lean").write_bytes(src.encode())
    deps = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *deps]))
    cmd = ["lean","-DautoImplicit=false","-DwarningAsError=true","-o","ForceLoop.olean","ForceLoop.lean"]
    run = subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,encoding="utf8")
    for line in run.stdout.splitlines():
        if not line.startswith("FORCE "):
            print(line,flush=True)
    run.check_returncode()
    subprocess.run(["leanchecker","-v","ForceLoop"],cwd=out,env=env,check=True)
    table = export(run.stdout, "FORCE", "ForceLoop",
                   ("three_force_limits", "iqn_solve_cutoff", "three_field_limits"), "ForceLoop.budgets")
    reports = re.findall(r"^#print axioms (ForceLoop\.[\w.]+)$", src, re.M)
    named = dict(theorem_lines(src))
    assert sorted(reports) == sorted(named)
    for name, text in [("force_graph.csv",table),("ForceProofs.md",inventory(src,table))]:
        path = HERE/name
        if args.write:
            path.write_bytes(text.encode())
        assert path.read_text(encoding="utf8") == text, name
    print("Proof checked and replayed in",out)


if __name__ == "__main__":
    main()
