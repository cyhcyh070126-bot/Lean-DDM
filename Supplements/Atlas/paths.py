"""Look up project declarations and test paths in Lean term bodies. Standard library only."""
from collections import defaultdict, deque
from pathlib import Path
import argparse
import csv
import hashlib

base = Path(__file__).resolve().parent
repo = base.parents[1]

def read(name):
    with (base / name).open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f))

decls = {d["id"]: d for d in read("declarations.csv")}
modules = {d["module"]: d for d in read("locations.csv")}
parents = defaultdict(set)
children = defaultdict(set)
for row in read("dependencies.csv"):
    a, b = row["prerequisite"], row["user"]
    assert a in decls and b in decls
    if row["in_body"] == "1" and a != b:
        parents[b].add(a)
        children[a].add(b)

def location(k):
    d = decls[k]
    src = modules[d["module"]]
    pos = int(src["offset"])
    if d["module"] == "GridPatches":
        assert src["source"] == "Proofs.md"
    line = int(d["module_line"] or 1) + pos
    return src["source"] + "#L" + str(line)

def proof(user, prerequisite):
    back = {user: None}
    todo = deque([user])
    while todo:
        x = todo.popleft()
        if x == prerequisite:
            result = []
            while x is not None:
                result.append(x)
                x = back[x]
            return result
        for v in sorted(parents[x]):
            if v not in back:
                back[v] = x
                todo.append(v)
    return []

def source_link(k):
    return location(k).replace(".md#L", ".md?plain=1#L")

def link(k):
    name = "`" + k.removeprefix("DDM.") + "`"
    if decls[k]["module_line"]:
        return f"[{name}](../../{source_link(k)})"
    # Generated constants have no source range. Require a matching name,
    # the same module and a direct body dependency before linking an owner.
    owners = [u for u in children[k] if decls[u]["module_line"]
              and decls[u]["module"] == decls[k]["module"] and f".{u}." in k]
    if len(owners) == 1:
        return f"{name} (generated in {link(owners[0])})"
    return f"{name} ([module start](../../{source_link(k)}))"

# Each tuple names the result first and the prerequisite second.
queries = {
    "Departure from the reference field at small loads": [
        ("SmallLoad.interior_cubic", "SmallLoad.excess_bound"),
        ("SmallLoad.interior_cubic", "SmallLoad.local_bound"),
        ("SmallLoad.load_cubic", "NonlinearLift.residual_bounds"),
        ("SmallLoad.load_cubic", "NonlinearLift.sector")],
    "Nonlinear material, interior solves and first stopping index": [
        ("NonlinearLift.nonlinear_solve", "NonlinearLift.sector"),
        ("NonlinearLift.nonlinear_solve", "NonlinearLift.material_control"),
        ("NonlinearLift.nonlinear_solve", "NonlinearLift.equilibrium"),
        ("NonlinearLift.nonlinear_solve", "NonlinearLift.fallback"),
        ("NonlinearLift.nonlinear_solve", "NonlinearLift.first_stop"),
        ("NonlinearLift.first_stop", "NonlinearLift.residual_bounds"),
        ("NonlinearLift.first_stop", "Projection.energy"),
        ("NonlinearLift.first_stop", "Error.exact_limit")],
    "Which increments can pass the test?": [
        ("IncrementTest.Example.more_calls", "IncrementTest.implies_linear"),
        ("IncrementTest.Example.more_calls", "IncrementTest.Example.conditions"),
        ("IncrementTest.feasible_iff", "IncrementTest.square"),
        ("IncrementTest.implies_linear", "IncrementTest.attained"),
        ("IncrementTest.linear_stopping", "IncrementTest.linear_safe"),
        ("IncrementTest.linear_stopping", "HistoryGuard.decrease"),
        ("IncrementTest.linear_stopping", "MatrixEnergy.energy_step")],
    "Exact samples and a computed stopping score": [
        ("HistoryGuard.converges_and_stops", "HistoryGuard.sample_valid"),
        ("HistoryGuard.converges_and_stops", "Refresh.dominates"),
        ("HistoryGuard.converges_and_stops", "MatrixEnergy.energy_step"),
        ("HistoryGuard.converges_and_stops", "HistoryGuard.decrease"),
        ("HistoryGuard.converges_and_stops", "MatrixEnergy.reference_bound")],
    "Harmonic functions and overlap": [
        ("Rectangle.end_to_end", "Dirichlet.well_posed"),
        ("Rectangle.end_to_end", "Maximum.compare_abs"),
        ("DiskSquare.classical", "Disk.analytic"),
        ("DiskSquare.classical", "DiskSquare.contraction"),
        ("DiskSquare.inexact_uniform", "Error.tube"),
        ("Chain.worst_orbit", "Chain.decompose"),
        ("GridPatches.limit", "Chain.positive")],
    "Products of projections and variable local solvers": [
        ("Cyclic.halperin", "Projection.energy"),
        ("XZ.identity", "Projection.energy"),
        ("InexactXZ.identity", "Projection.weak_solution"),
        ("VariableSweep.projection_iff", "InexactXZ.exact_budget"),
        ("VariableSweep.limit_iff", "Projection.energy"),
        ("VariableSweep.limit_iff", "Error.tube"),
        ("VariableSweep.no_common_cost", "InexactXZ.norm_iff"),
        ("VariableSweep.same_size", "VariableSweep.scalar_balance")],
    "Condensation, coupling and residual search": [
        ("Averaging.schur_transfer", "Schur.minimum"),
        ("SharpDN.dirichlet_neumann", "Interface.balance_iff"),
        ("Transmission.nn_range", "Poisson.equation"),
        ("FieldsDN.full_error", "Schur.energy_split"),
        ("FieldsDN.two_blocks", "Interface.recovered_reaction"),
        ("NonlinearPorts.solve_interior", "SecantLaw.law_solve"),
        ("LineFit.sharp", "LineBarrier.perpendicular"),
        ("LineFit.sharp", "SharpDN.step_bound"),
        ("WindowDN.converges", "SearchSpace.minimum_exists"),
        ("WindowDN.converges", "SchurLine.decrease"),
        ("HybridNewton.dn_inner", "HybridNewton.tangent")],
    "Full and reduced Krylov spaces": [
        ("KrylovTrace.matched", "KrylovTrace.powers"),
        ("KrylovTrace.agreement", "KrylovTrace.restriction"),
        ("KrylovTrace.different", "KrylovTrace.objectives"),
        ("KrylovTrace.different", "KrylovTrace.action"),
        ("KrylovTrace.Family.vanishes", "KrylovTrace.Family.squares"),
        ("KrylovTrace.Family.four_nodes", "KrylovTrace.objectives"),
        ("KrylovTrace.Family.solved_objectives", "KrylovTrace.Family.affine"),
        ("KrylovTrace.Family.solved_objectives", "KrylovTrace.Family.symmetry"),
        ("KrylovTrace.Family.solved_objectives", "KrylovTrace.Family.row_value"),
        ("KrylovTrace.Family.step_limit", "KrylovTrace.Family.right_hand_side")],
    "When the full and reduced objectives differ": [
        ("RestrictedBasis.restricted_column", "KrylovTrace.powers"),
        ("RestrictedBasis.restricted_column", "RestrictedBasis.load_solved"),
        ("RestrictedBasis.parametric_iff", "KrylovTrace.restriction"),
        ("TraceMetric.transfer", "KrylovTrace.powers"),
        ("TraceMetric.transfer", "TraceMetric.gap_iff"),
        ("TraceMetric.all_errors", "TraceMetric.orthogonal_iff"),
        ("TraceRank.sharp", "TraceRank.third"),
        ("TraceRank.sharp", "TraceRank.needs_three"),
        ("OverlapMap.assemble", "KrylovTrace.Family.affine"),
        ("OverlapMap.lifting", "TraceRank.two_traces"),
        ("OverlapFit.minimizers", "KrylovTrace.Family.squares"),
        ("OverlapBounds.any_schedule", "OverlapFit.rows"),
        ("OverlapBounds.any_schedule", "OverlapMap.geometry"),
        ("OverlapBounds.any_schedule", "OverlapFit.spectrum"),
        ("OverlapBounds.attained", "OverlapFit.H_bounds"),
        ("OverlapBounds.endpoints", "OverlapFit.spectrum")],
    "Full fields from two residual components": [
        ("TraceRecovery.comparison", "KrylovTrace.Family.squares"),
        ("TraceRecovery.comparison", "TraceRecovery.residual"),
        ("TraceRecovery.field_bound", "TraceRecovery.modes"),
        ("TraceRecovery.field_bound", "OverlapMap.intertwine"),
        ("TraceRecovery.bound", "OverlapFit.spectrum"),
        ("TraceRecovery.realizable", "TraceRank.two_traces")],
    "Nonmatching traces and learned corrections": [
        ("NoisyTrace.localized_minimax", "PatchSupport.reduction_exists"),
        ("TraceReturn.repeated", "TraceRatio.exact_threshold"),
        ("RunOrder.optimal_order", "MixedBound.quadratic_decay"),
        ("CoupledSearch.via_transfer", "NoisyTrace.invertible"),
        ("FieldStop.closed_loop", "Interface.balance_iff"),
        ("OverlapMany.exact_iff", "Error.tube"),
        ("LearnedCycle.witness", "LearnedCycle.alternating"),
        ("LearnedCycle.witness", "OverlapStencil.stiffness")]
}

def rendered():
    lines = ["# Paths through Lean proof terms", "",
             "[Mathematical guide](README.md) · [Variable sweeps](VariableSweep.md) · [Krylov transfer](Transfer.md) · [Dependency table](dependencies.csv)", "",
             "Read left to right, from prerequisite to result. Each arrow records a constant used in the next declaration's body. "
             "Breadth-first search selects one shortest path per query. For generated constants without a source range, the link in parentheses opens the enclosing declaration when identifiable or the module start. "
             "The `GridPatches` links open the original `Patches` block in [the proof companion](../../Proofs.md).", ""]
    for title, cases in queries.items():
        lines.extend(["## "+title,""])
        for target, start in cases:
            path = proof("DDM."+target, "DDM."+start)
            assert len(path) > 1, (target, start)
            lines += ["- " + " → ".join(map(link, path))]
        lines.append("")
    return "\n".join(lines)

def verify():
    split = {}
    for name, row in modules.items():
        file = row["source"]
        if file not in split:
            split[file] = (repo / file).read_text(encoding="utf8").splitlines(keepends=True)
        lines = split[file]
        off = int(row["offset"])
        stop = lines.index("```\n",off) if file.endswith(".md") else len(lines)
        section = "".join(lines[off:stop])
        assert hashlib.sha256(section.encode()).hexdigest() == row["source_sha256"], name
    assert {x["module"] for x in decls.values()} == set(modules)
    for k, d in decls.items():
        if d["module_line"] and d["kind"] == "theorem":
            file, line = location(k).rsplit("#L",1)
            assert k.split(".")[-1] in split[file][int(line)-1], (file,line,k)
    assert not proof("DDM.Patches.local_energy","DDM.GridPatches.local_energy")
    assert not proof("DDM.GridPatches.local_energy","DDM.Patches.local_energy")
    assert not proof("DDM.VariableSweep.limit_iff","DDM.XZ.identity")
    print(len(modules),"module hashes verified,", sum(map(len,queries.values())), "paths checked")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("result", nargs="?")
    p.add_argument("prerequisite", nargs="?")
    p.add_argument("--write", action="store_true", help="update Paths.md")
    args = p.parse_args()
    for k in (args.result,args.prerequisite):
        if k and k not in decls:
            p.error("Unknown declaration "+k)
    if args.result and args.prerequisite:
        route = proof(args.result,args.prerequisite)
        if not route:
            raise SystemExit("No body path for these endpoints.")
        for k in route:
            print(k,location(k))
    elif args.result:
        k = args.result
        print(k,location(k),decls[k]["axioms"])
        print("Uses",*sorted(parents[k]))
        print("Used by",*sorted(children[k]))
    else:
        expected = rendered()
        verify()
        if args.write:
            (base/"Paths.md").write_bytes(expected.encode())
        assert (base/"Paths.md").read_text(encoding="utf8") == expected
