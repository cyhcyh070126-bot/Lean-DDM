"""Generate the reading index from the combined Lean export and verify its proof edges."""
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "Visualization"))
from foundations import ROUTES
from build import table

# Reader annotations. The set of roots and the links below are computed.
TOPICS = {
    "Ref.Antiplane": ("Equilibrium in antiplane shear", "Antiplane.weak_form"),
    "DDM.Poisson": ("Classical interval solutions", "DDM.Poisson.primitive"),
    "DDM.Maximum": ("Harmonic comparison on a rectangle", "DDM.Maximum.compare_abs"),
    "DDM.Projection": ("Weak equations and energy projections", "DDM.Projection.weak_solution"),
    "DDM.Schur": ("Static condensation", "DDM.Schur.interior_pos"),
    "DDM.Bar": ("Scalar stiffness and reaction error", "FEMNO.bar_gate"),
    "DDM.Error": ("Contraction with a changing error", "DDM.Error.exact_limit"),
    "DDM.Guard": ("Acceptance and reference steps", "FEMNO.Interface.guarded_error"),
    "DDM.Vector": ("Vector perturbations", "DDM.Vector.radial_lip"),
    "DDM.Acceleration": ("Scalar acceleration", "DDM.Acceleration.aitken_eq_iqn"),
    "DDM.Multisecant": ("Multisecant residuals", "DDM.Multisecant.certificate"),
    "OverlapStencil": ("Discrete overlapping patches", "DDM.OverlapStencil.exact_map"),
    "KrylovTrace": ("Full and restricted residuals", "DDM.KrylovTrace.different"),
    "CrossedCell": ("Transfer across opposite diagonals", "DDM.CrossedCell.corner_rule"),
    "ReactionForms": ("Positive forms for reaction measurements", "DDM.Probes.Pos.cauchy"),
    "HybridNewton": ("Local nonlinear corrections", "DDM.HybridNewton.correction"),
    "Ref.WeightedRows": ("Positive comparison weights", "WeightedRows.scaling"),
    "Ref.ForceLoop": ("Nonlinear interface forces", "ForceLoop.ForcePath.ordered_iff"),
    "Ref.DualPrimal": ("BDDC weights and primal coupling", "DualPrimal.spectral_obstruction"),
    "Ref.ColumnCut": ("Optimal cuts on nonlinear grids", "ColumnCut.grounded_cut"),
    "Ref.OptimalCut": ("Optimal cut for a pair of parallel updates", "OptimalCut.optimal"),
    "Ref.TwoPass": ("Parallel interface products", "TwoPass.radius"),
    "Ref.UnpairedRobin": ("Mismatched scalar spectra", "UnpairedRobin.band"),
    "Ref.RestrictedNewton": ("Restriction of a Newton update", "RestrictedNewton.newton_steps"),
    "Ref.PowerMean": ("Growth of operator powers", "PowerMean.complex"),
    "Ref.DenseDraws": ("Dense random probes", "DenseDraws.dense"),
}


def records(name):
    yield from table(name + ".csv")


def generate():
    dec = {r["id"]: r for r in records("declarations")}
    src = {r["module"]: r for r in records("locations")}
    before, after = defaultdict(set), defaultdict(set)
    body = set()
    for row in records("dependencies"):
        a, b = row["prerequisite"], row["user"]
        u, v = dec[a]["module"], dec[b]["module"]
        if u != v:
            before[v].add(u)
            after[u].add(v)
        if row["in_body"] == "1" and a != b:
            body.add((a, b))
    assert set(TOPICS) == {m for m in src if not before[m]}
    counts = Counter(r["module"] for r in dec.values() if r["module_line"] and r["kind"] == "theorem")

    def link(name):
        r = dec[name]
        m = src[r["module"]]
        assert r["kind"] == "theorem" and r["module_line"]
        line = int(m["offset"]) + int(r["module_line"])
        path = m["source"] + ("?plain=1" if m["source"].endswith(".md") else "")
        return f"[`{name}`](../{path}#L{line})"

    result = [
        "# Starting points in the Lean proofs", "",
        "[The model](../README.md#the-model) · [3D explorer](../Visualization/explorer.html?raw=1) · [Historical sources](../References/Classical.md) · [More proof paths](../Supplements/Atlas/Paths.md)", "",
        f"## {len(ROUTES)} routes through the proofs", "",
        "In the downloaded explorer, choose **Follow a proof** and use the numbered steps. Each step after the first uses the preceding declaration in its Lean body. Other hypotheses and dependencies still enter at every step. The links below open the actual source lines.", ""]
    for i, (title, steps) in enumerate(ROUTES, 1):
        result += [f"### {i}. {title}", "", "| Step | Declaration | Reading |", "|---|---|---|"]
        prev = None
        for j, (key, label, formula, note) in enumerate(steps, 1):
            name = key if key in dec else "DDM." + key
            if prev is not None:
                assert (prev, name) in body, (prev, name)
            reading = f"**{label}.** {formula}<br>{note}".replace("|", r"\|")
            result.append(f"| {j} | {link(name)} | {reading} |")
            prev = name
        result.append("")
    result += ["## Root modules", "",
        f"The combined export has {len(TOPICS)} modules with no incoming reference from a different project module. Both declaration types and proof bodies count. Imports alone do not create an edge. For example, `DDM.Maximum` imports `DDM.Poisson`, but its exported declarations do not refer to any declaration in that module.", "",
        "A root may use Mathlib, Lean primitives and earlier results within the same file. An independent modern example can therefore be a root. The count in the last column is the number of distinct other modules that refer directly to this module.", "",
        "| Module | Subject | Example | Located theorems | Direct users |",
        "|---|---|---|---:|---:|"]
    for m, (subject, example) in TOPICS.items():
        assert dec[example]["module"] == m
        result.append(f"| `{m}` | {subject} | {link(example)} | {counts[m]} | {len(after[m])} |")
    result += ["", "## Reproduction", "",
        "Run `python Verification/Scripts/foundations.py` from the root. The command checks every route against the [atlas references](../Supplements/Atlas/dependencies.csv), [reaction references](../Supplements/Probes/edges.csv), [companion references](../References/companion_edges.csv), [column-cut references](../References/Columns/column_graph.csv), [spectral references](../References/Interfaces/spectral_graph.csv) and [coupled solver references](../References/Interfaces/force_graph.csv), recomputes the root set and verifies this index against [the guide](../Visualization/foundations.py). To regenerate it after an intentional change, add `--write`. Run `python Supplements/Atlas/paths.py` to check source hashes and positions.", ""]
    return "\n".join(result)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    page = ROOT / "docs" / "Foundations.md"
    text = generate()
    if parser.parse_args().write:
        page.write_bytes(text.encode())
    assert page.read_text(encoding="utf8") == text
    print(len(ROUTES), "routes,", sum(len(v)-1 for _, v in ROUTES),
          "body links and", len(TOPICS), "root modules verified.")
