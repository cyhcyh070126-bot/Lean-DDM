"""Run the independent column-cut study with the same imports as the core."""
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
    named, prefix = {}, "ColumnCut."
    for line, text in enumerate(code.splitlines(), 1):
        if text == "namespace Chain":
            prefix += "Chain."
        if text == "end Chain":
            prefix = "ColumnCut."
        if text.startswith("theorem "):
            name = prefix + text.split()[1]
            named[name] = line
    records = {r["declaration"]: r for r in csv.DictReader(io.StringIO(graph))}
    assert len(named) == 71 and named.keys() <= records.keys()
    edges = {k: set(records[k]["body_inputs"].split()) & named.keys() for k in named}
    for target, required in {
        "patch_schedule": ("attained_schedule", "patch_response"),
        "patch_response": ("homogeneous", "solve_mono", "solve_uses"),
        "pinned_iff": ("pinned_injective", "positive_rhs_reaches"),
        "comparison_iff": ("linear_compare", "pinned_iff"),
        "rank_iff": ("depth_step", "depth_bound"),
        "attained_schedule": ("optimal_schedule", "corner_greatest", "response_order"),
        "optimal_schedule": ("terminal_iff", "corridor_optimal"),
        "terminal_iff": ("alternating_fields", "site_bound"),
        "inexact_cut": ("retained_perturbation", "corridor_optimal"),
        "corridor_optimal": ("least_envelope", "obstruction_lower", "obstruction_test"),
    }.items():
        assert {"ColumnCut."+r for r in required} <= edges["ColumnCut."+target], target
    order = list(TopologicalSorter(edges).static_order())
    assert len(order) == len(named)
    text = ["# Direct proof references for the column cut", "",
            "Each row links to its Lean statement. Inputs are direct uses of other named theorems in the same file, extracted from proof terms. The [declaration table](column_graph.csv) also lists type references, definitions and imported names.", "",
            "| Lean theorem | Direct inputs |", "|---|---|"]
    def link(k):
        return f"[`{k.removeprefix('ColumnCut.')}`](ColumnCut.lean#L{named[k]})"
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
        raise SystemExit("Run lake env python References/Columns/replay.py with assertions")
    version = (HERE.parents[1]/"lean-toolchain").read_text().strip().split(":v")[-1]
    assert "version " + version + "," in subprocess.check_output(["lean","--version"], text=True)
    out = Path(tempfile.mkdtemp(prefix="ddm-columns-"))
    src = (HERE/"ColumnCut.lean").read_text(encoding="utf8")
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b", src.replace("Unexpected axiom", ""))
    (out/"ColumnCut.lean").write_bytes(src.encode())
    deps = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *deps]))
    cmd = ["lean","-DautoImplicit=false","-DwarningAsError=true","-o","ColumnCut.olean","ColumnCut.lean"]
    run = subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,encoding="utf8")
    for line in run.stdout.splitlines():
        if not line.startswith("CUT "):
            print(line,flush=True)
    run.check_returncode()
    subprocess.run(["leanchecker","-v","ColumnCut"],cwd=out,env=env,check=True)
    table = export(run.stdout, "CUT", "ColumnCut", ("grounded_cut","Chain.optimal","arbitrary_cut"),
                   "ColumnCut.rectangle")
    for name, text in [("column_graph.csv",table),("Proofs.md",inventory(src,table))]:
        path = HERE/name
        if args.write:
            path.write_bytes(text.encode())
        assert path.read_text(encoding="utf8") == text, name
    print("Proof checked and replayed in",out)


if __name__ == "__main__":
    main()
