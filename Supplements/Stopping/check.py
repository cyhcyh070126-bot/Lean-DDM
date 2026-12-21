"""Verify the proof edges and the reported ranges in the stopping study."""
import csv
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/"Atlas"))
import paths

if not __debug__:
    raise RuntimeError("Enable assertions")

sub = ["KrylovTrace.Family.squares", "OverlapMap.geometry", "OverlapMap.pos",
       "OverlapMap.intertwine", "TraceRecovery.norm_ext", "TraceRecovery.modes",
       "TraceRecovery.exact_split", "TraceRecovery.exact_error", "TraceRecovery.sqRows_add",
       "TraceRecovery.inexact", "TraceRecovery.field_bound", "TraceRecovery.invisible"]


def diagram():
    text = ["flowchart TD"]
    for j, k in enumerate(sub):
        name = "DDM." + k
        assert paths.decls[name]["kind"] == "theorem"
        text.append(f'    T{j}["{k.split(".")[-1]}"]')
    for j, k in enumerate(sub):
        for i, a in enumerate(sub):
            if "DDM."+a in paths.parents["DDM."+k]:
                text.append(f"    T{i} --> T{j}")
    return "\n".join(text)


def rows():
    with (here/"runs.csv").open(encoding="utf8", newline="") as f:
        data = list(csv.DictReader(f))
    for method in ("FE-FE","FE-NO","guarded","cached"):
        group = [r for r in data if r["method"] == method]
        assert sorted(int(r["seed"]) for r in group) == list(range(617, 627))
        assert all(r["first_step"] and float(r["increment"]) <= 1e-6 for r in group)
        steps = sorted({int(r["first_step"]) for r in group})
        residuals = [float(r["true_residual"]) for r in group]
        trace = [float(r["trace_error"]) for r in group]
        assert max(residuals) < 2e-7 if method != "FE-NO" else min(residuals) > .01
        if method == "FE-NO":
            for r in group:
                assert float(r["raw_residual"]) < 3e-7
                assert float(r["full_energy_squared"]) <= float(r["dual_score_squared"])
        where = ", ".join(map(str, steps))
        def span(v):
            return f"{min(v):.5g} to {max(v):.5g}" if min(v) != max(v) else f"{min(v):.5g}"
        yield f"| {method} | {where} | {span(residuals)} | {span(trace)} |"


if __name__ == "__main__":
    doc = (here/"README.md").read_text(encoding="utf8")
    assert diagram() in doc
    assert "\n".join(rows()) in doc
    count = 0
    for k, pin in re.findall(r"\[`(DDM\.[\w.]+)`\]\(\.\./\.\./([^)]+)\)", doc):
        assert paths.source_link(k) == pin, (k, pin, paths.source_link(k))
        count += 1
    assert count >= 8
    print("Checked four rows,", count, "theorem links and", diagram().count("-->"), "proof edges.")
