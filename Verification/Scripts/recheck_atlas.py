"""Recompile the supplementary Lean modules against a built core and compare the proof graph and chapter exports."""
import argparse
from collections import Counter
import csv
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import statement_register
import probes

ROOT = Path(__file__).resolve().parents[2]
ATLAS = ROOT / "Supplements" / "Atlas"


def table(name):
    with (ATLAS / name).open(encoding="utf8", newline="") as stream:
        return list(csv.DictReader(stream))


def extract(row):
    path = ROOT / row["source"]
    lines = path.read_text(encoding="utf8").splitlines(keepends=True)
    start = int(row["offset"])
    finish = lines.index("```\n", start) if path.suffix == ".md" else len(lines)
    code = "".join(lines[start:finish])
    assert sha256(code.encode()).hexdigest() == row["source_sha256"], row["module"]
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", code)
    if row["module"] == "GridPatches":
        # This companion chapter predates the distinct Patches module.
        assert len(re.findall(r"^(?:namespace|end) DDM\.Patches$", code, re.M)) == code.count("DDM.Patches") == 12
        code = code.replace("DDM.Patches", "DDM.GridPatches")
    return code


def inspect_source(modules):
    # Keep the Lean environment traversal and its axiom checks in one file.
    base = (ROOT / "Verification/Scripts/Audit.lean").read_text(encoding="utf8").split("#print axioms")[0]
    target = "mod == `DDM || mod.getRoot == `DDM"
    assert base.count(target) == base.count("import DDM\n") == base.count("Verification/kernel.json") == 1
    imports = "".join("import " + name + "\n" for name in modules)
    test = " || ".join(["mod.getRoot == `DDM"] + ["mod == `" + name for name in modules])
    return (base.replace("import DDM\n", "import DDM\n" + imports)
            .replace(target, test).replace("Verification/kernel.json", "all.json")
            .replace("in DDM modules", "in the combined environment"))


def compare(entries):
    actual = {r["id"]: r for r in entries}
    expected = table("declarations.csv")
    assert len(actual) == len(entries) == len(expected) == len({r["id"] for r in expected})
    for row in expected:
        r = actual[row["id"]]
        assert (r["module"], r["kind"], str(r["line"] or ""), " ".join(r["axioms"])) == (
            row["module"], row["kind"], row["module_line"], row["axioms"]), row["id"]
    core = json.loads((ROOT / "Verification/kernel.json").read_bytes())
    assert {k for k, v in actual.items() if v["module"].startswith("DDM.")} == {r["id"] for r in core}
    for r in core:
        assert all(r[key] == actual[r["id"]][key] for key in
                   ("kind", "line", "module", "typeRefs", "bodyRefs", "axioms")), r["id"]
    edges = set()
    for dst, r in actual.items():
        term, body = set(r["typeRefs"]), set(r["bodyRefs"])
        for src in (term | body) & actual.keys():
            edges.add((src, dst, int(src in term), int(src in body), int(src == dst)))
    saved = table("dependencies.csv")
    refs = {(v["prerequisite"], v["user"], int(v["in_type"]), int(v["in_body"]),
             int(v["self_reference"])) for v in saved}
    assert len(refs) == len(saved) and edges == refs, sorted(edges ^ refs)[:4]
    print(len(actual), "declarations and", len(edges), "dependency records verified, including self-references.")
    print("Kinds", dict(Counter(r["kind"] for r in entries)))


def run(focused=False, refresh=False):
    if not __debug__ or not os.environ.get("LEAN_PATH"):
        raise SystemExit("Run lake build, then lake env python Verification/Scripts/recheck_atlas.py with assertions enabled.")
    pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    assert "version " + pin + "," in subprocess.check_output(["lean", "--version"], text=True)
    rows = table("locations.csv")
    sources = {r["module"]: extract(r) for r in rows}
    assert len(sources) == len(rows)
    extras = {k: v for k, v in sources.items() if not k.startswith("DDM.")}
    if focused:
        extras = {}
    chapter = probes.sources()
    assert not extras.keys() & chapter.keys()
    extras.update(chapter)
    graph = {k: set(re.findall(r"^(?:public )?import (\S+)", v, re.M)) & extras.keys()
             for k, v in extras.items()}
    order = list(TopologicalSorter(graph).static_order())
    out = Path(tempfile.mkdtemp(prefix="lean-ddm-audit-"))
    print("Audit directory", out, flush=True)
    paths = [str(Path(item).resolve()) for item in os.environ["LEAN_PATH"].split(os.pathsep) if item]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *paths]))

    def invoke(*args):
        subprocess.run(args, cwd=out, env=env, check=True)

    for i, name in enumerate(order, 1):
        print(f"{i}/{len(order)} {name}", flush=True)
        (out / (name + ".lean")).write_bytes(extras[name].encode())
        invoke("lean", "-DautoImplicit=false", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean")
        invoke("leanchecker", "-v", name)
    (out / "InspectAll.lean").write_bytes((inspect_source(order) + probes.audit_commands()).encode())
    invoke("lean", "InspectAll.lean")
    entries = json.loads((out / "all.json").read_bytes())
    if not focused:
        earlier = [e for e in entries if e["module"] not in chapter]
        compare(earlier)
        statement_register.check(earlier)
    probes.compare(entries, out, refresh)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probes", action="store_true", help="Recompile only the reaction supplement over the core.")
    parser.add_argument("--write-probes", action="store_true", help="Regenerate the reaction exports after review.")
    args = parser.parse_args()
    run(args.probes, args.write_probes)
