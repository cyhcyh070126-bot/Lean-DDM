"""Verify the new editions, theorem locations and direct companion references."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

from check_passages import root, rows, emit

CHAPTERS = {
    "Receiver": "Elasticity",
    "LayerOrder": "Elasticity",
    "GlobalStrip": "Elasticity",
    "AxialShear": "Elasticity",
    "ReducedWork": "Elasticity",
    "Elasticity": "Elasticity",
    "Antiplane": "Elasticity",
    "ConsistentLoad": "Elasticity",
    "Triangle": "Elasticity",
    "LegMesh": "Elasticity",
    "RigidPatch": "Elasticity",
    "Triangulation": "Elasticity",
    "Strip": "Elasticity",
    "StripModes": "Elasticity",
    "ModeRange": "Elasticity",
    "StripTest": "Elasticity",

    "UnpairedRobin": "UnpairedRobin",
    "WeightedRows": "WeightedSchwarz",
    "SchwarzPatch": "WeightedSchwarz",
    "WeightedSweep": "WeightedSchwarz",
    "SchwarzRate": "WeightedSchwarz",
    "HSchwarz": "WeightedSchwarz",
    "SchwarzEndpoint": "WeightedSchwarz",

    "TwoPass": "TwoPass",
    "PoissonFour": "TwoPass",
    "OptimalCut": "TwoPass",
    "RestrictedNewton": "RestrictedNewton",
    "NewtonDefect": "RestrictedNewton",
    "NewtonBudget": "RestrictedNewton",

    "FieldStop": "FieldStop",
    "SchurCeiling": "SchurAudit",
    "RobinBand": "RobinBand",
    "ModeBudget": "ModeBudget",
    "PowerMean": "PowerTests",
    "DenseDraws": "PowerTests",
    "PowerProbe": "PowerTests",
    "PowerTest": "PowerTests",
    "ProbeCaps": "ProbeCoverage",
    "ProbeSets": "ProbeCoverage",
}


def editions(pdf_map):
    extra = rows("References/editions.csv")
    previous = rows("References/passages.csv") + rows("References/schur_sources.csv")
    hashes = {r["sha256"] for r in previous}
    doc = (root / "References/EditionNotes.md").read_text(encoding="utf-8")
    assert len(extra) == len({r["edition"] for r in extra}) == 14
    paths = json.loads(pdf_map.read_bytes()) if pdf_map else None
    if paths is not None:
        assert paths.keys() == {r["edition"] for r in extra}
    for r in extra:
        assert 1 <= int(r["page"]) <= int(r["pdf_pages"])
        assert r["url"] + "#page=" + r["page"] in doc, r["edition"]
        assert re.fullmatch("[0-9a-f]{64}", r["sha256"]) and r["sha256"] not in hashes
        hashes.add(r["sha256"])
        if paths is not None:
            assert sha256(Path(paths[r["edition"]]).read_bytes()).hexdigest() == r["sha256"]
    print(len(extra), "added editions,", len(hashes), "distinct PDF hashes in three reviews")


def register(write):
    records = [r for src in ("field", "schur", "model", "newton", "parallel", "weighted", "cut", "elasticity")
               for r in rows(f"References/{src}_graph.csv")]
    graph = {r["declaration"]: r for r in records}
    assert len(records) == len(graph)
    formal = {r["id"] for r in rows("Supplements/Atlas/declarations.csv")}
    direct = Counter()
    uses = [("prerequisite", "dependent", "type", "body", "origin")]
    for name, r in sorted(graph.items()):
        assert name.split(".")[0] in CHAPTERS
        assert set(r["axioms"].split()) <= {"Classical.choice", "propext", "Quot.sound"}
        ts, bs = (set(r[k].split()) for k in ("type_inputs", "body_inputs"))
        for dep in sorted(ts | bs):
            if dep.split(".")[0] in CHAPTERS:
                assert dep in graph, (name, dep)
                origin = "companion"
            elif dep.startswith("DDM."):
                if dep in formal:
                    origin = "atlas"
                else:
                    assert dep in {"DDM.Modes.reflect.eq_1", "DDM.SharpDN.update.eq_1"}, dep
                    origin = "generated equation"
            else:
                continue
            uses.append((dep, name, int(dep in ts), int(dep in bs), origin))
            direct[origin] += 1
    emit("companion_edges.csv", uses, write)
    terms = [("theorem", "source", "line", "guide", "axioms", "type_inputs", "body_inputs")]
    for mod, chapter in CHAPTERS.items():
        path = "References/" + mod + ".lean"
        code = (root / path).read_text(encoding="utf-8")
        assert not re.search(r"\b(sorry|admit|axiom)\b", code.replace("Unexpected axiom", ""))
        assert (root / "References" / (chapter + ".md")).is_file()
        for i, line in enumerate(code.splitlines(), 1):
            match = re.match(r"^theorem (\w+)", line)
            if match:
                name = mod + "." + match[1]
                record = graph[name]
                terms.append((name, path, i, "References/" + chapter + ".md",
                              *(record[k] for k in ("axioms", "type_inputs", "body_inputs"))))
    assert len(terms) - 1 == len({t[0] for t in terms[1:]}) == 287
    emit("companion_theorems.csv", terms, write)
    print(len(terms)-1, "explicit theorems,", len(graph), "exported names,", dict(direct))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--pdf-map", type=Path)
    args = parser.parse_args()
    editions(args.pdf_map)
    register(args.write)
