"""Reconcile module locations, axiom reports and the joint declaration graph."""
import argparse
from collections import Counter
import csv
import io
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "Visualization"))
from build import table, sources
from check_sources import classify

TARGET = ROOT / "docs" / "ModuleIndex.csv"


def index():
    loc = {r["module"]: r for r in table("locations.csv")}
    claims = table("declarations.csv")
    owners = {r["id"]: r["module"] for r in claims}
    assert len(owners) == len(claims) and set(owners.values()) == set(loc)
    manifest = json.loads((ROOT / "Visualization/manifest.json").read_bytes())
    assert sources(loc) == manifest["source_inputs"]
    points, _ = classify()
    counts = Counter(owners.values())
    located = Counter(owners[name] for name in points.values())
    incoming, internal = Counter(), Counter()
    pairs = set()
    for link in table("dependencies.csv"):
        pre, user = link["prerequisite"], link["user"]
        if pre == user:
            continue
        x, y = owners[pre], owners[user]
        pairs.add((pre, user))
        if x == y:
            internal[y] += 1
        else:
            incoming[y] += 1
    c = manifest["counts"]
    assert (len(loc), len(owners), sum(located.values())) == (c["nodes"], c["decl"], c["leaves"])
    assert len(pairs) == sum(incoming.values()) + sum(internal.values()) == c["deps"]
    for row in claims:
        assert set(row["axioms"].split()) <= {"Classical.choice", "Quot.sound", "propext"}, row["id"]
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(["module", "source", "first_source_line", "declarations", "located_proof_records",
                     "internal_references", "incoming_references"])
    kinds = Counter()
    for name, entry in sorted(loc.items()):
        src, offset = entry["source"], int(entry["offset"])
        path = ROOT / src
        kinds[path.suffix] += 1
        lines = path.read_text(encoding="utf8").splitlines()
        end = lines.index("```", offset) if path.suffix == ".md" else len(lines)
        code = "\n".join(lines[offset:end])
        # A source scan complements the exported axiom check. It cannot replace replay.
        banned = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s+", re.M)
        assert code.strip() and not banned.search(code), name
        writer.writerow([name, src, offset+1, counts[name], located[name], internal[name], incoming[name]])
    print("Source units", dict(kinds), "declarations", len(owners), "direct references", len(pairs))
    return buf.getvalue()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    result = index()
    if parser.parse_args().write:
        TARGET.write_bytes(result.encode())
    assert TARGET.read_text(encoding="utf8") == result, TARGET
