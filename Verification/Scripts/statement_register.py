"""Build the statement register from InspectAll's JSON export and the source map."""
from collections import Counter
from pathlib import Path
import argparse
import csv
import io
import json

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "Verification/Proofs.csv"


def register(entries):
    with (ROOT / "Supplements/Atlas/locations.csv").open(encoding="utf8", newline="") as f:
        loc = {r["module"]: r for r in csv.DictReader(f)}
    relations = json.loads((ROOT / "docs/Blueprint/sources.json").read_bytes())
    ids = {r["id"] for r in entries}
    assert len(ids) == len(entries)
    counts = Counter()
    output = io.StringIO()
    w = csv.writer(output, lineterminator="\n")
    w.writerow(["id", "module", "source", "line", "axioms", "type_inputs", "body_inputs",
                "source_status", "source_id", "locator", "lean_type"])
    for r in sorted(entries, key=lambda x: x["id"]):
        if r["kind"] != "theorem" or not r["line"]:
            continue
        name, module = r["id"], r["module"]
        meta = loc[module]
        mapping = relations.get(name, {})
        tier = "core_background" if module.startswith("DDM.") else "supplement_chapter"
        counts["individual" if mapping else tier] += 1
        def inputs(key):
            return len((ids.intersection(r[key])) - {name})
        assert r["type"].strip()
        w.writerow([name, module, meta["source"], int(meta["offset"]) + r["line"],
                    " ".join(r["axioms"]), inputs("typeRefs"), inputs("bodyRefs"),
                    mapping.get("relation", tier), mapping.get("source", ""),
                    mapping.get("locator", ""), " ".join(r["type"].split())])
    print("Source-located theorem records", dict(counts))
    return output.getvalue().encode()


def check(entries):
    actual = register(entries)
    # Accept either Git line-ending convention on Windows.
    if actual != OUT.read_bytes().replace(b"\r\n", b"\n"):
        raise ValueError("The theorem register differs from this Lean environment. Inspect the export.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="all.json produced by Verification/Scripts/recheck_atlas.py")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = json.loads(args.export.read_bytes())
    # The archived statement register covers the first 154 modules.
    # Probes has a separately verified export and new declarations.
    import probes
    data = [r for r in data if r["module"] not in probes.TOPICS]
    if args.write:
        OUT.write_bytes(register(data))
    else:
        check(data)
