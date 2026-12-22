"""Replay the companion against the built DDM core and check direct kernel references."""
import argparse
import csv
import io
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def export(output):
    records = [json.loads(line[6:]) for line in output.splitlines() if line.startswith("FIELD ")]
    graph = {r["id"]: r for r in records}
    if len(graph) != len(records) or not graph:
        raise ValueError("No unique field declarations found")
    if "DDM.Projection.cea" not in graph["FieldStop.total"]["bodyRefs"]:
        raise ValueError("Missing the Galerkin estimate")
    if not {"FieldStop.total", "FieldStop.small_mass"} <= graph.keys():
        raise ValueError("Missing the error bound or counterexample")
    buf = io.StringIO()
    csvout = csv.writer(buf, lineterminator="\n")
    csvout.writerow(["declaration", "axioms", "type_inputs", "body_inputs"])
    for name, r in sorted(graph.items()):
        for dep in r["typeRefs"] + r["bodyRefs"]:
            if dep.startswith("FieldStop.") and dep not in graph:
                raise ValueError("Unresolved dependency " + dep)
        csvout.writerow([name, *(" ".join(r[k]) for k in ("axioms", "typeRefs", "bodyRefs"))])
    return buf.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate after reviewing a proof change")
    args = parser.parse_args()
    check = subprocess.run(["lean", "References/FieldStop.lean"], cwd=ROOT,
                           stdout=subprocess.PIPE, encoding="utf-8")
    if check.returncode:
        print(check.stdout)
        check.check_returncode()
    actual = export(check.stdout)
    path = ROOT / "References/field_graph.csv"
    if args.write:
        path.write_text(actual, encoding="utf-8", newline="\n")
    if path.read_text(encoding="utf-8") != actual:
        raise SystemExit("Field increment companion graph changed")
    for line in check.stdout.splitlines():
        if not line.startswith("FIELD "):
            print(line)
    print("Field increment companion, axioms and direct references checked")


if __name__ == "__main__":
    main()
