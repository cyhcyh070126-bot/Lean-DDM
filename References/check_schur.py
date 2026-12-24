"""Compile the exact embedded Schur sources, then audit the ceiling corollaries."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check_field import ROOT, export

sys.path.insert(0, str(ROOT / "Verification/Scripts"))
import recheck_atlas


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Record reviewed dependency changes")
    args = parser.parse_args()
    if not __debug__ or not os.environ.get("LEAN_PATH"):
        raise SystemExit("Build the pinned core and run lake env python References/check_schur.py")
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    assert "version " + version + "," in subprocess.check_output(["lean", "--version"], text=True)
    out = Path(tempfile.mkdtemp(prefix="ddm-schur-ceiling-"))
    print("Replay directory", out, flush=True)
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *paths]))
    rows = {r["module"]: r for r in recheck_atlas.table("locations.csv")}
    for name in ("Substructures", "Scaling", "SchurCeiling"):
        if name == "SchurCeiling":
            code = (ROOT / "References/SchurCeiling.lean").read_text(encoding="utf-8")
        else:
            code = recheck_atlas.extract(rows[name])
        (out / (name + ".lean")).write_bytes(code.encode())
        run = subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-o",
                              name + ".olean", name + ".lean"], cwd=out, env=env,
                             stdout=subprocess.PIPE, encoding="utf-8")
        for line in run.stdout.splitlines():
            if not line.startswith("SCHUR "):
                print(line, flush=True)
        run.check_returncode()
        subprocess.run(["leanchecker", "-v", name], cwd=out, env=env, check=True)
    graph = export(run.stdout, "SCHUR", "SchurCeiling", ("feasible_iff", "optimal_strict"),
                   "DDM.Scaling.optimal")
    path = ROOT / "References/schur_graph.csv"
    if args.write:
        path.write_text(graph, encoding="utf-8", newline="\n")
    if graph != path.read_text(encoding="utf-8"):
        raise SystemExit("The direct Schur proof references changed")
    cmd = [sys.executable, str(ROOT/"References/Interfaces/replay.py")]
    subprocess.run(cmd + (["--write"] if args.write else []), check=True)
    print("Schur ceiling, strict improvement, axioms and direct references checked")


if __name__ == "__main__":
    main()
