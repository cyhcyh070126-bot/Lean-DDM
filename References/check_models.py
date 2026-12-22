"""Replay the transmission and sampling results against the pinned toolchain."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from check_field import ROOT, export

# Topological order. Check an actual proof-body reference on each route.
MODELS = (
    ("RobinBand", "ROBIN", ("robust_possible", "minimizer_unique"), "DDM.Modes.robin_optimum"),
    ("ModeBudget", "WEIGHTS", ("shared", "exact_design_unsafe"), "ModeBudget.valid_iff"),
    ("PowerMean", "POWERS", ("softmax", "complex"), "PowerMean.asymptotic"),
    ("DenseDraws", "DENSE", ("dense", "hit"), "DenseDraws.hit"),
    ("PowerProbe", "PROBE", ("weighted", "exact_limit"), "PowerMean.finite"),
    ("PowerTest", "PROBABILITY", ("confidence", "reliability"), "PowerTest.reliability"),
    ("ProbeCaps", "CAPS", ("exact_iff", "noisy"), "ProbeCaps.necessary"),
    ("ProbeSets", "UNIFORM", ("simultaneous", "all_hit"), "ProbeSets.all_hit"),
    ("UnpairedRobin", "UNPAIRED", ("uniform", "optimal"), "UnpairedRobin.band"),
)


def main(models=MODELS, graph_name="model_graph.csv"):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Record reviewed dependency changes")
    args = parser.parse_args()
    if not __debug__ or not os.environ.get("LEAN_PATH"):
        raise SystemExit("Build the pinned core and run lake env python References/check_models.py")
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    assert "version " + version + "," in subprocess.check_output(["lean", "--version"], text=True)
    out = Path(tempfile.mkdtemp(prefix="ddm-models-"))
    print("Replay directory", out, flush=True)
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *paths]))
    graph = ""
    for name, tag, targets, required in models:
        filename = name + ".lean"
        (out / filename).write_bytes((ROOT / "References" / filename).read_bytes())
        run = subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-o",
                              name + ".olean", filename], cwd=out, env=env,
                             stdout=subprocess.PIPE, encoding="utf-8")
        for line in run.stdout.splitlines():
            if not line.startswith(tag + " "):
                print(line, flush=True)
        run.check_returncode()
        subprocess.run(["leanchecker", "-v", name], cwd=out, env=env, check=True)
        chunk = export(run.stdout, tag, name, targets, required)
        graph += chunk.partition("\n")[2] if graph else chunk
    path = ROOT / "References" / graph_name
    if args.write:
        path.write_text(graph, encoding="utf-8", newline="\n")
    if graph != path.read_text(encoding="utf-8"):
        raise SystemExit("The extracted model proof references changed")
    print("All", len(models), "companions replayed with matching direct references")


if __name__ == "__main__":
    main()
