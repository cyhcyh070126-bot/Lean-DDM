"""Replay the RAS factor bounds and optimal cut on a uniform grid."""
from pathlib import Path
import subprocess
import sys

from check_models import main
from check_cut_example import main as check_cut_examples

PAIR = (
    ("TwoPass", "PAIR", ("radius", "paired"), "TwoPass.eigen_bound"),
    ("PoissonFour", "GRID", ("one_step", "two_steps"), "PoissonFour.exact_radius"),
)


if __name__ == "__main__":
    main(PAIR, "parallel_graph.csv")
    main((("OptimalCut", "CUT", ("optimal", "minimizers"), "OptimalCut.exact_gain"),),
         "cut_graph.csv")
    check_cut_examples()
    for script in ("replay.py", "verify.py"):
        subprocess.run([sys.executable, str(Path(__file__).parent / "Columns" / script)], check=True)
