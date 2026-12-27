"""Replay the coupled tests. Pin each witness before testing the error bounds."""
from pathlib import Path
import os
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent


def run():
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', OMP_NUM_THREADS='1',
               OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', NUMEXPR_NUM_THREADS='1')
    if not __debug__:
        raise RuntimeError("Use a Python interpreter with assertions enabled")
    for script in ("sources", "comparison", "check_cost", "check_bar", "examples", "profiles", "sensitivity", "freeze", "check_shear", "enclose", "verify_path",
                   "harmonic", "tangent", "line", "stability", "audit_figures"):
        start = time.monotonic()
        print("Checking", script, flush=True)
        args = [sys.executable, str(HERE/(script+".py"))]
        if script in {"enclose", "verify_path", "harmonic", "tangent", "line", "stability"}:
            args += ["--bits", "896"]
        subprocess.run(args, check=True, env=env)
        print(f"{script} took {time.monotonic()-start:.2f} seconds.", flush=True)


if __name__ == "__main__":
    run()
