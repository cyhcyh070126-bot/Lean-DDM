"""Replay each mathematical module separately after lake build."""
import os
from pathlib import Path
import subprocess

os.environ["LEAN_NUM_THREADS"] = "2"
for module in sorted(Path("DDM").glob("*.lean")):
    args = ["lake", "env", "leanchecker", "-v", "DDM." + module.stem]
    print(" ".join(args), flush=True)
    result = subprocess.run(args, check=False)
    print("exit", result.returncode, flush=True)
    result.check_returncode()
