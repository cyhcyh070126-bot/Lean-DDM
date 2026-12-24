"""Reproduce the offline checks using the active project's pinned toolchain.

Optionally use --lean-bin /directory/containing/lake and --cache for a
fresh checkout. --train needs the NumPy specified in Experiments/requirements.txt.
"""
import argparse
from pathlib import Path
import os
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean-bin", type=Path)
parser.add_argument("--cache", action="store_true")
parser.add_argument("--train", action="store_true")
args=parser.parse_args()
if not __debug__:
    raise SystemExit("Python assertions must be enabled.")
if args.lean_bin:
    os.environ["PATH"]=str(args.lean_bin.resolve())+os.pathsep+os.environ["PATH"]
os.environ.setdefault("LEAN_NUM_THREADS","4")
os.environ["MATHLIB_NO_CACHE_ON_UPDATE"]="1"
os.environ["PYTHONUTF8"]="1"
os.chdir(Path(__file__).resolve().parents[2])

def run(*cmd):
    print("+", " ".join(cmd),flush=True)
    subprocess.run(cmd, check=True)

def python(*argv):
    run(sys.executable,"-X","utf8","-B",*argv)

tag=Path("lean-toolchain").read_text().strip().split(":v")[-1]
version=subprocess.check_output(["lean","--version"],text=True).strip()
print(version,flush=True)
if ("version "+tag+",") not in version:
    raise SystemExit("Expected Lean "+tag)
if args.cache:
    python("Verification/Scripts/cache.py")
run("lake","build")
run("lake","env","lean","Verification/Scripts/Audit.lean")
python("Verification/Scripts/replay.py")
python("Verification/Scripts/site.py","--check")
python("Verification/Scripts/check_classical.py")
python("Experiments/check.py","--check")
if args.train:
    python("Experiments/trace_operator.py","--check")
if Path(".git").exists():
    run("git","diff","--exit-code","--stat","--","lake-manifest.json","Verification/kernel.json")
print("Passed the selected verification steps.")
