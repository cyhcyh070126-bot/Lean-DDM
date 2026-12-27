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

# The CLI treats DDM as a namespace prefix. Calling it again on DDM queues
# every component a second time. Invoke the same checker on the import file.
print("Replaying the import module DDM", flush=True)
subprocess.run(["lake", "env", "lean", "--stdin"], check=True, text=True, input="""
import LeanChecker

#eval unsafe do
  replayFromImports `DDM
  IO.println "Replayed DDM"
""")
