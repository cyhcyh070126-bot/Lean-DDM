"""Record the committed Lean sources after compiling and auditing them."""
from pathlib import Path
from hashlib import sha256
import subprocess
import json

def git(*args):
    return subprocess.check_output(["git",*args]).decode().strip()

sources = {}
for p in sorted([Path("DDM.lean"),*Path("DDM").glob("*.lean")]):
    if git("status","--porcelain","--",str(p)):
        raise SystemExit("Commit the tested sources first: "+str(p))
    sources[".".join(p.with_suffix("").parts)] = sha256(p.read_text(encoding="utf-8").encode()).hexdigest()
snapshot = {
    "commit":git("log","-1","--format=%H","--","DDM.lean","DDM"),
    "lean":Path("lean-toolchain").read_text().strip(),
    "mathlib":next(p["rev"] for p in json.loads(Path("lake-manifest.json").read_text())["packages"]
                   if p["name"]=="mathlib"),
    "sources":sources,
}
Path("Verification/snapshot.json").write_text(json.dumps(snapshot,indent=2)+"\n",encoding="utf-8",newline="\n")
