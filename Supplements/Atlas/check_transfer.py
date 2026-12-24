"""Compile and replay the residual-transfer, cached reaction and nonlinear chapters on the core alone."""
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Run without -O")
root = Path.cwd()
here = root / "Supplements/Atlas"
mods = ["KrylovTrace", "RestrictedBasis", "TraceMetric", "TraceRank",
        "OverlapMap", "OverlapFit", "OverlapBounds", "TraceRecovery", "HistoryGuard", "IncrementTest", "NonlinearLift", "SmallLoad"]
out = Path(tempfile.mkdtemp(prefix="ddm-trace-"))
print("Artifacts", out, flush=True)
paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [out, *paths]))

def run(*args):
    subprocess.run(args, cwd=out, check=True)

def rows(file):
    with (here/file).open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f))

def source(m):
    if m != "KrylovTrace":
        return (here/(m+".lean")).read_text(encoding="utf8")
    doc = (here/"KrylovTrace.md").read_text(encoding="utf8")
    blocks = re.findall(r'^'+'\x60'*3+r'lean4 KrylovTrace\n(.*?)^'+'\x60'*3+'$',doc,re.M|re.S)
    assert len(blocks)==1
    return blocks[0]

def verify_tables(data):
    seen = {d["id"]:d for d in rows("declarations.csv")}
    selected = {r["id"] for r in data}
    assert {k for k,d in seen.items() if d["module"] in mods} == selected
    expected = {(a["prerequisite"],a["user"],int(a["in_type"]),int(a["in_body"]))
                for a in rows("dependencies.csv") if a["user"] in selected}
    obtained = set()
    for d in data:
        k = d["id"]
        row = seen[k]
        assert (row["module"],row["kind"],row["module_line"],row["axioms"]) == (
            d["module"],d["kind"],str(d["line"] or "")," ".join(d["axioms"])), k
        ty, body = set(d["typeRefs"]),set(d["bodyRefs"])
        for s in (ty|body)&seen.keys():
            obtained.add((s,k,int(s in ty),int(s in body)))
    assert obtained==expected, sorted(expected^obtained)[:4]
    print("Matched",len(data),"kernel records and",len(obtained),"dependency rows")

count=0
for m in mods:
    src=source(m)
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",src)
    assert all(i in ("DDM","DDM.Refresh") or i in mods[:mods.index(m)] for i in
               re.findall(r"^(?:public )?import (\S+)",src,re.M))
    (out/(m+".lean")).write_bytes(src.encode())
    n=len(re.findall(r"^(?:private )?theorem ",src,re.M))
    count+=n
    print("Compiling",m,n,hashlib.sha256(src.encode()).hexdigest(),flush=True)
    run("lean","-DautoImplicit=false","-DwarningAsError=true","-o",m+".olean",m+".lean")
    run("leanchecker","-v",m)

audit=(root/"Verification/Scripts/Audit.lean").read_text(encoding="utf8").split("#print axioms")[0]
audit=audit.replace("import DDM\n","".join("import "+m+"\n" for m in mods))
condition="mod == "+chr(96)+"DDM || mod.getRoot == "+chr(96)+"DDM"
assert condition in audit
audit=audit.replace(condition," || ".join("mod == "+chr(96)+m for m in mods))
audit=audit.replace("Verification/kernel.json","slice.json").replace("in DDM modules","in transfer modules")
for n in ["RestrictedBasis.restricted_column","RestrictedBasis.parametric_iff","TraceMetric.all_errors",
          "TraceMetric.transfer","TraceRank.sharp","OverlapMap.assemble","OverlapMap.reach",
          "OverlapFit.minimizers","OverlapBounds.attained","OverlapBounds.any_schedule",
          "TraceRecovery.exact_error","TraceRecovery.bound","TraceRecovery.field_bound",
          "TraceRecovery.comparison","TraceRecovery.realizable","TraceRecovery.invisible",
  'HistoryGuard.sample_valid',
  'HistoryGuard.direction_eq',
  'HistoryGuard.on_span',
  'HistoryGuard.error_bound',
  'HistoryGuard.decrease',
  'HistoryGuard.score_limit',
  'HistoryGuard.converges_and_stops',
  'IncrementTest.square',
  'IncrementTest.necessary',
  'IncrementTest.attained',
  'IncrementTest.split',
  'IncrementTest.feasible_iff',
  'IncrementTest.implies_linear',
  'IncrementTest.linear_safe',
  'IncrementTest.strict_example',
  'IncrementTest.guarded_spec',
  'IncrementTest.linear_stopping',
  'IncrementTest.Example.conditions',
  'IncrementTest.Example.more_calls',
  'NonlinearLift.sector',
  'NonlinearLift.component',
  'NonlinearLift.material_control',
  'NonlinearLift.residual_bounds',
  'NonlinearLift.idempotent',
  'NonlinearLift.split_trace',
  'NonlinearLift.decrease',
  'NonlinearLift.fixed',
  'NonlinearLift.equilibrium',
  'NonlinearLift.fallback',
  'NonlinearLift.convergence',
  'NonlinearLift.first_stop',
  'NonlinearLift.nonlinear_solve',
  'SmallLoad.excess_bound',
  'SmallLoad.cubic',
  'SmallLoad.local_bound',
  'SmallLoad.interior_cubic',
  'SmallLoad.load_cubic']:
    audit+="#print axioms DDM."+n+"\n"
(out/"TransferCheck.lean").write_bytes(audit.encode())
run("lean","TransferCheck.lean")
data=json.loads((out/"slice.json").read_bytes())
assert {r["module"] for r in data}==set(mods)
assert all(set(r["axioms"])<={"Classical.choice","propext","Quot.sound"} for r in data)
verify_tables(data)
print("Checked",len(mods),"modules with",count,"explicit theorem statements including private lemmas.")
