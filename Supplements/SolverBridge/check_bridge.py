"""Replay the coupled solver and overlap modules on top of Recovery."""
from pathlib import Path
import hashlib,json,os,sys,subprocess,tempfile,re
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
root=Path.cwd()
here=Path(__file__).resolve().parent
if len(sys.argv)<2:
    raise SystemExit("Pass the Recovery replay directory, Localization, then any earlier batches.")
deps=[Path(p).resolve() for p in sys.argv[1:]]
assert all(p.is_dir() for p in deps)
prev=json.loads((deps[0]/"dependency_graph.json").read_bytes())
base=(root/"Verification/Scripts/Audit.lean").read_text(encoding="utf8").split("#print axioms")[0]
out=Path(tempfile.mkdtemp(prefix="ddm-bridge-"))
print("Artifacts",out,flush=True)
paths=[str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"]=os.pathsep.join([str(out),*map(str,deps),*paths])
def run(*args):
    subprocess.run(args,cwd=out,check=True)
mods=["VaryingTrace", "SchurLine", "LineBarrier", "LineFit", "CoupledSearch", "FieldsDN", "OverlapStencil", "LearnedCycle", "VanishingDefect", "SearchSpace", "WindowDN", "OverlapMany", "HybridNewton"]
stats={}
old=prev["declarations"]
new=[]
named=[]
for m in mods:
    code=(here/(m+".lean")).read_text(encoding="utf8")
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",code)
    names=["DDM."+m+"."+n for n in re.findall(r"^(?:theorem|def|abbrev) (\w+)",code,re.M)]
    named.extend(names)
    (out/(m+".lean")).write_bytes(code.encode())
    run("lean","-DautoImplicit=false","-DwarningAsError=true","-o",m+".olean",m+".lean")
    run("leanchecker","-v",m)
    job=base.replace("import DDM\n","import "+m+"\n")
    job=job.replace("mod == `DDM || mod.getRoot == `DDM","mod == `"+m)
    job=job.replace("Verification/kernel.json",m+".json").replace("in DDM modules","in "+m)
    job+="".join("#print axioms "+name+"\n" for name in names)
    f="Inspect"+m+".lean"
    (out/f).write_bytes(job.encode())
    run("lean",f)
    rows=json.loads((out/(m+".json")).read_bytes())
    assert set(names)<={r["id"] for r in rows}
    stats[m]=dict(sha256=hashlib.sha256(code.encode()).hexdigest(),named=len(names),theorems=len(re.findall(r"^theorem ",code,re.M)),exported=len(rows))
    new.extend(rows)
rows=old+new
ids={r["id"] for r in rows}
assert len(rows)==len(ids)
edges=sorted((r["id"],a) for r in rows for a in set(r["typeRefs"]+r["bodyRefs"]) if a in ids or a.startswith(("DDM.","FEMNO.")))
ax=sorted({x for r in new for x in r["axioms"]})
assert set(ax)<={"propext","Quot.sound","Classical.choice"}
assert set(map(tuple,prev["edges"]))<=set(edges)
data=dict(declarations=rows,edges=edges,external=sorted({b for a,b in edges if b not in ids}))
(out/"dependency_graph.json").write_text(json.dumps(data,ensure_ascii=False),encoding="utf8")
links=[dict(user=r["id"],requires=a,body=a in r["bodyRefs"],signature=a in r["typeRefs"])
       for r in new for a in sorted(set(r["bodyRefs"]+r["typeRefs"])) if a in ids or a.startswith(("DDM.","FEMNO."))]
result=dict(modules=stats,axioms=ax,statements={r["id"]:r["type"] for r in new if r["id"] in named},links=links)
(out/"audit.json").write_bytes((json.dumps(result,indent=2,ensure_ascii=False)+"\n").encode())
if (here/"audit.json").is_file():
    previous=json.loads((here/"audit.json").read_bytes())
    for k in ["modules","axioms","links","statements"]:
        assert previous[k]==result[k],k
print(stats,ax,len(links),"project references",flush=True)
subprocess.run([sys.executable,str(root/"run-local/proof_local.py"),str(out),
                "DDM.FieldsDN.two_blocks","DDM.SharpDN.optimal"],check=True)
merged=json.loads((out/"combined.json").read_bytes())
from collections import defaultdict,deque
uses=defaultdict(list)
for edge in merged["edges"]:
    if edge["kind"]=="formal_proof":
        uses[edge["target"]].append(edge["source"])
def trace(a,b):
    q,seen=deque([[a]]),{a}
    while q:
        path=q.popleft()
        if path[-1]==b:
            print(" -> ".join(path))
            return
        for v in sorted(uses[path[-1]]):
            if v not in seen:
                seen.add(v)
                q.append(path+[v])
    raise RuntimeError((a,b))
for a,b in [("FieldsDN.two_blocks","Interface.recovered_reaction"),
            ("FieldsDN.full_error","Schur.energy_split"),
            ("VaryingTrace.all_schedules","NoisyTrace.minimax"),
            ("CoupledSearch.via_transfer","NoisyTrace.invertible"),
            ("LineFit.sharp","LineBarrier.perpendicular"),
            ("LineFit.sharp","SharpDN.step_bound"),
            ("LearnedCycle.witness","LearnedCycle.alternating"),
            ("LearnedCycle.witness","OverlapStencil.stiffness"),
            ("VanishingDefect.overlap","Error.tube"),
            ("OverlapMany.exact_iff","Error.tube"),
            ("OverlapMany.comparison","OverlapMany.bound"),
            ("WindowDN.converges","SearchSpace.minimum_exists"),
            ("WindowDN.converges","SchurLine.decrease"),
            ("HybridNewton.dn_inner","HybridNewton.tangent")]:
    trace("DDM."+a,"DDM."+b)
print("All replays and graph checks passed.")
