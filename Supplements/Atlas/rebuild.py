"""Replay the historical sources, Schur scaling, variable sweeps, Krylov restriction, cached reactions and nonlinear field lifts."""
from pathlib import Path
import csv,os,json,hashlib,re,sys,subprocess,tempfile
from graphlib import TopologicalSorter
from collections import Counter
if not __debug__:raise RuntimeError("Enable assertions")
root=Path.cwd()
here=Path(__file__).resolve().parent
inputs=[Path(s).resolve() for s in sys.argv[1:]]
if not inputs:raise SystemExit("Supply the SolverBridge replay directory followed by all earlier replay paths.")
prev=json.loads((inputs[0]/'combined.json').read_bytes())
md=(root/'docs/Proofs.md').read_text(encoding='utf8')
base=(root/'Verification/Scripts/Audit.lean').read_text(encoding='utf8').split('#print axioms')[0]
out=Path(tempfile.mkdtemp(prefix='ddm-atlas-'))
print('Artifacts',out,flush=True)
paths=[str(Path(p).resolve()) for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
os.environ['LEAN_PATH']=os.pathsep.join([str(out),*map(str,inputs),*paths])
def run(*args):
    subprocess.run(args,cwd=out,check=True)
modules={
 'Scaling':('lean4 Scaling','26f332030eea363eff54bb1d43124d7216637192b4e6e7c0a34b5271ad0968f6'),
 'ClassicalDD':('lean4 ClassicalDD','5dc2e2fdec8b43b86f04fece24e1dad123e451878fc186abe28a91f343f24cce'),
 'GridPatches':('lean4 Patches','97a3e05dd2a374f18a884ecaac001833f062b1baa980621b8cb8bc5aced31f5d'),
 'Companion':('lean','f2e142220813ea68c2d85443fcfcca8454faedcae43baedc365509e71a8caef6'),
 'Averaging':('lean4 Averaging','b9d1959422a547e5abf2d9c970f7c0e67fde6ab2fbc32bbebdbda2dc8c23adab'),
 'KrylovTrace':('lean4 KrylovTrace','4a079f212b1b52ba07b70a68883b34b7e8878d398b6a8d64a4699111fc061860'),
 'Research':('lean4','cc088a22854718a010e63d6462135c5f3fb63a8f574bedd3012e27706d6de9ce')}
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
manifest=[]
for name,(tag,digest) in modules.items():
    source=(root/'Supplements/Schur/README.md').read_text(encoding='utf8') if name=='Scaling' else md
    if name=='KrylovTrace':source=(root/'Supplements/Atlas/KrylovTrace.md').read_text(encoding='utf8')
    hits=list(re.finditer(r'^'+'\x60'*3+re.escape(tag)+r'\n(.*?)^'+'\x60'*3+'$',source,re.M|re.S))
    assert len(hits)==1
    src=hits[0][1]
    assert sha(src)==digest,name
    if name=='GridPatches':
        assert len(re.findall(r'^(?:namespace|end) DDM\.Patches$',src,re.M))==12
        assert src.count('DDM.Patches')==12
        src=src.replace('DDM.Patches','DDM.GridPatches')
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',src)
    (out/(name+'.lean')).write_bytes(src.encode())
    count=len(re.findall(r'^theorem ',src,re.M))
    manifest.append([name,digest,sha(src),count])
    print('Compiling',name,count,sha(src),flush=True)
    run('lean','-DautoImplicit=false','-DwarningAsError=true','-o',name+'.olean',name+'.lean')
    run('leanchecker','-v',name)
direct={
    'VariableSweep':'17a02573f7a9744a3d6c5d85c4bee665b2b5e0bbd7fd143213774bbcc3c32025',
    'RestrictedBasis':'27c60507bfd67ad54d55a73b5ac90a948f362b071754ea7692869a106683c48e',
    'TraceMetric':'167212e75d771df5aefa096c00f39191520d6d46dbf9177e4660d5a9f636b15d',
    'TraceRank':'b78265be686b749dfb18df461583bb9f2a4696fac9d8f81981ad00c9c83aa4f8',
    'OverlapMap':'4a2b77499f519e31744b8bcfa72b4008d2020958f50b0dfe07affadbe463143d',
    'OverlapFit':'9505a3e98c43ed0c52ff18d2ddee89ac7db21d4e41bd73b73b893c9a95b9a302',
    'OverlapBounds':'196fcbceefc5086ac8a9b39e14d07efd5f5f80b1ee557f9997813a2109706533',
    'TraceRecovery':'103ba711ee1d87cb1c8c595b62491f756e95b1c5c7fb94f698959aa292673e63',
    'HistoryGuard':'ad02003a211b1c6af3dc1d87129e627f9a7acc642b3be07150b70e7bbbad5538',
    'IncrementTest':'acc6b114e0d8eb0ef4db442916f1e276b0321ce78d22032a857bdf52082e0715',
    'NonlinearLift':'7b373f9d4dd4d95911bc430d6196f5c4f06054f68c1c8b8d1717922577f1035a',
    'SmallLoad':'53900e7b1fc2b2eeb5a4f12af0a13b514d840c59f7403c89c952c679cd12f45a',
}
for name,digest in direct.items():
    src=(here/(name+'.lean')).read_text(encoding='utf8')
    assert sha(src)==digest,name
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',src)
    (out/(name+'.lean')).write_bytes(src.encode())
    count=len(re.findall(r'^theorem ',src,re.M))
    manifest.append([name,'',sha(src),count])
    print('Compiling',name,count,sha(src),flush=True)
    run('lean','-DautoImplicit=false','-DwarningAsError=true','-o',name+'.olean',name+'.lean')
    run('leanchecker','-v',name)
    modules[name]=None
existing={n['id']:n for n in prev['nodes']}
oldmods=sorted({n['module'] for n in existing.values() if not n['module'].startswith('DDM.')})
assert not set(modules).intersection(oldmods)
imports=''.join('import '+m+'\n' for m in [*oldmods,*modules])
job=base.replace('import DDM\n','import DDM\n'+imports)
job=job.replace('mod == '+chr(96)+'DDM || mod.getRoot == '+chr(96)+'DDM',' || '.join(
 ['mod.getRoot == '+chr(96)+'DDM']+['mod == '+chr(96)+m for m in [*oldmods,*modules]]))
job=job.replace('Verification/kernel.json','whole.json').replace('in DDM modules','in the combined environment')
job+=''.join('#print axioms '+name+'\n' for name in [
  'DDM.Patches.local_energy','DDM.GridPatches.local_energy','DDM.Scaling.certified','DDM.InexactXZ.identity',
  'DDM.Sharp.schwarz','DDM.Averaging.work','DDM.Disk.analytic','DDM.LearnedCycle.witness',
  'DDM.WindowDN.converges','DDM.XZ.identity','DDM.Rectangle.end_to_end',
  'DDM.VariableSweep.limit_iff','DDM.VariableSweep.projection_iff',
  'DDM.VariableSweep.no_common_cost','DDM.VariableSweep.same_size',
  'DDM.KrylovTrace.agreement','DDM.KrylovTrace.matched','DDM.KrylovTrace.different',
  'DDM.KrylovTrace.Family.vanishes','DDM.KrylovTrace.Family.four_nodes',
  'DDM.KrylovTrace.Family.solved_objectives','DDM.KrylovTrace.Family.step_limit',
  'DDM.RestrictedBasis.restricted_column','DDM.RestrictedBasis.parametric_iff',
  'DDM.TraceMetric.transfer','DDM.TraceMetric.all_errors','DDM.TraceRank.sharp',
  'DDM.OverlapMap.assemble','DDM.OverlapMap.reach','DDM.OverlapFit.minimizers',
  'DDM.OverlapBounds.attained','DDM.OverlapBounds.any_schedule',
  'DDM.TraceRecovery.exact_error','DDM.TraceRecovery.bound','DDM.TraceRecovery.field_bound',
  'DDM.TraceRecovery.comparison','DDM.TraceRecovery.realizable','DDM.TraceRecovery.invisible',
  'DDM.HistoryGuard.sample_valid',
  'DDM.HistoryGuard.direction_eq',
  'DDM.HistoryGuard.on_span',
  'DDM.HistoryGuard.error_bound',
  'DDM.HistoryGuard.decrease',
  'DDM.HistoryGuard.score_limit',
  'DDM.HistoryGuard.converges_and_stops',
  'DDM.IncrementTest.square',
  'DDM.IncrementTest.necessary',
  'DDM.IncrementTest.attained',
  'DDM.IncrementTest.split',
  'DDM.IncrementTest.feasible_iff',
  'DDM.IncrementTest.implies_linear',
  'DDM.IncrementTest.linear_safe',
  'DDM.IncrementTest.strict_example',
  'DDM.IncrementTest.guarded_spec',
  'DDM.IncrementTest.linear_stopping',
  'DDM.IncrementTest.Example.conditions',
  'DDM.IncrementTest.Example.more_calls',
  'DDM.NonlinearLift.sector',
  'DDM.NonlinearLift.component',
  'DDM.NonlinearLift.material_control',
  'DDM.NonlinearLift.residual_bounds',
  'DDM.NonlinearLift.idempotent',
  'DDM.NonlinearLift.split_trace',
  'DDM.NonlinearLift.decrease',
  'DDM.NonlinearLift.fixed',
  'DDM.NonlinearLift.equilibrium',
  'DDM.NonlinearLift.fallback',
  'DDM.NonlinearLift.convergence',
  'DDM.NonlinearLift.first_stop',
  'DDM.NonlinearLift.nonlinear_solve',
  'DDM.SmallLoad.excess_bound',
  'DDM.SmallLoad.cubic',
  'DDM.SmallLoad.local_bound',
  'DDM.SmallLoad.interior_cubic',
  'DDM.SmallLoad.load_cubic'])
(out/'InspectAtlas.lean').write_bytes(job.encode())
run('lean','InspectAtlas.lean')
rows=json.loads((out/'whole.json').read_bytes())
idx={r['id']:r for r in rows}
assert len(idx)==len(rows) and set(existing)<=set(idx)
for key,r in existing.items():
    for f in ['module','kind','typeRefs','bodyRefs','axioms']:
        assert r[f]==idx[key][f],(f,key)
assert all(r['module'] in modules for r in rows if r['id'] not in existing)
assert {a for r in rows for a in r['axioms']}<={'propext','Classical.choice','Quot.sound'}
pairs={}
for key,r in idx.items():
    ty,body=map(set,(r['typeRefs'],r['bodyRefs']))
    for src in sorted((ty|body)&idx.keys()):
        pairs[src,key]=(int(src in ty),int(src in body))
prereqs={k:set() for k in idx}
for src,dst in pairs:
    if src!=dst:prereqs[dst].add(src)
assert len(list(TopologicalSorter(prereqs).static_order()))==len(rows)
def table(fn,header,data):
    with (out/fn).open('w',encoding='utf8',newline='') as stream:
        w=csv.writer(stream,lineterminator='\n')
        w.writerow(header)
        w.writerows(data)
    if (here/fn).is_file():
        assert (out/fn).read_bytes()==(here/fn).read_bytes().replace(b'\r\n',b'\n'),fn
table('modules.csv',['module','extracted_sha256','compiled_sha256','named_theorems'],manifest)
table('declarations.csv',['id','module','kind','module_line','axioms'],
      [[k,idx[k]['module'],idx[k]['kind'],idx[k]['line'],' '.join(idx[k]['axioms'])] for k in sorted(idx)])
table('dependencies.csv',['prerequisite','user','in_type','in_body','self_reference'],
      [[s,t,*v,int(s==t)] for (s,t),v in sorted(pairs.items())])
# Line offsets count preceding Markdown lines.
sources={}
def add(m,path,offset,text):
    assert m not in sources,m
    sources[m]=(path.relative_to(root).as_posix(),offset,sha(text))
for path in sorted((root/'DDM').rglob('*.lean')):
    add('.'.join(path.relative_to(root).with_suffix('').parts),path,0,path.read_text(encoding='utf8'))
for path in sorted((root/'Supplements').glob('*/*.lean')):
    add(path.stem,path,0,path.read_text(encoding='utf8'))
for path in [root/'docs/Proofs.md',root/'Supplements/Atlas/KrylovTrace.md',*sorted((root/'Supplements').glob('*/README.md'))]:
    content=path.read_text(encoding='utf8')
    pattern=r'^'+'\x60'*3+r'(lean(?:4)?(?: \w+)?)\n(module\n.*?)^'+'\x60'*3+'$'
    for found in re.finditer(pattern,content,re.M|re.S):
        tag,code=found.groups()
        if path==root/'docs/Proofs.md':
            name=next(m for m,s in modules.items() if s and s[0]==tag)
        else:
            name=tag.split()[1]
        add(name,path,content[:found.start(2)].count('\n'),code)
assert set(sources)==set(r['module'] for r in rows),set(sources)^set(r['module'] for r in rows)
table('locations.csv',['module','source','offset','source_sha256'],
      [[m,*sources[m]] for m in sorted(sources)])
print('Replayed modules',len(modules),'public theorem statements',sum(v[-1] for v in manifest))
print('Full environment',len(set(r['module'] for r in rows)),'modules',len(rows),'declarations',
      sum(s!=t for s,t in pairs),'non-self pairs',sum(s==t for s,t in pairs),'self pairs')
print('Entries by kind',dict(Counter(r['kind'] for r in rows)))
print('Transfer extension public theorem statements',sum(v[-1] for v in manifest if v[0] in direct and v[0]!='VariableSweep'))
print('Theorem records with source positions',sum(r['kind']=='theorem' and r['line'] is not None for r in rows))
print('Distinct non-self pairs in types and bodies',*(sum(s!=t and v[i] for (s,t),v in pairs.items()) for i in range(2)))
print('All prior references and axiom sets agree.')
