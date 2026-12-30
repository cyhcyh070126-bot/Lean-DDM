"""Build a dependency-ordered proof tree from the jointly checked Lean export."""
from __future__ import annotations
import csv
from foundations import checked_routes
from source_revision import revision
import hashlib
import json
import math
from pathlib import Path
import random
import re
from collections import Counter, defaultdict
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
ATLAS = HERE.parent / 'Supplements' / 'Atlas'

# Concept, source declaration, short mathematical caption, spoken-language reading.
STOPS = [
    ('Schur complement', 'DDM.Schur.condensation', 'S = D − Bᵀ A⁻¹ B',
     'Eliminate the interior unknowns to obtain an equation on the interface.'),
    ('Schwarz exchange', 'DDM.Schwarz.geometric', 'eₙ = qⁿ e₀',
     'One round of two overlapping solves multiplies the trace error by q.'),
    ('Optimal relaxation', 'DDM.SharpDN.optimal', 'ω∗ = 2 / (a + b)',
     'The extreme interface modes determine the best fixed relaxation.'),
    ('Subspace correction', 'DDM.XZ.identity', '‖S‖² = 1 − 1 / (1 + c∗)',
     'The cost of splitting a vector controls a full sweep of projections.'),
    ('Field reconstruction', 'DDM.TraceRecovery.exact_error', '‖x − z(y)‖² = Φ(g)',
     'Two trace mismatches determine the nodal error of the reconstructed field.'),
    ('Learned reactions', 'DDM.FieldStop.closed_loop', 'Uₙ ≤ ε²',
     'A checked reaction and a local consistency test certify a stopping step.'),
    ('Energy control', 'DDM.FieldsDN.full_error', '‖e‖²ₖ ≤ pᵀ N⁻¹ p',
     'The reference force imbalance bounds the error after harmonic recovery.'),
    ('History acceleration', 'DDM.WindowDN.converges', '0 ≤ d < 4ab / (a + b)²',
     'A checked direction keeps the interface iteration convergent as its search space changes.'),
]
PROBES = ATLAS.parent / 'Probes'
EXTRA = {'locations.csv':'sources.csv', 'declarations.csv':'claims.csv', 'dependencies.csv':'edges.csv'}


REF = HERE.parent / 'References'
REGISTERS = [n + '_graph.csv' for n in ('field', 'schur', 'model', 'newton', 'parallel', 'weighted', 'cut', 'elasticity')]
FILES = REGISTERS + ['companion_theorems.csv', 'companion_edges.csv']


def read(path):
    with path.open(encoding='utf8', newline='') as f:
        return list(csv.DictReader(f))


def legacy(name):
    # Keep the Lean names intact. Prefix only the module key to disambiguate FieldStop.
    rows = read(REF / 'companion_theorems.csv')
    ts = {r['theorem']: r for r in rows}
    assert len(ts) == len(rows) == 287
    modules = {r['theorem'].split('.')[0]: r['source'] for r in rows}
    assert len(modules) == 39
    if name == 'locations.csv':
        return [dict(module='Ref.' + key, source=src, offset='0',
                     source_sha256=sha(HERE.parent / src)) for key, src in sorted(modules.items())]
    if name == 'declarations.csv':
        records = [row for f in REGISTERS for row in read(REF / f)]
        indexed = {r['declaration']: r for r in records}
        assert len(indexed) == len(records) == 629
        assert all(all(indexed[k][field] == r[field] for field in ('axioms', 'type_inputs', 'body_inputs'))
                   for k, r in ts.items())
        return [dict(id=k, module='Ref.' + k.split('.')[0],
                     kind='theorem' if k in ts else 'auxiliary', module_line=ts.get(k, {}).get('line', ''),
                     axioms=r['axioms']) for k, r in sorted(indexed.items())]
    assert name == 'dependencies.csv'
    entries = read(REF / 'companion_edges.csv')
    # These generated equations have no atlas row. Never redirect them to a parent.
    missing = [e for e in entries if e['origin'] == 'generated equation']
    assert Counter(e['prerequisite'] for e in missing) == {
        'DDM.Modes.reflect.eq_1': 4, 'DDM.SharpDN.update.eq_1': 1}
    return [dict(prerequisite=e['prerequisite'], user=e['dependent'],
                 in_type=e['type'], in_body=e['body']) for e in entries if e not in missing]


def nested():
    """Read chapter-local Lean exports. Match explicit theorems to their source lines."""
    paths = sorted(p for p in REF.rglob('*_graph.csv') if p.parent != REF)
    locations, declarations, entries, inputs = {}, {}, {}, {}
    for p in paths:
        inputs[p.relative_to(REF).as_posix()] = sha(p)
        records = read(p)
        assert records, p
        for r in records:
            name = r['declaration']
            key = name.split('.')[0]
            src = p.with_name(key + '.lean')
            assert name not in entries and src.is_file(), (name, p)
            assert locations.setdefault(key, src) == src
            entries[name] = r
    for key, path in sorted(locations.items()):
        src = path.relative_to(HERE.parent).as_posix()
        module = 'Ref.' + key
        locations[key] = dict(module=module, source=src, offset='0', source_sha256=sha(path))
        names = {n for n in entries if n.startswith(key + '.')}
        lines, stack = {}, []
        for i, line in enumerate(path.read_text(encoding='utf8').splitlines(), 1):
            tokens = line.split()
            if tokens[:1] == ['namespace']:
                stack.append(tokens[1])
            elif tokens[:1] == ['end'] and stack and tokens[1:2] == [stack[-1]]:
                stack.pop()
            elif tokens[:1] == ['theorem']:
                name = '.'.join([*stack, tokens[1]])
                assert name in names and name not in lines, (path, i, name)
                lines[name] = str(i)
        assert lines and not stack, (path, stack)
        for name in sorted(names):
            declarations[name] = dict(id=name, module=module, module_line=lines.get(name, ''),
                kind='theorem' if name in lines else 'auxiliary', axioms=entries[name]['axioms'])
    known = set(declarations)
    for rows in (read(ATLAS/'declarations.csv'), read(PROBES/'claims.csv'),
                 legacy('declarations.csv')):
        known.update(r['id'] for r in rows)
    deps = []
    for name, r in sorted(entries.items()):
        types, body = (set(r[k].split()) for k in ('type_inputs', 'body_inputs'))
        for dep in sorted(((types | body) & known) - {name}):
            deps.append(dict(prerequisite=dep, user=name, in_type=str(int(dep in types)), in_body=str(int(dep in body))))
    return {'locations.csv':list(locations.values()), 'declarations.csv':list(declarations.values()),
            'dependencies.csv':deps, 'inputs':inputs}


def companions(name):
    return legacy(name) + nested()[name]


def sources(src):
    root = HERE.parent
    paths = {r['source'] for r in src.values()}
    files = {p.relative_to(root).as_posix() for folder in ('References', 'DDM', 'Supplements')
             for p in (root/folder).rglob('*.lean')}
    files.update(p.name for p in root.glob('*.lean') if p.name != 'DDM.lean')
    assert files <= paths, ('Lean files missing from the graph', sorted(files - paths))
    paths.update(('DDM.lean', 'lean-toolchain', 'lake-manifest.json', 'lakefile.toml'))
    return {p:sha(root/p) for p in sorted(paths)}


def table(name):
    base = read(ATLAS/name)
    new = read(PROBES/EXTRA[name])
    assert all(set(base[0]).issubset(r) for r in new)
    return base + new + companions(name)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def excerpt(row,location,cache):
    line=int(row['module_line']) + int(location['offset'])
    path=location['source']
    if path not in cache:
        cache[path]=(HERE.parent/path).read_text(encoding='utf8').splitlines()
    lines=cache[path]
    assert 1<=line<=len(lines) and row['id'].split('.')[-1] in lines[line-1],(path,line,row['id'])
    # Treat a projection as a field only when the source line is a field.
    # Split also has ordinary theorems in the same namespace.
    first = lines[line - 1].strip()
    if first.startswith(row['id'].split('.')[-1] + ' :'):
        return first
    assert first.startswith(('theorem ', 'private theorem ', 'instance ')), (path, line)
    result = []
    depth = 0
    for k in range(line - 1, len(lines)):
        entry = lines[k].rstrip()
        # Never run into the next declaration or silently cut off a conclusion.
        if entry.startswith(chr(96)*3) or (result and entry and not entry[0].isspace()):
            break
        result.append(entry)
        # An assignment in a binder or a local let is part of the statement.
        for match in re.finditer(r'[(){}\[\]]|:=', entry.split('--', 1)[0]):
            token = match.group()
            if token == ':=':
                if not depth and not re.search(r'\blet\b', entry[:match.start()]):
                    return '\n'.join(result)
            else:
                depth += 1 if token in '([{' else -1
                assert depth >= 0, (path, k + 1, entry)
    raise ValueError(f"Incomplete Lean source excerpt for {row['id']} at {path}:{line}")

def build():
    rng=random.Random(7628)
    src={r['module']:r for r in table('locations.csv')}
    data=table('declarations.csv')
    ids={r['id']:i for i,r in enumerate(data)}
    assert len(ids)==len(data)
    modules=sorted(src)
    mid={m:i for i,m in enumerate(modules)}
    groups=[[] for _ in modules]
    deps=[]; edges=Counter(); parent={m:set() for m in modules}
    decl=[]; snippets={}; cache={}
    for i,r in enumerate(data):
        mod=r['module']
        doc=src[mod]
        line=int(doc['offset'])+int(r['module_line']) if r['module_line'] else 0
        decl.append([r['id'],mid[mod],line,r['kind']])
        if line and r['kind']=='theorem':
            groups[mid[mod]].append(i)
            snippets[i]=excerpt(r,doc,cache)
    for e in table('dependencies.csv'):
        a,b=ids[e['prerequisite']],ids[e['user']]
        if a==b: continue
        mode=int(e['in_type'])+2*int(e['in_body'])
        assert mode in (1,2,3)
        deps.append([a,b,mode])
        u,v=data[a]['module'],data[b]['module']
        if u!=v:
            edges[u,v]+=1
            parent[v].add(u)
    assert len(deps)==len({(a,b) for a,b,t in deps})
    assert all(groups)
    order=list(TopologicalSorter({m:sorted(parent[m]) for m in modules}).static_order())
    depth={}; spine0={}; after=defaultdict(list)
    for v in order:
        for u in sorted(parent[v]): after[u].append(v)
        path=max(parent[v],key=lambda u:(depth[u],edges[u,v],u),default=None)
        spine0[v]=path
        depth[v]=depth[path]+1 if path else 0
    last=max(order,key=lambda m:(depth[m],m))
    height=depth[last]
    trunk=[]
    while last is not None:
        trunk.append(last)
        last=spine0[last]
    trunk=trunk[::-1]
    # Distribute slack across a longest-path layering. Ends may linger higher
    # to avoid filling the foot with short independent branches.
    late={}
    for m in reversed(order):
        late[m]=min([late[k]-1 for k in after[m]] or [height])
    anchors=[data[ids[s[1]]]['module'] for s in STOPS]
    preferred=dict(zip(anchors,[0,2,4,6,9,12,16,17]))
    assert height==preferred[anchors[-1]]
    for m in reversed(order):
        late[m]=min([late[m],preferred.get(m,height)]+[late[k]-1 for k in after[m]])
        assert late[m]>=depth[m]
    levels={}
    for m in order:
        earliest=max([levels[k]+1 for k in parent[m]] or [0])
        goal=round(depth[m]+(late[m]-depth[m])*rng.uniform(.07,.69))
        if m in preferred:goal=preferred[m]
        if m in ['DDM.Poisson','DDM.Bar']: goal=0
        if m in ['DDM.Modes','DDM.Error','DDM.Cyclic','DDM.Many']:goal=depth[m]
        if m=='KrylovTrace': goal=1
        if m in ('TraceRank','OverlapMap','OverlapFit','OverlapBounds'):goal=depth[m]+1
        levels[m]=min(late[m],max(earliest,goal))
    assert all(levels[a]<levels[b] for a,b in edges)
    # Coordinates are in an orthographic 1000 x 1000 volume. The white route
    # is selected exclusively from the measured cross-module edges.
    def axis(t):return 498+48*math.sin((t-.03)*6.4)+21*math.sin(13*t+1.75)
    depth_slots=defaultdict(list)
    for m in modules: depth_slots[levels[m]].append(m)
    xyz={}; radius={}
    def flow(t):return .055+ .90*t
    def span(t):return 80+270*math.sin(math.pi*(.06+.88*t))**.87
    for lev,ms in depth_slots.items():
        t=lev/height
        rest=[m for m in ms if m not in trunk]
        rng.shuffle(rest)
        for i,m in enumerate(rest):
            row=(i//2+1)/math.ceil(len(rest)/2)
            s=1 if (i+lev)%2 else -1
            y=t+rng.uniform(-.37,.37)/height
            y=max(.028,min(.962,y))
            x=axis(y)+s*span(y)*row*.87
            z=(rng.random()-.5)*1.36*span(t)*math.sqrt(1-(row*.85)**2)
            xyz[m]=[x,992-965*flow(y),z]
        xyz[trunk[lev]]=[axis(t),992-965*flow(t),28*math.sin(7*t)]
    # Relax crowded module centers and reserve extra room for larger fans.
    for m in modules:radius[m]=13+math.sqrt(len(groups[mid[m]]))*4.6
    for _ in range(70):
        for j,a in enumerate(modules):
            if a in trunk:continue
            p=xyz[a]
            for b in modules:
                if a==b:continue
                q=xyz[b]
                dx=p[0]-q[0]; dy=p[1]-q[1]
                dist=max(.001,math.hypot(dx,dy))
                delta=radius[a]+radius[b]-dist
                if delta>0:
                    p[0]+=.24*delta*dx/dist
                    p[1]+=.055*delta*dy/dist
            p[0]=max(133,min(867,p[0]))
            p[1]=max(111,min(929,p[1]))
            base=xyz[trunk[levels[a]]][1]
            p[1]=max(base-24,min(base+24,p[1]))
    def cyc(m):return levels[m]/height
    nodes=[]; leaves=[]
    for i,m in enumerate(modules):
        x,y,z=xyz[m]; t=cyc(m)
        side=1 if x>axis(t) else -1
        if m in trunk:side=1 if levels[m]%2 else -1
        n=len(groups[i])
        orient=math.atan2(-.48+rng.uniform(-.42,.45),side)
        phase=levels[m]+rng.uniform(0,.34)
        # Reserve the final 0.32 for the last point and 0.48 for its fade.
        phase=min(phase,height+.26)
        if m in trunk: phase=levels[m]+.05
        nodes.append(dict(m=m,p=[round(v,3) for v in xyz[m]],d=levels[m],
                          t=round(phase,4),n=n,src=src[m]['source'],s=side))
        # Each curved filament is one source-located theorem, not a proof edge.
        ordered=sorted(groups[i],key=lambda j:(decl[j][2],j))
        for h,j in enumerate(ordered):
            a=(h+.5)/n-.5
            direction=orient+2.3*a
            r=(36+6.4*math.sqrt(n))*(.56+.58*rng.random())*(1-.18*abs(2*a))
            dx,dy=r*math.cos(direction),r*math.sin(direction)
            if y+dy<33: dy=(34-y)*rng.uniform(.58,1)
            if y+dy>966:dy=(965-y)*rng.uniform(.54,1)
            if x+dx<27:dx=28-x
            if x+dx>973:dx=972-x
            leaves.append([i,j,*[round(v,3) for v in (dx,dy,rng.uniform(-.68,.68)*r,
                        0.28*r*math.cos(orient),.28*r*math.sin(orient),phase+.08+.24*rng.random())]])
    top=set(zip(trunk,trunk[1:]))
    links=[[mid[a],mid[b],v,int((a,b) in top)] for (a,b),v in sorted(edges.items())]
    stops=[dict(mod=mid[m],id=ids[s[1]],label=s[0],eq=s[2],read=s[3]) for s,m in zip(STOPS,anchors)]
    assert all(s['id'] in groups[s['mod']] for s in stops)
    assert all(nodes[a]['t']<nodes[b]['t'] for a,b,_,_ in links)
    assert all(nodes[a['mod']]['d']<nodes[b['mod']]['d'] for a,b in zip(stops,stops[1:]))
    assert all(abs(x[7]-nodes[x[0]]['t'])<.33 for x in leaves)
    assert len({k[1] for k in leaves})==len(leaves)
    assert len(top)==height
    assert all(nodes[u]['t'] < nodes[v]['t']-.38 for u,v,_,_ in links)
    assert max(l[-1]+.48 for l in leaves)<=height+1.07
    output=dict(routes=checked_routes(ids,deps,snippets),snippets=snippets,nodes=nodes,leaves=leaves,links=links,stops=stops,decl=decl,deps=deps,h=height)
    manifest=dict(inputs={n:sha(ATLAS/n) for n in ('locations.csv','declarations.csv','dependencies.csv')},
       companion_inputs={**{n:sha(REF/n) for n in FILES}, **nested()['inputs']},
       source_inputs=sources(src),
       probe_inputs={n:sha(PROBES/n) for n in EXTRA.values()},
       counts={k:len(v) for k,v in output.items() if k!='h'},spine=trunk,
       focus=[dict(module=s['m'],declaration=decl[r['id']][0],file=s['src'],
                   line=decl[r['id']][2],level=s['d']) for r in stops for s in [nodes[r['mod']]]])
    output['revision'] = manifest['source_revision'] = revision(manifest['source_inputs'])
    return output,manifest

if __name__=='__main__':
    obj,manifest=build()
    print(manifest['counts'],[(k['module'],k['level']) for k in manifest['focus']])
    print(manifest['spine'])
    (HERE/'manifest.json').write_bytes((json.dumps(manifest,indent=2)+'\n').encode())
    html=(HERE/'viewer.html.in').read_text(encoding='utf8').replace('/*ENGINE*/',(HERE/'tree.js').read_text(encoding='utf8'))
    html=html.replace('/*EQUATIONS*/',(HERE/'scene_math.json').read_text(encoding='utf8'))
    html=html.replace('/*VOLUME*/',(HERE/'volume.js').read_text(encoding='utf8'))
    html=html.replace('/*DATA*/',json.dumps(obj,separators=(',',':'),ensure_ascii=False).replace('</','<\\/'))
    (HERE/'explorer.html').write_bytes(html.encode('utf8'))
