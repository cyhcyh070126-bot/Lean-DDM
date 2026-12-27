"""Independent P1 residual assembly, shared witnesses and matched paths."""
from csv import DictReader
from math import isclose
import json

import numpy as np
from numpy.linalg import norm, solve

from freeze import frozen
from study import ALL, DATA, CASES, LOADS, records, model_at
from force_path import data as paths


def near(x,y,rtol=2.e-8,atol=1.e-11):
    assert np.allclose(x,y,rtol=rtol,atol=atol), (x,y)


def scatter(U, n, contrast, beta):
    """Scatter edge differences on the two triangles of each square."""
    u = U.reshape(n+1,n+1)
    r = np.zeros_like(u)
    for i in range(n):
        for j in range(n):
            a = contrast if i>=n//2 and j<n//2 else 1.
            ll, lr, ur, ul = (i,j), (i+1,j), (i+1,j+1), (i,j+1)
            for s,t,v,w in [(ll,lr,lr,ur),(ul,ur,ll,ul)]:
                dx = u[t]-u[s]
                dy = u[w]-u[v]
                b = .5*a*(1+beta*n*n*(dx*dx+dy*dy))
                r[t] += b*dx
                r[s] -= b*dx
                r[w] += b*dy
                r[v] -= b*dy
    return r


def physical(P, U, f):
    V, W = P.fields(U)
    c = P.case
    m, n = c.left, c.right
    left = scatter(V,m,c.contrast,c.beta)
    right = scatter(W,n,1,0)
    near(right[1:-1,1:-1],0.)
    source = np.linspace(0,1,n+1)
    target = np.linspace(0,1,m+1)
    basis = np.eye(n+1)
    R = np.stack([np.interp(target,source,col) for col in basis[1:-1]],axis=1)
    near(V.reshape(m+1,m+1)[-1], R@W[1:n])
    boundary = R.T@left[-1] + right[0,1:-1]
    free = left[1:-1,1:-1].ravel()
    raw = solve(P.U,boundary)-f
    full = solve(P.U,boundary+P.left[6].T@free)-f
    interior = solve(P.V,free)
    return raw,full,interior


def audit_fe():
    data = frozen()
    for i, c in enumerate(CASES):
        model = model_at(i,data)
        P = model.patch
        for w, key in zip(data[i]['checkpoints'],LOADS,strict=True):
            x = np.array(w['trace'])
            true = np.array(w['field'])
            f = P.load(*key)
            for U in (true,model.predict(x),model.predict(true[:P.p])):
                raw,g,r = physical(P,U,f)
                h,H = P.residual(U,f,True)
                near(h,np.r_[g,r])
                near(P.bare(h),raw)
                if U is true:
                    near(h,0.)
                v = np.cos(np.arange(len(U))+1)
                # Centered fourth order difference is exact on cubics
                # in real arithmetic.
                step = 1.e-3
                def weak(a):
                    _,a1,a2 = physical(P,U+a*step*v,f)
                    return np.r_[a1,a2]
                d = (weak(-2)-8*weak(-1)+8*weak(1)-weak(2))/(12*step)
                near(d,H@v,atol=3.e-10)
                assert np.linalg.eigvalsh(H)[0]>1.-2.e-12
                near(H,H.T)
            # Directional derivative of the fitted free-coordinate map.
            v = np.sin(np.arange(P.p)+.2)
            d = (model.predict(x+1.e-5*v)-model.predict(x-1.e-5*v))/(2.e-5)
            near(d,np.r_[v,model.derivative(x)@v],atol=5.e-10)
    print('180 element scatters and physical tangents; 60 network derivatives.')


def rows(name):
    with (DATA/name).open(encoding='ascii',newline='') as f:
        return list(DictReader(f))


def replay(label, values):
    old = rows('shear_'+label+'.csv')
    for a,w in zip(values,old,strict=True):
        assert a.keys()==w.keys()
        for key,current in a.items():
            source = w[key]
            if isinstance(current, str):
                assert current==source,(label,key,current,source)
            elif isinstance(current,(int,np.integer)):
                assert current==int(source),(label,key,current,source,w)
            else:
                assert isclose(float(source), current, rel_tol=5.e-6, abs_tol=3.e-10), (
                    label,key,current,source,w)
    print(label,len(values))


def indexed(name):
    all_rows = rows(name+'.csv')
    result = {(int(r['model']),int(r['load'])):r for r in all_rows}
    assert len(result)==len(all_rows)==60
    return result


def link(out):
    eq, hm, path, line = map(indexed, ('confirmed','harmonic','path_bounds','line_bounds'))
    assert hm.keys()==eq.keys()==path.keys()==line.keys()
    assert [v['filtered_ranks'] for v in hm.values() if v['filtered_ranks']]==['4 4 3']
    assert sum(int(v['full_pass']) for v in hm.values())==51
    assert sum(v['result']=='crossing' for v in path.values())==6
    assert sum(v['classification']=='excluded' for v in eq.values())==6
    assert max(int(v['bound_8285']) for v in line.values())==3989
    assert min(int(v['lo']) for v in path.values())==5417390381
    assert max(int(v['trace_hi']) for v in hm.values())==2319632
    t = {(int(v['model']),int(v['load'])):v for v in rows('tangent.csv')
         if int(v['numerator'])==32}
    assert t.keys()==hm.keys()
    for v in out['cases']:
        i = v['model'],v['load']
        r,b = eq[i],path[i]
        assert (r['classification']=='excluded')==(b['result']=='crossing')
        for k,w in [('nodal','bare_error'),('lifted','lifted_error')]:
            near(v[w],int(t[i][k])/1.e18)
        near(v['bare_error'],int(b['bias_lo'])/1.e12)
        near(v['nominal_shift'],int(r['root_lower_ppb'])/1.e9,atol=1.1e-9)
    hits = {m:0 for m in ALL}
    for row in out['solvers']:
        i = row['model'],row['load']
        key = row['method']
        stat = row['status']
        d = row['trace_error']
        if stat=='stop' and d<=.01:
            hits[key]+=1
        if key=='raw':
            assert eq[i]['raw_status']==('budget' if stat=='limit' else stat)
            assert int(eq[i]['raw'])==row['iterations']
            assert row['last_evaluation']+int(stat=='guard')==row['iterations']
            continue
        assert stat=='stop'
        if key in ('IQN','fixed','Aitken'):
            assert row['iterations']==int(eq[i][key])
            assert (d>.01)==(eq[i]['classification']=='excluded')
            assert int(eq[i]['relative_lower_ppb'])/1.e9-1.e-10 <= d
            assert d <= int(eq[i]['relative_upper_ppb'])/1.e9+1.e-10
        elif key.startswith('lift-'):
            # The altered test uses an unchanged predictor and interpolation.
            assert (row['full_error']<=.01)==bool(int(hm[i]['full_pass']))
            assert row['iterations']==int(hm[i][key[5:]])
            assert d <= int(hm[i]['trace_hi'])/1.e9+1.e-10
        elif key in ('short','common'):
            assert row['bound'] < int(line[i]['bound_75' if key=='short'
                                              else 'bound_8285'])/1.e6+1.e-11
    for m, hit in hits.items():
        assert hit==(0 if m=='raw' else 54 if m in ('IQN','Aitken','fixed') else 60)
    print('Every returned trace classified, including the raw guard cases.')


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    audit_fe()
    out = records()
    for label, entries in out.items():
        replay(label, entries)
    link(out)
    display, witnesses = paths()
    replay('path', display)
    trials = json.loads((DATA/'path_trials.json').read_text(encoding='ascii'))
    for old,new in zip(trials,witnesses,strict=True):
        assert (new['model'],new['load'])==(old['model'],old['load'])
        for a,b in zip(old['points'],new['points'],strict=True):
            assert abs(a['index']-b['index'])<=1
            near(a['trial'],b['trial'],atol=2.e-10)


if __name__ == '__main__':
    main()
