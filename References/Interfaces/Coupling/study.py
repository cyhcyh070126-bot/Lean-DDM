"""Matched solves, physical diagnostics, and restart costs for nonlinear shear.

Only the comparison routines use the fully assembled solution. In particular
the restart, transfer and line methods do not read the reference fields.
Use a single BLAS thread for timing. Times are never correctness criteria.
"""
from argparse import ArgumentParser
from collections import Counter
from copy import copy
from csv import DictWriter
from io import StringIO
from pathlib import Path
from time import perf_counter

import numpy as np
from numpy.linalg import norm, solve

from freeze import frozen, proxy
from shear import (Patch, Readout, CASES, LOADS, METHODS, MAX, TOL, solve_path,
                   RELAX)


DATA = Path(__file__).resolve().parent/'data'
RESTART = ('read-1', 'read-2', 'read-4', 'solve-1', 'solve-4')
LINES = ('unit', 'short', 'common')
HARMONIC = ('lift-fixed','lift-Aitken','lift-IQN')
ALL = METHODS+HARMONIC+RESTART+LINES
SHOW = ((1, 3), (9, 4), (8, 2))
WIDTH = {'unit': 1., 'short': .75, 'common': .8285}


def model_at(i, table):
    N = object.__new__(Readout)
    N.patch = Patch(CASES[i])
    N.A = np.array(table[i]['forms'])
    N.B = np.array(table[i]['weights'])
    return N


def correction(N, f, method, seed):
    """One update from an IQN return. The extra evaluation checks its bound."""
    t = WIDTH[method]
    P = N.patch
    h, u = seed['h'], seed['u']
    v = u - t*h
    r = P.residual(v, f)
    assert (1+.01)*norm(r) <= .01*norm(v[:P.p])
    yield dict(k=seed['k']+1, x=v[:P.p], field=v, u=v, h=r, residual=r,
               step=0*seed['x'], status='stop', action='postprocess',
               calls=seed['calls']+1, exact=0, predictions=seed['predictions'],
               interiors=0, tangents=0, rank=0, anchors=0,
               relative_bound=norm(r)/(norm(v[:P.p])-norm(r)))


def restart(N, f, method, seed):
    """Restart an IQN return from a fresh preconditioned physical reaction.

    solve-j equilibrates at a fixed trace. read-j first tries the network
    field and takes free Newton steps only as needed. Both use j updates
    per refresh. Within a restart all differences refer to the same anchor.
    """
    P, y = N.patch, seed['x'].copy()
    p = len(y)
    n = int(method.split('-')[-1])
    eps = TOL*norm(f)
    # Derivatives of the fitted map only. Each includes one assembly.
    c = y.copy()
    for _ in range(5):
        v, J = proxy(N, f, c)
        c -= solve(J, v)
    B = np.linalg.inv(proxy(N, f, c)[1])
    L = norm(B, 2)
    work, net = seed['calls']+6, seed['predictions']+6
    tangents, refreshes, interiors, exact = 6, 0, 0, 0
    k = seed['k']
    while True:
        refreshes += 1
        item = N.predict(y)
        net += 1
        h = P.residual(item, f)
        work += 1
        My = P.bare(h)
        if method.startswith('solve'):
            item, h, it, cost = P.minimize(x=y, f=f, y=item[p:])
            work += cost
            exact += 1
            tangents += it+1
            interiors += it
        it = 0
        while True:
            a = B@h[:p]
            if norm(h) <= eps:
                status = 'stop'
                break
            M = P.cap(item, h)
            if L*(M-1)*norm(h[p:]) <= .025*np.sqrt(M)*norm(a):
                status = 'continue' if k+n <= MAX else 'limit'
                break
            if it >= 10:
                status = 'inner-limit'
                break
            _, J = P.residual(item, f, True)
            item[p:] -= solve(J[p:, p:], h[p:])
            h = P.residual(item, f)
            work += 2
            tangents += 1
            interiors += 1
            it += 1
        x = y
        if status == 'continue':
            x = y-a
            for _ in range(n-1):
                Mx = P.bare(P.residual(N.predict(x), f))
                net += 1
                work += 1
                x = x-a-B@(Mx-My)
        yield dict(k=k, x=y, field=item, u=item, h=h, residual=h, step=y-x,
                   status=status, action='read', calls=work, exact=exact, predictions=net,
                   tangents=tangents, interiors=interiors, rank=0, anchors=refreshes)
        if status != 'continue':
            return
        y, k = x, k+n


def run(N, f, method):
    if method in HARMONIC:
        test = copy(N)
        test.patch = copy(N.patch)
        test.patch.transfer = np.zeros_like(N.patch.transfer)
        yield from solve_path(test, f, method[5:])
        return
    if method in METHODS:
        yield from solve_path(N, f, method)
        return
    for s in solve_path(N, f, 'IQN'):
        if s['status'] == 'continue':
            yield s
        else:
            assert s['status'] == 'stop'
            if method in LINES:
                yield dict(s, status='continue', step=WIDTH[method]*s['h'][:len(f)])
                yield from correction(N, f, method, s)
            else:
                yield from restart(N, f, method, s)


def at_trace(N, f, x, jets=False):
    P = N.patch
    p = P.p
    v, r = P.minimize(x=x, f=f)[:2]
    u = N.predict(x)
    h = P.residual(u, f)
    g = P.bare(h)
    assert norm(r[p:]) <= 2.e-12*max(1., norm(f), norm(v))
    # Residual is measured in force coordinates. The update uses compliance.
    out = dict(same_field=norm(u-v), bare_error=norm(g-r[:p])/norm(f),
               lifted_error=norm(h[:p]-r[:p])/norm(f),
               response_error=norm(P.compliance@(g-r[:p]))/norm(P.compliance@f),
               true_residual=norm(r[:p])/norm(f), proxy_residual=norm(g)/norm(f),
               free_residual=norm(h[p:])/norm(f), lift_residual=norm(h[:p])/norm(f))
    if jets:
        _, J = P.residual(v, f, True)
        S = J[:p,:p]-J[:p,p:]@solve(J[p:,p:], J[p:,:p])
        G = proxy(N, f, x)[1]
        F, U = P.compliance@S, P.compliance@G
        out.update(tangent_error=norm(G-S, 2)/norm(S, 2),
                   raw_radius=max(abs(np.linalg.eigvals(np.eye(p)-U))),
                   fixed_radius=max(abs(np.linalg.eigvals(np.eye(p)-RELAX*U))),
                   fixed_fe=max(abs(np.linalg.eigvals(np.eye(p)-RELAX*F))))
    return out


def observations(N, f, sol, method, states, key):
    """These diagnostic solves and residuals are off-line."""
    P = N.patch
    z = sol[:P.p]
    Z = norm(z)
    assert min(Z, norm(f)) > 0
    count = Counter(s['action'] for s in states)
    last = states[-1]
    x, v = last['x'], last['field']
    assert norm(v[:P.p]-x) < 1.e-13 or method in ('center', 'protected')
    for s, nxt in zip(states, states[1:]):
        assert norm(s['x']-s['step']-nxt['x']) < 1.e-13
        if s['action'] in ('accept', 'fallback'):
            assert norm(nxt['x']-z) <= s['q']*norm(s['x']-z)+2.e-13
        if s['action'] == 'read':
            assert norm(nxt['x']-z) <= (3/7)*norm(s['x']-z)+2.e-13
    # At a guard event the rejected proposal has not been evaluated.
    terminal = dict(**key, method=method, status=last['status'],
                    iterations=last['k']+int(last['status']=='guard'), last_evaluation=last['k'],
                    assemblies=last['calls'], tangents=last['tangents'],
                    equilibrations=last['exact'], interior_updates=last['interiors'],
                    predictions=last['predictions'], anchors=last.get('anchors', 0),
                    accepted=count['accept'], fallback=count['fallback'],
                    clipped=last.get('clipped', 0), trace_error=norm(x-z)/Z,
                    reconstructed_trace=norm(v[:P.p]-z)/Z,
                    full_error=norm(v-sol)/norm(sol), final_residual=norm(P.residual(v, f))/norm(f),
                    bound=last.get('relative_bound', 0.),
                    **at_trace(N, f, x))
    if method in LINES:
        assert max(terminal['full_error'], terminal['trace_error']) <= terminal['bound']+1.e-12
    if method in RESTART:
        assert terminal['final_residual'] <= TOL
    history = []
    if (key['model'], key['load']) in SHOW:
        for l, s in enumerate(states):
            x = s['x']
            hist = dict(**key, method=method, entry=l, k=s['k'], action=s['action'],
                        status=s['status'], rank=s['rank'], assemblies=s['calls'],
                        anchors=s.get('anchors', 0),
                        increment=(norm(x-states[l-1]['x'])/Z if l else 0.),
                        trace_error=norm(x-z)/Z, full_error=norm(s['field']-sol)/norm(sol),
                        joint=norm(s['h'])/norm(f), **at_trace(N, f, x))
            history.append(hist)
    return terminal, history


def records():
    table = frozen()
    cases, summary, paths = [], [], []
    for i, setting in enumerate(CASES):
        N = model_at(i, table)
        P = N.patch
        for j, (scale, mode) in enumerate(LOADS):
            key = dict(model=i, load=j)
            w = table[i]['checkpoints'][j]
            f = P.load(scale, mode)
            sol = P.minimize(f=f)[0]
            assert norm(sol-np.array(w['field'])) < 1.e-11
            v = np.array(w['trace'])
            z = sol[:P.p]
            case = dict(**key, **vars(setting), scale=scale, mode=mode,
                        reference_norm=norm(z), whole_norm=norm(sol), load_norm=norm(f),
                        nominal_shift=norm(v-z)/norm(z), **at_trace(N, f, z, jets=True))
            case.update({'at_proxy_'+k:t for k, t in at_trace(N, f, v, jets=True).items()})
            cases.append(case)
            for method in ALL:
                current, history = observations(N, f, sol, method, list(run(N, f, method)), key)
                summary.append(current)
                paths.extend(history)
    return dict(cases=cases, solvers=summary, histories=paths)


def as_csv(rows):
    buf = StringIO()
    w = DictWriter(buf, fieldnames=rows[0], lineterminator='\n')
    w.writeheader()
    for row in rows:
        w.writerow({k: (format(float(v), '.12g') if isinstance(v, (float, np.floating)) else v)
                    for k, v in row.items()})
    return buf.getvalue()


def timing(rounds):
    """Median wall time per end-to-end batch of sixty, excluding diagnostics."""
    cases = []
    table = frozen()
    for i, _ in enumerate(CASES):
        N = model_at(i, table)
        cases.extend((N,N.patch.load(*w)) for w in LOADS)
    elapsed = {m:[] for m in ALL}
    rng = np.random.default_rng(179)
    for j in range(rounds+1):
        for m in rng.permutation(ALL):
            start = perf_counter()
            for N, f in cases:
                for s in run(N, f, m):
                    pass
                assert s['status'] == 'stop' or m == 'raw'
            dt = perf_counter()-start
            if j:
                elapsed[m].append(dt)
    print(as_csv([dict(method=m, minimum=min(t), median=np.median(t), maximum=max(t),
                       rounds=rounds) for m,t in elapsed.items()]),end='')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--time', type=int, default=0)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Enable assertions')
    if args.time:
        timing(args.time)
        return
    out = records()
    for key, rows in out.items():
        if args.write:
            (DATA/('shear_'+key+'.csv')).write_bytes(as_csv(rows).encode('ascii'))
        print(key,len(rows))
    for m in ALL:
        seq = [z for z in out['solvers'] if z['method']==m]
        print(m, sum(r['status']=='stop' and r['trace_error']<=.01 for r in seq),
              max(r['trace_error'] for r in seq), *[sum(r[k] for r in seq)
              for k in ('assemblies','predictions','tangents','anchors','equilibrations')])


if __name__ == '__main__':
    main()
