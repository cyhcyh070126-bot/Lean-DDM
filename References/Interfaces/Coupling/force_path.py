"""Trace an assembled force perturbation, with a separate interval audit."""
import argparse
import json
from math import floor

from scipy.optimize import brentq
import numpy as np
from numpy.linalg import norm, solve

from freeze import frozen, proxy
from study import DATA, model_at, LOADS, as_csv


def trial(N, f, a, start):
    """The second block fixes the free states of the *physical* reaction."""
    P, x = N.patch, start.copy()
    p = P.p
    for _ in range(12):
        h, J = P.residual(x, f, True)
        d, T = proxy(N, f, x[:p])
        h[:p] = (1-a)*h[:p]+a*d
        if norm(h) < 4.e-15*norm(f):
            return x
        J[:p, :] *= 1-a
        J[:p, :p] += a*T
        x -= solve(J, h)
    raise ArithmeticError('No mixed equilibrium')


def observations(N, w, f, i, j):
    P = N.patch
    p = P.p
    u = np.array(w['field'])
    x = u[:p]
    shift = norm(P.bare(P.residual(N.predict(x), f)))/norm(f)

    def err(t):
        return norm(trial(N, f, t, u)[:p]-x)/norm(x)

    if err(1.) > .01:
        # The order proof is checked by verify_path.py, also for all
        # intermediate amplitudes absent from this diagnostic table.
        a = brentq(lambda t: err(t)-.01, 0., 1., xtol=1.e-13)
        k = floor(a*1.e10)
        levels = [k-1, k+2, k-30000, k+30001]
    else:
        levels = [10**10]
    cert = [dict(index=l, trial=trial(N, f, l/1.e10, u).tolist()) for l in levels]
    rows = []
    for m in range(41):
        t = m/40
        v = trial(N, f, t, u)
        rv = P.residual(v, f)
        mv = P.bare(P.residual(N.predict(v[:p]), f))
        assert norm((1-t)*rv[:p]+t*mv) < 5.e-14*norm(f)
        c = dict(model=i, load=j, amplitude=t, imposed_error=t*shift,
                 trace_error=norm(v[:p]-x)/norm(x), on_path=norm(rv[:p])/norm(f),
                 trained=norm(mv)/norm(f), full=norm(v-u)/norm(u))
        rows.append(c)
    return dict(model=i, load=j, points=cert), rows


def data():
    table = frozen()
    path, check = [], []
    for i, cfg in enumerate(table):
        N = model_at(i, table)
        for j, w in enumerate(cfg['checkpoints']):
            f = N.patch.load(*LOADS[j])
            tests, rows = observations(N, w, f, i, j)
            check.append(tests)
            path.extend(rows)
    return path, check


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    path, check = data()
    if args.write:
        (DATA/'shear_path.csv').write_bytes(as_csv(path).encode('ascii'))
        text = json.dumps(check, indent=1, allow_nan=False)+'\n'
        (DATA/'path_trials.json').write_bytes(text.encode('ascii'))
    print(len(path), 'samples for plotting')
    for q in check:
        if len(q['points'])>1:
            print(q['model'],q['load'],[r['index'] for r in q['points']])


if __name__ == '__main__':
    main()
