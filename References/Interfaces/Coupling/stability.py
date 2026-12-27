"""Separate local stability, entry and a finite budget for the undamped map.

All field fits, loads and stopping scales are shared with enclose.py. The
long runs continue the seven paths cut off at 120 steps. A moving Euclidean
ball contains the exact iterate, including loss in forming its new center.
Eigenvalue enclosures refer to the derivative at the exact proxy root.
"""
import argparse
from collections import Counter
from csv import DictWriter
from functools import reduce
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path

from flint import arb, acb_mat, ctx
from enclose import Certified, col, frob_upper, norm, test_norm, spectral, rounded


DATA = Path(__file__).resolve().parent / 'data'
LIMIT = 2500


def linear_data(P, p, f, r):
    # A small ball contains the zero of the relaxed map. The external
    # compliance comes from an invertible Cholesky change of coordinates.
    d = norm(P.C*(P.raw(p)-f))
    tiny = norm(f)/10**11
    A = P.C*P.tangent(p, tiny)
    assert spectral(P.eye-A/4) < arb("3/4")
    assert d < tiny
    eigen = acb_mat(A).eig(algorithm="rump")
    assert len(eigen) == P.p and all(v.real > 0 for v in eigen)
    # For each eigenvalue lambda, |1-w*lambda| < 1 on this open interval.
    end = reduce(arb.min, (2*v.real/(abs(v)**2) for v in eigen))
    rho = reduce(arb.max, (abs(1-v) for v in eigen))
    damped = reduce(arb.max, (abs(1-v/4) for v in eigen))
    assert end > arb('1/4') and damped < 1
    q = spectral(P.eye-P.C*P.tangent(p, r))
    if end > 1:
        assert rho < 1 and q < 1 and d < (1-q)*r
    else:
        assert end < 1 and rho > 1
    return end, rho, damped, q


def follow(P, p, f, r, *, budget):
    x = col([0]*P.p)
    F = norm(f)
    eps = F/10**8
    first = None
    nearest = norm(x-p)
    rad = arb(0)
    for n in range(budget+1):
        distance = norm(x-p)
        nearest = nearest.min(distance-rad)
        if distance+rad < r and first is None:
            first = n
        elif first is None:
            assert distance-rad > r
        if norm(x)-rad > 50*F:
            return n, "guard", first, nearest/F
        assert norm(x)+rad < 50*F
        mismatch = P.raw(x)-f
        trial = x-P.C*mismatch
        if budget <= 120:
            assert norm(mismatch) > eps
            x = trial
            continue
        # Avoid repeated interval matrix wrapping on the long trajectories.
        # A Jacobian box on the old ball gives a slope for this step only.
        J = P.tangent(x, rad)
        tail = frob_upper(J)*rad
        if norm(mismatch)+tail < eps:
            return n, "stop", first, nearest/F
        assert norm(mismatch)-tail > eps
        T = P.eye-P.C*J
        try:
            test_norm(T.mid(), arb('109/100'))
            gain = arb('109/100')+frob_upper(T-T.mid())
        except AssertionError:
            gain = frob_upper(T)
        x = trial.mid()
        rad = (gain*rad+norm(x-trial)).upper()
        assert rad < F/10**20
    return None


def results():
    raw = (DATA/'shear_weights.json').read_bytes()
    key = sha256(raw).hexdigest()
    for i, row in enumerate(json.loads(raw)):
        P = Certified(row)
        for j, t in enumerate(row["checkpoints"]):
            p = col(t['trace'])
            f = P.traction(t['scale'], t['mode'])
            r = norm(f)/10**5
            end, rho, damped, q = linear_data(P, p, f, r)
            stop = follow(P, p, f, r, budget=120)
            if stop is None:
                stop = follow(P, p, f, r, budget=LIMIT)
                assert stop is not None and stop[0] > 120
            k, reason, entry, nearest = stop
            if reason == "stop":
                assert end > 1 and 0 < entry < k
            else:
                assert entry is None
                if end > 1:
                    assert nearest > arb("9/10")
            out = dict(model=i, load=j, event=reason, index=k, entry=entry,
                       closest_lower=rounded(nearest, 10**9, False),
                       ball_upper=rounded(q, 10**6, True))
            for name, value in [('step',end), ('raw',rho), ('fixed',damped)]:
                out[name+'_lo'] = rounded(value, 10**9, False)
                out[name+'_hi'] = rounded(value, 10**9, True)
            out['weights_sha256'] = key
            print(i, j, reason, k, entry, float(q), flush=True)
            yield out


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, default=896)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    ctx.prec = args.bits
    rows = list(results())
    counts = Counter((r['raw_hi'] < 10**9, r['event']) for r in rows)
    assert counts == {(True,'stop'):6, (True,'guard'):2, (False,'guard'):52}
    s = StringIO()
    w = DictWriter(s, fieldnames=list(rows[0]), lineterminator='\n')
    w.writeheader()
    w.writerows(rows)
    dest = DATA/'stability.csv'
    if args.write:
        dest.write_bytes(s.getvalue().encode('ascii'))
    assert dest.read_text(encoding='ascii') == s.getvalue()
    print('Checked at', ctx.prec, 'bits', counts)


if __name__ == '__main__':
    main()
