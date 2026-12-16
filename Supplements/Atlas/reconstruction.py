"""Distributed forcing, two local Dirichlet solves and a monolithic reference.

Run from the repository root. All quantities are rational. The two local
solutions take the candidate trace as boundary data, with no extension matrix.
"""
from fractions import Fraction as Q
from pathlib import Path
from itertools import chain
import csv
import io
import sys

from overlap import K, dot, patch, sub, thomas

if not __debug__:
    raise RuntimeError("Enable Python assertions")


def sq(v):
    return dot(v, v)


def local_fields(f, m, k, y):
    left, right = f[:2*m-k], f[k:]
    left[-1] += y[1]
    right[0] += y[0]
    return thomas(left)[:m] + thomas(right)[m-k:]


def estimate(g, moment, L, k):
    plus = (g[0]+g[1])/(L-k)
    minus = (g[0]-g[1])/(L+k)
    return moment*(plus**2 + minus**2)/2


def records(m, k):
    M, A, R, _, B = patch(m, k)
    L = 2*m+1-k
    moment = Q(sum(i*i for i in range(1, m+1)))
    forcing = {
        "constant": [Q(1)]*(2*m),
        "ramp": [Q(i, 2*m+1) for i in range(1, 2*m+1)],
        "alternating": [Q((-1)**i) for i in range(2*m)],
    }
    offsets = [(1, 1), (1, -1), (2, -3), (0, 0)]
    for name, f in forcing.items():
        x = thomas(f)
        r = M(f)
        assert A(x) == r
        b = R(r)
        # The reference is used only to choose controlled test offsets
        # and to validate errors, never inside the estimator.
        for u, v in offsets:
            y = sub(R(x), [Q(u), Q(v)])
            z = local_fields(f, m, k, y)
            g = sub(b, B(y))
            e = sub(x, z)
            d = M(sub(f, K(z)))
            observed = sq(e)
            predicted = estimate(g, moment, L, k)
            assert observed == predicted
            assert sq(d) == moment*sq(g)/L**2
            assert (L-k)**2*observed <= moment*sq(g) <= (L+k)**2*observed
            if u == v:
                assert (L-k)**2*observed == moment*sq(g)
            if u == -v:
                assert (L+k)**2*observed == moment*sq(g)
            if (u, v) == (0, 0):
                assert z == x and g == [0, 0]
            # Give the candidate a unit interior defect on an unobserved node.
            w = z.copy()
            w[1 if k == 1 else 0] += 1
            assert R(w) == R(z)
            residual = M(sub(f, K(w)))
            assert R(residual) == R(d)
            if (u, v) == (0, 0):
                assert R(residual) == [0, 0] and sq(sub(x, w)) == 1
            for t in (Q(1, 3), Q(1), Q(5)):
                assert sq(sub(x, w)) <= (1+t)*predicted + (1+1/t)*sq(sub(z, w))
                assert sq(sub(x, w)) <= (1+t)*estimate(R(residual), moment, L, k) + (1+1/t)*sq(residual)
            yield [m, k, name, u, v, *y, *g, observed, predicted, sq(d), sq(sub(x, w))]


def main():
    grids = list(chain(((m, k) for m in range(2, 17) for k in range(1, m+1)),
                       ((m, k) for m in [32, 64, 128, 256, 512] for k in [1, m//2, m-1, m])))
    out = io.StringIO()
    tab = csv.writer(out, lineterminator="\n")
    tab.writerow(["half_size", "transfer_index", "force", "offset_left", "offset_right",
                  "trial_left", "trial_right", "gap_left", "gap_right", "error_squared",
                  "estimate", "reconstructed_residual_squared", "perturbed_error_squared"])
    n = 0
    for m, k in grids:
        for row in records(m, k):
            tab.writerow(row)
            n += 1
    assert len(grids) == 155 and n == 1860
    path = Path(__file__).with_name("reconstruction.csv")
    if "--write" in sys.argv:
        path.write_bytes(out.getvalue().encode())
    assert path.read_text(encoding="utf8") == out.getvalue()
    print("155 grids, 465 distributed-load solves, 1860 exact reconstructions and 1860 interior perturbations verified.")


if __name__ == "__main__":
    main()
