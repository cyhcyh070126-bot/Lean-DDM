"""Outward tests for a common correction on the frozen shear maps.

All public test points are approximate proxy roots. The reference solutions
are neither read by the polynomial checks nor used in selecting a step.
"""
from argparse import ArgumentParser
from csv import DictWriter
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path

from flint import arb, arb_mat, ctx
from enclose import (Certified, col, norm, rowjet, eye, spectral, widen, test_norm,
                     frob_upper, rounded, row_pair, run)


DATA = Path(__file__).resolve().parent/'data'


def predicted(P, x):
    phi = col(t.tanh()-t for t in (P.forms*x).entries())
    return col(x.entries()+(P.B*phi).entries())


def trace(P, u):
    return col(u.entries()[:P.p])


def free(P, u):
    return col(u.entries()[P.p:])


def dot(x, y):
    return (x.transpose()*y)[0, 0]


def square(terms):
    d = [arb(0) for _ in range(2*len(terms)-1)]
    for i, a in enumerate(terms):
        for j, b in enumerate(terms):
            d[i+j] += dot(a, b)
    return d


def evaluate(d, s):
    result = arb(0)
    for di in reversed(d):
        result = result*s+di
    return result


def slope(d, s):
    return evaluate([i*x for i, x in enumerate(d)][1:], s)


def response(P, U, f):
    """Complete stress expansion along the negative weak residual."""
    D = P.grad
    r = P.reference_residual(U, f)
    g = D*U
    h = -(D*r)
    second = []
    for j, b in enumerate(P.weights):
        x, y = g[2*j, 0], g[2*j+1, 0]
        a, t = h[2*j, 0], h[2*j+1, 0]
        l, k = a*a+t*t, 2*(a*x+t*y)
        second.extend([b*(l*x+k*a), b*(l*y+k*t)])
    poly = [r, -r+D.transpose()*rowjet(g, P.weights, h),
            D.transpose()*col(second), D.transpose()*rowjet(h, P.weights, None)]
    return square(poly), square([trace(P, U), -trace(P, r)])


def level(polys, tol):
    a, b = polys
    scale = (tol/(1+tol))**2
    return [u-scale*v for u, v in zip(a, b+[arb(0)]*4, strict=True)]


def estimate(polys, step):
    value = evaluate(polys[0], step).nonnegative_part().sqrt()
    base = evaluate(polys[1], step).nonnegative_part().sqrt()
    assert base > value
    return value/(base-value)


def curvature(polys):
    d = level(polys, arb('1/100'))
    c = d[2]-sum(abs(d[i])*i*(i-1)*2**(i-2)/2 for i in range(3, 7))
    assert c > 0 and d[0].is_finite()
    assert polys[1][0] > 4*polys[1][2]
    return c


def signs(polys, tol, cut, side):
    d = level(polys, tol)
    assert evaluate(d, cut) > 0
    assert side*slope(d, cut) > 0


def point(key, polys):
    """At the stored p, certify the common interval and minimax bracket."""
    active = {(1, 3): -1, (9, 4): 1}
    c = curvature(polys)
    tol = arb('1/100')
    lo = arb('0.65736806')
    hi = arb('1.06098409')
    lower, upper = arb('0.003957820880'), arb('0.003957820882')
    trial = arb('0.828518075575')
    assert evaluate(level(polys, tol), lo) < 0
    assert evaluate(level(polys, tol), hi) < 0
    assert evaluate(level(polys, upper), trial) < 0
    if key in active:
        j = active[key]
        # Every possible pass for a tolerance up to 1% has |step| < 2.
        assert 99*polys[0][0].sqrt() > polys[1][0].sqrt()
        signs(polys, tol, arb('0.65736805' if j < 0 else '1.06098410'), j)
        signs(polys, lower, trial, j)
        signs(polys, upper, arb('0.828518075' if j < 0 else '0.828518076'), j)
    # At opposite ends each active load also passes the LOWER test.
    # Every other scenario passes that lower test on the entire bracket.
    if active.get(key, 0) <= 0:
        assert evaluate(level(polys, lower), arb('0.828518076')) < 0
    if active.get(key, 0) >= 0:
        assert evaluate(level(polys, lower), arb('0.828518075')) < 0
    return c/polys[0][0]


def neighborhood(P, p, f):
    tau = norm(f)/10**8
    # Establish the entry test independently of any reference field.
    R = norm(f)/10**5
    T = P.eye-P.C*P.tangent(p, R)*arb('1/4')
    test_norm(T.mid(), arb('67/100'))
    assert frob_upper(T-T.mid()) < arb('9/100')
    test_norm(P.C, arb(8))
    defect = norm(P.C*(P.raw(p)-f))/4
    D = (defect+2*tau)/arb('.24')
    assert D < R
    Y = widen(p, [D.upper()]*P.p)
    polys = response(P, predicted(P, Y), f)
    curvature(polys)
    for step in ('0.66', '1.06'):
        assert evaluate(level(polys, arb('1/100')), arb(step)) < 0
    result = {}
    for step in ('0.75', '0.8285'):
        value = estimate(polys, arb(step))
        result['bound_'+step[2:]] = rounded(value, 10**6, True)
    return R, tau, result


def measured(P, f, y, B, L, K):
    """One Newton increment in free coordinates at the returned trace."""
    U = predicted(P, y)
    H = P.reference_residual(U, f)
    Y = P.free
    J = rowjet(P.grad*U, P.weights, Y)
    tangent = eye(Y.ncols())+Y.transpose()*J
    delta = tangent.solve(free(P, H))
    U = col(y.entries()+(free(P, U)-delta).entries())
    F = P.reference_residual(U, f)
    interior = norm(free(P, F))
    strain = (P.grad*U).tolist()
    peak = max((norm(arb_mat(strain[2*i:2*i+2]))+a*norm(F)).upper()
               for i, a in enumerate(K))
    M = 1+3*P.beta*peak*peak
    theta = (M-1)/(2*M.sqrt())
    v = B*trace(P, F)
    assert norm(v) > 0
    price = L*theta*interior/norm(v)
    assert price < arb('1/80')
    return price


def chamber(P, p, f, key):
    at_center = response(P, predicted(P, p), f)
    curvature_ratio = point(key, at_center)
    R, tau, y = neighborhood(P, p, f)
    B = P.tangent(p, arb(0)).inv()
    L = spectral(B)
    K = [row_pair(block) for block in blocks(P.grad)]
    errors = []
    for method in ('fixed', 'Aitken', 'IQN'):
        _, _, x, status = run(P, f, p, R, tau, method)
        assert status == 'stop' and norm(x-p) < R
        error = measured(P, f, x, B, L, K)
        errors.append(rounded(error, 10**6, True))
    return dict(model=key[0], load=key[1], active=int(key in ((1, 3), (9, 4))),
                curvature_floor=rounded(curvature_ratio, 10**4, False),
                bound_center=rounded(estimate(at_center, arb('0.828518075575')), 10**9, True),
                **y, fixed=errors[0], Aitken=errors[1], IQN=errors[2])


def blocks(M):
    rows = M.tolist()
    for i in range(0, len(rows), 2):
        yield rows[i:i+2]


def rows():
    src = (DATA/'shear_weights.json').read_bytes()
    key = sha256(src).hexdigest()
    for i, data in enumerate(json.loads(src)):
        P = Certified(data)
        for j, w in enumerate(data['checkpoints']):
            p = col(w['trace'])
            f = P.traction(w['scale'], w['mode'])
            v = chamber(P, p, f, (i, j))
            yield dict(**v, weights_sha256=key)


def main():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--bits', type=int, default=896)
    args = parser.parse_args()
    ctx.prec = args.bits
    result = list(rows())
    assert len(result) == 60 and sum(row['active'] for row in result) == 2
    buf = StringIO()
    w = DictWriter(buf, fieldnames=list(result[0]), lineterminator='\n')
    w.writeheader()
    w.writerows(result)
    target = DATA/'line_bounds.csv'
    if args.write:
        target.write_bytes(buf.getvalue().encode('ascii'))
    assert target.read_text(encoding='ascii') == buf.getvalue()
    print(f'Checked 60 common-step polynomials and 180 inexact responses at {ctx.prec} bits.')
    for key in ('bound_center', 'bound_75', 'bound_8285', 'fixed', 'Aitken', 'IQN'):
        print(key, max(r[key] for r in result))


if __name__ == '__main__':
    main()
