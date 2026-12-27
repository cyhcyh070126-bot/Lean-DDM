"""Outward enclosures on the public P1 shear problem, using python-flint.

The only inputs are dyadic network coefficients and trial fields in the
public JSON. The full equilibrium and the exact proxy root are unknowns.
This program assembles the grid over the reals independently of shear.py.
It does not enclose the roundoff of the production of the JSON.
"""
from pathlib import Path
import json

from flint import arb, arb_mat, ctx


def col(values):
    return arb_mat([[arb(t)] for t in values])


def eye(n):
    A = arb_mat(n, n)
    for i in range(n):
        A[i, i] = 1
    return A


def join(L, R):
    return arb_mat([l+r for l, r in zip(L.tolist(), R.tolist(), strict=True)])


def part(A, lo, hi):
    return arb_mat([r[lo:hi] for r in A.tolist()])


def norm(x):
    return sum(t*t for t in x.entries()).nonnegative_part().sqrt()


def frob_upper(A):
    return sum(t.abs_upper()**2 for t in A.entries()).sqrt().upper()


def row_upper(row):
    return sum(t.abs_upper()**2 for t in row).sqrt().upper()


def chol(A):
    """Enclose the Cholesky factor of a symmetric positive matrix."""
    n = A.nrows()
    D = arb_mat(n, n)
    for i in range(n):
        for j in range(i+1):
            t = A[i, j]-sum(D[i, k]*D[j, k] for k in range(j))
            if i == j:
                assert t > 0, (i, t)
                D[i, i] = t.sqrt()
            else:
                D[i, j] = t/D[j, j]
    return D


def test_norm(A, bound):
    assert bound > 0
    chol(eye(A.ncols())*(bound*bound)-A.transpose()*A)


def piece(n, m, a, left):
    """Square of n-by-n cells. The trace lives on m equal intervals."""
    p = m-1
    width = p+(n-1)**2

    def basis(i, j):
        if j in (0, n):
            return {}
        if i == (n if left else 0):
            # Integer barycentric numerators on the right trace grid.
            return {k-1: n-abs(j*m-k*n) for k in range(1, m) if abs(j*m-k*n) < n}
        if i in (0, n):
            return {}
        return {p+(i-1)*(n-1)+j-1: n}

    def diff(x, y):
        row = [0]*width
        for k, v in x.items():
            row[k] += v
        for k, v in y.items():
            row[k] -= v
        return row

    grad, w = [], []
    for i in range(n):
        for j in range(n):
            ll, lr = basis(i, j), basis(i+1, j)
            ul, ur = basis(i, j+1), basis(i+1, j+1)
            grad.extend([diff(lr, ll), diff(ur, lr), diff(ur, ul), diff(ul, ll)])
            assert n % 2 == 0
            w.extend([arb(a if left and 2*i >= n and 2*j < n else 1)/(2*n*n)]*2)
    B = arb_mat(grad)
    T = part(B, 0, p)
    U = part(B, p, width)
    WB = arb_mat([[w[i//2]*v for v in row] for i, row in enumerate(grad)])
    WT, WU = part(WB, 0, p), part(WB, p, width)
    A = U.transpose()*WU
    H = -A.solve(U.transpose()*WT)
    S = T.transpose()*(WT+WU*H)
    return T, U, w, A, H, S


def rowjet(v, w, B):
    """Cubic term of the two gradient rows of each cell and its action."""
    value, tangent = [], []
    for j, weight in enumerate(w):
        i = 2*j
        a, b = v[i, 0], v[i+1, 0]
        if B is None:
            t = weight*(a*a+b*b)
            value.extend([a*t, b*t])
        else:
            xx, yy, xy = weight*a*a, weight*b*b, 2*weight*a*b
            tangent.append([(3*xx+yy)*B[i, k]+xy*B[i+1, k] for k in range(B.ncols())])
            tangent.append([xy*B[i, k]+(xx+3*yy)*B[i+1, k] for k in range(B.ncols())])
    return col(value) if B is None else arb_mat(tangent)


def scale_rows(A, diag):
    return arb_mat([[v*u for u in row] for v, row in zip(diag, A.tolist(), strict=True)])


def widen(A, radii):
    return col(t+arb(0, d) for t, d in zip(A.entries(), radii, strict=True))


class Certified:
    def __init__(self, data):
        n, m = data["mesh"]
        self.p = p = m-1
        a = int(data["contrast"])
        assert a == data["contrast"] and a > 0
        beta = arb(str(data["beta"]))
        assert beta >= 0
        T, U, w, A, H, S = piece(n, m, a, True)
        ext = piece(m, m, 1, False)[-1]
        self.Root = L = chol(S+ext)
        V = chol(A)
        self.area = w
        self.beta = beta
        self.weights = [v*beta for v in w]
        self.C = L.transpose()*ext.solve(L)
        self.eye = eye(p)
        self.forms = arb_mat(data["forms"])
        self.B = arb_mat(data["weights"]).transpose()
        self.harmonic = (T+U*H)*L.transpose().inv()
        self.free = U*V.transpose().inv()
        self.grad = join(self.harmonic, self.free)
        self.transfer = L.solve(H.transpose()*V)
        self.readout = self.transfer*self.B
        self.local = self.free*self.B
        self.bare = self.harmonic.transpose()-self.transfer*self.free.transpose()
        self.unit_norms = [row_upper(row) for row in self.forms.tolist()]

    def traction(self, scale, mode):
        p = self.p
        def one(j):
            x = arb(j)/(p+1)
            c = arb('1/4' if mode == 3 else '7/10')
            return arb(scale)*(x.sin_pi()+c*(mode*x).sin_pi())/(p+1)
        return self.Root.solve(col(one(j) for j in range(1, p+1)))

    def reference_residual(self, u, f):
        v = u+self.grad.transpose()*rowjet(self.grad*u, self.weights, None)
        for j in range(self.p):
            v[j, 0] -= f[j, 0]
        return v

    def raw(self, x):
        l = self.forms*x
        feature = col(v.tanh()-v for v in l.entries())
        return x-self.readout*feature+self.bare*rowjet(
            self.harmonic*x+self.local*feature, self.weights, None)

    def tangent(self, x, d):
        # A single Euclidean ball in trace coordinates. The derivative of
        # tanh(s)-s is -tanh(s)^2. Use a mean value bound for each strain.
        t = self.forms*x
        z = widen(t, [n*d for n in self.unit_norms])
        deriv = scale_rows(self.forms, [-v*v for v in (a.tanh() for a in z.entries())])
        grad = self.harmonic+self.local*deriv
        middle = self.harmonic*x+self.local*col(v.tanh()-v for v in t.entries())
        strain = widen(middle, [row_upper(row)*d for row in grad.tolist()])
        return self.eye-self.readout*deriv+self.bare*rowjet(strain, self.weights, grad)


def filtered_inverse(gram):
    """An isolated-eigenvalue check on the smaller symmetric Gram matrix."""
    from flint import acb_mat
    vals = acb_mat(gram).eig(algorithm='rump')
    assert all(v.imag.contains(0) for v in vals)
    roots = sorted((v.real for v in vals), key=lambda v: float(v.mid()))
    assert all(a < b for a,b in zip(roots,roots[1:]))
    # The spectrum is real. Evaluate the truncated reciprocal polynomial
    # on the Gram matrix. An ambiguous mode causes an assertion failure.
    n = gram.ncols()
    I = eye(n)
    inverse = arb_mat(n,n)
    edge = roots[-1]*arb('1e-20')
    retained = 0
    for i,s in enumerate(roots):
        if s > edge:
            term = I/s
            for j,t in enumerate(roots):
                if i!=j:
                    term = term*(gram-I*t)/(s-t)
            inverse += term
            retained += 1
        else:
            assert s < edge
    assert 0 < retained <= n
    return inverse, retained


def iqn(past, x, d, audit=None):
    """Check the cutoff before solving the Euclidean fit."""
    X = arb_mat([(x-s).entries() for s, _ in past]).transpose()
    V = arb_mat([(d-t).entries() for _, t in past]).transpose()
    W = V.transpose()
    tall = V.nrows() >= V.ncols()
    gram = W*V if tall else V*W
    # A strict sufficient test for retaining every singular mode at 1e-10.
    tau2 = arb('1e-20')*sum(t*t for t in V.entries())
    try:
        chol(gram-eye(gram.nrows())*tau2)
    except AssertionError:
        if audit is None:
            raise
        inverse, rank = filtered_inverse(gram)
        audit.append(rank)
        a = inverse*W*d if tall else W*inverse*d
    else:
        a = gram.solve(W*d) if tall else W*gram.solve(d)
    return X*a+(d-V*a)


def run(P, f, p, radius, tol, method, audit=None):
    x = col([0]*P.p)
    past = []
    w = arb('1/4')
    entry = None
    for k in range(121):
        r = P.raw(x)-f
        if norm(x-p) < radius and entry is None:
            entry = k
        if norm(r) < tol:
            return k, entry, x, "stop"
        assert norm(r) > tol
        if k == 120:
            return k, entry, x, "budget"
        d = P.C*r
        if method == 'raw':
            step = d
        elif method == 'fixed':
            step = d*w
        elif method == 'IQN':
            step = iqn(past, x, d, audit) if past else d*w
        elif method == 'Aitken':
            if past:
                v = past[-1][1]
                delta = d-v
                divisor = (delta.transpose()*delta)[0, 0]
                assert divisor > 0
                w = -w*(v.transpose()*delta)[0, 0]/divisor
            step = d*w
        else:
            raise ValueError(method)
        past = (past+[(x, d)])[-6:]
        x = x-step
        if norm(x) > 50*norm(f):
            return k+1, entry, x, "guard"
        assert norm(x) < 50*norm(f)


def verify(P, w, *, raw=True, audit=None):
    p = col(w["trace"])
    u = col(w["field"])
    x = col(u.entries()[:P.p])
    f = P.traction(w["scale"], w["mode"])
    err = norm(P.reference_residual(u, f))
    assert err < arb('1e-12')
    assert norm(x) > err
    tau = norm(f)/10**8
    # Ball large enough to contain every trace within 1% of the true trace.
    sep = norm(x-p)
    trace_lo = norm(x)-err
    trace_hi = norm(x)+err
    radius = (sep+err+trace_hi/100+tau).upper()
    T = P.eye-P.C*P.tangent(p, radius)*arb('1/4')
    test_norm(T.mid(), arb('67/100'))
    spread = frob_upper(T-T.mid())
    assert spread < arb('9/100')
    q = arb('76/100')
    defect = norm(P.C*(P.raw(p)-f))/4
    assert defect < (1-q)*radius
    # Strict test for a point in the ball with proxy residual at most tau.
    test_norm(P.C, arb(8))
    possible = (defect+2*tau)/(1-q)
    lo = (sep-err-possible)/trace_hi
    hi = (sep+err+possible)/trace_lo
    if raw:
        assert lo > 0
    bad = lo > arb('1/100')
    assert bad or hi < arb('1/100')
    low_point = (sep-err-defect/(1-q))/trace_hi
    high_point = (sep+err+defect/(1-q))/trace_lo
    assert low_point > lo and high_point < hi
    out = {}
    for method in ('fixed', 'Aitken', 'IQN'):
        k, entry, ret, status = run(P, f, p, radius, tau, method, audit)
        assert status == "stop" and entry is not None
        assert norm(ret-p) < radius and norm(ret-p) < possible
        out[method] = k
        if method == 'fixed':
            out['entry'] = entry
    if raw:
        k, _, _, status = run(P, f, p, radius, tau, 'raw')
        assert status in ('guard', 'budget')
        out['raw'] = k
        out['raw_status'] = status
    return out, [err, radius, spread, defect, possible, lo, hi, low_point, high_point], bad

def spectral(A):
    # Every retained midpoint bound came from Cholesky or Frobenius.
    B = A.mid()
    lo = arb(0)
    hi = frob_upper(B)
    for _ in range(12):
        m = (lo+hi)/2
        try:
            test_norm(B, m)
        except AssertionError:
            lo = m
        else:
            hi = m
    return (hi+frob_upper(A-B)).upper()


def row_pair(rows):
    """Operator norm of a two-row matrix."""
    R = arb_mat(rows)
    D = R*R.transpose()
    a, b, c = D[0, 0], D[0, 1], D[1, 1]
    gap = a-c
    disc = (gap*gap+4*b*b).nonnegative_part().sqrt()
    return ((a+c+disc)/2).nonnegative_part().sqrt().upper()


def stress_bound(B, w):
    diagonal = [t for t in w for _ in range(2)]
    S = scale_rows(B, diagonal)
    V = B.transpose()*S
    return spectral(V).sqrt().upper()



def schur_jet(P, u):
    """Trial-field Schur matrix and free lift, in reference coordinates."""
    D = P.grad
    p = P.p
    H = eye(D.ncols())+D.transpose()*rowjet(D*u, P.weights, D)
    X = arb_mat(H.tolist()[:p])
    Y = arb_mat(H.tolist()[p:])
    Z = -part(Y, p, D.ncols()).solve(part(Y, 0, p))
    S = part(X, 0, p)+part(X, p, D.ncols())*Z
    return S, P.harmonic+P.free*Z


def strain_box(P, u, L, a, r, beta):
    G = P.grad
    p = G*u
    w = P.area
    levels, slopes = [], []
    cost = []
    pp, GG, LL = p.tolist(), G.tolist(), L.tolist()
    for i in range(len(w)):
        j = 2*i
        aa = slice(j, j+2)
        c = norm(arb_mat(pp[aa])).upper()
        grad = row_pair(GG[aa])
        lip = row_pair(LL[aa])
        h = grad*a
        d = lip*r
        b = beta*(3*(2*c+h)*h+(3*(c+h)+d)*d)
        cost.append(w[i]*b*b)
        levels.append(c+h+d)
        slopes.append(grad)
    H = stress_bound(L, cost)
    largest = max((z+s*H*r).upper() for z, s in zip(levels, slopes, strict=True))
    M = 1+3*beta*largest*largest
    return H, M


def lifted_remainder(P, u, L, a, r, beta):
    H, M = strain_box(P, u, L, a, r, beta)
    t = (M-1)/(2*M.sqrt())
    return H*(1+t*t).sqrt()


def restart(P, w):
    """Bound one nonlinear response on every radius from zero to r."""
    p = col(w['trace'])
    f = P.traction(w['scale'], w['mode'])
    phi = col(t.tanh()-t for t in (P.forms*p).entries())
    trial = col(p.entries()+(P.B*phi).entries())
    u = trial-P.reference_residual(trial, f)*arb('3/4')
    x = col(u.entries()[:P.p])
    a = norm(P.reference_residual(u, f)).upper()
    r = (norm(x-p)+a+(norm(P.C*(P.raw(p)-f))/4+2*norm(f)/10**8)/arb('.24')).upper()
    T = P.tangent(p, arb(0))
    B = T.inv()
    halo = P.tangent(x, r+a)
    S, L = schur_jet(P, u)
    err = lifted_remainder(P, u, L, a, r, P.beta)
    gap = spectral(P.eye-B*S)
    area = spectral(B)*err
    g = spectral(B*(T-halo))
    assert g < arb('1/8') and gap+area < arb('15/64')
    assert norm(p) > r and r < arb('11/500')*(norm(p)-r)
    return r, g, gap, area, r/(norm(p)-r), a, spectral(B), err



def rounded(x, scale, up):
    """An integer bound, checked again against the ball without rounding."""
    y = x*scale
    k = int((y.upper().ceil() if up else y.lower().floor()).unique_fmpz())
    assert (y <= k if up else y >= k)
    return k


def enclosures(root):
    from hashlib import sha256

    source = (root / 'shear_weights.json').read_bytes()
    key = sha256(source).hexdigest()
    for i, data in enumerate(json.loads(source)):
        P = Certified(data)
        for j, checkpoint in enumerate(data['checkpoints']):
            counts, v, bad = verify(P, checkpoint)
            err, radius, spread, defect, delta, lo, hi, low, high = v
            y = dict(model=i, load=j, classification='excluded' if bad else 'within',
                     relative_lower_ppb=rounded(lo, 10**9, False),
                     relative_upper_ppb=rounded(hi, 10**9, True),
                     root_lower_ppb=rounded(low, 10**9, False),
                     root_upper_ppb=rounded(high, 10**9, True),
                     equilibrium_bound=rounded(err, 10**15, True),
                     radius_ceiling=rounded(radius, 10**9, True),
                     spread_bound_1e4=rounded(spread, 10**4, True),
                     defect_bound=rounded(defect, 10**15, True),
                     location_bound=rounded(delta, 10**12, True))
            # The correction bounds use only the fitted map, load and p.
            # The stored monolithic trial field is deliberately withheld.
            review = {k: checkpoint[k] for k in ('trace', 'scale', 'mode')}
            rad, g, bias, rem, ratio, a, bn, serr = restart(P, review)
            y.update(restart_radius=rounded(rad, 10**9, True),
                     relative_radius=rounded(ratio, 10**6, True),
                     derivative_bound=rounded(g, 10**5, True),
                     linear_gap=rounded(bias, 10**5, True),
                     nonlinear_gap=rounded(rem, 10**5, True),
                     corrected_bound=rounded(a, 10**9, True),
                     inverse_bound=rounded(bn, 10**5, True),
                     schur_remainder=rounded(serr, 10**5, True))
            y.update(counts)
            y['weights_sha256'] = key
            yield y


def main():
    from argparse import ArgumentParser
    from collections import Counter
    from csv import DictWriter
    from io import StringIO

    if not __debug__:
        raise RuntimeError('Run without -O to enforce all interval checks')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, default=896)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    ctx.prec = args.bits
    data = Path(__file__).resolve().parent/'data'
    results = list(enclosures(data))
    assert len(results) == 60
    target = data/'confirmed.csv'
    text = StringIO()
    writer = DictWriter(text, fieldnames=results[0].keys(), lineterminator='\n')
    writer.writeheader()
    writer.writerows(results)
    if args.write:
        target.write_bytes(text.getvalue().encode('ascii'))
    if target.read_text(encoding='ascii') != text.getvalue():
        raise ValueError(f'{target} differs from the recomputed enclosures')
    print(f'Validated {len(results)} cases at {ctx.prec} bits.')
    for name in ['classification', 'raw_status']:
        print(name, dict(Counter(row[name] for row in results)))


if __name__ == '__main__':
    main()
