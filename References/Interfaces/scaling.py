"""Reassemble reflected triangles and grounded networks, then compare full BDDC spectra."""
import argparse
import csv
import io
from pathlib import Path

import numpy as np
import sympy as sp
from scipy import sparse
from scipy.sparse.linalg import splu
from scipy.linalg import eigvalsh, eigh, solve
from mesh import square

HERE = Path(__file__).resolve().parent
LOW, HIGH = .25, 16.
ROBUST = 2/3


def check(x, y):
    np.testing.assert_allclose(x, y, atol=3e-10, rtol=3e-10)


def schur(a, sign):
    """Independent P1 quadrature, doubled on both sides to match the Lean convention."""
    n, _, _ = a.shape
    xy, tri, _, _, uniform = square(n, sign)
    geom = np.concatenate((np.ones((*tri.shape, 1)), xy[tri]), axis=2)
    grad = np.linalg.inv(geom)[:, 1:, :]
    coef = a.transpose(2, 0, 1).ravel()
    elem = (coef*np.abs(np.linalg.det(geom)))[:, None, None] * (grad.transpose(0, 2, 1) @ grad)
    ij = (np.repeat(tri, 3, axis=1).ravel(), np.tile(tri, (1, 3)).ravel())
    K = sparse.coo_matrix((elem.ravel(), ij), shape=(len(xy),)*2).tocsc()
    m = n+1
    K = K[:n*m, :n*m]
    lift = np.vstack([np.eye(m), -splu(K[m:, m:]).solve(K[m:, :m].toarray())])
    F = K @ lift
    check(F[m:], 0)
    S = F[:m]
    check(S, S.T)
    if np.all(a == a.flat[0]):
        check(S, 2*a.flat[0]*uniform)
    return (S+S.T)/2


class Pair:
    """Compare the partially assembled solve with a smaller jump eigenproblem."""
    def __init__(self, A, B, dual):
        self.A, self.B, self.dual = A, B, list(dual)
        m = len(A)
        S = A+B
        self.L = np.linalg.cholesky(S)
        k = len(dual)
        eye = np.eye(m+k)
        X, Y = eye[:m], eye[:m].copy()
        Y[dual] = eye[m:]
        self.X, self.Y = X, Y
        self.H = X.T@A@X + Y.T@B@Y
        # Minimize with a prescribed jump before restricting to the free coordinates.
        W = solve(S, B, assume_a="pos")
        J = W.T@A@W + (W-np.eye(m)).T@B@(W-np.eye(m))
        check(J, B-B@W)
        part = np.ix_(dual, dual)
        self.a, self.b, self.j = A[part], B[part], J[part]
        assert min(eigvalsh(self.j)) > 0
        assert min(eigvalsh(self.a+self.b, self.j)) >= 4-1e-9

    def matrix_peak(self, W):
        """Apply x - W(x-y) only to dual rows. No primal value is changed."""
        E = self.X.copy()
        E[self.dual] -= W @ (self.X-self.Y)[self.dual]
        C = self.L.T @ E
        values = eigvalsh(C @ solve(self.H, C.T, assume_a="pos"))
        R = W-np.eye(len(W))
        M = W.T @ self.a @ W + R.T @ self.b @ R
        check(values[0], 1.)
        check(values[-1], eigvalsh(M, self.j)[-1])
        return float(values[-1])

    def deluxe(self):
        W = solve(self.a+self.b, self.b, assume_a="pos")
        check((self.a+self.b) @ W, self.b)
        return W, self.matrix_peak(W)

    def spectrum(self, t):
        E = t*self.X + (1-t)*self.Y
        C = self.L.T@E
        values = eigvalsh(C@solve(self.H, C.T, assume_a="pos"))
        check(values[0], 1)
        return values

    def peak(self, t):
        vals, vecs = eigh((1-t)**2*self.a+t*t*self.b, self.j)
        d = vecs[:, -1]
        slope = d@(t*self.b-(1-t)*self.a)@d
        return vals[-1], slope, d

    def test(self, t):
        v = self.spectrum(t)
        q = self.peak(t)[0]
        check(v[-1], q)
        return float(q)

    def optimum(self):
        lo, hi = 0., 1.
        for _ in range(48):
            t = (lo+hi)/2
            if self.peak(t)[1] < 0:
                lo = t
            else:
                hi = t
        t = (lo+hi)/2
        c = self.test(t)
        for s in [0., .25, .5, ROBUST, .9, 1.]:
            assert self.test(s) >= c*(1+(s-t)**2/(t*(1-t)))-2e-9
        return t, c


def gain(r, t):
    return (1+r)*(t*t/r+(1-t)**2)


def graded(n):
    i, j, k = np.indices((n, n, 2))
    b = np.exp2(((5*i+3*j+7*k) % 9)-4.)
    ratio = np.where((i+2*j+5*k) % 7 < 2, LOW, HIGH)
    return ratio*b, b


def tested_grids():
    for n in (2, 3, 4, 8, 16, 32, 64):
        a, b = graded(n)
        B = schur(b, 1)
        d = np.arange(1, n)
        for regime, coef in [("lower", LOW*b), ("upper", HIGH*b), ("mixed", a)]:
            A = schur(coef, -1)
            ev = eigvalsh(A, B)
            assert LOW-1e-9 < ev[0] <= ev[-1] < HIGH+1e-9
            pair = Pair(A, B, d)
            t, c = pair.optimum()
            fixed = pair.test(ROBUST)
            equal = pair.test(.5)
            assert c <= fixed+1e-9 and fixed <= 85/36+1e-9
            if regime != "mixed":
                r = LOW if regime == "lower" else HIGH
                check([t, c, fixed], [r/(1+r), 1, 85/36])
                check(pair.spectrum(ROBUST), np.r_[1, 1, np.full(n-1, 85/36)])
            yield regime, n, t, c, fixed, equal


def patch(hard):
    m = np.full((3, 3, 2), LOW if hard else HIGH)
    m[0, 1] = HIGH if hard else LOW
    return m


def exact_p1(a):
    """Rational leg assembly with grounded vertices still present in the incidence matrix."""
    K = sp.zeros(16)
    for i in range(3):
        for j in range(3):
            o = 4*i+j
            for k, u in enumerate((o, o+5)):
                for v in (o+1, o+4):
                    d = sp.eye(16)[:, u]-sp.eye(16)[:, v]
                    K += sp.Rational(float(a[i, j, k]))*d*d.T
    return K[:4, :4]-K[:4, 4:12]*K[4:12, 4:12].inv()*K[4:12, :4]


def modes(hard):
    """Two parity channels with an exact crossing and a stationary linear combination."""
    a = patch(hard)
    b = np.ones_like(a)
    A, B = exact_p1(a), exact_p1(b)
    J = B-B*(A+B).inv()*B
    pair = Pair(schur(a, -1), schur(b, 1), [1, 2])
    check(np.array(A, float), pair.A)
    check(np.array(B, float), pair.B)
    check(np.array(J[1:3, 1:3], float), pair.j)
    U = sp.Matrix([[0, 1, 1, 0], [0, 1, -1, 0]])
    mats = [U*M*U.T for M in (A, B, J)]
    assert all(M.is_diagonal() and min(M.diagonal()) > 0 for M in mats)
    x, y, j = (M.diagonal() for M in mats)
    u, v = ([z[i]/j[i] for i in range(2)] for z in (x, y))
    ratio = -(u[0]-u[1])/(v[0]-v[1])
    assert ratio > 0
    odds = sp.sqrt(ratio)
    t = odds/(1+odds)
    q = [sp.cancel((u[i]+v[i]*ratio)/(1+odds)**2) for i in range(2)]
    assert sp.simplify(q[0]-q[1]) == 0
    slope = [odds*y[i]-x[i] for i in range(2)]
    assert slope[0]*slope[1] < 0
    mix = sp.cancel(-slope[0]/slope[1])
    # d = even + sqrt(mix) odd. Test stationarity and equality without rounding.
    assert mix > 0 and sp.simplify(slope[0]+mix*slope[1]) == 0
    da, db, dj = [z[0]+mix*z[1] for z in (x, y, j)]
    assert sp.simplify(da*db-q[0]*(da+db)*dj) == 0
    check(pair.optimum(), [float(t), float(q[0])])
    compressed = np.sqrt(float(x[0]*x[1]/(y[0]*y[1])))
    naive = compressed/(1+compressed)
    assert pair.test(naive) > float(q[0])+1e-6
    return (float(t), float(q[0]), pair.test(ROBUST), naive, pair.test(naive),
            float(sp.sqrt(mix))), list(zip(x, y, j))


def wire(w):
    A = np.array([[4, 0, -w], [0, 4, 0], [-w, 0, 5]], float)
    B = np.diag([4., 1., 1.])
    return Pair(A, B, [0, 1])


def twin(p, i):
    # Order the two jump coordinates first and the two primal coordinates last.
    d = .5/(p+1)
    A = np.diag([p, 1, p+d, d])
    B = np.diag([1, p, d, p+d])
    if i:
        A[0, 2] = A[2, 0] = -p
    else:
        B[1, 3] = B[3, 1] = -p
    return Pair(A, B, [0, 1])


def network_checks():
    s = 1/(1+np.sqrt(7/20))
    bound = gain(1, s)
    check(bound, .9*gain(4, s))
    for w in np.linspace(0, 4, 81):
        pair = wire(w)
        t, c = pair.optimum()
        check(pair.j, np.diag([4*(24-w*w)/(48-w*w), .8]))
        assert pair.test(s)/c <= bound+1e-10
        if w == 0 or w == 4:
            check([t, c], [2/3, 10/9] if w == 0 else [.5, 2])
            check(pair.test(s)/c, bound)
    for p in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        left, right = (twin(p, i) for i in (True, False))
        for M, N in [(left.A, right.A), (left.B, right.B)]:
            check(M[:2, :2], N[:2, :2])
            check(M[2:, 2:], N[2:, 2:])
        for i, pair in enumerate((left, right)):
            t = (p if not i else 1)/(p+1)
            check(pair.optimum(), [t, p+1])
            check(pair.deluxe()[1], p+1)
            check(pair.test(.5)/(p+1), (p+1)**2/(4*p))
        for t in np.linspace(0, 1, 25):
            factor = max(left.test(t), right.test(t))/(p+1)
            check(factor, max(gain(p, t), gain(p, 1-t)))
        yield p, round(left.test(.5), 6), round(left.test(p/(p+1)), 6), f"{(p+1)**2/(4*p):.10f}"


def link_formula(p, q, r):
    """Independent links. q and r denote off-diagonal magnitudes."""
    def height(x):
        k = p - x*x / (p+1/(p+1))
        return p*(1+1/k)/(p+1)
    a, b = height(q), height(r)
    U, V = p*a-b, p*b-a
    if p*p*V <= U:
        t = p/(p+1)
    elif p*p*U <= V:
        t = 1/(p+1)
    else:
        z = np.sqrt(U/V)
        t = z/(1+z)
    return t, max(a,b), max(a*gain(p,t), b*gain(p,1-t))


def independent_links():
    """Two-dimensional array of parameters. Each entry uses a new assembled solve."""
    p = 4.
    for i in range(41):
        for j in range(41):
            q, r = j/10, i/10
            d = 1/(2*(p+1))
            A = np.diag([p, 1., p+d, d])
            B = np.diag([1., p, d, p+d])
            A[0,2] = A[2,0] = -q
            B[1,3] = B[3,1] = -r
            pair = Pair(A,B,[0,1])
            t, best, scalar = link_formula(p,q,r)
            check(pair.test(t),scalar)
            W, cost = pair.deluxe()
            check(W,np.diag([.2,.8]))
            check(cost,best)
            check(pair.test(.5),25/16*best)
            if i % 5 == j % 5 == 0 or i == j:
                check(pair.optimum(),[t,scalar])
            if i == j:
                check([t,scalar/best],[.5,25/16])
            yield q,r,t,best,scalar,scalar/best


def matrix_checks():
    # Same visible blocks for all 81 pairs. Vary only the off-diagonal couplings.
    p = 4.
    off, on = twin(p, False), twin(p, True)
    for share in np.linspace(0, 1, 81):
        A = (1-share)*off.A + share*on.A
        B = (1-share)*off.B + share*on.B
        pair = Pair(A, B, [0, 1])
        W, best = pair.deluxe()
        check(W, np.diag([.2, .8]))
        t, scalar = pair.optimum()
        equal = pair.test(.5)
        check([t, best, scalar], link_formula(p, p*share, p*(1-share)))
        check(pair.matrix_peak((1-t)*np.eye(2)), scalar)
        # Eliminate the common primal value in each independent branch.
        def height(z):
            k = p - (p*z)**2 / (p+1/(p+1))
            return p/(p+1)*(1+1/k)
        a, b = height(share), height(1-share)
        check(best, max(a,b))
        check(scalar, max(a*gain(p,t),b*gain(p,1-t)))
        check(equal/best, 25/16)
        assert best-1e-9 <= scalar <= equal+1e-9
        if share in (0, 1):
            check([best, scalar], [5., 5.])
        if share == .5:
            check([t, scalar], [.5, equal])
        yield share, t, best, scalar, equal, scalar/best


def dense_checks():
    # Real SPD pairs, with nonsymmetric corrections and noncommuting restrictions.
    rng = np.random.default_rng(1719)
    for m in (3, 5, 8, 13):
        for _ in range(16):
            X, Y = rng.normal(size=(2, m, m))
            pair = Pair(X.T@X+np.eye(m), Y.T@Y+np.eye(m), list(range(1, m)))
            W, best = pair.deluxe()
            assert np.linalg.norm(W-W.T) > 1e-9
            a, b = pair.a, pair.b
            l, u = eigvalsh(a, b)[[0, -1]]
            t = np.sqrt(l*u)/(1+np.sqrt(l*u))
            check(gain(l,t), gain(u,t))
            assert pair.test(t) <= gain(l,t)*best+1e-9
            for _ in range(3):
                F = rng.normal(size=W.shape)
                def cost(R):
                    Q = R-np.eye(m-1)
                    return R.T@a@R + Q.T@b@Q
                check(cost(F)-cost(W), (F-W).T@(a+b)@(F-W))
                assert pair.matrix_peak(F) >= best-1e-9


def diagonal_study():
    # Check 1,681 matrices and two one-dimensional slices.
    B = np.array([[.5,.25,1.],[.25,.5,1.],[1.,1.,14.]])
    A = np.diag([1.,1.,28.])-B
    assert all(eigvalsh(M)[0] > 0 for M in [A,B])
    pair = Pair(A,B,[0,1])
    check(pair.j, np.array([[17.,-4.],[-4.,17.]])/112)
    for s in np.linspace(0.,1.,41):
        for t in np.linspace(0.,1.,41):
            k = pair.matrix_peak(np.diag([s,t]))
            floor = 1.75 + 56/15*((s-.625)**2+(t-.625)**2)
            assert k >= floor-1e-10
            if s == t == .625:
                check(k, 1.75)
    for i in range(181):
        s = .49+.27*i/180
        same = (3/16+(s-.75)**2)*112/13
        opposite = (3/16+(s-.25)**2)*112/21
        peak = pair.matrix_peak(s*np.eye(2))
        check(peak, max(same,opposite))
        theta = np.deg2rad(i)
        d = np.array([np.cos(theta),np.sin(theta)])
        axis = i % 90 == 0
        if axis:
            d = np.rint(d)
        # For a zero component the feasible image lies on a coordinate axis.
        w = np.where(d == 0, 0., pair.b@d)
        val = (w@pair.a@w+(w-d)@pair.b@(w-d))/(d@pair.j@d)
        limit = 21/(17-4*np.sin(2*theta))
        check(val, 28/17 if axis else limit)
        assert val <= 28/17+1e-10
        yield s,same,opposite,peak,i,val,limit


def encode(header, rows):
    stream = io.StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(header.split())
    for row in rows:
        writer.writerow(f"{x:.8f}" if isinstance(x, (float, np.floating)) else x for x in row)
    return stream.getvalue()


def tables():
    dense_checks()
    tests = []
    modes_exact = []
    for flag, name in [(False, "soft"), (True, "hard")]:
        result, channels = modes(flag)
        tests.append([name, *result])
        for key, coeff in zip(("even", "odd"), channels):
            modes_exact.append([name, key, *coeff])
    return {
        "contrast": encode("field n optimal_weight optimum robust equal", tested_grids()),
        "patches": encode("patch optimal_weight optimum robust compressed_weight compressed odd_amplitude", tests),
        "parity": encode("patch mode left_energy right_energy parallel_energy", modes_exact),
        "gap": encode("weight same opposite peak angle directional limit", diagonal_study()),
        "links": encode("left right left_weight deluxe scalar relative", independent_links()),
        "corrections": encode("share left_weight deluxe scalar equal relative", matrix_checks()),
        "penalty": encode("contrast equal informed ratio", network_checks()),
    }


def verify(write=False):
    for name, data in tables().items():
        dest = HERE/(name+".csv")
        if write:
            dest.write_bytes(data.encode())
        assert dest.read_text(encoding="utf8") == data, name
    print("21 coefficient pairs, two exact crossing tests, 81 conductances and nine twin pairs passed.")
    print("1,681 diagonal pairs and 181 directional tests passed.")
    print("1,681 link pairs, 81 coupling shares and 64 dense pairs with 192 matrix competitors passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    verify(parser.parse_args().write)
