"""Reassemble reflected triangles and grounded networks, then compare full BDDC spectra."""
import argparse
import csv
import io
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp
from scipy import sparse
from scipy.optimize import lsq_linear
from scipy.sparse.linalg import splu
from scipy.linalg import eigvalsh, eigh, solve
from balance import design_tables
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


def diagonal_pair():
    B = np.array([[.5,.25,1.],[.25,.5,1.],[1.,1.,14.]])
    A = np.diag([1.,1.,28.])-B
    assert all(eigvalsh(M)[0] > 0 for M in [A,B])
    pair = Pair(A,B,[0,1])
    check(pair.j, np.array([[17.,-4.],[-4.,17.]])/112)
    return pair


def diagonal_study():
    # Check 1,681 matrices and two one-dimensional slices.
    pair = diagonal_pair()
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


def bounded_formula(h):
    """Fixed and directional optima, followed by the extreme maximizing ratios."""
    a = 4*h
    if a <= .5:
        c = 7*(3+(1-a)**2)/13
        return c, c, .5 if a == .5 else 1., 1.
    if a >= 16/17:
        return 7/4, 28/17, 0., 0.
    # The larger root of the tangency equation on the one-active-bound branch.
    L = 119+17*a*a-8*a
    z = (L+np.sqrt(L**2-156*(84+21*a*a)))/78
    ratio = (4*z-7*a)/(17*z-21-7*a*a)
    assert 0 < ratio < a and 28/17 < z < 7/4
    return 7/4, z, ratio, ratio


def direction_solver(pair):
    """Return the original residual solver with the Cholesky factors cached."""
    LA, LB = (np.linalg.cholesky(M).T[:, :2] for M in (pair.A, pair.B))

    def refit(h, d):
        # Minimize the original energy by bounded least squares. This also
        # handles a zero jump component without division by that component.
        T = np.vstack([LA, LB])*d
        rhs = np.r_[np.zeros(3), LB@d]
        if h is None:
            w, _, rank, _ = np.linalg.lstsq(T, rhs, rcond=None)
            assert rank == np.count_nonzero(d)
        elif h == 0:
            w = np.array([.5, .5])
        else:
            sol = lsq_linear(T, rhs, bounds=(.5-h, .5+h), method="bvls", tol=1e-13)
            assert sol.success
            w = sol.x
        assert h is None or np.max(abs(w-.5)) <= h+1e-12
        e = T@w-rhs
        return (e@e)/(d@pair.j@d)

    return refit


def bounded_study():
    """Use the original three-coordinate forms to check the box-constrained formulas."""
    pair = diagonal_pair()
    refit = direction_solver(pair)
    # Two-sided probes near both thresholds, in addition to a uniform grid.
    for a in [*np.linspace(0, 2, 33), .499, .501, 16/17-.001, 16/17, 16/17+.001]:
        h = a/4
        c, z, lo, hi = bounded_formula(h)
        grid = np.linspace(.5-h, .5+h, 9)
        for s in grid:
            for t in grid:
                assert pair.matrix_peak(np.diag([s, t])) >= c-1e-10
        for r in np.linspace(-1, 1, 65):
            m = 21*(1+r*r)+7*(max(abs(r)-a, 0)**2+max(1-a*abs(r), 0)**2)
            for d in (np.array([1., r]), np.array([r, 1.])):
                val = refit(h, d)
                check(val, m/(17*(1+r*r)-8*r))
                assert val <= z+1e-10
                if lo <= r <= hi:
                    check(val, z)

    # Exact grid indices 272 and 512 select 1/8 and 4/17 respectively.
    # The two endpoints encode the entire set of maximizers at the first tie.
    for i in range(1089):
        h = i/2176
        c, z, lo, hi = bounded_formula(h)
        weight = .5+min(h, .125)
        check(pair.matrix_peak(weight*np.eye(2)), c)
        for ratio in {lo, hi}:
            check(refit(h, np.array([1., ratio])), z)
        yield h, weight, c, z, lo, hi


# The smaller positive solution of 2*a^2-17*a+2=0, divided by four.
SWITCH = (17-np.sqrt(273))/16
SLOPES = (1., .5, .25)
WIDTHS = (0., 1/17, .5, 2.)
EXCESS_COLUMNS = ("parameter h0 h1_17 h1_2 h2 r1 r1_2 r1_4 "
                  "supremum attained maximizing_min maximizing_max")


def excess_value(h, r):
    """Cost of restricting the weights, relative to the unrestricted directional fit."""
    if r == 0:
        return 0.
    a = 4*h
    return 7*(max(0., r-a)**2+max(0., 1-a*r)**2)/(17*(1+r*r)-8*r)


def excess_peak(h):
    """Supremum and endpoints of the maximizing set in the ordered ratio chart."""
    a = 4*h
    if h <= SWITCH:
        return 7*(1-a)**2/13, 1, a if h == SWITCH else 1., 1.
    if h < 1/17:
        r = (4-17*a)/(17-4*a)
        assert 0 < r < a
        return 7*(17-8*a+17*a*a)/273, 1, r, r
    # No direction attains this supremum. Empty endpoint fields are intentional.
    return 7/17, 0, None, None


def excess_study():
    """Check both fits against the original three-coordinate residual problem."""
    refit = direction_solver(diagonal_pair())

    def trial(h, r):
        d = np.array([1., r])
        actual = refit(h, d)-refit(None, d)
        expected = excess_value(h, r)
        assert np.isfinite(actual) and abs(actual-expected) < 2e-11
        assert 0 <= expected <= excess_peak(h)[0]+2e-12
        return expected

    # Nonzero powers of two make the distinction between the exact axis
    # and the nearby limit observable without relying on a screen pixel.
    for h in WIDTHS:
        assert trial(h, 0.) == 0.
        for k in range(4, 41, 4):
            v = trial(h, 2.**(-k))
        assert abs(v-7/17) < 1e-10

    # The same abscissa indexes the slope scans (h columns) and width scans
    # (r columns). Include the algebraic breakpoint and the exact plateau start.
    for t in sorted([i/544 for i in range(545)]+[SWITCH]):
        left = [trial(h, t) for h in WIDTHS]
        right = [trial(t, r) for r in SLOPES]
        peak, attained, lo, hi = excess_peak(t)
        if attained:
            assert peak > 7/17
            for r in {lo, hi}:
                check(trial(t, r), peak)
        else:
            assert all(v < peak for v in right)
        if t == SWITCH:
            for r in np.linspace(lo, hi, 33):
                check(trial(t, r), peak)
        yield t, *left, *right, peak, attained, lo, hi


LAYER_COLUMNS = ("rescaled_ratio excess_quarter excess_half excess_one excess_limit "
                 "scaled_one scaled_two scaled_four scaled_limit")


def layer_study():
    """Resolve the thin active region, retaining the exact axis value."""
    refit = direction_solver(diagonal_pair())

    def test(h, t):
        r = t/(4*h)
        d = np.array([1., r])
        actual = refit(h, d)-refit(None, d)
        val = excess_value(h, r)
        assert np.isfinite(actual) and abs(actual-val) < 2e-11
        profile = 7*(1-t)**2/17 if t else 0.
        denom = 17*(1+r*r)-8*r
        # Direct subtraction loses digits as the two profiles coalesce.
        scaled = 7*t*(1-t)**2*(8-17*r)/(68*denom)
        assert abs(h*(actual-profile)-scaled) < h*2e-11
        if h >= 1:
            limit = 14*t*(1-t)**2/289
            assert 0 <= scaled <= limit+1e-15 and limit <= 56/7803+1e-15
            residual = 7*t*(1-t)**2*r*(225+136*r)/(1156*denom)
            assert abs(limit-scaled-residual) < 1e-15
        return val, scaled

    # Resolve the limiting maximum along the fixed rescaled ratio 1/3.
    previous = 0.
    for k in range(21):
        _, current = test(2.**k, 1/3)
        assert previous < current < 56/7803
        previous = current
    assert 56/7803-current < 1e-8
    for i in range(601):
        t = i/600
        results = [test(h, t) for h in (.25, .5, 1., 2., 4.)]
        yield (t, *(x[0] for x in results[:3]), 7*(1-t)**2/17 if t else 0.,
               *(x[1] for x in results[2:]), 14*t*(1-t)**2/289)


FINITE_COLUMNS = "half_width peak_ratio scaled_shift peak_discrepancy"


def finite_study():
    """Locate the maximum at finite width by rational bisection in t."""
    refit = direction_solver(diagonal_pair())
    t, w = sp.symbols("t w")
    r = w*t
    D = 17*(1+r**2)-8*r
    profile = 7*t*(1-t)**2*(8-17*r)/(68*D)
    # Half of the stationary polynomial after removing the endpoint factor.
    polynomial = 289*t**4*w**3-272*t**3*w**2+642*t**2*w-289*t*w-204*t+68
    assert sp.cancel(34*D**2*sp.diff(profile,t)-7*(1-t)*polynomial) == 0
    center = {w:0, t:sp.Rational(1,3)}
    # w=1/(4h). The first displacement is minus one quarter of dt/dw.
    assert polynomial.subs(center) == 0
    slope = (sp.diff(polynomial,w)/(4*sp.diff(polynomial,t))).subs(center)
    assert slope == sp.Rational(25,816)

    # Each octave includes 64 equal subintervals. The figure stops at 32
    # so that the finite values remain visibly separate from their limits.
    for i in range(513):
        j, k = divmod(i,64)
        h = Fraction(2**j*(64+k),64)
        u = 1/(4*h)
        lo, hi = Fraction(0), Fraction(1,3)
        for _ in range(64):
            x = (lo+hi)/2
            y = u*x
            p = ((289*y-272)*y+642)*y*x-289*y-204*x+68
            if p > 0:
                lo = x
            else:
                hi = x
        assert 0 < lo < hi < Fraction(1,3)
        x = (lo+hi)/2
        y = u*x
        shift = h*(Fraction(1,3)-x)
        peak = 7*x*(1-x)**2*(8-17*y)/(68*(17*(1+y*y)-8*y))
        # Assemble the two local objectives at the candidate and on each
        # side. These are numerical checks, separate from the extremum proof.
        for offset in [-.01, 0., .01]:
            z = float(x)+offset
            d = np.array([1., float(u)*z])
            val = refit(float(h), d)-refit(None, d)
            observed = float(h)*(val-7*(1-z)**2/17)
            if offset:
                assert observed < float(peak)
            else:
                assert abs(observed-float(peak)) < 2e-11*float(h)
        yield tuple(map(float,(h,x,shift,peak)))


PHASE_COLUMNS = ("coupling primal_stiffness fixed_threshold fitted_threshold "
                 "fixed_value fitted_value gap assembled_peak axis_fit equal_fit")
PRIMAL_COLUMNS = "ratio below tie above wide_tie"
STIFFNESSES = (17, Fraction(56,3), 20, 22, 24, Fraction(80,3), 28, 31, 35, 40, 48)


def primal_pair(b):
    """Vary the shared primal stiffness, leaving both dual blocks fixed."""
    assert 0 < b < .5
    tau = 16*(1+b)/(3*b)
    B = np.array([[.5,.25,1.],[.25,.5,1.],[1.,1.,tau/2]])
    A = np.diag([1.,1.,tau])-B
    assert tau > 16 and min(eigvalsh(A)[0],eigvalsh(B)[0]) > 0
    pair = Pair(A,B,[0,1])
    check(pair.j, (3/16)*np.eye(2)-np.ones((2,2))/tau)
    check(pair.j, 3*np.array([[1.,-b],[-b,1.]])/(16*(1+b)))
    return tau,pair


def phase_study():
    """Compare the two saturation thresholds with spectra and local fits."""
    # Include both transition values and the marked stiffnesses exactly.
    grid = {Fraction(i,1000) for i in range(50,481)}
    grid.update(Fraction(16,3*t-16) for t in STIFFNESSES)
    for key in sorted(grid):
        b = float(key)
        tau,pair = primal_pair(b)
        offset = 4*b/(1+np.sqrt(1-4*b*b)) if b < .4 else 1.
        low,high = offset/4,min(b,.25)
        fixed = (1+b)*(3+(1-offset)**2)/(3*(1-b))
        fitted = (1+b)*max(4.,3/(1-b))/3
        gap = (1+b)*(offset**2 if b <= .25 else (1-offset)**2/(1-b))/3
        check(fixed-fitted,gap)
        assert (gap > 0) == (low < high) == (b < .4)
        if key == Fraction(1,4):
            check([gap,fixed/fitted],[5*(4-2*np.sqrt(3))**2/12,8-4*np.sqrt(3)])

        # The assembled scalar optimum comes from a spectral bisection.
        # The complementary diagonal correction has entries 1-left.
        left,assembled = pair.optimum()
        check([1-left,assembled],[.5+low,fixed])
        check(pair.matrix_peak((.5+low)*np.eye(2)),fixed)
        refit = direction_solver(pair)
        axis, equal = np.array([1.,0.]), np.ones(2)
        axis_fit, equal_fit = refit(.25,axis), refit(.25,equal)
        check(max(axis_fit,equal_fit),fitted)
        check(refit(low,equal),fixed)
        check(refit(high,axis if b <= .25 else equal),fitted)

        if low < high:
            # At the midpoint the active ray is strictly inside the first arc.
            h = (low+high)/2
            a = 4*h
            vals,vecs = eigh(np.array([[4.,-a],[-a,3+a*a]]),
                             np.array([[1.,-b],[-b,1.]]))
            ratio = vecs[1,-1]/vecs[0,-1]
            assert 0 < ratio < a
            interior = refit(h,np.array([1.,ratio]))
            check(interior,(1+b)*vals[-1]/3)
            assert fitted < interior < fixed
        measured = [f"{v:.9f}" for v in (assembled,axis_fit,equal_fit)]
        yield b,tau,low,high,fixed,fitted,gap,*measured


def primal_study():
    """Normalize the fitted quotient by its value on the first axis."""
    cases = [(.20,.25),(.25,.25),(.30,.25),(.25,.50)]
    solvers = [direction_solver(primal_pair(b)[1]) for b,_ in cases]
    for j in range(401):
        r = j/400
        values = []
        for (b,h),refit in zip(cases,solvers,strict=True):
            a = 4*h
            val = (3*(1+r*r)+max(0.,1-a*r)**2)/(4*(1+r*r-2*b*r))
            measured = refit(h,np.array([1.,r]))
            check(val*4*(1+b)/3,measured)
            values.append(val)
        yield r,*values


FAN_COLUMNS = "half_width coupling_010 coupling_030 coupling_060 coupling_070 ratio_at_quarter"
FAN_RATIOS = (.1,.3,.6,.7)


def fan_study():
    """Continue maximizing directions to a common parameter pair."""
    a,r,v,b = sp.symbols("a r v b")
    n = a*(1-r**2)+(1-a*a)*r
    L = 4-(3+a*a)*r**2
    arc = 4-2*a*v+(3+a*a)*v**2
    residual = L*(1+v**2)-2*n*v-(1-r**2)*arc
    assert sp.expand(residual-(1-a*a)*(v-r)**2) == 0
    outer = (a-r)*((v-a)*(1-r*v)+(v-r)*(1-a*v))
    assert sp.expand(residual-(1-r**2)*(v-a)**2-outer) == 0
    contact = (4*b-a)+(a*a-1)*r+(a-(3+a*a)*b)*r**2
    quarter = (1-a)*(1-(1+a)*r-(3-a)*r**2/4)
    assert sp.expand(contact.subs(b,sp.Rational(1,4))-quarter) == 0

    for j in range(141):
        h = (360+j)/2000
        a = 4*h
        couplings = []
        for r in FAN_RATIOS:
            n = a*(1-r*r)+(1-a*a)*r
            L = 4-(3+a*a)*r*r
            couplings.append(n/L)
        # Keep the incoming ratio on the fixed-coupling path at its endpoint.
        # The whole tie set at that point is drawn separately.
        fixed = 2/(np.sqrt(a*a+a+4)+1+a)
        for b,r in zip(couplings+[.25],(*FAN_RATIOS,fixed),strict=True):
            _,pair = primal_pair(b)
            value = direction_solver(pair)(h,np.array([1.,r]))
            modes,vec = eigh(np.array([[4.,-a],[-a,3+a*a]]),np.array([[1.,-b],[-b,1.]]))
            check(value,(1+b)*modes[-1]/3)
            check(modes[-1],(4-(3+a*a)*r*r)/(1-r*r))
            if j < 140:
                assert a < 4*b and b*(4+a*a) < 2*a
                assert modes[0] < modes[1]
                check(vec[1,-1]/vec[0,-1],r)
            else:
                check([b,*modes],[.25,4.,4.])
        yield h,*couplings,fixed


MIXED_COLUMNS = "offset aligned opposed mixture probability optimal_offset optimized single"


def mixed_study():
    """Fit two normalized jumps with independent diagonal weights."""
    pair = diagonal_pair()
    LA,LB = (np.linalg.cholesky(M).T[:, :2] for M in (pair.A,pair.B))

    def task(d):
        norm = np.sqrt(d@pair.j@d)
        return np.vstack([LA,LB])*d/norm, np.r_[np.zeros(3),LB@d]/norm

    P,y = task(np.array([1.,1.]))
    N,v = task(np.array([1.,-1.]))
    single = direction_solver(pair)(.25,np.array([1.,0.]))
    check(single,28/17)
    check(pair.matrix_peak(.625*np.eye(2)),7/4)
    for j in range(401):
        u,p = (j-200)/200,j/400
        w = np.full(2,.5+u/4)
        plus,minus = (7/13)*(3+(1-u)**2),(3+(1+u)**2)/3
        mix = (13*plus+7*minus)/20
        ep,en = P@w-y,N@w-v
        check([ep@ep,en@en],[plus,minus])
        check(mix,7/4+7/15*(u-.5)**2)
        # Scale the residuals before stacking. Each task has its own
        # denominator. The box is imposed on the two physical weights.
        S = np.vstack([np.sqrt(p)*P,np.sqrt(1-p)*N])
        rhs = np.r_[np.sqrt(p)*y,np.sqrt(1-p)*v]
        fit = lsq_linear(S,rhs,bounds=(.25,.75),method="bvls",tol=1e-13)
        assert fit.success
        alpha,beta = 7*p/13,(1-p)/3
        optimum = (alpha-beta)/(alpha+beta)
        cost = 3*(alpha+beta)+4*alpha*beta/(alpha+beta)
        check(fit.x,np.full(2,.5+optimum/4))
        check(2*fit.cost,cost)
        check(cost,7/4-(alpha+beta)*(optimum-.5)**2)
        yield u,plus,minus,mix,p,optimum,cost,28/17


SHARP_COLUMNS = ("center coupling tangent slope distance ray lower upper")


def sharp_maximum():
    """Isolate the unique positive critical point independently of the mesh."""
    z = sp.Symbol("z")
    slope = 2*z*(1-z*z)*(z*z+2*z+4)/(3*(z**4+z*z+4))
    polynomial = z**8+8*z**5+35*z**4+32*z**3+40*z**2-16*z-16
    assert sp.cancel(sp.diff(slope,z)+2*polynomial/(3*(z**4+z*z+4)**2)) == 0
    # The derivative of polynomial/z has positive numerator for z>0.
    assert all(c >= 0 for c in sp.Poly(sp.cancel(z*z*sp.diff(polynomial/z,z)),z).all_coeffs())
    evaluate = sp.lambdify(z,polynomial,modules="math")
    lo,hi = Fraction(0),Fraction(1)
    for _ in range(64):
        mid = (lo+hi)/2
        if evaluate(mid) < 0:
            lo = mid
        else:
            hi = mid
    assert evaluate(lo) < 0 < evaluate(hi)
    z = (lo+hi)/2
    return float(2*z/(4+z*z)),float(2*z*(1-z*z)*(z*z+2*z+4)/(3*(z**4+z*z+4)))


def sharp_study():
    """Test all four edges of the max-norm unit square and the sharp ray."""
    from scipy.optimize import minimize_scalar

    def linear_term(pair,z):
        W = (.5+z/4)*np.eye(2)
        R = pair.a@W+pair.b@(W-np.eye(2))

        def derivative(u,v):
            M = np.diag([u,v])@R/4
            return M+M.T

        return derivative

    # At the reference coupling, form the difference quotient before
    # computing the eigenvalue. The two eigenvalues coincide at the center.
    ref = diagonal_pair()
    direction = np.diag([-1.,7/23])/4
    first = linear_term(ref,.5)(-1,7/23)
    second = direction@(ref.a+ref.b)@direction
    peak_coupling,peak = sharp_maximum()
    for i in range(401):
        z = i/400
        b = 2*z/(4+z*z)
        L = 2*z*(1-z*z)/(1+z*z-2*b*z)
        slope = (1+b)*L/3
        assert slope < peak and b != peak_coupling
        e = 1-2*z*z-L*(z-b)
        if 0 < i < 400:
            _,pair = primal_pair(b)
            check(pair.matrix_peak((.5+z/4)*np.eye(2)),(1+b)*(4+z*z)/3)
            derivative = linear_term(pair,z)
            assert -1 < e < 1
            for axis in (0,1):
                for sign in (-1,1):
                    def edge(t):
                        M = derivative(sign,t) if axis == 0 else derivative(t,sign)
                        return eigvalsh(M,pair.j)[-1]
                    fit = minimize_scalar(edge,bounds=(-1.,1.),method="bounded",
                                          options={"xatol":1e-13})
                    assert fit.success
                    best = min(fit.fun,edge(-1.),edge(1.))
                    if sign == -1:
                        check(best,slope)
                        assert abs(fit.x-e) < 2e-6
                        check(edge(e),slope)
                    else:
                        assert best > slope
        else:
            # The endpoints give one-sided limits of the interior formula.
            check(slope,0.)
        d = i/800
        ray = eigvalsh(first+d*second,ref.j)[-1]
        lower,upper = 7/23,7/23+(7/13)*d
        W = .625*np.eye(2)+d*direction
        check(ref.matrix_peak(W),7/4+d*ray)
        if d:
            assert lower < ray < upper
        else:
            check(ray,lower)
        yield z,b,e,slope,d,ray,lower,upper


CONTACT_COLUMNS = "distance excess bound slack"


def contact_study():
    """Resolve the second equality in the quadratic estimate at fixed t."""
    from decimal import Decimal as D, localcontext

    tau,pair = primal_pair(.3)
    check(tau,208/9)
    check(pair.matrix_peak((2/3)*np.eye(2)),52/27)
    # The eigenvalue equation for the secant slope is
    # (91/100) r^2 - (d-11/15) r - 1 = 0. At the proposed lower bound
    # its residual is exactly -(24d-7)^2/47^2. Rationalize the difference
    # of the positive root and the bound before rounding either value.
    with localcontext() as context:
        context.prec = 80
        coeff,scale = D(91)/100,D(13)/30
        for i in range(481):
            d = D(i)/480
            linear = d-D(11)/15
            root = (linear**2+4*coeff).sqrt()
            series = (100+60*d)/141
            excess = scale*d*(linear+root)/(2*coeff)
            bound = scale*d*series
            residual = (D(i-140)/20/47)**2
            slack = 2*scale*d*residual/(root-linear+2*coeff*series)
            assert abs(excess-bound-slack) < D("1e-75")
            assert (slack == 0) == (i in (0,140))
            # The uncondensed partially assembled spectrum is an
            # independent test of the physical excess. It is not used to
            # subtract two nearly equal values in the right-hand panel.
            W = np.diag([2/3-float(d)/4,2/3])
            check(pair.matrix_peak(W),52/27+float(excess))
            if i == 140:
                check(float(excess),91/864)
                check(W,np.diag([.5+(3/8)/4,2/3]))
            yield tuple(f"{value:.18f}" for value in (d,excess,bound,slack))


TILT_COLUMNS = "distance curvature witness sharp remainder upper"


def tilt_study():
    """Resolve the second-order term on the positive-tilt ray."""
    from decimal import Decimal as D, localcontext

    pair = diagonal_pair()
    direction = np.diag([-1.,7/23])/4
    center = .625*np.eye(2)
    R = pair.a@center+pair.b@(center-np.eye(2))
    first = direction@R+R.T@direction
    second = direction@(pair.a+pair.b)@direction
    distances = {Fraction(i,800) for i in range(401)}
    distances.update(Fraction(1,2**k) for k in range(1,41))
    assert len(distances) == 436
    # In physical units the secant eigenvalue is S+d*C. Substitution
    # into its characteristic equation and division by d give
    #   a*d*C^2 + (b-g*d)*C + h*d - b*T = 0.
    # Solve directly for C-T. The positive root in rationalized form
    # retains the small remainder even when d is near the grid origin.
    with localcontext() as context:
        context.prec = 80
        S,T = D(7)/23,D(5075)/36501
        witness = D(7)/69
        a,b,g,h = 474513,365010,225998,7889
        rho = g*T-a*T*T-h
        assert rho > 0 and witness < T
        for key in sorted(distances):
            d = D(key.numerator)/key.denominator
            m = b+(2*a*T-g)*d
            assert m > 0
            remainder = 2*rho*d/(m+(m*m+4*a*rho*d*d).sqrt())
            curvature = T+remainder
            upper = 7*d/13
            assert (0 < remainder < upper) if d else (remainder == 0)
            # Compare both spectra without forming a difference quotient.
            # At zero, the curvature entry is the one-sided limit.
            secant = eigvalsh(first+float(d)*second,pair.j)[-1]
            assert abs(secant-float(S+d*curvature)) < 5e-14
            W = center+float(d)*direction
            check(pair.matrix_peak(W),1.75+float(d*(S+d*curvature)))
            yield (format(d,"f"),*(f"{v:.28f}" for v in
                                   (curvature,witness,T,remainder,upper)))


BLOCKTEST_COLUMNS = ("test dimension blocks x y angle_fraction diagonal off_diagonal "
                     "fixed_loss fitted_loss")


def blocktest_study():
    """Compare trace-free fits to one direction and to coordinate blocks."""
    from decimal import Decimal, ROUND_HALF_EVEN
    from mpmath import mp

    # The platform atan2 can change the last published decimal. Round the
    # angle directly from a high-precision value, without binary64 conversion.
    def fraction_of_pi(y,x,precision):
        with mp.workdps(precision):
            value = mp.atan2(y,x)/mp.pi
            return format(Decimal(str(value)).quantize(
                Decimal("1e-15"),rounding=ROUND_HALF_EVEN),"f")

    # Normalize (x,y) by dividing by sqrt(q). Both matrix entries stay
    # rational, and the residual test can use the original integer vector.
    for i in range(401):
        x = 200-i
        y = 200-abs(x)
        q = x*x+y*y
        s,t = Fraction(x*x-y*y,q),Fraction(2*x*y,q)
        assert s*x+t*y == x and t*x-s*y == y
        assert s*s+t*t == 1
        angle = fraction_of_pi(y,x,60)
        assert angle == fraction_of_pi(y,x,90)
        yield "direction",2,1,x,y,angle,s,t,1,0

    def fit(W):
        # Global normalization does not affect an exact fit. Compute an
        # orthogonal complement over the rationals, including repeated tests.
        v = W.T.nullspace()[0]
        R = W.rows*v*v.T/v.dot(v)
        X = sp.eye(W.rows)-R
        assert X == X.T and X.trace() == 0 and X*W == W

    for n in range(1,9):
        I = sp.eye(n)
        for r in range(1,n+1):
            W = I[:,:r]
            assert W.norm()**2 == r
            if r < n:
                fit(W)
                fit(W+sp.ones(n,r))
            else:
                # On W/sqrt(n), every symmetric trace-free matrix gives
                # loss 1+||X||_F^2/n. Verify the identity symbolically.
                X = sp.zeros(n)
                for j in range(n):
                    for k in range(j,n):
                        X[j,k] = X[k,j] = sp.Symbol(f"x{j}_{k}",real=True)
                X[n-1,n-1] -= X.trace()
                assert X.trace() == 0
                assert sp.expand(sum(v*v for v in I-X)-sum(v*v for v in X)) == n
                if n > 1:
                    fit(sp.ones(n,n))
            yield "coordinates",n,r,"","","","","",1,int(r == n)


RETENTION_COLUMNS = (
    "dimension first_parameter oversized clipped "
    "mass1 mass2 mass3 mass4 mass5 intact score tight ceiling "
    "post1 post2 post3 post4 post5"
)


def retention_study():
    """The best tight design and the general bound share only the balanced branch."""
    from attenuation import rows as attenuation_rows

    for n, x, k, p, mass, intact, score, post in attenuation_rows():
        s = (x, Fraction(9, 7), 1) if n == 2 else (x, Fraction(11, 6), Fraction(22, 15), 1, 1)
        # Tight frames have mass at most 1/n in any probe. Cap the first
        # k masses and distribute the rest in proportion to their parameters.
        unit = Fraction(1, n)
        tail = (1 - k*unit) / sum(s[k:])
        tight_mass = (unit,)*k + tuple(tail*v for v in s[k:])
        assert sum(tight_mass) == 1 and max(tight_mass) <= unit
        assert max(a/v for a, v in zip(tight_mass, s)) == tail
        tight = (1 - n*tail) / (1 - (n-1)*tail)
        ceiling = (sum(s)-n) / (sum(s)-n+1)
        assert 0 < tight <= score <= ceiling <= 1
        padding = ("",)*(5-len(post))
        yield n, x, k, p, *mass, *padding, intact, score, tight, ceiling, *post, *padding


DIRECTION_COLUMNS = (
    "dimension first_parameter first_energy_a first_energy_e floor_a floor_e score_a score_e "
    "gain_a1 gain_a2 gain_a3 gain_a4 gain_a5 gain_e1 gain_e2 gain_e3 gain_e4 gain_e5"
)


def direction_study():
    """Record each surviving squared gain before taking the worst one."""
    from attenuation import direction_rows

    for n, x, pa, pe, ga, ge, sa, se in direction_rows():
        padding = ("",)*(5-len(ga))
        yield n, x, pa, pe, min(ga), min(ge), sa, se, *ga, *padding, *ge, *padding


FRONTIER_COLUMNS = (
    "first_parameter progress first_energy gain1 gain2 gain3 "
    "floor score relative_score_loss relative_floor_gain"
)


def frontier_study():
    """Two sections of the planar frontier in rational arithmetic."""
    from attenuation import frontier_rows

    yield from frontier_rows()


SWITCH_COLUMNS = (
    "required_gain parameter scale1 scale2 scale3 gain1 gain2 gain3 "
    "score1 score2 score3 trace_score weight1 weight2 weight3"
)


def switches_study():
    """Evaluate the four supported allocations of the three-probe example."""
    q = Fraction
    s = (q(2), q(103,91), q(100,91))
    h = tuple(1/(z-1) for z in s)
    knots = [q(1,25), q(72,1751), q(180,4223), q(36,829), q(36,781)]
    for part, (left, right) in enumerate(zip(knots, knots[1:])):
        for k in range(0 if part == 0 else 1,49):
            d = left + (right-left)*q(k,48)
            p = 103*d/12
            if part == 0:
                x = (q(3,17),q(6,17),q(8,17))
            elif part == 1:
                x = (1-7*p/3,p,4*p/3)
            elif part == 2:
                x = (3*(1-p)/13,p,10*(1-p)/13)
            else:
                x = (1-709*p/309,p,400*p/309)
            v = ((x[2]/x[0])**2-1)/h[2] if part <= 1 else q(1)
            gamma = (q(0),1-v,v)
            assert sum(x) == 1 and min(x) > 0 and min(gamma) >= 0 and sum(gamma) == 1
            gains, scores = [], []
            for i in range(3):
                # The frame lies on the coordinate axes. Each loss changes
                # exactly one entry of the diagonal information matrix.
                diagonal = list(x)
                diagonal[i] *= 1-1/s[i]
                gains.append(min(diagonal))
                scores.append(9/sum(1/w for w in diagonal))
            assert min(gains) >= d and scores[2] == min(scores)
            assert (scores[1] == scores[2]) == (p <= q(15,41))
            assert scores[0] > scores[2]
            assert all(g == 0 or r == min(scores) for g,r in zip(gamma,scores))
            yield d, p, *x, *gains, *scores, min(scores), *gamma


CORNER_COLUMNS = (
    "segment position required_gain level price score derivative relative_loss loss_slope multiplier "
    "scale1 scale2 scale3 scale4 scale5 scale6 weight1 weight2 weight3 weight4 weight5 weight6"
)


def corners_study():
    """Six independent directions, with both one-sided derivatives at every join."""
    q = Fraction
    h = tuple(q(i) for i in range(24,30))
    # The last point is the feasibility ceiling. The first interval of
    # constant score extends a little to the left of the first corner.
    ends = [1/sum(max(1+u,(1+v)*u/v) for u in h) for v in h]
    width = ends[-1]-ends[0]
    starts = [ends[0]-q(2,25)*width] + ends[:-1]
    initial = 36/(sum(h)*(1+sum(1/u for u in h)))
    for m,(start,end) in enumerate(zip(starts,ends)):
        # m rows on directional floors. The others share the same h_i/x_i.
        a = sum(1/(1+u) for u in h[:m])
        b = sum(1+u for u in h[:m])
        H = sum(h[m:])
        C = 1+sum(1/u for u in h[m:])
        gamma = tuple(q(0) if i<m else C*u/H-1/u for i,u in enumerate(h))
        assert min(gamma)>=0 and sum(gamma)==1
        for k in range(41):
            d = start + q(k,40)*(end-start)
            y = (1-b*d)/H
            x = tuple(max((1+u)*d,u*y) for u in h)
            assert min(x)>0 and sum(x)==1
            L = a/d+C*H/(1-b*d)
            mu = C*H/(1-b*d)**2
            score = 36/L
            derivative = 36*(a/d**2-b*mu)/L**2
            assert L == sum(1/z for z in x)+max(u/z for u,z in zip(h,x))
            assert derivative<=0
            yield (m,(d-ends[0])/width,d,y,L,score,derivative,
                   100*(1-score/initial),-100*width*derivative/initial,mu,*x,*gamma)


STEP_COLUMNS = (
    "error_base error_root test_energy reaction_base reaction_root "
    "gain_base gain_root update norm_base norm_root"
)


def step_study():
    """Each pair of rational coefficients represents a + b sqrt(165).
    An independent six-by-six matrix recurrence checks the exact powers.
    The sampled residual is measured after attenuation of the first column.
    """
    q = Fraction
    root = np.sqrt(165.)
    h = np.arange(24.,30.)
    identity = np.eye(6)
    e = identity[:,0]
    T, M = identity-(identity+identity)/4, identity/4
    probes = np.diag(np.sqrt((1+h)/165))
    check(np.sum(probes**2),1.)
    weights = 1+1/h
    damaged = probes.copy()
    damaged[:,0] *= np.sqrt(1-1/weights[0])
    check(np.linalg.eigvalsh(damaged@damaged.T)[0],1/165)
    errors = [(q(j,100),q(0)) for j in range(19)]
    errors.insert(16,(q(0),q(2,165)))
    for a,b in errors:
        eps = float(a)+float(b)*root
        A = eps*root*np.outer(e,e)
        N = identity-A
        update = T+M@A
        check(update,identity-M@(identity+N))
        # The same discrepancy with all probes intact costs 25 times as much.
        assert not a*b
        test = a*a+165*b*b
        check(np.sum((A@damaged)**2),float(test))
        check(np.sum((A@probes)**2),25*float(test))
        n0,n1 = 1-165*b,-a
        check(np.linalg.eigvalsh(N)[0],float(n0)+float(n1)*root)
        p,r = q(1,2)+165*b/4,a/4
        check(np.linalg.norm(update,2),float(p)+float(r)*root)
        x = e.copy()
        v,w = q(1),q(0)
        for k in range(13):
            # The iterates remain in the first coordinate direction.
            check(x,(float(v)+float(w)*root)*e)
            yield a,b,test,n0,n1,p,r,k,v,w
            x = update@x
            v,w = v*p+165*w*r,v*r+w*p


PASSIVE_COLUMNS = (
    "level squared_budget free_gain soft_reaction stiff_reaction "
    "soft_loss stiff_loss soft_factor stiff_factor gain update soft_error stiff_error"
)


def passive_study():
    """Two attainable endpoints for symmetric positive semidefinite reactions.

    All fields are rational. The explicit six-mode calculation uses the
    weakened first column and compares both matrix updates with those fields.
    """
    q = Fraction
    I = np.eye(6)
    e = I[:,0]
    P = np.outer(e,e)
    h = np.arange(24.,30.)
    W = np.diag(np.sqrt((1+h)/165))
    check(np.sum(W**2),1.)
    W[:,0] *= np.sqrt(1-1/(1+1/h[0]))
    check(np.linalg.eigvalsh(W@W.T)[0],1/165)

    for j in range(113):
        c = q(j,16)
        budget = c*c/165
        free = q(1,2)+c/4
        gain = max(q(1,2)+min(c,q(1))/4,c/4-q(1,2))
        levels = (max(q(0),1-c),1+c)
        losses = tuple((1-n)**2/165 for n in levels)
        factors = tuple(1-(1+n)/4 for n in levels)
        matrices = []
        for n,loss,value in zip(levels,losses,factors):
            N = I+float(n-1)*P
            A = I-N
            assert np.linalg.eigvalsh(N)[0] >= 0 and loss <= budget
            check(np.sum((A@W)**2),float(loss))
            U = I-(I+N)/4
            check(U,I/2+A/4)
            check(U@e,float(value)*e)
            matrices.append(U)
        check(max(np.linalg.norm(U,2) for U in matrices),float(gain))
        check(np.linalg.norm(I/2+float(c)*P/4,2),float(free))
        vectors = [e.copy(),e.copy()]
        errors = (q(1),q(1))
        for k in range(13):
            for x,err in zip(vectors,errors):
                check(x,float(err)*e)
            yield c,budget,free,*levels,*losses,*factors,gain,k,*errors
            vectors = [U@x for U,x in zip(matrices,vectors)]
            errors = tuple(v*err for v,err in zip(factors,errors))


ALLOWANCE_COLUMNS = (
    "allowance left_limit corner required_floor attained_floor score relative_loss "
    "scale1 scale2 scale3 scale4 scale5 scale6"
)


def allowance_study():
    """Best trace score at the least worst-case gain for six PSD modes.

    The required floor is a constraint. The trace optimizer can exceed it.
    Store the excluded left limit separately from the value at the jump.
    """
    q = Fraction
    h = tuple(q(i) for i in range(24,30))
    limit = q(1,25)
    # Reuse the six-branch abscissas once, including the five internal joins.
    detail = sorted({165*r[2] for r in corners_study()})
    knots = {165/sum(max(1+u,(1+v)*u/v) for u in h) for v in h[:-1]}
    assert len(detail)==241 and len(knots)==5 and knots.issubset(detail)
    left = [(q(k,800),int(k==32)) for k in range(1,33)]
    main = [limit+(detail[0]-limit)*k/48 for k in range(48)]
    tail = [1+q(k,160) for k in range(1,17)]
    initial = 36/(sum(h)*(1+sum(1/u for u in h)))
    for z,excluded in left+[(v,0) for v in main+detail+tail]:
        d = z/165 if not excluded and limit<=z<=1 else q(1,165)
        for m in range(6):
            y = (1-d*sum(1+u for u in h[:m]))/sum(h[m:])
            x = tuple(max(d*(1+u),y*u) for u in h)
            if sum(x)==1:
                break
        else:
            raise AssertionError("No allocation at this allowance")
        actual = min(a/(1+u) for a,u in zip(x,h))
        assert actual>=d and min(x)>0
        score = 36/(sum(1/a for a in x)+max(u/a for u,a in zip(h,x)))
        loss = 100*(1-score/initial)
        yield z,excluded,int(z in knots),d,actual,score,loss,*x


NESTED_COLUMNS = (
    "outer_error inner_error defect step iterate inner_value "
    "perturbed_inner outer_value next_iterate limit norm_bound"
)


def nested_study():
    """Two perturbed evaluations in (15) of Birken, arXiv:1309.7766v2."""
    half = Fraction(1,2)
    eps = Fraction(1)
    slope = -half*half
    for j in range(41):
        delta = Fraction(j,40)
        defect = delta-half*eps
        limit = defect/(1-slope)
        # (17) bounds the magnitude. The fixed point uses the signed slope.
        bound = (half*abs(eps)+abs(delta))/(1-abs(slope))
        assert abs(limit)<=bound and -half*(half*limit+eps)+delta==limit
        x = Fraction(1)
        for m in range(8):
            inner = half*x
            shifted = inner+eps
            outer = -half*shifted
            y = outer+delta
            assert y-slope*x==defect
            assert y-limit==slope*(x-limit)
            yield delta,eps,defect,m,x,inner,shifted,outer,y,limit,bound
            x = y


OBLIQUE_COLUMNS = (
    "panel weight left right second first cosine lower_sq cost_sq"
)


def oblique_study():
    """Dyadic enclosures of the stationary points and exact equality witnesses."""
    q = Fraction

    def sample(panel,g,left,right):
        b = (left+right)/2
        a = 2+4/(2+b)
        cosine = (2-a+b)/(a+b)
        assert -1<=cosine<=1 and a>=b>=0
        # The first term decreases with b, the second increases.
        lower = (2+4/(2+right))**2+g*left**2
        value = a*a+g*b*b
        assert 0<=value-lower<q(1,10**12)
        return panel,g,left,right,b,a,cosine,lower,value

    def minimum(g):
        left,right = q(0),q(2)
        for _ in range(49):
            b = (left+right)/2
            if g*b*(2+b)**3<8*(b+4):
                left = b
            else:
                right = b
        return sample("threshold",g,left,right)

    for decade in (1,10,100):
        for start,parts,count in ((1,20,20),(2,10,30),(5,4,20)):
            for i in range(count):
                yield minimum(decade*(start+q(i,parts)))
    yield minimum(q(1000))
    for i in range(161):
        b = q(i,500)
        yield sample("profile",q(25),b,b)


SPECTRAL_COLUMNS = (
    "panel weight norm_cost_sq_upper pair_cost_sq real_cost_sq spectral_cost_sq "
    "power scalar factor gain_offset gain_radicand rotation_scalar rotation_factor rotation_gain_sq"
)


def spectral_study():
    """Compare two sharp costs, then propagate their attaining matrices at equal weight."""
    for panel,g,*_,cost in oblique_study():
        if panel=="threshold" and g<=100:
            pair = 8*(1+g)
            real = 36
            assert cost<min(pair,real)
            yield ("threshold",g,cost,pair,real,min(pair,real),*[""]*8)

    # T^k=aI+bA with A^2=-4I. Its norm is |b|+sqrt(a^2+5b^2).
    # The rotation has powers uI+vJ, where J^2=-7I and J is skew.
    a,b = Fraction(1),Fraction(0)
    u,v = a,b
    for k in range(13):
        assert u*u+7*v*v==1
        yield "power",1,"","","","",k,a,b,abs(b),a*a+5*b*b,u,v,u*u+7*v*v
        a,b = a/2-b,a/4+b/2
        u,v = (3*u-7*v)/4,(u+3*v)/4


SPECTRAL_CAP_COLUMNS = "weight cost real_bound pair_bound supremum attained mode"


def spectral_cap_study():
    """Attainment of the universal stability limit for a fixed measured cost."""
    q = Fraction
    grid = [q(i,40) for i in range(321)]+[8+q(i,8) for i in range(1,449)]
    for g in (q(1),q(7,2),q(25)):
        for c in grid:
            real = 2/(c+2)
            pair = 2*(1+g)/c**2 if c else None
            limit = min(q(1,2),real) if pair is None else min(q(1,2),real,pair)
            attained = limit*(c+2)<2 and limit*c**2<2*(1+g)
            if attained:
                mode = "cap"
            elif limit==real:
                mode = "tie" if limit==pair else "real"
            else:
                mode = "pair"
            assert attained==(c<2)
            yield g,c,real,pair,limit,int(attained),mode


COMPLETION_COLUMNS = "curve parameter upper lower cost work_slack tangent_slack"


def completion_study():
    """Real completions of the fixed column (1,3) and their tangent cost level."""
    def record(curve,param,u,v):
        cost = 10+u**2+v**2
        slack = 4*v-(u+3)**2
        tangent = v-u-2
        assert cost-12==(u+1)**2+(v-1)**2+2*tangent
        return curve,param,u,v,cost,slack,tangent

    for i in range(501):
        u = Fraction(i,100)-4
        v = (u+3)**2/4
        yield record("boundary",u,u,v)
    # Rotate (-1,1) using a rational half-angle parameter, retaining the
    # visible arc. The final clipping point has coordinates (-sqrt(7)/2,-1/2).
    for i in range(-200,130):
        t = Fraction(i,200)
        cosine,sine = (1-t*t)/(1+t*t),2*t/(1+t*t)
        u,v = -cosine-sine,cosine-sine
        yield record("level",t,u,v)


GAINWINDOW_COLUMNS = (
    "weight relaxation shift root_left root_right gain_sq_lower gain_sq_upper spectral_sq"
)


def gainwindow_study():
    """Enclose the two critical squared costs as relaxation varies."""
    q = Fraction
    for g in (1,25):
        for i in range(50,251):
            w = q(i,500)
            t = 1/w-2
            left,right = q(0),q(4 if t else 0)
            if t:
                for _ in range(54):
                    b = (left+right)/2
                    if g*b*(2+b)**3<4*t*(2+b+t):
                        left = b
                    else:
                        right = b
            # Bound the decreasing and increasing terms separately below.
            # Evaluating at the midpoint gives a feasible upper bound.
            b = (left+right)/2
            lower = (2+2*t/(2+right))**2+g*left**2
            upper = (2+2*t/(2+b))**2+g*b**2
            spectral = min((2*t+2)**2,(2*t+4)*(1+g))
            assert 0<=upper-lower<q(1,10**12)
            assert (upper<spectral if t else upper==spectral==4)
            yield g,w,t,left,right,lower,upper,spectral


def encode(header, rows, digits=8):
    stream = io.StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(header.split())
    for row in rows:
        writer.writerow(f"{x:.{digits}f}" if isinstance(x, (float, np.floating)) else x for x in row)
    return stream.getvalue()


def cycle_tables():
    """Normalized quarter-step trajectories and the two equal-weight thresholds."""
    from decimal import Decimal as D, localcontext

    with localcontext() as ctx:
        ctx.prec = 70
        a,b = 1+D(5).sqrt(),D(5).sqrt()-1
        x,y = a/D(12).sqrt(),b/D(12).sqrt()
        z,w = x,y
        eps = D("1e-64")
        trajectory = []
        for j in range(13):
            fixed = (x*x+y*y).sqrt()
            alternating = (z*z+w*w).sqrt()
            assert abs(alternating-1)<eps
            if j%4==0:
                assert abs(fixed-D(4)**(-j//4))<eps
            trajectory.append([j,*[format(v,".28g") for v in (x,y,z,w,fixed,alternating)]])
            # T = (2I+A)/4, with first row of A equal to (0,-b).
            x,y = (2*x-b*y)/4,(a*x+2*y)/4
            if j%2:
                z,w = (2*z+a*w)/4,(-b*z+2*w)/4
            else:
                z,w = (2*z-b*w)/4,(a*z+2*w)/4

        # Include the tie between the real and conjugate spectral mechanisms.
        samples = {D(i)/1000 for i in range(100,501)} | {(3-D(5).sqrt())/2}
        thresholds = []
        for omega in sorted(samples):
            t = 1/omega-2
            b = (1+2*t).sqrt()-1
            a = 2+b
            assert abs(t*a-b*b-(t+2)*b)<eps and abs(a*a+t*b-(t+2)*a)<eps
            budget = 4*(1+t)
            assert abs(a*a+b*b-budget)<eps
            spectral = min((2*t+2)**2,4*t+8)
            assert budget<=spectral and (budget==spectral)==(t==0)
            thresholds.append([format(v,".28g") for v in (omega,spectral,budget)])
        return {
            "cycle": encode("step fixed_x fixed_y alternating_x alternating_y "
                            "fixed_norm alternating_norm",trajectory),
            "cycle_thresholds": encode("relaxation squared_spectral_cost squared_return_cost",
                                       thresholds),
        }


EXCHANGE_COLUMNS = (
    "panel budget step a11 a12 a21 a22 input_x input_y output_x output_y gain"
)


def exchange_study():
    """Attaining sequences at quarter relaxation. Each step uses A or its transpose."""
    from decimal import Decimal as D, localcontext

    with localcontext() as ctx:
        ctx.prec = 70
        eps = D("1e-62")

        def run(budget,history):
            if budget<=1:
                d = f = h = budget.sqrt()/2
                x = y = 1/D(2).sqrt()
            else:
                q = (24+budget).sqrt()/2-2
                z = (5*(2*q-1)).sqrt()
                d,f,h = 1-q,q-z,q+z
                x,y = 2+q+z,3-q
                size = (x*x+y*y).sqrt()
                x,y = x/size,y/size
            # The symmetric part has equal diagonal entries and off-diagonal (f+h)/2.
            assert d+abs(f+h)/2<=1+eps and abs(2*d*d+f*f+h*h-budget)<eps
            u,v = x,y
            for step in range(13 if history else 2):
                norm = (x*x+y*y).sqrt()
                if step or history:
                    values = (d,f,h,d,u,v,x,y,norm)
                    yield ("powers" if history else "single",budget,step,
                           *(format(w,".28g") for w in values))
                if step%2:
                    x,y = ((2+d)*x+h*y)/4,(f*x+(2+d)*y)/4
                else:
                    x,y = ((2+d)*x+f*y)/4,(h*x+(2+d)*y)/4

        # A quadratic mesh resolves the square root at zero. The grids meet at one.
        for i in range(26):
            yield from run((D(i)/25)**2,False)
        for i in range(26,401):
            yield from run(D(i)/25,False)
        for budget in (8,12,16):
            yield from run(D(budget),True)


OPTIMAL_EXCHANGE_COLUMNS = (
    "budget relaxation optimal_gain quarter_gain"
)


def optimal_exchange_study():
    """Sample both gains, including the transition and the tie with a quarter step."""
    from decimal import Decimal as D, localcontext

    with localcontext() as ctx:
        ctx.prec = 70
        transition = 6-2*D(5).sqrt()
        tie = 18-2*D(41).sqrt()
        samples = {(D(i)/25)**2 for i in range(26)}
        samples.update(D(i)/25 for i in range(26,601))
        for budget in sorted(samples | {transition,tie}):
            def gain(w):
                if budget<=1:
                    return 1-2*w+w*budget.sqrt()
                return (4-12*w+(8+budget)*w*w).sqrt()+2*w-1

            if budget<=transition:
                w = D(".5")
            else:
                w = (6-4*((budget-1)/(budget+4)).sqrt())/(budget+8)
            best = gain(w)
            quarter = gain(D(".25"))
            assert 0<w<=D(".5") and 0<=best<1
            assert (abs(best-quarter)<D("1e-62") if budget==tie else best<quarter)
            yield tuple(format(v,".28g") for v in (budget,w,best,quarter))


def data_name(key):
    """Map each plotting table and its optional exact certificate to a file."""
    return key if key.endswith(".json") else key+".csv"


WEIGHTED_SWITCH_COLUMNS = (
    "panel shift critical_budget sufficient_weight necessary_weight step x y euclidean_sq weighted_sq bound"
)


def weighted_switch_study():
    """Sufficient weight and exact budget threshold, then a fixed planar trajectory."""
    q = Fraction
    for i in range(201):
        t = q(i,50)
        budget = (2*t+2)**2
        weight = ((t+2)*(2*t+1))**2
        yield "range",t,budget,weight,(t+1)**2,"","","","","",""
    # A = [[-3,0],[4,0]] at shift two, budget 25 and second weight 400.
    x,y = q(1),q(0)
    for n in range(6):
        energy = (20*x*x+y*y)/20
        limit = q(309,320)**n
        assert energy<=limit
        yield "orbit",2,36,400,9,n,x,y,x*x+y*y,energy,limit
        x,y = -x/4,x+y/2


VARIED_EXCHANGE_COLUMNS = (
    "panel schedule step budget relaxation a11 a12 a21 a22 "
    "input_x input_y output_x output_y norm excess lower"
)


def varied_exchanges_study():
    """Rotate a maximizing pair onto each input. Then hold one saddle matrix fixed."""
    from decimal import Decimal as D, localcontext

    with localcontext() as ctx:
        ctx.prec = 70
        half,quarter = D(".5"),D(".25")
        optimum = (3-D(3).sqrt())/12

        def extremizer(budget,w):
            if budget==1:
                return (half,half,half,half), (half.sqrt(),half.sqrt())
            t = 1/w-2
            q = (4*t*(t+1)+budget).sqrt()/2-t
            z = ((2*t+1)*(2*q-1)).sqrt()
            x,y = t+q+z,t+1-q
            size = (x*x+y*y).sqrt()
            return (1-q,q-z,q+z,1-q), (x/size,y/size)

        def rotate(A,direction,x,y):
            u,v = direction
            size = (x*x+y*y).sqrt()
            c,s = (x*u+y*v)/size,(y*u-x*v)/size
            a,b,d,f = A
            p,q,r,t = c*a-s*d,c*b-s*f,s*a+c*d,s*b+c*f
            return p*c-q*s,p*s+q*c,r*c-t*s,r*s+t*c

        def update(A,w,x,y):
            a,b,c,d = A
            return (1-2*w)*x+w*(a*x+b*y),(1-2*w)*y+w*(c*x+d*y)

        def values(items):
            return tuple(format(v,".28g") for v in items)

        for name in ("half","quarter","optimal"):
            x,y = D(1),D(0)
            yield ("path",name,0,"","","","","","",1,0,1,0,1,"","")
            for k in range(1,13):
                budget = 1 if k%2 else 16
                w = {"half":half, "quarter":quarter, "optimal":half if k%2 else optimum}[name]
                A = rotate(*extremizer(budget,w),x,y)
                u,v = update(A,w,x,y)
                norm = (u*u+v*v).sqrt()
                yield ("path",name,k,budget,*values((w,*A,x,y,u,v,norm)),"","")
                x,y = u,v

        A,(x,y) = extremizer(16,optimum)
        p,q = update(A,optimum,x,y)
        minimum = p*p+q*q
        for w in sorted({D(i)/200 for i in range(1,101)} | {optimum}):
            u,v = update(A,w,x,y)
            norm2 = u*u+v*v
            excess,lower = norm2-minimum,(w-optimum)**2
            assert excess>=lower
            yield ("response","fixed","",16,
                   *values((w,*A,x,y,u,v,norm2.sqrt(),excess,lower)))


REDUNDANT_FRAME_COLUMNS = (
    "panel loss first_pair least root_left root_right gain_lower gain_upper flip rotation spectral"
)


def redundant_frame_study():
    """Four planar probes in two orthogonal pairs, with a single attenuated test."""
    q = Fraction
    b = q(1,2)
    for panel,steps in (("loss",120),("allocation",140)):
        for i in range(steps+1):
            loss,share = (q(i,steps),b) if panel=="loss" else (q(5,6),q(i,steps))
            a = b-loss*max(share,1-share)/2
            left,right = q(0),q(2)
            for _ in range(55):
                mid = (left+right)/2
                if b*mid*(2+mid)**3 < 8*a*(4+mid):
                    left = mid
                else:
                    right = mid
            r = (left+right)/2
            lower = a*(2+4/(2+right))**2+b*left**2
            upper = a*(2+4/(2+r))**2+b*r**2
            flip,rotation = 36*a,8*(a+b)
            assert 0 < upper-lower < q(1,10**14)
            assert upper < min(flip,rotation)
            yield panel,loss,share,a,left,right,lower,upper,flip,rotation,min(flip,rotation)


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
        "bounded": encode("half_width fixed_weight fixed adaptive ratio_min ratio_max", bounded_study()),
        "excess": encode(EXCESS_COLUMNS, excess_study()),
        "layer": encode(LAYER_COLUMNS, layer_study(), digits=12),
        "finite": encode(FINITE_COLUMNS, finite_study(), digits=12),
        "phase": encode(PHASE_COLUMNS, phase_study(), digits=12),
        "primal": encode(PRIMAL_COLUMNS, primal_study(), digits=12),
        "fan": encode(FAN_COLUMNS, fan_study(), digits=12),
        "mixed": encode(MIXED_COLUMNS, mixed_study(), digits=12),
        "sharp": encode(SHARP_COLUMNS, sharp_study(), digits=12),
        "contact": encode(CONTACT_COLUMNS, contact_study()),
        "tilt": encode(TILT_COLUMNS, tilt_study()),
        "blocktest": encode(BLOCKTEST_COLUMNS, blocktest_study(), digits=15),
        "retention": encode(RETENTION_COLUMNS, retention_study()),
        "direction": encode(DIRECTION_COLUMNS, direction_study()),
        "frontier": encode(FRONTIER_COLUMNS, frontier_study()),
        "switches": encode(SWITCH_COLUMNS, switches_study()),
        "corners": encode(CORNER_COLUMNS, corners_study()),
        "step": encode(STEP_COLUMNS, step_study()),
        "passive": encode(PASSIVE_COLUMNS, passive_study()),
        "allowance": encode(ALLOWANCE_COLUMNS, allowance_study()),
        "nested": encode(NESTED_COLUMNS, nested_study()),
        "oblique": encode(OBLIQUE_COLUMNS, oblique_study()),
        "spectral": encode(SPECTRAL_COLUMNS, spectral_study()),
        "spectral_cap": encode(SPECTRAL_CAP_COLUMNS, spectral_cap_study()),
        "completion": encode(COMPLETION_COLUMNS, completion_study()),
        "gainwindow": encode(GAINWINDOW_COLUMNS, gainwindow_study()),
        **cycle_tables(),
        **design_tables(encode),
        "exchange-envelope": encode(EXCHANGE_COLUMNS, exchange_study()),
        "optimal-exchange": encode(OPTIMAL_EXCHANGE_COLUMNS, optimal_exchange_study()),
        "weighted-switch": encode(WEIGHTED_SWITCH_COLUMNS, weighted_switch_study()),
        "varied-exchanges": encode(VARIED_EXCHANGE_COLUMNS, varied_exchanges_study()),
        "redundant-frame": encode(REDUNDANT_FRAME_COLUMNS, redundant_frame_study()),
        "links": encode("left right left_weight deluxe scalar relative", independent_links()),
        "corrections": encode("share left_weight deluxe scalar equal relative", matrix_checks()),
        "penalty": encode("contrast equal informed ratio", network_checks()),
    }


def verify(write=False):
    for name, data in tables().items():
        dest = HERE/data_name(name)
        if write:
            dest.write_bytes(data.encode())
        assert dest.read_text(encoding="utf8") == data, name
    print("21 coefficient pairs, two exact crossing tests, 81 conductances and nine twin pairs passed.")
    print("1,681 diagonal pairs and 181 directional tests passed.")
    print("1,089 half-widths, 3,078 fixed-pair trials and 4,940 directional trials passed.")
    print("546 excess samples per curve, with both box and unrestricted fits checked.")
    print("601 rescaled ratios at five widths and 21 powers of two at the limiting peak passed.")
    print("513 finite maxima bracketed and 1,539 pairs of local fits checked.")
    print("438 assembled optima and 356 intermediate directions checked.")
    print("401 component ratios at four coupling and width pairs checked.")
    print("700 simple maximizing modes and five repeated eigenvalue cases passed.")
    print("401 paired jump tests and 401 constrained fits to mixed jumps passed.")
    print("1,596 slope fits and 401 assembled tests along the sharp ray passed.")
    print("481 finite displacements and both quadratic contacts passed.")
    print("436 positive-tilt samples, including the limiting curvature, passed.")
    print("401 reflection fits, 36 block tests, 28 dense fits and seven repeated block fits passed.")
    print("244 probe designs and 930 individual attenuations checked.")
    print("916 pairs of A- and E-optimal frames checked against both criteria.")
    print("338 points on the two planar frontiers checked.")
    print("193 three-probe designs and 579 single losses checked.")
    print("241 gain levels and both supporting slopes at five interior corners checked.")
    print("20 probe errors, each with 13 interface error norms checked.")
    print("113 scaled errors, two semidefinite reactions and 13 signed iterates per case checked.")
    print("336 positive allowances and the excluded left limit of the minimax trace score checked.")
    print("41 outer perturbations and 328 exact nested updates checked.")
    print("211 weighted thresholds and 161 costs at weight 25 checked.")
    print("141 spectral thresholds and 13 pairs of matrix powers checked.")
    print("2,307 relaxation limits at three measurement weights checked.")
    print("501 real completions and 330 points on the tangent level checked.")
    print("402 pairs of one-step and spectral thresholds checked.")
    print("13 fixed and alternating states and 402 pairs of squared thresholds checked.")
    print("10 exact probe certificates and 52 allocation ratios checked.")
    print("101 spectral margins and 99 strict interior chord gaps checked.")
    print("401 one-step budgets and 39 states of three alternating histories checked.")
    print("603 optimal and quarter-step gains checked.")
    print("201 weighted switching thresholds and six trajectory states checked.")
    print("39 states at alternating budgets and 101 fixed-matrix responses checked.")
    print("262 tight-frame designs with four possible single losses checked.")
    print("1,681 link pairs, 81 coupling shares and 64 dense pairs with 192 matrix competitors passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    verify(parser.parse_args().write)
