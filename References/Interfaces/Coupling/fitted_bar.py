"""A trained displacement map on a three-element nonlinear bar.

A and B minimize squared error in the only free interior coefficient.
No test value of the inverse local law enters the prediction or acceleration.
The tabulated true residuals are matched-state diagnostics.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import asinh, hypot, sinh, sqrt

import numpy as np

TRAIN = ((.25, 1.), (.6, 1.2))
METHODS = ("FE", "FE-Newton", "FE-secant", "FE-IQN", "raw", "fixed", "Aitken", "IQN", "refresh", "secant")
LIMIT = 80
RELATIVE_TOL = 1.e-10


def trace(w):
    return 2*w + w**3


def load(w):
    return 3*w + 2*w**3


def inverse(x):
    """Real branch of w^3+2w=x, without subtractive cancellation."""
    u = sqrt(2/3)
    return 2*u*sinh(asinh(x/(2*u**3))/3)


@dataclass(frozen=True)
class Bar:
    a: float
    b: float
    A: float
    B: float

    @staticmethod
    def fit(a, b):
        W = np.array([0., a, b])
        D = trace(W)
        fit = np.linalg.lstsq(np.column_stack([D, -D**2]), W, rcond=None)[0]
        # The zero row is exact. Solve the other two equations over the
        # rationals before rounding once, so the trace does not depend on
        # which dense least-squares implementation produced the last bit.
        q, r = Fraction(str(a)), Fraction(str(b))
        t, u = 2*q+q**3, 2*r+r**3
        B = (q*u-r*t)/(t*u*(u-t))
        A = (q*u**2-r*t**2)/(t*u*(u-t))
        assert np.max(abs(fit-[float(A),float(B)])) < 1.e-14
        return Bar(a, b, float(A), float(B))

    def predict(self, d):
        return d*(self.A-self.B*d)

    def solve(self, f):
        return 2*f / ((2-self.A)+self.tangent(f))

    def tangent(self, f):
        return hypot(2-self.A, 2*sqrt(self.B*f))

    def residual(self, d, f):
        return 2*d-self.predict(d)-f

    def cap(self):
        return 2*self.B+25*sqrt(30)/864

    def extra(self, w):
        a, b = self.a, self.b
        C = 4+a*a+a*b+b*b
        return (a+b)*w**3+(a+b)**2*w**2+(a+b)*C*w+a*b*C-4


def material_table():
    rows = []
    for a, b in TRAIN:
        model = Bar.fit(a, b)
        for j in range(1, 201):
            w = j/100
            f = load(w)
            d = trace(w)
            p = model.solve(f)
            eta = abs(model.residual(d, f))
            # Signed error at the physical trace, before any update.
            rows.append([a, b, model.A, model.B, w, f, d, p, model.extra(w),
                         model.predict(d)-w, eta/f, (p-d)/d, model.tangent(f),
                         2/model.tangent(f), abs(2*p-inverse(p)-f)/f])
    return (["train_low", "train_high", "A", "B", "interior", "load", "reference", "proxy",
             "cubic", "field_offset", "relative_force_bias", "signed_trace_error", "slope",
             "relaxation_boundary", "physical_residual"], rows)


def secant_correct(M, prev, curr, q=.5, b=.035):
    """One inexact solve with a discrepancy interpolated from two real calls.

    The two records are (trace, signed physical residual, unmodified proxy residual).
    Use the cheaper physical step when the sufficient preparation test fails.
    """
    x, sx, rx = prev
    y, sy, ry = curr
    U, V, m = abs(sy), abs(sx), 1.5
    C = b + M.cap()*(1+q)*(1+q*q)/(2*m*m)
    if U > q*V or C*V > q or y == x:
        return y-4*sy/7, "prepare", 0, 0., 0.
    tau = b*U*V
    r = (1+q)*U/m
    lo, hi = y-r, y+r
    t = ((ry-sy)-(rx-sx))/(y-x)

    def residual(z):
        # Stable expansion of M(z) minus the affine interpolant of the discrepancy.
        return sy+(z-y)*((2-M.A)+M.B*(z+y)-t)

    assert residual(lo) <= 0 <= residual(hi)
    for k in range(1, 81):
        z = lo+(hi-lo)*.5
        R = residual(z)
        if abs(R) <= tau:
            return z, "two-point", k, abs(R), tau
        if z == lo or z == hi:
            break
        if R > 0:
            hi = z
        else:
            lo = z
    # No tolerance claim if binary64 cannot resolve the tested interval.
    return y-4*sy/7, "resolution", k, abs(R), tau


def paths(model, w, method, limit=LIMIT):
    f, d = load(w), trace(w)
    x, omega = 0., 1.
    history = []
    calls = probes = 0
    before, action = None, "initial"
    used, target = 0., 0.
    for n in range(limit+1):
        u = inverse(x)
        s = 2*x-u-f
        r = model.residual(x, f)
        uses_fe = method.startswith("FE") or method in ("secant", "refresh")
        calls += int(uses_fe)
        probes += int(not method.startswith("FE"))
        cost = s if uses_fe else r
        status = ("stop" if abs(cost) <= RELATIVE_TOL*f else
                  "guard" if abs(x) > 1.e4*d else "limit" if n == limit else "continue")
        yield [w, method, n, x, abs(x-before)/d if n else "", r/f, s/f, abs(x-d)/d,
               abs(s-r)/f, calls, probes, action, used/f, target/f, status]
        if status != "continue":
            return
        before = x
        action = method
        if method == "FE":
            x -= 4*s/7
        elif method == "FE-Newton":
            x -= s/(2-1/(2+3*u*u))
        elif method == "FE-secant":
            if history:
                y, t, _ = history[-1]
                x -= s*(x-y)/(s-t)
            else:
                x -= s
        elif method == "raw":
            x -= r
        elif method == "fixed":
            x -= .5*r
        elif method == "Aitken":
            if history:
                prev = history[-1][2]
                assert prev != r
                omega *= -prev/(r-prev)
            x -= omega*r
        elif method in ("FE-IQN", "IQN"):
            residual, col = (s, 1) if uses_fe else (r, 2)
            if not history:
                x -= residual
            else:
                X = np.array([x-v[0] for v in history[-5:]])
                V = np.array([residual-v[col] for v in history[-5:]])
                assert V@V > 0
                c = -residual*V/(V@V)
                x += X@c - (residual+V@c)
        elif method == "refresh":
            # M(z)=M(x)-R(x) is solved on the positive branch.
            x = model.solve(f+r-s)
        elif method == "secant":
            if not history:
                action = "prepare"
                x -= 4*s/7
            else:
                x, action, k, used, target = secant_correct(model, history[-1], (x, s, r))
                probes += k
        else:
            raise KeyError(method)
        history.append((before, s, r))


def path_table():
    model = Bar.fit(*TRAIN[0])
    rows = []
    for j in range(1, 41):
        w = j/20
        for method in METHODS:
            rows.extend(paths(model, w, method))
    return (["interior", "method", "iteration", "trace", "increment", "proxy_residual",
             "physical_residual", "displacement_error", "force_error", "physical_evaluations",
             "proxy_evaluations", "previous_action", "inner_residual", "inner_tolerance",
             "status"], rows)

def bifurcation_table():
    """Use displacement coordinates in the learned update, without the logistic reduction."""
    rows = []
    model = Bar.fit(*TRAIN[0])
    f = load(1.5)
    p = model.solve(f)
    t = model.tangent(f)
    for j in range(120, 246):
        z = j/100
        omega = z/t
        x = 0.
        for _ in range(1199):
            x -= omega*model.residual(x, f)
        y = x-omega*model.residual(x, f)
        left, right = sorted([x, y])
        u = sqrt(max(0., z*z-4))/2
        scale = omega*model.B
        rows.append([z, omega, abs(1-z), p, left, right, p+(min(1-z/2, 0)-u)/scale,
                     p+(min(1-z/2, 0)+u)/scale, 5-z*z if z >= 2 else ""])
    return (["scaled_tangent", "weight", "local_factor", "root", "observed_low", "observed_high",
             "branch_low", "branch_high", "two_step_multiplier"], rows)


def rate_table():
    # Both critical curves are in error coordinates for scalar real recurrences.
    rows = []
    model = Bar.fit(*TRAIN[0])
    f = load(1.5)
    omega = 2/model.tangent(f)
    p = model.solve(f)
    u = -omega*model.B*p
    v = .75
    for i in range(1, 2**19+1):
        u = (-1-u)*u
        v -= v*v/2
        if i <= 80 or i & (i-1) == 0:
            rows.append([i, u, v, i*u*u, i*v])
    return ["iteration", "signed_error", "majorant_gap", "scaled_square", "scaled_gap"], rows


def anchor_table():
    rows = []
    for name, k, a, e in [("fixed", 3., 1.5, 1/6), ("window", 3., 1.5, 1/6),
                          ("endpoint", 2., 1.125, .125)]:
        def R(x):
            return max(x-a, k*(x-1))
        hist = [0., 1/(1+e)]
        for i in range(18):
            x = hist[-1]
            y = hist[-2] if name == "window" else hist[0]
            rows.append([name, i, k, a, x, R(x), y, "" if i == 0 else abs(x-hist[-2])])
            if R(x) == 0.:
                break
            hist.append(x-R(x)*(x-y)/(R(x)-R(y)))
    return ["memory", "accelerated_steps", "slope_ratio", "break_load", "trace",
            "residual", "stored_trace", "step"], rows


def horizon_table():
    rows = []
    for n in [*range(1, 41), *[2**k for k in range(6, 17)]]:
        e = 1/(4*n)
        c = (1-e)/(1+e)
        start = 1/(1+e)
        x = start
        # One current difference, always with the same anchor at zero.
        for _ in range(n):
            r = max(x-1-e, 2*(x-1))
            x -= r*x/(r+1+e)
        rows.append([n, e, start, x, abs(x-1), c, n*abs(x-1), 1/16, 9.])
    return (["accelerated_steps", "width", "initial_trace", "final_trace", "absolute_error",
             "coordinate_factor", "scaled_error", "lower", "upper"], rows)


def pulse(z):
    """Evaluate the compact hat in local coordinates, avoiding large cancellation."""
    return max(0., 2-abs(z-1))


def hinge_table():
    # Fixed interface d=3. At this point T(1)=3 and R(3)=5-f.
    rows = []
    for i in [*range(2, 51), 64, 100, 200, 400, 800, 1600]:
        h = 1/(2*i+1)
        u, v = inverse(3-h), inverse(3+h)
        p0 = (v-u)/(2*h)
        mid = (v+u)/2
        magnitude = h/2
        g = 1+magnitude
        k = (g-mid)/h
        r = trace(g)-3
        tangent = p0+1/h**2
        reaction = 5-magnitude+tangent*r
        target = (magnitude-1)/r
        ell = (target-p0)*h**2
        derivative = 2-2*target+(2+3*g*g)*target**2
        # One linearized interior correction at the same trace.
        new = g-r/(2+3*g*g)
        rows.append([i, 3*(2*i+1)+1, h, p0, mid, k, magnitude, abs(reaction-5), ell,
                     target, derivative, 2-tangent, new-1, 18*h*h])
    return (["level", "samples", "spacing_half", "base_tangent", "interpolant", "readout",
             "direct_force_error", "pulled_force_error", "balanced_weight", "balanced_tangent",
             "pullback_slope", "direct_slope", "corrected_error", "upper_bound"], rows)


def hidden_table():
    """Two networks on exactly the same interpolation data. Never differentiate at a corner."""
    i = 2
    h = 1/(2*i+1)
    u, v = inverse(3-h), inverse(3+h)
    p0 = (v-u)/(2*h)
    mid = (v+u)/2
    a = (1-mid)/h
    y = 1+h/2
    p = (h/2-1)/(trace(y)-3)
    b, ell = a+.5, (p-p0)*h*h
    rows = []
    for j in range(-500, 501):
        z = 25*j/500
        x = 3+z*h**3
        base = mid+p0*(x-3)
        f1, f2 = h*pulse(z), h*pulse(-z)
        g = base+((a+1)*f1+(a-1)*f2)/2
        n = base+((b+ell)*f1+(b-ell)*f2)/2
        direct = 2*x-g-5
        pulled = ""
        if -1 < z < 1:
            pulled = 2*x-n-4+p*(trace(n)-x)
        rows.append([z, x, inverse(x), base, g, 2*x-inverse(x)-5, direct, n, pulled])
    return ["local_coordinate", "trace", "reference", "interpolant", "unstable_prediction",
            "physical_residual", "direct_residual", "balanced_prediction", "pullback_residual"], rows


def tables():
    return {"bar-fit": material_table(), "bar-history": path_table(),
            "bar-stability": bifurcation_table(), "bar-rates": rate_table(),
            "bar-memory": anchor_table(), "bar-horizons": horizon_table(),
            "bar-force": hinge_table(), "bar-hidden": hidden_table()}
