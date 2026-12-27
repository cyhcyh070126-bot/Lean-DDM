"""Check FE equilibrium, fitted coefficients, accepted steps and analytic limits."""
from collections import defaultdict, Counter
from math import isclose, sqrt

import numpy as np
from scipy.optimize import brentq

import fitted_bar as fb


def near(a, b, tol=7.e-12):
    assert isclose(a, b, abs_tol=tol, rel_tol=tol), (a, b)


def local(x):
    bound = 1+abs(x)
    return brentq(lambda v: v**3+2*v-x, -bound, bound, xtol=1.e-15)


def fitted(a, b):
    t, u = 2*a+a**3, 2*b+b**3
    B = (a/t-b/u)/(u-t)
    return a/t+B*t, B


def fit(data):
    for a, b, A, B, w, f, d, p, Q, delta, ef, ex, s, omega, gap in data:
        A0, B0 = fitted(a, b)
        near(A, A0)
        near(B, B0)
        near(2*d-local(d), f)
        near(d*(A-B*d)-w, delta)
        near(p*(2-A+B*p), f)
        D = (2+a*a)*(2+b*b)*(2+a*a+a*b+b*b)
        near(-D*delta, w*(w-a)*(w-b)*Q)
        near((p-d)*(2-A+B*(p+d)), delta)
        near(abs(delta)/f, ef)
        near(ex, p/d-1)
        near(s, 2-A+2*B*p)
        near(gap, abs(2*p-local(p)-f)/f)
        near(omega*s, 2.)


def histories(data):
    bins = defaultdict(list)
    for row in data:
        bins[tuple(row[:2])].append(row)
    assert len(bins) == 400
    A, B = fitted(*fb.TRAIN[0])
    stats = Counter()
    for (w, method), rows in bins.items():
        f, d = 3*w+2*w**3, 2*w+w**3
        assert len(rows) <= 81 and rows[-1][-1] in {"stop", "limit", "guard"}
        n = len(rows)-1
        stats[method, rows[-1][-1]] += 1
        for i, row in enumerate(rows):
            _, _, j, x, dx, r, s, error, force, calls, probes, action, used, budget, status = row
            assert i == j
            near(r*f, 2*x-x*(A-B*x)-f)
            near(s*f, 2*x-local(x)-f)
            near(error, abs(x/d-1))
            near(force, abs(s-r))
            phys = method.startswith("FE") or method in ("refresh", "secant")
            assert calls == (j+1 if phys else 0)
            assert probes >= (0 if method.startswith("FE") else j+1)
            assert (status == "stop") == (abs(s if phys else r) <= 1.e-10)
            assert status == "continue" or i == n
            if not i:
                assert x == 0 and dx == "" and action == "initial"
                continue
            y = rows[i-1][3]
            R, S = np.array(rows[i-1][5:7])*f
            near(dx, abs(x-y)/d)
            if action in ("FE", "prepare", "resolution"):
                near(x, y-4*S/7)
            elif method == "FE-Newton":
                # Solve the full two-by-two Newton system on the equilibrated interior.
                J = np.array([[2+3*local(y)**2, -1.], [-1., 2.]])
                near(x, y+np.linalg.solve(J, [0., -S])[1])
            elif method.startswith("FE-") and i == 1:
                near(x, y-S)
            elif method == "FE-secant":
                u = rows[i-2][3]
                T = rows[i-2][6]*f
                near(x, (u*S-y*T)/(S-T))
            elif method == "refresh":
                near(r*f, R-S)
            elif action == "two-point":
                u = rows[i-2][3]
                P, T = np.array(rows[i-2][5:7])*f
                sec = (R-S)+(x-y)*((R-S)-(P-T))/(y-u)
                near(abs(r*f-sec), used*f)
                near(.035*abs(T*S), budget*f)
                assert used <= budget and abs(x-y) <= abs(S)
                assert abs(s)*f <= .5*abs(S)
            elif method == "fixed":
                near(x, y-.5*R)
            elif method == "raw" or i == 1:
                near(x, y-R)
            elif method == "Aitken":
                u = rows[i-2][3]
                near(x, (f+B*y*u)/(2-A+B*(y+u)))
            elif method in ("IQN", "FE-IQN"):
                if phys:
                    R = S
                u = np.array([z[3] for z in rows[max(i-6, 0):i-1]])
                v = np.array([z[6 if phys else 5] for z in rows[max(i-6, 0):i-1]])
                c = np.linalg.lstsq((R/f-v).reshape(1, -1), [-R/f], rcond=1.e-12)[0]
                near(x, y+(y-u)@c)
            else:
                raise ValueError(row)
    assert stats["raw", "limit"] == 24 and sum(n for (_, s), n in stats.items() if s == "stop") == 376
    print(len(bins), "bar histories,", len(data), "states,", stats["raw", "limit"], "budget limits")


def pulses(data, hidden):
    for i, samples, h, p, mid, k, direct, pulled, ell, t, slope, grad, corr, bound in data:
        assert samples == 3*(2*i+1)+1 and abs(ell) <= 1 and abs(k) <= 1
        near(h*(samples-1), 3.)
        u = 1+h/2
        near(2*3-u+((2*u+u**3)-3)*t, 4.)
        near(p+ell/h**2, t)
        near(direct, h/2)
        assert pulled > 2/h and grad < 0 < slope
        assert 0 <= corr <= bound
        near(corr, ((u-1)**2*(2*u+1))/(2+3*u**2))
    sign = []
    for z, x, y, base, out, s, reported, bal, pull in hidden:
        near(y, local(x))
        near(s, 2*x-y-5)
        near(reported, 2*x-out-5)
        if abs(z) == 25:
            near(out, y)
            near(bal, y)
        if z == 0:
            near(reported, 0)
            near(pull, 0)
        if abs(z) < 1:
            near(pull, 2*x-bal-4+data[0][9]*(2*bal+bal**3-x))
        if abs(reported) > 1.e-11:
            sign.append(np.sign(reported))
    assert np.count_nonzero(np.diff(sign)) == 3


def dynamics(data):
    A, B = fitted(*fb.TRAIN[0])
    for z, omega, gain, p, x, y, l, h, mu in data["bar-stability"][1]:
        step = lambda d: d-omega*((2-A)*d+B*d*d-11.25)
        near(z, omega*((2-A)+2*B*p))
        near(gain, abs(1-z))
        near(step(l), h)
        near(step(h), l)
        assert min(abs(step(x)-y), abs(step(y)-x)) < 1.e-12
        if mu != "":
            near(mu, (1-omega*(2-A+2*B*l))*(1-omega*(2-A+2*B*h)))
    for mode, n, k, a, x, r, y, _ in data["bar-memory"][1]:
        near(r, max(x-a, k*(x-1)))
        if mode != "window":
            e = (1/6 if mode == "fixed" else .125)
            near(x, 1/(1+e*(1-k/a)**n))
            assert y == 0
    for n, e, y, x, gap, c, scaled, lo, hi in data["bar-horizons"][1]:
        near(x, 1/(1+e*(-c)**n), 1.e-10)
        assert lo <= n*gap <= hi
    n, u, v, c, w = data["bar-rates"][1][-1]
    assert n == 524288 and abs(c-.5) < .001 and abs(w-2) < .0001


def check():
    data = fb.tables()
    fit(data["bar-fit"][1])
    histories(data["bar-history"][1])
    pulses(data["bar-force"][1], data["bar-hidden"][1])
    dynamics(data)
    print(sum(len(t[1]) for t in data.values()), "bar rows checked")


if __name__ == "__main__":
    check()
