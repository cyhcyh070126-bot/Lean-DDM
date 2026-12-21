"""Reproduce the nonmatching P1 test with rational Schur matrices and a learned trial."""
import argparse
import json
import os
from pathlib import Path
import sys

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
import sympy as s
import mpmath as mp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "Experiments"))
import trace_operator as net

Q = s.Rational
N = 8
M = 11
RATIO = Q(2)
T = (RATIO - 1) / (RATIO + 1)
F = s.Matrix([Q(j * (8 - j) + 3 * (j % 2), 128) for j in range(1, N)])


def real(A):
    return np.array(A.tolist(), dtype="float64")


def coeff(i, j):
    """One value on both triangles of a cell, independent of the trial."""
    if (i >= 5 and j <= 3) or (1 <= i <= 3 and j >= 4):
        return Q(2)
    return Q(1, 2) if (i >= 4 or j <= 1) else Q(3, 2)


def block(m, left, material):
    """Zero values on three outer edges. Unit square, rising diagonal."""
    interior = [(i, j) for i in range(1, m) for j in range(1, m)]
    trace = [(m if left else 0, j) for j in range(1, m)]
    loc = {v: k for k, v in enumerate(interior + trace)}
    K = s.zeros(len(loc))
    for i in range(m):
        for j in range(m):
            k = material(i, j)
            assert Q(1, 2) <= k <= 2
            a, b, c, d = (i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)
            # Orthogonal P1 edge differences on the two right triangles.
            for u, v in [(a, b), (b, d), (a, c), (c, d)]:
                for w in (u, v):
                    if w in loc:
                        K[loc[w], loc[w]] += k / 2
                if u in loc and v in loc:
                    K[loc[u], loc[v]] -= k / 2
                    K[loc[v], loc[u]] -= k / 2
    p = len(interior)
    lift = (-K[:p, :p].inv(method="DM") * K[:p, p:]).col_join(s.eye(m - 1))
    rows = K * lift
    S = rows[p:, :]
    assert rows[:p, :].is_zero_matrix and S == S.T
    return K, S, lift


def transfer(n, m):
    """Sample the coarse linear trace at finer nodes, omitting both endpoints."""
    def hat(j, i):
        return max(0, 1 - abs(i + 1 - Q(n*(j + 1), m)))
    return s.Matrix(m - 1, n - 1, hat)


def quadratic(K, x):
    return (x.T * K * x)[0]


def positive(K):
    """Sylvester test by symmetric elimination with exact positive pivots."""
    assert K == K.T
    while K.rows:
        assert K[0, 0] > 0
        K = K[1:, 1:] - K[1:, 0] * K[0, 1:] / K[0, 0]


def spike(x, col):
    pivot = col.dot(x)
    if pivot == 0:
        assert col.is_zero_matrix
        return s.zeros(len(x))
    assert pivot > 0
    return (col * col.T) / pivot


def update(L, U, x, y):
    low = L + spike(x, y-L*x)
    high = U - spike(x, U*x-y)
    assert low*x == high*x == y
    return low, high


def setup():
    assert net.M == N
    _, D0, _ = block(N, True, lambda i, j: Q(1))
    K, D, lift = block(N, True, coeff)
    W, E, extend = block(M, False, lambda i, j: Q(1))
    R = transfer(N, M)
    # Independently assembled constant-coefficient FE matrices.
    for m, S in ((N, D0), (M, E)):
        np.testing.assert_allclose(real(S), net.subdomain(False, m=m)[1], atol=2e-13, rtol=0)
    right = R.T * E * R
    L, A, U = right + D0/2, right + D, right + 2*D0
    positive(L)
    positive(A - L)
    positive(U - A)
    positive(RATIO**2 * L - U)
    assert L*U != U*L
    true = A.inv(method="DM") * F
    # Independent monolithic comparison with exactly the same trace ties.
    p, r = K.rows-N+1, W.rows-M+1
    J = s.zeros(K.rows + W.rows, p+r+N-1)
    J[:p, :p] = s.eye(p)
    J[p:K.rows, p+r:] = s.eye(N-1)
    J[K.rows:K.rows+r, p:p+r] = s.eye(r)
    J[K.rows+r:, p+r:] = R
    rhs = np.r_[np.zeros((p+r, 1)), real(F)]
    assembled = real(J).T @ real(s.diag(K, W)) @ real(J)
    ref = np.linalg.solve(assembled, rhs)
    lifted = real((lift * true).col_join(extend * R * true))
    np.testing.assert_allclose(real(J) @ ref, lifted, atol=3e-13, rtol=0)
    return L, A, U, true, right, D0


def solve(K, f):
    # Clear denominators before fraction-free elimination.
    factor = s.ilcm(*[x.q for x in K])
    return (factor*K).inv(method="DM") * (factor*f)


def width(L, U):
    a, b = solve(L, F), solve(U, F)
    return F.dot(a-b), (a+RATIO*b)/(1+RATIO)


def run(L, A, U, true, steps):
    initial, _ = width(L, U)
    samples, rows = [], []
    for k in range(steps+1):
        w, c = width(L, U)
        loss = quadratic(A, c-true)
        assert 0 <= loss <= T*w and w <= initial*T**(2*k)
        if k:
            assert w <= T**2 * last
        for x, y in samples:
            assert L*x == U*x == y
        rows.append(dict(k=k, width=float(w), center_loss=float(loss), bound=float(T*w),
                         cap=float(T**(2*k+1) * initial), trace=list(map(float, c))))
        last = w
        if k < steps:
            y = A*c
            samples.append((c, y))
            L, U = update(L, U, c, y)
    return rows


def band(L, U, A, true, x):
    """One full column at the candidate. All values except the report are rational."""
    y = A*x
    low, high = update(L, U, x, y)
    a, b = solve(low, F), solve(high, F)
    lower = quadratic(high, x-b)
    upper = quadratic(low, x-a)
    err = quadratic(A, x-true)
    assert lower <= err <= upper and upper-lower == F.dot(a-b)
    assert 0 <= lower
    # The q-independent auxiliary certificate at scalar zero uses no target column.
    blind = quadratic(U, x) - 2*F.dot(x) + F.dot(solve(L, F))
    assert upper <= blind
    center = (a+RATIO*b)/(1+RATIO)
    corrected = quadratic(A, center-true)
    assert 0 <= corrected <= T*(upper-lower)
    return dict(corrected_loss=float(corrected), corrected_cap=float(T*(upper-lower)),
                corrected=list(map(float, center)), optimistic=float(lower), actual=float(err), guaranteed=float(upper),
                before_test=float(blind), width=float(upper-lower),
                verdict="accept" if upper <= Q(1, 1000) else
                        "reject" if lower > Q(1, 1000) else "undecided")


def trained(right, D0, seed):
    """No training or stopping data from the heterogeneous target."""
    features = net.features()
    params, test = net.train(real(D0), features, np.random.default_rng(seed))
    N0 = real(right)
    f = real(F).ravel()
    x = np.zeros(N-1)
    for i in range(1, 129):
        pred = net.forward(params, x[None, :], features)[0]
        dx = net.ETA*np.linalg.solve(N0, f-N0@x-pred)
        x += dx
        if np.linalg.norm(dx) < 1e-11:
            break
    assert i < 129 and np.all(np.isfinite(x))
    # Freeze the trial on a specified decimal grid before testing its exact reaction.
    z = s.Matrix([Q(int(np.rint(a*10**8)), 10**8) for a in x])
    return z, dict(seed=seed, test_relative_frobenius=float(test), steps=i,
                   last_update_norm=float(np.linalg.norm(dx)))


def control(L, U, A, true, right, D0):
    candidate = solve(right+D0, F)
    nominal = band(L, U, A, true, candidate)
    nominal["trace"] = list(map(float, candidate))
    fits = []
    for seed in range(617, 622):
        z, metrics = trained(right, D0, seed)
        metrics.update(band(L, U, A, true, z))
        base = right + D0
        nominal_check = band(L, U, base, candidate, z)
        metrics.update(nominal_verdict=nominal_check["verdict"],
                       nominal_upper=nominal_check["guaranteed"])
        metrics.update(trace=list(map(float, z)),
                       nominal_loss=float(quadratic(right+D0, z-candidate)),
                       target_imbalance=float(np.linalg.norm(real(A*z-F))))
        fits.append(metrics)
    return nominal, fits


def floating(L, A, U, true):
    """Additional binary64 steps, stopped before all seven directions are exhausted."""
    L, A, U, ref = map(real, (L, A, U, true))
    rhs = real(F)
    rows = []
    for k in range(7):
        a, b = np.linalg.solve(L, rhs), np.linalg.solve(U, rhs)
        x = (a+2*b)/3
        w = (rhs.T@(a-b)).item()
        loss = ((x-ref).T@A@(x-ref)).item()
        assert 0 < loss <= w/3
        if k:
            assert 0 < w <= last/9
        rows.append(dict(k=k, width=w, center_loss=loss, bound=w/3))
        if k == 6:
            break
        last = w
        p, q = (A-L)@x, (U-A)@x
        d, e = (x.T@p).item(), (x.T@q).item()
        assert d > 0 and e > 0
        L, U = L+p@p.T/d, U-q@q.T/e
        assert np.linalg.norm((U-L)@x) < 1e-12
    return rows


def high_precision(L, A, U, true):
    """Recompute independently in high precision. The seventh column completes the basis."""
    with mp.workdps(90):
        def num(K):
            return mp.matrix([[mp.mpf(int(x.p))/int(x.q) for x in row] for row in K.tolist()])
        L, A, U, ref, rhs = map(num, (L, A, U, true, F))
        rows, observations = [], []
        for k in range(N):
            a, b = mp.lu_solve(L, rhs), mp.lu_solve(U, rhs)
            x = (a+2*b)/3
            w = mp.fdot(rhs, a-b)
            loss = mp.fdot(x-ref, A*(x-ref))
            if k == N-1:
                assert mp.norm(A-L) < mp.mpf("1e-58") and mp.norm(U-A) < mp.mpf("1e-58")
                assert mp.norm(x-ref) < mp.mpf("1e-58")
                break
            assert 0 < loss <= w/3
            if k:
                assert w <= last/9
            rows.append(dict(k=k, width=float(w), center_loss=float(loss), bound=float(w/3)))
            last = w
            observations.append((x, A*x))
            p, q = (A-L)*x, (U-A)*x
            d, e = mp.fdot(x,p), mp.fdot(x,q)
            assert d > 0 and e > 0
            L, U = L+p*p.T/d, U-q*q.T/e
            for v, y in observations:
                assert mp.norm(L*v-y)+mp.norm(U*v-y) < mp.mpf("1e-58")
        return rows


def report():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    L, A, U, true, right, D0 = setup()
    rows = run(L, A, U, true, 3)
    high = high_precision(L, A, U, true)
    approx = floating(L, A, U, true)
    for row, ref in zip(approx, high, strict=True):
        for name in ("width", "center_loss", "bound"):
            np.testing.assert_allclose(row[name], ref[name], rtol=1e-6, atol=2e-16)

    for row in rows:
        for key in ("width", "center_loss", "bound"):
            np.testing.assert_allclose(row[key], approx[row["k"]][key], rtol=1e-7, atol=1e-17)
    nominal, fits = control(L, U, A, true, right, D0)
    for fit in fits:
        assert fit["nominal_verdict"] == "accept" and fit["verdict"] == "reject"
        assert fit["corrected_cap"] < 0.001
    assert nominal["verdict"] == "reject" and rows[1]["bound"] < 0.001
    probes = [band(L, U, A, true, v) for v in (solve(L, F), solve(U, F), width(L, U)[1])]
    assert abs(probes[2]["width"] - rows[1]["width"]) < 1e-15
    return dict(dofs=[(N-1)**2, (M-1)**2, N-1], true_trace=list(map(float, true)),
                exact_steps=rows, high_precision=high, nominal=nominal, fits=fits,
                first_trials=dict(zip(("soft", "stiff", "center"), probes)))


def check(actual, saved, path=""):
    if isinstance(saved, dict):
        assert actual.keys() == saved.keys(), path
        for k in saved:
            check(actual[k], saved[k], path + "/" + k)
    elif isinstance(saved, list):
        assert len(actual) == len(saved), path
        for i, (x, y) in enumerate(zip(actual, saved)):
            check(x, y, path + "/" + str(i))
    elif isinstance(saved, float):
        rtol = 3e-7 if "/fits/" in path else 1e-12
        atol = 2e-14 if path.endswith("last_update_norm") else 1e-30
        np.testing.assert_allclose(actual, saved, rtol=rtol, atol=atol, err_msg=path)
    else:
        assert actual == saved, path


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Refresh the table after review")
    args = parser.parse_args()
    data = report()
    result = HERE / "results.json"
    if args.write:
        result.write_bytes((json.dumps(data, indent=2, allow_nan=False) + "\n").encode())
    check(data, json.loads(result.read_bytes()))
    print("Checked P1 assembly, exact rational bounds, 90-digit and binary64 extensions and five nominal fits.")
