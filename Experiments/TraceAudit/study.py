"""Paired fixed-mesh tests of an exact and a supervised interface reaction.

Run from the repository root with python -m Experiments.TraceAudit.study.
The default run checks the tables. Use --write only to generate new records.
"""
from pathlib import Path
import argparse
import csv
import io

import numpy as np
from numpy.linalg import norm, solve
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu

from Experiments import trace_operator as net

HERE = Path(__file__).resolve().parent
M = 32
N = M - 1
SEEDS = range(617, 622)
SCALES = (0.01, 1., 10.)
MODES = (1, 15, 31)
TOL = 1e-8
CAP = 64


def assemble(width):
    """Assemble element gradients on the unit-height P1 strip, including the cut."""
    rows, cols, vals = [], [], []
    ids = np.arange((width+1)*(M+1)).reshape(width+1, M+1)
    for i in range(width):
        for j in range(M):
            for offsets in (((0, 0), (1, 0), (1, 1)), ((0, 0), (1, 1), (0, 1))):
                points = np.array(offsets, dtype=float) / M
                basis = np.column_stack((np.ones(3), points))
                grad = np.linalg.inv(basis)[1:]
                K = abs(np.linalg.det(basis)) / 2 * grad.T @ grad
                ix = [ids[i+a, j+b] for a, b in offsets]
                rows.extend(np.repeat(ix, 3))
                cols.extend(np.tile(ix, 3))
                vals.extend(K.ravel())
    shape = (ids.size, ids.size)
    return coo_matrix((vals, (rows, cols)), shape=shape).tocsc(), ids


def reference():
    K, ids = assemble(M)
    ii, cut = ids[1:-1, 1:-1].ravel(), ids[-1, 1:-1]
    lift = -splu(K[ii][:, ii]).solve(K[ii][:, cut].toarray())
    D = K[cut][:, cut].toarray() + K[cut][:, ii] @ lift
    assert np.max(np.abs(lift).sum(axis=1)) <= 1 + 1e-13
    np.linalg.cholesky(D)
    # Preserve the training labels from the published modal calculation.
    j = np.arange(1, M)
    F = np.sqrt(2/M)*np.sin(np.pi/M*np.outer(j, j))
    gamma = 2*np.arcsinh(np.sin(np.pi*j/M/2))
    modal = (F*(np.sinh(gamma)/np.tanh(M*gamma))) @ F.T
    np.testing.assert_allclose(D, modal, atol=2e-14, rtol=0)
    K, ids = assemble(2*M)
    interior = ids[1:-1, 1:-1].ravel()
    assert len(interior) == 1953
    global_solver = splu(K[interior][:, interior])
    X, Y = np.meshgrid(np.arange(1, 2*M)/M, j/M, indexing="ij")
    f = sum(a*(r*r+t*t)*np.sin(r*X)*np.sin(t*Y)
            for r,t,a in [(np.pi/2,np.pi,1.), (np.pi/2,2*np.pi,.22), (np.pi,np.pi,.16)])
    U = global_solver.solve((f/M**2).ravel()).reshape(X.shape)
    b = (f[:M-1]/M**2).ravel()
    # Condense both interior loads. Only the original load has a volume term.
    right = (f[M:][::-1]/M**2).ravel()
    g = f[M-1]/M**2 + lift.T @ (b + right)
    z = U[M-1]
    np.testing.assert_allclose(2*D @ z, g, atol=1e-13, rtol=0)
    cases = {"original": (g, z)}
    for k in MODES:
        prescribed = np.sin(k*np.pi*j/M)
        load = 2*D @ prescribed
        force = np.zeros_like(U)
        force[M-1] = load
        sol = global_solver.solve(force.ravel()).reshape(U.shape)
        np.testing.assert_allclose(sol[M-1], prescribed, atol=1e-13, rtol=0)
        cases[f"mode{k}"] = (load, sol[M-1])
    return D, modal, F, cases


def fit(seed, D, F):
    rng = np.random.default_rng(seed)
    X = rng.normal(size=(1536, N)) @ F.T
    Z = rng.normal(size=(512, N)) @ F.T
    Y = X @ D.T
    P = [rng.normal(0, .08, (N, 48)), np.zeros(48), rng.normal(0, .15, (48, N)),
         rng.normal(0, .45, (N, N)), np.zeros(N)]
    avg, var = [[np.zeros_like(p) for p in P] for _ in range(2)]
    for k in range(1, 3001):
        i = rng.integers(len(X), size=128)
        grad = net.objective(P, X[i], Y[i], F)[1]
        lr = .007 if k <= 1500 else (.002 if k <= 2600 else .0005)
        for p, m, v, d in zip(P, avg, var, grad):
            m *= .9
            m += .1*d
            v *= .999
            v += .001*d*d
            p -= lr*(m/(1-.9**k))/(np.sqrt(v/(1-.999**k))+1e-8)
    def predict(x):
        return net.forward(P, x, F)
    # Fit the available exact linear hypothesis with precisely the same samples.
    coef, _, rank, _ = np.linalg.lstsq(X, Y, rcond=None)
    assert rank == N
    np.testing.assert_allclose(coef.T, D, atol=4e-14, rtol=0)
    def linear(x):
        return x @ coef
    return predict, linear, norm(predict(Z) - Z@D.T)/norm(Z@D.T), norm(linear(Z) - Z@D.T)/norm(Z@D.T)


def trial(D, g, z, predict, method):
    x = np.zeros(N)
    C = norm(solve(2*D, np.eye(N)), np.inf)
    def dual(r):
        return np.sqrt(r @ solve(D, r))
    history = []
    step = step_max = 0.
    for k in range(CAP+1):
        r = 2*D@x-g
        error = norm(x-z, np.inf)
        bound = C*norm(r, np.inf)
        assert error <= bound + 2e-12
        history.append([k, error, bound, norm(r)/norm(g), step/norm(z), "", step, step_max])
        if bound <= TOL or k == CAP:
            break
        d = np.zeros(N) if method == "FE-FE" else predict(x)-D@x
        take = method != "guarded" or dual(d) <= .25*dual(r+d)
        if method == "FE-FE":
            history[-1][5] = "FE"
        elif method == "linear":
            history[-1][5] = "linear"
        else:
            history[-1][5] = "network" if take else "fallback"
        y = x - .25*solve(D, r+d if take else r)
        if method in ("FE-FE", "guarded"):
            before = (x-z) @ D @ (x-z)
            after = (y-z) @ D @ (y-z)
            assert after <= .84*before + 1e-18
        step = norm(x-y)
        step_max = norm(x-y, np.inf)
        x = y
    return history


def check_original(method, seed, hist, saved):
    for k, E, B, R, relative, action, _, _ in hist:
        row = saved.pop((method, str(seed), k))
        assert row["next_reaction"] == action
        values = [float(row[name] or 0) for name in
                  ("max_field_error", "residual_bound", "relative_FE_residual", "relative_increment")]
        np.testing.assert_allclose([E, B, R, relative], values, rtol=2e-5, atol=3e-12,
                                   err_msg=str((method, seed, k)))


def table():
    D, modal, F, cases = reference()
    with (HERE.parents[1] / "assets/readme/matched.csv").open(encoding="utf8", newline="") as f:
        records = list(csv.DictReader(f))
    saved = {(r["method"], r["seed"], int(r["update"])): r for r in records}
    assert len(records) == len(saved) == 504
    yield ["seed", "test_ratio", "probe", "scale", "policy", "updates", "first_step_l2",
           "error_at_l2", "first_step_linf", "error_at_linf", "first_step_relative_l2",
           "final_error", "final_bound", "relative_force", "accepted", "fallback", "zero_reaction_l2"]
    for seed in SEEDS:
        predict, linear, ratio, lin_ratio = fit(seed, modal, F)
        offset = norm(predict(np.zeros(N)))
        print(seed, "DeepONet, least squares, zero-input defect", ratio, lin_ratio, offset, flush=True)
        for key, (g, z) in cases.items():
            for scale in SCALES:
                for method in ("FE-FE", "direct", "guarded", "linear"):
                    if method == "FE-FE" and seed != SEEDS.start:
                        continue
                    model = linear if method == "linear" else predict
                    hist = trial(D, scale*g, scale*z, model, method)
                    if key == "original" and scale == 1 and method != "linear":
                        check_original(method, "" if method == "FE-FE" else seed, hist, saved)
                    first = next((r for r in hist if r[0] > 0 and r[6] < TOL), None)
                    maximum = next((r for r in hist if r[0] > 0 and r[7] < TOL), None)
                    relative = next((r[0] for r in hist if r[0] > 0 and r[4] < TOL), "")
                    k, E, B, R = hist[-1][:4]
                    if method != "direct":
                        assert B <= TOL
                    test = lin_ratio if method == "linear" else ratio
                    yield [seed if method != "FE-FE" else "", test if method != "FE-FE" else "",
                           key, scale, method, k, first[0] if first else "", first[1] if first else "",
                           maximum[0] if maximum else "", maximum[1] if maximum else "", relative,
                           E, B, R, sum(r[5] == "network" for r in hist),
                           sum(r[5] == "fallback" for r in hist),
                           offset if method in ("direct", "guarded") else 0.]
    assert not saved


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    output = io.StringIO()
    writer = csv.writer(output, lineterminator="\n")
    for row in table():
        writer.writerow([format(x, ".12g") if isinstance(x, (float, np.floating)) else x for x in row])
    assert len(output.getvalue().splitlines()) == 193
    path = HERE / "runs.csv"
    if args.write:
        path.write_bytes(output.getvalue().encode())
    else:
        with path.open(encoding="utf8", newline="") as f:
            got = csv.reader(io.StringIO(output.getvalue()))
            saved = csv.reader(f)
            assert next(got) == next(saved)
            for a, b in zip(got, saved, strict=True):
                for i, (x, y) in enumerate(zip(a, b, strict=True)):
                    if i in (1, 7, 9, 11, 12, 13, 16) and x and y:
                        np.testing.assert_allclose(float(x), float(y), rtol=2e-5, atol=3e-12)
                    else:
                        assert x == y, (a, b)
    print("Checked the P1 trace operator, 504 published records and 192 trajectories.")


if __name__ == "__main__":
    main()
