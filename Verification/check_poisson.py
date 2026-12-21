"""Recompute the 714 Poisson rows with discrete tridiagonal solves in each sine mode."""
from collections import defaultdict
from pathlib import Path
import csv
import numpy as np
from scipy.linalg import solve_banded

ROOT = Path(__file__).resolve().parents[1]


def check(grid, rough, method, rule, rows):
    m = int(grid)
    h = 1/m
    x = np.arange(2*m+1) * h
    terms = [(1, 1, 1.), (1, 2, .22), (2, 1, .16)]
    if rough == "mode15":
        terms.append((1, 15, .001))
    modes = sorted(set(k for _, k, _ in terms))
    w = 1 if rule == "two_cells" else m//16
    A, B = m + w, m - w
    U, exact = (np.zeros((2*m+1, len(modes))) for _ in range(2))
    errors = np.zeros_like(U)
    rates = np.zeros(len(modes))
    for j, k in enumerate(modes):
        lam = 2 + 4*np.sin(k*np.pi*h/2)**2

        def interior(rhs):
            bands = np.full((3, len(rhs)), -1.)
            bands[1] = lam
            return solve_banded((1, 1), bands, rhs)

        def lift(length):
            # Boundary values 0 and 1 on the ends of a strip.
            rhs = np.zeros(length-1)
            rhs[-1] = 1
            return np.r_[0., interior(rhs), 1.]

        force = np.zeros(len(x))
        for a, b, c in terms:
            if k == b:
                profile = c*np.sin(a*np.pi*x/2)
                exact[:, j] += profile
                force += np.pi**2*((a/2)**2 + b**2)*profile
        U[1:-1, j] = interior(h*h*force[1:-1])
        if method == "Schwarz":
            left = np.zeros_like(x)
            left[:A+1] = lift(A)
            q = left[B]
            blend = np.clip((A - np.arange(len(x)))/(A-B), 0, 1)
            errors[:, j] = U[A, j]*(left*blend + q*left[::-1]*(1-blend))
            rates[j] = q*q
        else:
            assert method in ("DN", "Robin")
            phi = lift(m)
            # The interface row receives half of the transverse stencil.
            s = lam/2 - phi[-2]
            rates[j] = .5 if method == "DN" else ((2.5*h-s)/(2.5*h+s))**2
            errors[:, j] = U[m, j]*rates[j]*np.r_[phi, phi[-2::-1]]

    V = np.sin(np.pi*np.outer(modes, np.arange(m+1)*h))
    disc = np.max(np.abs((U-exact) @ V))
    for sweep, row in enumerate(rows, 1):
        assert sweep == int(row["sweep"])
        if method == "Schwarz":
            assert float(row["physical_overlap"]) == 2*w*h
        err = np.max(np.abs(errors @ V))
        # Subtracting two O(1) fields loses digits in the fine-grid discretization error.
        np.testing.assert_allclose(disc, float(row["max_discretization_error"]), rtol=0., atol=1e-12)
        np.testing.assert_allclose(err, float(row["max_iteration_error"]), rtol=2e-9, atol=2e-14)
        assert (err <= 1e-8) == (sweep == len(rows))
        errors *= rates


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    histories = defaultdict(list)
    with (ROOT / "assets/readme/poisson.csv").open(encoding="utf8", newline="") as f:
        for item in csv.DictReader(f):
            histories[tuple(item[k] for k in ("cells_per_unit", "solution", "method", "overlap_rule"))].append(item)
    assert len(histories) == 19 and sum(map(len, histories.values())) == 714
    for args, data in histories.items():
        check(*args, data)
    print("Recomputed all 714 sweeps in 19 histories using discrete boundary solves.")
