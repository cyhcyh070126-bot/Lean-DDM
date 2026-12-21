"""Reproduce the overlapping P1 experiment and check every trace against discrete modes."""
import argparse
import csv
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu

TABLE = Path(__file__).with_name("overlap.csv")
WIDTHS = (32, 16, 8, 4)  # d = 1 / denominator
MESHES = (32, 64, 128)   # h = 1 / mesh
TOL = 1e-8


def dirichlet(nx, ny):
    """Assemble unit-diffusivity P1 stiffness on an nx by ny grid of squares.

    Each square uses the southwest to northeast diagonal. Both right triangles
    have the same local matrix in the order (right angle, leg, leg).
    """
    ids = np.arange((ny + 1) * (nx + 1)).reshape(ny + 1, nx + 1)
    sw = ids[:-1, :-1].ravel()
    se, nw, ne = sw + 1, sw + nx + 1, sw + nx + 2
    triangles = np.vstack((np.stack([se, sw, ne], 1), np.stack([nw, sw, ne], 1)))
    local = np.array([[2, -1, -1], [-1, 1, 0], [-1, 0, 1]]) / 2
    rows = np.repeat(triangles, 3, axis=1).ravel()
    cols = np.tile(triangles, (1, 3)).ravel()
    matrix = coo_matrix((np.tile(local.ravel(), len(triangles)), (rows, cols)),
                        shape=(ids.size, ids.size)).tocsc()
    interior = ids[1:-1, 1:-1].ravel()
    boundary = np.setdiff1d(ids, interior)
    solve = splu(matrix[interior][:, interior]).solve
    coupling = matrix[interior][:, boundary]

    def extend(values):
        u = values.ravel().copy()
        u[interior] = solve(-(coupling @ u[boundary]))
        return u.reshape(ids.shape)

    return extend


def run(mesh, denominator):
    """Solve both local systems in order. The first left/right pair is n = 0."""
    if mesh % denominator:
        raise ValueError("The two interfaces must be mesh lines.")
    w = mesh // denominator
    a, b = mesh + w, mesh - w
    y = np.arange(mesh + 1) / mesh
    x = np.arange(2 * mesh + 1) / mesh
    truth = np.outer(y, x)
    left_ref, right_ref = truth[:, :a+1], truth[:, b:]
    extend = dirichlet(a, mesh)  # congruent rectangles, one factorization
    modes = np.array([1, 3])
    waves = np.sin(np.outer(y, modes * np.pi))
    waves[[0, -1]] = 0
    amplitude = np.array([1.0, 0.2])
    trace = truth[:, a] + waves @ amplitude

    # Independent reference from the five-point interior difference equation.
    gamma = 2 * np.arcsinh(np.sin(modes * np.pi / (2 * mesh)))
    rho = (np.sinh(gamma * b) / np.sinh(gamma * a)) ** 2
    q = (b / a) ** 2
    records = []
    for n in range(200):
        left = left_ref.copy()
        left[:, -1] = trace
        left = extend(left)
        right = right_ref.copy()
        right[:, 0] = left[:, b]
        right = extend(right)
        returned = right[:, a-b]
        errors = left - left_ref, right - right_ref
        if n == 0:
            fields = errors
        error = max(np.abs(field).max() for field in errors)
        change = np.abs(returned - trace).max()
        expected = waves @ (amplitude * rho ** (n+1))
        np.testing.assert_allclose(returned - truth[:, a], expected, atol=3e-12, rtol=0)
        np.testing.assert_allclose(error, np.abs(trace - truth[:, a]).max(),
                                   atol=3e-12, rtol=0)
        bound = change / (1-q)
        if error > bound + 3e-12:
            raise ArithmeticError("Nodal error exceeded the barrier estimate.")
        records.append(dict(mesh=mesh, denominator=denominator, n=n, error=error,
                            change=change, bound=bound, mode1_factor=rho[0]))
        if error <= TOL:
            return records, fields
        trace = returned
    raise ArithmeticError("Failed to reach the requested accuracy.")


def experiment(check):
    data = {}
    for mesh in MESHES:
        for den in WIDTHS:
            data[mesh, den] = run(mesh, den)
        print(f"h=1/{mesh}, first n with E_n <= {TOL:g}:",
              [data[mesh, den][0][-1]["n"] for den in WIDTHS])
    rows = [row for records, _ in data.values() for row in records]
    if check:
        with TABLE.open(encoding="utf8", newline="") as stream:
            saved = list(csv.DictReader(stream))
        for row, ref in zip(rows, saved, strict=True):
            if set(row) != set(ref):
                raise ValueError("Unexpected columns in overlap.csv")
            for name in row:
                np.testing.assert_allclose(row[name], float(ref[name]), rtol=1e-9,
                                           atol=3e-12, err_msg=f"{name} at {ref}")
    else:
        with TABLE.open("w", encoding="utf8", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    print(f"{len(rows)} pairs of finite element solves verified.")
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare with the stored CSV.")
    experiment(parser.parse_args().check)
