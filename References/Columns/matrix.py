"""Independent whole-grid check of the ten straight cuts and the linear staircase."""
from pathlib import Path
from fractions import Fraction
import csv
import numpy as np

HERE = Path(__file__).resolve().parent


def difference_matrix():
    # Row-major ordering. Assemble the full operator from edge energies, without
    # using the local stencil code, the two patch matrices or the visualizations.
    rows, cols = 9, 15
    rx = np.ones(cols + 1)
    rx[[2,12]] = 3
    rx[[5,9]] = 2
    conductance = np.outer([1,1,2,3,4,5,4,2,1], 1/rx)
    conductance[:4,:8] *= 8
    conductance[-4:,8:] *= 8
    dx = np.diff(np.pad(np.eye(cols), ((1,1),(0,0))), axis=0)
    dy = np.diff(np.pad(np.eye(rows), ((1,1),(0,0))), axis=0)
    gx, gy = np.kron(np.eye(rows),dx), np.kron(dy,np.eye(cols))
    return gx.T @ (conductance.ravel()[:,None]*gx) + gy.T @ gy


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    K = difference_matrix()
    assert np.linalg.eigvalsh(K)[0] > 0
    I = np.eye(len(K))
    col = np.tile(np.arange(1,16),9)
    # For each patch form the full error map from a residual correction.
    def update(indices):
        R = I[indices,:]
        correction = np.linalg.solve(R @ K @ R.T, R @ K)
        return I - R.T @ correction

    left = update(col < 13)
    right = update(col > 3)

    def score(cuts):
        take = col <= np.repeat(cuts,15)
        T = np.where(take[:,None],left,right)
        return np.abs(T @ T).sum(axis=1).reshape(9,15).max(axis=1)

    with (HERE/"gains.csv").open(encoding="utf8") as stream:
        records = [r for r in csv.DictReader(stream) if r["gamma"]=="0"]
    assert [int(r["cut"]) for r in records] == list(range(3,13))
    errors = np.array([score([m]*9) for m in range(3,13)])
    straight = errors.max(axis=1)
    for gain,row in zip(straight,records,strict=True):
        assert Fraction(row["lower_gain"]) < Fraction(float(gain)) < Fraction(row["upper_gain"])
    cuts = 3 + errors.argmin(axis=0)
    assert cuts.tolist() == [10,10,10,10,9,7,7,7,7] and 3 + straight.argmin() == 9
    per_row = score(cuts)
    assert np.max(np.abs(per_row-errors.min(axis=0))) < 1e-12
    assert 0.0468281172 < per_row.max() < 0.0468281271
    print("Straight gains",straight)
    print("Rowwise cuts",cuts)
    print("Peak",per_row.max(),"relative reduction",1-per_row.max()/straight.min())


if __name__=="__main__":
    main()
