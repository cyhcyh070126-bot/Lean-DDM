"""Public benchmark witnesses, recomputed from the two grids and seed.

The file of binary64 coefficients identifies the particular maps audited
with ball arithmetic. A new LAPACK fit may differ in its last digits.
Regenerating a different map requires replaying the enclosure checks.
"""
import argparse
import json
from pathlib import Path

import numpy as np

from shear import CASES, LOADS, fit, solve_path

HERE = Path(__file__).resolve().parent
WEIGHTS = HERE / "data" / "shear_weights.json"


def proxy(model, f, x):
    P = model.patch
    h, J = P.residual(model.predict(x), f, True)
    tangent = P.bare(J@np.vstack([np.eye(P.p), model.derivative(x)]))
    return P.bare(h), tangent


def tables():
    for case in CASES:
        N = fit(case)
        P = N.patch
        witness = []
        for scale, mode in LOADS:
            f = P.load(scale, mode)
            last = list(solve_path(N, f, "IQN"))[-1]
            assert last["status"] == "stop"
            x = last["x"].copy()
            for _ in range(5):
                r, J = proxy(N, f, x)
                x -= np.linalg.solve(J, r)
            z = P.minimize(f=f)[0]
            witness.append(dict(scale=scale, mode=mode, field=z.tolist(), trace=x.tolist()))
        yield dict(mesh=[case.left, case.right], contrast=case.contrast, beta=case.beta,
                   forms=N.A.tolist(), weights=N.B.tolist(), checkpoints=witness)


def frozen():
    return json.loads(WEIGHTS.read_text(encoding="ascii"))


def check():
    count = 0
    error = 0.
    for current, snapshot in zip(tables(), frozen(), strict=True):
        for key in ("mesh", "contrast", "beta"):
            assert current[key] == snapshot[key]
        for key in ("forms", "weights"):
            a = np.array(current[key])
            b = np.array(snapshot[key])
            error = max(error, np.linalg.norm(a-b)/np.linalg.norm(b))
            assert np.linalg.norm(a-b) < 2.e-8*np.linalg.norm(b)
        for a, b in zip(current["checkpoints"], snapshot["checkpoints"], strict=True):
            assert a["scale"] == b["scale"] and a["mode"] == b["mode"]
            for key in ("field", "trace"):
                assert np.linalg.norm(np.array(a[key])-np.array(b[key])) < 1.e-11
            count += 1
    assert count == len(CASES)*len(LOADS)
    print(f"Regenerated {count} checkpoints. Maximum relative matrix difference {error:.4g}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    if parser.parse_args().write:
        WEIGHTS.parent.mkdir(exist_ok=True)
        WEIGHTS.write_bytes((json.dumps(list(tables()), allow_nan=False, indent=1)+"\n").encode())
    check()
