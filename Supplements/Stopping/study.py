"""Evaluate an increment threshold on all stored loop designs and ten consecutive seeds.

Run from the repository root after installing Experiments/requirements.txt.
The reference FE operator is used offline to measure error and balance.
"""
import argparse
import csv
import io
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from Experiments import trace_operator as model
import numpy as np

if not __debug__:
    raise RuntimeError("The checks require enabled assertions")

OUT = Path(__file__).with_name("runs.csv")
THRESHOLD = 1e-6
SEEDS = range(617, 627)
norm = np.linalg.norm


def raw_audit(D, N, F, P, sim):
    """Recreate the raw trajectory and measure the force and field energy terms."""
    A = N + D
    z = F @ np.array([1.2, -.4, .8, .2, -.2, .3, -.15])
    f = A @ z
    x = np.zeros_like(z)
    rows = {}
    kl, _, el = model.subdomain(True)
    kr, _, er = model.subdomain(False)
    for row in sim["traces"]["FE-NO"]:
        true = A @ x - f
        learned = N @ x + model.forward(P, x, F) - f
        defect = learned - true
        score = true @ np.linalg.solve(N, true)
        error = (x-z) @ A @ (x-z)
        dl, dr = el @ (x-z), er @ (x-z)
        volume = dl @ kl @ dl + dr @ kr @ dr
        np.testing.assert_allclose(volume, error, rtol=1e-11, atol=1e-14)
        np.testing.assert_allclose(norm(true)/norm(f), row["residual"], atol=1e-13)
        np.testing.assert_allclose(norm(x-z)/norm(z), row["displacement"], atol=1e-13)
        assert error <= score + 1e-13
        rows[row["k"]] = [norm(learned)/norm(f), norm(defect)/norm(f), volume, score]
        x = x - sim["omega"] * np.linalg.solve(N, learned)
    return rows


def study():
    ref = json.loads((ROOT/"Experiments"/"trace_results.json").read_text(encoding="utf8"))
    _, D, _ = model.subdomain(True)
    _, N, _ = model.subdomain(False)
    F = model.features()
    for seed in SEEDS:
        P, test = model.train(D, F, np.random.default_rng(seed))
        sim = model.simulate(D, N, F, P)
        if seed == ref["seed"]:
            model.compare(model.round_tree(sim["traces"]), ref["traces"])
        raw = raw_audit(D, N, F, P, sim)
        for name, history in sim["traces"].items():
            first = next((r for r in history[1:] if r["increment"] <= THRESHOLD), None)
            hit = [first[k] for k in ("k", "increment", "residual", "displacement")] if first else [""]*4
            extra = raw[first["k"]] if name == "FE-NO" and first else [""]*4
            switches = sum(r["action"] in {"fallback", "refresh"} for r in history)
            yield [seed, name, float(test), *hit, *extra, history[-1]["k"], history[-1]["residual"], switches]


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    buf = io.StringIO()
    tab = csv.writer(buf, lineterminator="\n")
    tab.writerow(["seed", "method", "test_error", "first_step", "increment", "true_residual",
                  "trace_error", "raw_residual", "reaction_defect", "full_energy_squared",
                  "dual_score_squared", "last_step", "last_true_residual", "fallback_or_refresh_count"])
    for row in study():
        tab.writerow([format(v, ".10g") if isinstance(v, (np.floating, float)) else v for v in row])
    if args.write:
        OUT.write_bytes(buf.getvalue().encode())
    got = list(csv.reader(io.StringIO(buf.getvalue())))
    with OUT.open(encoding="utf8", newline="") as f:
        ref = list(csv.reader(f))
    assert got[0] == ref[0] and len(got) == len(ref) == 1+4*len(SEEDS)
    for a, b in zip(got[1:], ref[1:], strict=True):
        for i, (v, w) in enumerate(zip(a, b, strict=True)):
            if i in (0, 1, 3, 11, 13) or not v or not w:
                assert v == w, (a[:2], got[0][i], v, w)
            else:
                np.testing.assert_allclose(float(v), float(w), rtol=2e-4, atol=1e-11)
    for method in ("FE-FE", "FE-NO", "guarded", "cached"):
        rows = [r for r in got[1:] if r[1] == method and r[3]]
        values = [float(r[5]) for r in rows]
        print(method, len(rows), "crossings", sorted({int(r[3]) for r in rows}),
              (min(values), max(values)) if values else "none")


if __name__ == "__main__":
    main()
