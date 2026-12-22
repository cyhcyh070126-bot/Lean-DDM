"""Compile the two worked Lean consequences in TwoPass.md and check the finite grid data."""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import csv
import os
import re
import subprocess
import tempfile

from check_stencil import verify

HERE = Path(__file__).resolve().parent


def finite_check():
    measured = {}
    assert verify(measured) == (220, 715, 6578)
    grids = defaultdict(dict)
    with (HERE / "Figures/cuts.csv").open(encoding="utf8", newline="") as f:
        for row in csv.DictReader(f):
            length, a, b, m = (int(row[key]) for key in ("L", "a", "b", "m"))
            values = grids[length, a, b]
            left, right, q = measured.pop((m, length, a, b))
            peak = max(left, right)
            assert peak == q * max(Fraction(m, b), Fraction(length - 1 - m, length - a))
            assert m not in values and abs(float(peak) - float(row["peak"])) < 1e-12
            values[m] = peak
    assert not measured
    ties = misses = total = 0
    assert set(grids) == {(length, a, b) for length in range(3, 13)
                          for a in range(2, length) for b in range(1, a)}
    for (length, a, b), values in grids.items():
        assert set(values) == set(range(b, a))
        denominator = length - a + b
        k, r = divmod(b * length, denominator)
        minimum = min(values.values())
        winners = {m for m, value in values.items() if value == minimum}
        assert winners == ({k} if r else {k - 1, k})
        ties += len(winners) == 2
        x = Fraction(b * (length - 1), denominator)
        misses += x % 1 != Fraction(1, 2) and round(x) not in winners
        total += len(values)
    assert (len(grids), total, ties, misses) == (220, 715, 39, 8)
    print("220 grids, 715 cuts, 39 ties, 8 strict rounding failures away from half integers")


def main():
    if not __debug__ or not os.getenv("LEAN_PATH"):
        raise SystemExit("Run lake env python References/check_cut_example.py with assertions on")
    finite_check()
    page = (HERE / "TwoPass.md").read_text(encoding="utf8")
    section = page.split("### A direct integer formula", 1)[1].split("## Four interior", 1)[0]
    proofs = re.findall(r"^```lean\n(.*?)^```", section, re.M | re.S)
    names = ["CutRule.optimal_iff", "CutRule.rounding_failure"]
    out = Path(tempfile.mkdtemp(prefix="ddm-cut-example-"))
    deps = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *deps]))
    args = ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-o"]
    (out / "OptimalCut.lean").write_bytes((HERE / "OptimalCut.lean").read_bytes())
    built = subprocess.run([*args, "OptimalCut.olean", "OptimalCut.lean"], cwd=out, env=env,
                           stdout=subprocess.PIPE, encoding="utf8")
    if built.returncode:
        print(built.stdout)
        built.check_returncode()
    for code, name in zip(proofs, names, strict=True):
        if (not code.startswith("import OptimalCut\n") or "theorem " + name + " " not in code
                or re.search(r"\b(?:admit|sorry|axiom)\b", code)):
            raise ValueError("Expected a complete proof of " + name)
        mod = "Rule" if name == names[0] else "Rounding"
        (out / (mod + ".lean")).write_bytes((code + "\n#print axioms " + name + "\n").encode())
        run = subprocess.run([*args, mod + ".olean", mod + ".lean"], cwd=out, env=env,
                             stdout=subprocess.PIPE, encoding="utf8")
        print(run.stdout, flush=True)
        run.check_returncode()
        match = re.search(re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", run.stdout)
        assert match and {ax.strip() for ax in match[1].split(",")} <= {
            "propext", "Classical.choice", "Quot.sound"}
        subprocess.run(["leanchecker", "-v", mod], cwd=out, env=env, check=True)
    print("Replayed the closed formula and the rounding example in", out)


if __name__ == "__main__":
    main()
