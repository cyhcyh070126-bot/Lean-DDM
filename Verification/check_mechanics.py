"""Replay the small elasticity and nonmatching tests from their reviewed chapter sources."""
from hashlib import sha256
from math import isclose
from pathlib import Path
import json
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def run(folder, chapter, name, digest, report):
    chapter = ROOT / "Supplements" / chapter / "README.md"
    source, = re.findall(r"^```python " + re.escape(name) + r"\n(.*?)^```$",
                         chapter.read_text(encoding="utf8"), re.M | re.S)
    if sha256(source.encode()).hexdigest() != digest:
        raise ValueError(f"Review changed chapter code before replaying {name}")
    (folder / name).write_bytes(source.encode())
    subprocess.run([sys.executable, "-I", name], cwd=folder, check=True)
    return json.loads((folder / report).read_bytes())


def elasticity(data):
    assert (data["face"]["faceRank"], data["face"]["weakRank"]) == (4, 6)
    assert set(data["runs"]) == {"17", "37", "97"}
    for seed, updates, accepts in [("17", 9, 7), ("37", 10, 6), ("97", 10, 7)]:
        runs = data["runs"][seed]
        assert set(runs) == {"test", "FE", "fixed", "refresh", "unchecked", "iqn"}
        assert runs["iqn"]["updates"] == runs["iqn"]["trials"] == updates
        assert len(runs["iqn"]["calls"]) == 3 and runs["iqn"]["accepted"] == accepts
        for policy in ("FE", "unchecked", "fixed", "refresh", "iqn"):
            case = runs[policy]
            hist = case["history"]
            assert len(hist) == case["updates"] + 1
            assert all(0 <= x["field"] <= x["upper"] + 1e-11 for x in hist)
            if policy == "unchecked":
                assert hist[-1]["step"] <= 1e-6 and hist[-1]["field"] > 4e-3
            else:
                assert hist[-1]["upper"] <= 1e-6
    for name, u, count, error in [("FE", 32, 33, 9.22e-7), ("unchecked", 32, 0, 4.39e-3),
                                  ("refresh", 33, 3, 6.34e-7), ("iqn", 9, 3, 5.87e-8)]:
        case = data["runs"]["17"][name]
        assert case["updates"] == u and len(case["calls"]) == count
        assert float(format(case["history"][-1]["field"], ".3g")) == error


def interfaces(data):
    for direction, shift, full, selective in [("forward", .02402, 18, 16), ("reverse", .03534, 15, 13)]:
        result = data[direction]
        assert round(result["badTrace"], 5) == shift
        cases = result["cases"]
        assert set(cases) == {"exact", "unchecked", "all", "selective"}
        assert sum(cases["all"]["calls"]) == full
        assert sum(cases["selective"]["calls"]) == selective
        for name, case in cases.items():
            steps = case["steps"]
            assert all(0 <= x["field"] <= x["bound"] + 1e-11 for x in steps)
            if name == "unchecked":
                assert steps[-1]["residual"] < 1e-6 and steps[-1]["field"] > .05
            else:
                assert steps[-1]["bound"] < 1e-6
    cases = data["forward"]["cases"]
    assert isclose(cases["unchecked"]["steps"][-1]["residual"], 7.43e-7, rel_tol=.001)
    assert isclose(cases["selective"]["steps"][-1]["field"], 7.57e-7, rel_tol=.001)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    folder = Path(tempfile.mkdtemp(prefix="ddm-mechanics-"))
    print("Reports", folder, flush=True)
    elasticity(run(folder, "Reactions", "elasticity.py",
                   "69a316d5a049ea7f52831c82d248891e0f9105e9bf6c1ef85a2fbccb4c7c8d26", "results.json"))
    interfaces(run(folder, "Interfaces", "network.py",
                   "795b2084ece335899a43b799093412e01de9989ee9a8d5443a4eb0a2da1bc7da", "network.json"))
    print("Checked 15 elasticity runs and 8 spring-network runs.")
    subprocess.run([sys.executable, str(ROOT / "Experiments/ReactionBounds/study.py")],
                   cwd=ROOT, check=True)
    subprocess.run([sys.executable, str(ROOT / "Experiments/ReactionBounds/stress.py")],
                   cwd=ROOT, check=True)
