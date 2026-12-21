"""Compare a fresh P2 nodal-tie calculation with both stored CSV histories."""
from pathlib import Path
from math import isclose
import argparse
import csv
import json

ROOT = Path(__file__).resolve().parents[1]


def check(data):
    with (ROOT / "assets/readme/tube_p2.csv").open(encoding="utf8", newline="") as f:
        records = list(csv.DictReader(f))
    assert len(records) == 144
    assert 0 <= data["residual"] < 1e-10 and 0 <= data["trueBalance"] < 3e-9
    assert 0 <= data["gradient"] < 1e-7
    assert round(data["reactionAtTruth"], 5) == .18751
    assert round(data["flipped"], 5) == 1.98988

    def same(x, y):
        assert isclose(float(x), y, rel_tol=1e-8, abs_tol=1e-13), (x, y)

    for key, method, end in [("0.100-0", "relaxation", 118), ("0.100-8", "IQN-ILS", 24)]:
        result = data["runs"][key]
        rows = [r for r in records if r["method"] == method]
        assert len(rows) == end + 1
        for k, (row, step) in enumerate(zip(rows, result["history"], strict=True)):
            assert int(row["update"]) == step[0] == k
            same(row["relative_fixed_point_residual"], step[1])
            same(row["relative_trace_error"], step[2])
            assert (step[1] < 1e-7) == (k == end)
            if k == end:
                same(row["exit_FE_imbalance"], result["balance"])
            else:
                assert not row["exit_FE_imbalance"]
        assert all(0 <= x < 1e-10 for x in result["auditDirichlet"][1::2])
        print(method, end, "updates, FE imbalance", result["balance"])
    excursion = data["runs"]["0.200-0"]
    assert excursion["history"][-1][2] > 5 and "balance" not in excursion
    print("Checked all 144 records and the separate relaxation 0.2 excursion.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="quad_results.json produced by tube2.py")
    check(json.loads(parser.parse_args().report.read_bytes()))
