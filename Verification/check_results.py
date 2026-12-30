"""Cross-check the numbers in the research guide against the committed records."""
from collections import Counter, defaultdict
from pathlib import Path
import csv
import math

ROOT = Path(__file__).resolve().parents[1]


def read(path):
    return (ROOT / path).read_text(encoding="utf8")


def rows(path):
    with (ROOT / path).open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f))


def group(records, *keys):
    result = defaultdict(list)
    for row in records:
        result[tuple(row[k] for k in keys)].append(row)
    return result


def probes():
    cases = rows("Experiments/TraceAudit/runs.csv")
    assert len(cases) == len(group(cases, "probe", "scale", "seed", "policy")) == 192
    runs = group(cases, "probe", "scale", "policy")
    output = []
    for shape in ("original", "mode1", "mode15", "mode31"):
        for scale in ("0.01", "1", "10"):
            direct, guarded, linear, base = [runs[shape, scale, method] for method in
                                             ("direct", "guarded", "linear", "FE-FE")]
            assert len(base) == 1
            for rs in (direct, guarded, linear):
                assert {int(x["seed"]) for x in rs} == set(range(617, 622))
            for x in guarded:
                assert int(x["accepted"]) + int(x["fallback"]) == int(x["updates"])
            for x in linear:
                assert float(x["test_ratio"]) < 1e-13
                assert x["updates"] == base[0]["updates"]
            assert all(int(x["updates"]) == 64 for x in direct)
            assert all(float(x["final_bound"]) > 1e-8 for x in direct)
            assert all(float(x["final_bound"]) <= 1e-8 for x in base + guarded + linear)
            if shape == "original" and scale == "1":
                for x in direct:
                    assert [x[k] for k in ("first_step_l2", "first_step_linf",
                                            "first_step_relative_l2")] == ["29", "27", "27"]

            def span(key):
                values = [int(x[key]) for x in guarded]
                return str(min(values)) if min(values) == max(values) else f"{min(values)}–{max(values)}"
            res = [100*float(x["relative_force"]) for x in direct]
            output.append(f"| {shape} | {scale} | {min(res):.2f}–{max(res):.2f}% | "
                          f"{base[0]['updates']} | {span('updates')} | {span('accepted')} |")
    direct = [x for x in cases if x["policy"] == "direct"]
    fired = [x for x in direct if x["first_step_l2"]]
    assert len(fired) == 50 and min(float(x["error_at_l2"]) for x in fired) > 1e-3
    safe = [x for x in cases if x["policy"] == "guarded"]
    assert sum(int(x["accepted"]) == 0 for x in safe) == 10
    assert [sum(int(x[k]) for x in safe) for k in ("updates", "accepted", "fallback")] == [1739, 173, 1566]
    return "\n".join(output)


def numerical():
    main = read("README.md")
    assert probes() in read("Experiments/TraceAudit/README.md")
    matched = rows("docs/figures/matched.csv")
    assert len(matched) == 504
    for (method, seed), run in group(matched, "method", "seed").items():
        assert [int(r["update"]) for r in run] == list(range(len(run)))
        assert all(float(x["max_field_error"]) <= float(x["residual_bound"]) + 1e-12 for x in run)
        if method == "guarded":
            assert next(i for i,x in enumerate(run) if float(x["residual_bound"]) <= 1e-8) == 29
            assert Counter(x["next_reaction"] for x in run) == {"network":5, "fallback":24, "":1}
        if method == "direct" and seed == "617":
            assert len(run) == 65 and f"{float(run[-1]['relative_FE_residual']):.2%}" in main
    sweeps = rows("docs/figures/poisson.csv")
    assert len(sweeps) == 714
    expected = {"Schwarz":24, "DN":27, "Robin":11}
    sizes = {16:24, 32:48, 64:94, 128:188}
    histories = group(sweeps, "cells_per_unit", "solution", "method", "overlap_rule")
    assert len(histories) == 19
    for (m, sol, method, rule), series in histories.items():
        end = sizes[int(m)] if rule == "two_cells" else expected[method]
        if method == "Robin" and sol == "mode15":
            end = 61
        assert [int(r["sweep"]) for r in series] == list(range(1, end+1))
        assert min(float(r["max_iteration_error"]) for r in series[:-1]) > 1e-8
        assert float(series[-1]["max_iteration_error"]) <= 1e-8
    seven = rows("Supplements/Stopping/runs.csv")
    assert len(seven) == len(group(seven, "seed", "method")) == 40
    vals = [float(x["true_residual"]) for x in seven if x["method"] == "FE-NO"]
    assert len(vals) == 10 and f"{min(vals):.2%}–{max(vals):.2%}" in main
    assert max(float(x["true_residual"]) for x in seven if x["method"] in ("guarded","cached")) < 2e-7
    tube = rows("docs/figures/tube_p2.csv")
    assert len(tube) == 144
    table = main.replace("**", "").splitlines()
    tube_header = "| Solver | Steps <br> Residual | Trace <br> Force |"
    assert table.count(tube_header) == 1
    tube_start = table.index(tube_header)
    assert table[tube_start + 1] == "|---|---:|---:|"
    for (method,), series in group(tube, "method").items():
        last = {"IQN-ILS":24, "relaxation":118}[method]
        assert [int(x["update"]) for x in series] == list(range(last+1))
        assert all(not x["exit_FE_imbalance"] and float(x["relative_fixed_point_residual"]) >= 1e-7
                   for x in series[:-1])
        x = series[-1]
        assert float(x["relative_fixed_point_residual"]) < 1e-7
        assert f"{float(x['relative_trace_error']):.3%}" == "2.094%"
        assert f"{float(x['exit_FE_imbalance']):.2%}" == "23.16%" and "23.16%" in main
        row, label = {"relaxation": (2, "Fixed"), "IQN-ILS": (3, "IQN-ILS")}[method]
        residual = float(x["relative_fixed_point_residual"])
        assert table[tube_start + row] == (
            rf"| {label} | {last} <br> ${residual * 1e8:.2f}\times10^{{-8}}$ "
            f"| {float(x['relative_trace_error']):.3%} <br> {float(x['exit_FE_imbalance']):.2%} |"
        )

    # Preserve the pairing. The four fits in C share eight directions and three thresholds.
    all_runs = rows("Supplements/Atlas/nonlinear.csv")
    assert len(all_runs) == 9072
    for x in all_runs:
        assert 0 <= float(x["field_error"]) <= float(x["bound"]) + 2e-11
        assert float(x["bound"]) <= 1e-6 and math.isfinite(float(x["force_residual"]))
    cases = [x for x in all_runs if int(x["seed"]) in range(625,629)]
    pairs = group(cases, "seed", "strength", "load", "amplitude", "eta")
    assert len(pairs) == 288 and all(len(v) == 9 for v in pairs.values())
    wins, matched = Counter(), Counter()
    counts, systems, seed_savings = defaultdict(Counter), Counter(), Counter()
    policies = ("picard2", "hybrid", "cubic_hybrid")
    for (seed, c, load, amp, eta), rs in pairs.items():
        assert float(c) == .45 and len({r["policy"] for r in rs}) == 9
        by_policy = {r["policy"]: r for r in rs}
        a, h, b = (int(by_policy[p]["local_solves"]) for p in policies)
        wins[(a > b) - (a < b)] += 1
        matched[(h > b) - (h < b)] += 1
        seed_savings[seed] += a - b
        for p in policies:
            counts[amp][p] += int(by_policy[p]["local_solves"])
            systems[p] += int(by_policy[p]["newton_systems"])
    assert wins == {1:192, 0:36, -1:60}
    assert matched == {1:11, 0:271, -1:6}
    assert systems == {"picard2":1816, "hybrid":947, "cubic_hybrid":945}
    assert set(counts) == {"0.03", "0.65", "3.5"}
    totals = Counter()
    header = "| Load | Picard | +L | −L |"
    assert table.count(header) == 1
    start = table.index(header)
    assert table[start + 1] == "|---|---:|---:|---:|"
    assert "The baseline takes two Picard steps." in main
    assert "The hybrid readouts include (+L) or omit (−L) a linear term." in main
    assert f"Each total covers {len(pairs)} runs." in main
    expected_rows = [("0.03",28,96,88), ("0.65",484,234,236), ("3.5",440,237,238)]
    for i, (amp, a, h, b) in enumerate(expected_rows, start=2):
        assert sum(key[3] == amp for key in pairs) == 96
        assert counts[amp] == dict(zip(policies, (a,h,b)))
        assert table[start + i] == f"| {amp} | {a} | {h} | {b} |"
        totals.update(counts[amp])
    assert [totals[p] for p in policies] == [952, 567, 562]
    assert table[start + 2 + len(expected_rows)] == "| Total | 952 | 567 | 562 |"
    assert sum(seed_savings.values()) == 390
    print("Additional Newton calls avoided by fit", sorted(seed_savings.items()))
    print("Checked 714 Poisson sweeps, 504 reaction records, 40 stopping cases, 144 tube rows,")
    print("192 control trajectories and 9,072 nonlinear trajectories. No external inputs loaded.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    numerical()
