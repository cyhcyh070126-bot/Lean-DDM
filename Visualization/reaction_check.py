"""Compare two stopping signals at the same update on the same Poisson mesh."""
import argparse
import csv
from pathlib import Path

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mt
import typography as paper

ART = Path(__file__).resolve().parents[1] / "docs/figures"
BLUE, RUST = "#17668b", "#ab4216"
END = 27


def histories():
    with (ART / "matched.csv").open(encoding="utf8", newline="") as f:
        data = [r for r in csv.DictReader(f) if r["seed"] == "617"]
    direct, checked = ([r for r in data if r["method"] == m] for m in ("direct", "guarded"))
    for series, length in [(direct, 65), (checked, 30)]:
        assert [int(r["update"]) for r in series] == list(range(length))
        assert not series[0]["relative_increment"]
        assert all(float(r["relative_increment"]) > 1e-8 for r in series[1:END])
        assert float(series[END]["relative_increment"]) < 1e-8
    assert [r["next_reaction"] for r in checked[:-1]] == ["network"]*5 + ["fallback"]*24
    assert all(float(r["residual_bound"]) > 1e-8 for r in checked[:-1])
    assert float(checked[-1]["max_field_error"]) <= float(checked[-1]["residual_bound"]) < 1e-8
    return direct[:END+1], checked[:END+1]


def scientific(y):
    value, exp = f"{y:.2e}".split("e")
    return rf"${value}\times 10^{{{int(exp)}}}$"


def draw(write):
    direct, checked = histories()
    paper.configure(export=write)
    mpl.rcParams.update({
        "text.color": paper.INK, "axes.labelcolor": paper.INK,
        "xtick.color": paper.INK, "ytick.color": paper.INK,
        "axes.spines.top": False, "axes.spines.right": False,
        "axes.edgecolor": paper.INK, "axes.linewidth": .9,
        "svg.hashsalt": "ddm-balance-617", "path.simplify": False,
    })
    fig = plt.figure(figsize=(12, 5), facecolor="white")
    for j, series in enumerate((direct, checked)):
        ax = fig.add_axes([.092+.5*j, .268, .38, .602])
        paper.header(ax, "ab"[j], ("Direct prediction", "Prediction with FE fallback")[j], pad=14)
        ax.set(yscale="log", xlim=(-.45, 27.65), ylim=(1e-9, 2.5),
               xticks=range(0, 28, 3), yticks=[1, 1e-2, 1e-4, 1e-6, 1e-8],
               xlabel="Completed interface updates", ylabel="Relative magnitude")
        ax.yaxis.set_minor_locator(mt.NullLocator())
        ax.tick_params(length=3.5, pad=4)
        ax.xaxis.labelpad = ax.yaxis.labelpad = 6
        ax.set_axisbelow(True)
        ax.grid(axis="y", color="#d2dce6", linewidth=.72)
        for field, start, ink, style, mark, label in [
                ("relative_increment", 1, BLUE, "-", "o", "Displacement update"),
                ("relative_FE_residual", 0, RUST, (0, (4, 2)), "s", "FE force imbalance")]:
            y = [float(r[field]) for r in series[start:]]
            assert all(1e-9 < value < 2.5 for value in y)
            # Stagger symbols so two nearly coincident curves remain distinguishable.
            indexes = [k-start for k in range(start, END+1) if k % 4 == (2 if start else 0)]
            if j == 0 or not start:
                indexes.append(END-start)
            line, = ax.plot(range(start, END+1), y, color=ink, ls=style, lw=2, marker=mark,
                            markevery=indexes, ms=6.3, mfc="white", mew=1.5, label=label)
            line.set_gid(series[0]["method"]+"-"+field)
        if j:
            ax.annotate("First FE correction", (6, float(series[6]["relative_FE_residual"])),
                        xytext=(10.8, .26), color=paper.INK, va="center", fontsize=paper.KEY,
                        arrowprops=dict(arrowstyle="-", lw=1, color=paper.INK, shrinkB=5))
        residual = float(series[END]["relative_FE_residual"])
        ax.annotate(scientific(residual) if j else f"{residual:.2%}",
                    (END, residual), xytext=(-6 if j else -12, 82 if j else 14), textcoords="offset points",
                    ha="right", color=RUST, fontsize=paper.LABEL,
                    arrowprops=dict(arrowstyle="-", color=RUST, lw=1, shrinkB=5))
        if not j:
            change = float(series[END]["relative_increment"])
            ax.annotate(scientific(change), (END, change), xytext=(-57, -10),
                        textcoords="offset points", color=BLUE, ha="right", fontsize=paper.LABEL,
                        arrowprops=dict(arrowstyle="-", color=BLUE, lw=1, shrinkB=5))
    fig.legend(*ax.get_legend_handles_labels(), loc="lower center", bbox_to_anchor=(.5, .012),
               ncol=2, frameon=False, handlelength=2.8, columnspacing=2.4)
    paper.finish(fig, data_colors=(BLUE, RUST))
    from study_plates import compose
    compose(fig, 47, ART/"reaction-check-mobile.svg" if write else None)
    rd = fig.canvas.get_renderer()
    key = fig.legends[0].get_window_extent(rd)
    for j, ax in enumerate(fig.axes):
        box = ax.get_tightbbox(rd)
        assert j*fig.bbox.width/2 < box.x0 < box.x1 < (j+1)*fig.bbox.width/2
        assert key.y1+5 < box.y0 < box.y1 < fig.bbox.height
        ticks = [t.get_window_extent(rd) for t in ax.get_xticklabels()]
        assert all(a.x1+3 < b.x0 for a,b in zip(ticks, ticks[1:]))
    if write:
        for ext, meta in [("svg", {"Date": None}), ("pdf", {"CreationDate": None, "ModDate": None})]:
            dest = ART / ("reaction-check."+ext)
            fig.savefig(dest, metadata=meta)
            if ext == "svg":
                dest.write_bytes(dest.read_bytes().replace(b"\r\n", b"\n"))
    plt.close(fig)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    draw(parser.parse_args().write)
