"""Draw the four panels from the checked data. No stochastic computation."""
import argparse
import json
import os
import sys
from pathlib import Path

os.environ["MPLBACKEND"] = "Agg"
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection, PolyCollection
from matplotlib.patches import Patch
import numpy as np

from study import HERE, ROOT, M, N, coeff

sys.path.insert(0, str(ROOT))
from Visualization import typography as paper

mpl.rcParams.update({
    "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": 0.85,
    "axes.edgecolor": "#516273", "text.color": "#172b3d", "axes.labelcolor": "#263c4d",
    "xtick.color": "#344e60", "ytick.color": "#344e60", "svg.fonttype": "path",
    "svg.hashsalt": "reaction-intervals-v1",
    "legend.frameon": False,
})
INK, BLUE, ORANGE, GRAY = "#162e43", "#006f8a", "#b44c19", "#718394"
SHADES = {0.5: "#f6e4c5", 1: "#e7eef2", 1.5: "#8ececb", 2: "#288692"}


def mesh(ax):
    for x0, m in [(0, N), (1, M)]:
        xy, colors, seg = [], [], []
        for i in range(m):
            for j in range(m):
                a, b = (x0+i/m, j/m), (x0+(i+1)/m, j/m)
                c, d = (x0+i/m, (j+1)/m), (x0+(i+1)/m, (j+1)/m)
                xy.append([a, b, d, c])
                colors.append(SHADES[float(coeff(i, j)) if not x0 else 1])
                seg.append([a, d])
        ax.add_collection(PolyCollection(xy, facecolors=colors, edgecolors="#607783", linewidths=.38))
        ax.add_collection(LineCollection(seg, colors=INK, alpha=.55, linewidths=.32))
    ax.axvline(1, color=INK, lw=1.1)
    for m, side, marker in [(N, -1, "o"), (M, 1, "s")]:
        ax.scatter(np.ones(m-1)+side*.017, np.arange(1, m)/m, marker=marker, s=18,
                   color=INK if side < 0 else ORANGE, edgecolors="white", linewidths=.6, zorder=6)
    ax.set(xticks=[0, .5, 1, 1.5, 2], yticks=[0, .5, 1], xlim=(0, 2), ylim=(0, 1),
           xlabel="Horizontal coordinate", ylabel="Height")
    ax.set_aspect("equal", adjustable="box", anchor="C")
    ax.legend(handles=[Patch(facecolor=color, edgecolor="#8a9eac", label=str(k))
                       for k, color in SHADES.items()],
              loc="upper center", bbox_to_anchor=(.5, -.26), ncols=4, columnspacing=1, handlelength=1.25)


def chart(ax, data):
    h = np.linspace(0, 1, N+1)
    fit = data["fits"][0]
    for t, label, color, marker, ls in [
        (data["true_trace"], "Target FE", INK, "o", "-"),
        (fit["trace"], "FE–NO trial", ORANGE, "s", "--"),
        (fit["corrected"], "Corrected", BLUE, "^", "-.")]:
        ax.plot(h, [0, *t, 0], ls, marker=marker, color=color, ms=8 if label == "Target FE" else 5.7, lw=1.9, label=label,
                mfc="white" if label != "Corrected" else BLUE, mew=1.25)
    ax.set(xlim=(-.024, 1.024), xticks=[0, .25, .5, .75, 1], ylim=(-.008, .20),
           xlabel="Interface height", ylabel="Trace value")
    ax.grid(axis="y", color="#dde5eb", lw=.75)
    ax.legend(ncols=3, loc="upper center", bbox_to_anchor=(.5, -.26),
              columnspacing=1.05, handlelength=1.65, handletextpad=.46)


def intervals(ax, data):
    fits = data["fits"]
    y = np.arange(len(fits))[::-1]
    ax.axvline(.001, ls=(0, (4, 3)), color=GRAY, lw=1.35)
    ax.text(.0011, 4.5, "Tolerance", color="#42586b", va="center", fontsize=paper.KEY)
    for i, (f, height) in enumerate(zip(fits, y)):
        ax.plot([f["optimistic"], f["guaranteed"]], [height, height], color=ORANGE, lw=2.2,
                marker="|", ms=9, mew=1.45, label="Trial interval" if not i else None)
        ax.scatter(f["actual"], height, s=34, color=INK, zorder=4, edgecolor="white",
                   linewidth=.65, label="Trial error" if not i else None)
        ax.scatter(f["corrected_cap"], height, s=50, color=BLUE, marker="<", zorder=4,
                   label="Corrected upper bound" if not i else None)
    ax.set(xscale="log", yticks=y, yticklabels=[f["seed"] for f in fits],
           ylabel="Training seed", xlabel="Squared energy error", ylim=(-.48, 4.86),
           xlim=(.00051, .0075))
    ax.set_xticks([.0006, .001, .002, .004, .006],
                  labels=["0.0006", "0.001", "0.002", "0.004", "0.006"])
    ax.xaxis.set_minor_locator(mpl.ticker.NullLocator())
    ax.legend(ncols=3, loc="upper center", bbox_to_anchor=(.43, -.26),
              columnspacing=.75, handletextpad=.36, handlelength=1.6)


def decay(ax, data):
    exact = data["exact_steps"]
    assert [r["k"] for r in exact] == list(range(4))
    w = np.array([r["width"] for r in data["high_precision"]])
    np.testing.assert_allclose(w[:4], [r["width"] for r in exact], rtol=1e-13, atol=0)
    w[:4] = [r["width"] for r in exact]
    k = np.arange(w.size)
    ax.semilogy(k, w[0]*9.**(-k), "--", lw=1.8, color=GRAY, label=r"Bound  $\Delta_0/9^k$")
    ax.plot(k, w, "-", lw=1.9, color=BLUE)
    ax.plot(k[:4], w[:4], "o", color=BLUE, ms=6.8, label="Rational")
    ax.plot(k[4:], w[4:], "o", mfc="white", mec=BLUE, mew=1.6, ms=6.4, label="90 digits")
    ax.set(xlim=(-.12, 6.15), xticks=k, ylim=(1e-15, 1),
           yticks=[1, 1e-3, 1e-6, 1e-9, 1e-12, 1e-15],
           xlabel="Number of reaction queries", ylabel="Compliance width")
    ax.grid(axis="y", color="#dde5eb", lw=.75)
    ax.legend(ncols=3, loc="upper center", bbox_to_anchor=(.5, -.235),
              columnspacing=.92, handletextpad=.42, handlelength=1.7)


def render(dest, preview=None):
    data = json.loads((HERE / "results.json").read_bytes())
    assert [r["seed"] for r in data["fits"]] == list(range(617,622))
    assert all(r["corrected_loss"] <= r["corrected_cap"] < 1e-3 < r["optimistic"]
               <= r["actual"] <= r["guaranteed"] for r in data["fits"])
    widths = [r["width"] for r in data["high_precision"]]
    assert [r["k"] for r in data["high_precision"]] == list(range(7))
    assert all(0 < 9*b <= a for a,b in zip(widths, widths[1:]))
    paper.configure(export=True)
    fig = plt.figure(figsize=(12, 8.75), facecolor="white")
    axs = [fig.add_axes((x,y,.382,.382*6/8.75)) for y in (.656,.154) for x in (.092,.589)]
    a, b, c, d = axs
    mesh(a)
    chart(b, data)
    intervals(c, data)
    decay(d, data)
    for ax, letter, name in zip(axs, "abcd", [
            "Diffusivity on nonmatching P1 grids", "Trace correction for seed 617",
            "Error bounds for five trials", "Repeated queries at updated centers"]):
        paper.header(ax, letter, name, pad=24)
    from Visualization.study_plates import compose
    paper.finish(fig)
    compose(fig, 48, dest.with_name(dest.stem+"-mobile.svg"))
    renderer = fig.canvas.get_renderer()
    boxes = [ax.get_tightbbox(renderer) for ax in axs]
    for i, box in enumerate(boxes):
        assert 0 < box.x0 < box.x1 < fig.bbox.width and 0 < box.y0 < box.y1 < fig.bbox.height
        assert not any(box.overlaps(other) for other in boxes[:i])
        legend = fig.legends[i].get_window_extent(renderer)
        # Each legend must fit in its own column.
        split = fig.bbox.width / 2
        assert (i % 2) * split + 5 < legend.x0 < legend.x1 < (i % 2 + 1) * split - 5
        assert legend.y1+3 < axs[i].xaxis.label.get_window_extent(renderer).y0
    fig.savefig(dest, format="svg", metadata={"Date": None, "Creator": "Lean-DDM"})
    dest.write_bytes(dest.read_bytes().replace(b"\r\n", b"\n"))
    if preview:
        fig.savefig(preview, dpi=125, metadata={"CreationDate":None,"ModDate":None} if preview.suffix==".pdf" else None)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preview", type=Path)
    parser.add_argument("--output", type=Path, default=ROOT / "docs/figures/reaction-bounds.svg")
    args = parser.parse_args()
    render(args.output, args.preview)
