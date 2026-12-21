"""Draw the four panels from the checked data. No stochastic computation."""
import argparse
import json
import os
from pathlib import Path

os.environ["MPLBACKEND"] = "Agg"
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection, PolyCollection
from matplotlib.patches import Patch
import numpy as np

from study import HERE, ROOT, M, N, coeff

mpl.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 11.4, "axes.titlesize": 13.4,
    "axes.titleweight": "medium", "axes.labelsize": 11.5, "legend.fontsize": 10.2,
    "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": 0.85,
    "axes.edgecolor": "#516273", "text.color": "#172b3d", "axes.labelcolor": "#263c4d",
    "xtick.color": "#344e60", "ytick.color": "#344e60", "svg.fonttype": "path",
    "svg.hashsalt": "reaction-intervals-v1", "mathtext.fontset": "stix",
    "xtick.labelsize": 10.7, "ytick.labelsize": 10.7, "legend.frameon": False,
})
INK, BLUE, ORANGE, GRAY = "#162e43", "#006f8a", "#b44c19", "#718394"
SHADES = {0.5: "#f6e4c5", 1: "#e7eef2", 1.5: "#8ececb", 2: "#288692"}


def title(ax, letter, name):
    ax.text(-.16, 1.095, "(" + letter + ")", ha="left", va="center", weight="bold",
            fontsize=13.8, color=INK, transform=ax.transAxes)
    ax.text(0, 1.095, name, ha="left", va="center", fontsize=13.8, weight="semibold",
            color=INK, transform=ax.transAxes)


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
                       for k, color in SHADES.items()], title="Diffusivity",
              loc="upper center", bbox_to_anchor=(.5, -.29), ncols=4, columnspacing=1, handlelength=1.25)


def chart(ax, data):
    h = np.linspace(0, 1, N+1)
    fit = data["fits"][0]
    for t, label, color, marker, ls in [
        (data["true_trace"], "Target FE", INK, "o", "-"),
        (fit["trace"], "FE–NO trial", ORANGE, "s", "--"),
        (fit["corrected"], "Corrected", BLUE, "^", "-.")]:
        ax.plot(h, [0, *t, 0], ls, marker=marker, color=color, ms=6.3, lw=1.9, label=label,
                mfc="white" if label != "Corrected" else BLUE, mew=1.25)
    ax.set(xlim=(-.02, 1.02), xticks=[0, .25, .5, .75, 1], ylim=(-.005, .20),
           xlabel="Interface height", ylabel="Trace value")
    ax.grid(axis="y", color="#dde5eb", lw=.75)
    ax.legend(ncols=3, loc="upper center", bbox_to_anchor=(.5, -.24),
              columnspacing=1.05, handlelength=2.1, handletextpad=.46)


def intervals(ax, data):
    fits = data["fits"]
    y = np.arange(len(fits))[::-1]
    ax.axvline(.001, ls=(0, (4, 3)), color=GRAY, lw=1.35)
    ax.text(.0011, 4.5, "Tolerance", color="#42586b", va="center", fontsize=10)
    for i, (f, height) in enumerate(zip(fits, y)):
        ax.plot([f["optimistic"], f["guaranteed"]], [height, height], color=ORANGE, lw=2.2,
                marker="|", ms=9, mew=1.45, label="Trial interval" if not i else None)
        ax.scatter(f["actual"], height, s=34, color=INK, zorder=4, edgecolor="white",
                   linewidth=.65, label="Trial loss" if not i else None)
        ax.scatter(f["corrected_cap"], height, s=50, color=BLUE, marker="<", zorder=4,
                   label="Corrected bound" if not i else None)
    ax.set(xscale="log", yticks=y, yticklabels=[f["seed"] for f in fits],
           ylabel="Training seed", xlabel="Squared energy error", ylim=(-.48, 4.86),
           xlim=(.00051, .0075))
    ax.set_xticks([.0006, .001, .002, .004, .006],
                  labels=["0.0006", "0.001", "0.002", "0.004", "0.006"])
    ax.xaxis.set_minor_locator(mpl.ticker.NullLocator())
    ax.legend(ncols=3, loc="upper center", bbox_to_anchor=(.5, -.24),
              columnspacing=.75, handletextpad=.36, handlelength=1.6, fontsize=9.9)


def decay(ax, data):
    w = np.array([r["width"] for r in data["high_precision"]])
    k = np.arange(w.size)
    ax.semilogy(k, w[0]*9.**(-k), "--", lw=1.8, color=GRAY, label=r"Ceiling  $\Delta_0/9^k$")
    ax.plot(k, w, "-", lw=1.9, color=BLUE)
    ax.plot(k[:4], w[:4], "o", color=BLUE, ms=6.8, label="Rational")
    ax.plot(k[4:], w[4:], "o", mfc="white", mec=BLUE, mew=1.6, ms=6.4, label="90 digits")
    ax.set(xlim=(-.12, 6.15), xticks=k, ylim=(1e-15, 1),
           yticks=[1, 1e-3, 1e-6, 1e-9, 1e-12, 1e-15],
           xlabel="Number of reaction queries", ylabel="Compliance width")
    ax.grid(axis="y", color="#dde5eb", lw=.75)
    ax.legend(ncols=3, loc="upper center", bbox_to_anchor=(.5, -.24),
              columnspacing=.92, handletextpad=.42, handlelength=1.9)


def render(dest, preview=None):
    data = json.loads((HERE / "results.json").read_bytes())
    fig, axs = plt.subplots(2, 2, figsize=(12, 8.6), facecolor="white")
    fig.subplots_adjust(left=.085, bottom=.137, right=.98, top=.93, wspace=.34, hspace=.90)
    a, b, c, d = axs.flat
    mesh(a)
    chart(b, data)
    intervals(c, data)
    decay(d, data)
    for ax, letter, name in zip(axs.flat, "abcd", [
            "Nonmatching P1 grids", "Before and after one reaction",
            "Testing five learned traces", "Probing successive centers"]):
        title(ax, letter, name)
    fig.savefig(dest, format="svg", metadata={"Date": None, "Creator": "Lean-DDM"})
    dest.write_bytes(dest.read_bytes().replace(b"\r\n", b"\n"))
    if preview:
        fig.savefig(preview, dpi=125)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preview", type=Path)
    parser.add_argument("--output", type=Path, default=ROOT / "assets/readme/reaction-bounds.svg")
    args = parser.parse_args()
    render(args.output, args.preview)
