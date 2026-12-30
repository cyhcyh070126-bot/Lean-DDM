"""Plot exact affine error profiles for the two interval problems in README.md."""
from fractions import Fraction as Q
from pathlib import Path
import argparse
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from Visualization import typography as paper

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator

HERE = Path(__file__).resolve().parent
NAVY, BLUE, ORANGE = "#1c3041", "#006e89", "#b34821"


def profiles():
    L, b, a = Q(2), Q(4, 5), Q(6, 5)
    incoming = Q(1)
    cross = incoming * b / a
    returned = cross * (L - a) / (L - b)
    c, k, j = Q(1), Q(2), Q(1)
    force = k * incoming / c
    raw = -(L - c) * force / j
    weight = Q(1, 3)
    assert cross == Q(2, 3) and returned == Q(4, 9)
    assert (incoming - returned) / (1 - returned / incoming) == incoming
    assert raw == -2 and force + j * raw / (L - c) == 0
    assert (1 - weight) * incoming + weight * raw == 0
    return [([(0, 0), (a, incoming)], [(b, cross), (L, 0)]),
            ([(0, 0), (c, incoming)], [(c, raw), (L, 0)])]


def plot():
    plt.rcParams.update({"text.color": NAVY, "axes.labelcolor": NAVY,
        "xtick.color": NAVY, "ytick.color": NAVY, "axes.edgecolor": NAVY,
        "svg.hashsalt": "ddm-intervals", "svg.fonttype": "path"})
    paper.configure(export="--write" in sys.argv)
    fig = plt.figure(figsize=(12, 4.7), dpi=120)
    names = ("Overlapping Schwarz", "Dirichlet–Neumann")
    for i, (left, right) in enumerate(profiles()):
        x0 = (.083, .574)[i]
        ax = fig.add_axes((x0, .273, .385, .535))
        paper.header(ax, "ab"[i], names[i], pad=19)
        ax.set_xlim(-.03, 2.03)
        ax.set_ylim(*[(-.045, 1.15), (-2.22, 1.3)][i])
        ax.set_ylabel("Signed error", labelpad=6)
        ax.set_xlabel("Position", labelpad=3)
        ax.spines[["right", "top"]].set_visible(False)
        ax.yaxis.set_major_locator(FixedLocator(([0, .5, 1], [-2, -1, 0, 1])[i]))
        ax.tick_params(labelsize=14, length=3)
        ax.axhline(0, lw=.9, color=paper.INK)
        if not i:
            ax.set_xticks([0, .8, 1.2, 2], ["0", "$b$", "$a$", "$L$"])
            ax.axvspan(.8, 1.2, color="#eae5f5")
            ax.text(1, 1.045, "overlap", fontsize=13, color="#5b447f", ha="center")
            for x in (.8, 1.2):
                ax.axvline(x, ls=(0, (3, 3)), lw=1, color="#806e9d")
            ax.text(.72, .705, "$2/3$", color=BLUE, ha="right")
            ax.text(1.27, .98, "$1$", color=BLUE)
            ax.text(1.28, .485, "$4/9$", color=ORANGE)
            ax.plot([1.2], [4/9], marker="s", ms=7, mfc="white", mec=ORANGE, mew=1.8, zorder=6)
        else:
            ax.set_xticks([0, 1, 2], ["0", "$c$", "$L$"])
            ax.axvline(1, ls=(0, (3, 3)), lw=1, color="#806e9d")
            ax.text(.91, 1.025, "$1$", color=BLUE, ha="right")
            ax.text(1.085, -2.045, "$-2$", color=ORANGE)
            ax.plot([1], [0], marker="D", ms=7, mfc="#654176", mec="white", zorder=6)
            ax.text(1.08, .16, r"Relaxed with $\omega=1/3$", fontsize=14, color="#654176")
        for j, (points, color) in enumerate(zip((left, right), (BLUE, ORANGE))):
            x, y = zip(*points)
            ax.plot(list(map(float, x)), list(map(float, y)), color=color, lw=2.45,
                    ls=("-" if j==0 else (0, (5, 2))), zorder=4,
                    marker=("o", "s")[j], ms=7, mfc=color, mec="white",
                    label=("Left solve", "Right solve before relaxation")[j])
    fig.legend(*ax.get_legend_handles_labels(), loc="lower center", bbox_to_anchor=(.5, .012),
               ncol=2, frameon=False, columnspacing=3, handlelength=3)
    paper.finish(fig, data_colors=(BLUE, ORANGE, "#654176", "#5b447f"))
    from Visualization.study_plates import compose
    path = HERE.parents[1]/"docs/figures/first-exchange-mobile.svg"
    compose(fig, 23, path if "--write" in sys.argv else None)
    for text in fig.findobj(matplotlib.text.Text):
        if text.get_text() and text.get_visible():
            box = text.get_window_extent()
            assert box.x0 >= 0 and box.x1 <= fig.bbox.width and box.y0 >= 0 and box.y1 <= fig.bbox.height
    return fig


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the SVG after checking both profiles")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    fig = plot()
    if args.write:
        with (HERE / "first_exchange.svg").open("w", encoding="utf8", newline="\n") as output:
            fig.savefig(output, format="svg", metadata={"Date": None})
    plt.close(fig)
    print("Verified the two interval examples, returned errors 4/9 and -2, relaxed error 0.")
