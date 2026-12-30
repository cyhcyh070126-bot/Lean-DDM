"""Global and local solutions of the eight-node ramp problem, with one hidden defect."""
import argparse
import csv
from fractions import Fraction as Q
from io import BytesIO
from pathlib import Path
import sys
import xml.etree.ElementTree as ET

from transfer import paper, INK, GRAY, GRID, plt, Line2D

DATA = Path(__file__).resolve().parents[2] / "Supplements" / "Atlas"
sys.path.insert(0, str(DATA))
from reconstruction import K, thomas, sq, sub, local_fields, patch

if not __debug__:
    raise RuntimeError("Enable assertions")

GREEN, RED = "#00776E", "#AE431B"


def data():
    with (DATA/"reconstruction.csv").open(encoding="utf8", newline="") as f:
        tab = {(int(d["offset_left"]), int(d["offset_right"])): d
               for d in csv.DictReader(f)
               if (d["half_size"], d["transfer_index"], d["force"]) == ("4", "3", "ramp")}
    force = [Q(i, 9) for i in range(1, 9)]
    x = thomas(force)
    M, A, R, _, B = patch(4, 3)
    assert R(x) == [4, 5] and A(x) == M(force)
    for offsets in [(2, -3), (0, 0)]:
        row = tab[offsets]
        y = [Q(row["trial_left"]), Q(row["trial_right"])]
        assert sub(R(x), y) == list(offsets)
        z = local_fields(force, 4, 3, y)
        w = z.copy()
        w[0] += 1
        assert R(w) == R(z)
        assert R(M(sub(force, K(w)))) == R(M(sub(force, K(z))))
        assert sub(R(M(force)), B(y)) == [Q(row["gap_left"]), Q(row["gap_right"])]
        assert sq(sub(x, z)) == Q(row["estimate"]) == Q(row["error_squared"])
        assert sq(sub(x, w)) == Q(row["perturbed_error_squared"])
        yield [0, *map(float, x), 0], [0, *map(float, z), 0], float(w[0]), tuple(map(int, y))


def draw():
    fig = plt.figure(figsize=(11.3, 4.8))
    for i, (x, z, w1, y) in enumerate(data()):
        x0 = [.071, .56][i]
        title = ("Inexact" if i == 0 else "Exact") + r" trace,  $y=(" + str(y[0]) + "," + str(y[1]) + ")$"
        fig.text(x0-.032, .906, "("+("ab"[i])+")", size=paper.size(fig, paper.HEADING), weight="bold")
        fig.text(x0+.409/2, .906, title, size=paper.size(fig, paper.HEADING), ha="center")
        ax = fig.add_axes([x0, .277, .409, .567])
        ax.set(xlim=(-.2, 9.2), ylim=(-.17, 7.5), xticks=range(10), yticks=range(8))
        ax.tick_params(pad=4, length=3)
        ax.set_axisbelow(True)
        ax.grid(axis="y", lw=.65, color=GRID)
        ax.axvspan(3.5, 5.5, color="#E5ECEF", lw=0, zorder=0)
        for j in [3, 6]:
            ax.axvline(j, color=GRAY, ls=(0, (2, 3)), lw=.8, zorder=1)
        ax.set_xlabel("Node index", labelpad=4)
        ax.set_ylabel("Nodal value", labelpad=6)
        ax.plot(range(10), x, color=INK, lw=1.8, zorder=2)
        ax.plot(range(10), z, color=GREEN, lw=1.95, ls=(0, (5, 2)), zorder=3)
        ax.plot(range(10), x, color=INK, ls="none", marker="o", ms=7.8,
                mfc="white", mew=1.3, zorder=4, clip_on=False)
        ax.plot(range(10), z, color=GREEN, ls="none", marker="s", ms=4.2, mew=0, zorder=5)
        ax.plot([1, 1], [z[1]+.11, w1-.12], color=RED, lw=1.4, ls=(0, (2, 1.5)), zorder=5)
        ax.plot(1, w1, color=RED, marker="D", ms=6.6, mew=.7, mec="white", zorder=6)
    handles = [Line2D([], [], marker="o", color=INK, mfc="white", ms=7.8, mew=1.3, lw=1.8,
                      label="Global solution"),
               Line2D([], [], marker="s", color=GREEN, ms=5, lw=1.95, ls=(0, (5, 2)),
                      label="Patch reconstruction"),
               Line2D([], [], marker="D", color=RED, ms=6, ls="none",
                      label="Perturbed value at node 1")]
    legend = fig.legend(handles=handles, ncol=3, loc="lower center", bbox_to_anchor=(.51, .012),
                        columnspacing=2.2, handlelength=2.2, handletextpad=.65, frameon=False)
    paper.finish(fig)
    from Visualization.study_plates import compose
    compose(fig, 29, Path(__file__).with_name("fields-mobile.svg"), check_viewbox="--write" not in sys.argv)
    legend, = fig.legends
    rend = fig.canvas.get_renderer()
    bounds = [ax.get_tightbbox(rend) for ax in fig.axes]
    assert bounds[0].x1+10 < bounds[1].x0
    assert all(bb.y0 > legend.get_window_extent(rend).y1+5 for bb in bounds)
    return fig


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--preview", type=Path)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    fig = draw()
    if args.preview:
        fig.savefig(args.preview, dpi=115)
    buf = BytesIO()
    fig.savefig(buf, format="svg", metadata={"Date": None, "Title": "Reconstruction and a hidden interior defect"})
    path = Path(__file__).with_name("fields.svg")
    if args.write:
        path.write_bytes(buf.getvalue())
        fig.savefig(path.with_suffix(".png"), dpi=600)
    expected = ET.parse(path).getroot().attrib["viewBox"]
    actual = ET.fromstring(buf.getvalue()).attrib["viewBox"]
    assert actual == expected, (actual, expected)
    print("Checked two global comparisons, both trace tests, interior errors and layout.")
