"""Three vector plates from the checked eight-triangle shear problem."""
import csv
from fractions import Fraction as Q
from pathlib import Path
import sys

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap, Normalize
from matplotlib.lines import Line2D
from matplotlib.patches import Rectangle
from matplotlib.tri import Triangulation
import numpy as np

from typography import configure

SOURCE = Path(__file__).resolve().parents[1] / "References"
DEST = SOURCE / "Figures"
sys.path.insert(0, str(SOURCE))
import strip_test as test

BLUE, AMBER, TEAL, VIOLET = "#104e89", "#b6430b", "#006e67", "#774291"
DISP = LinearSegmentedColormap.from_list("axial", ["#f1f9f7", "#92d0cb", "#248394", "#123354"])
DIFF = LinearSegmentedColormap.from_list("local", ["#fff7eb", "#f4bb72", "#d45739", "#6d1737"])


def data(kind):
    with (SOURCE / ("strip_" + kind + ".csv")).open(encoding="utf8") as f:
        return [{k: Q(v) if k != "receiver" else v for k, v in r.items()} for r in csv.DictReader(f)]


def paper(small, height):
    configure(export=True)
    # The printed plate is 180 mm wide. Match the axis and heading sizes of
    # the other plates when the site displays them on an 864 pt frame.
    ratio = 180 / 25.4 * 72 / 864
    ticks = 10.6 if small else 14.5 * ratio
    mpl.rcParams.update({
        "svg.hashsalt": "eight-triangle-strips", "axes.linewidth": .65,
        "xtick.major.width": .65, "ytick.major.width": .65,
        "xtick.major.size": 2.8, "ytick.major.size": 2.8,
        "xtick.labelsize": ticks, "ytick.labelsize": ticks,
        "axes.labelsize": 11.45 if small else 16 * ratio, "axes.labelpad": 2.6,
        "mathtext.fontset": "stix", "axes.unicode_minus": True,
        "legend.fontsize": ticks})
    return plt.figure(figsize=((90 if small else 180)/25.4, height/25.4), facecolor="white")


def panel(fig, small, pos, letter, name):
    left, y, w, h = pos
    ax = fig.add_axes([left, 1-(y+h)/size(fig), w, h/size(fig)])
    title = 1-(y-4.4)/size(fig)
    for x, label, align in ((left-(.142 if small else .068), "("+letter+")", "left"),
                            (left+w/2, name, "center")):
        fig.text(x, title, label, ha=align, va="baseline", color="#000000",
                 size=12.2 if small else 17 * fig.get_figwidth() * 72 / 864, weight="bold")
    return ax


def size(fig):
    return fig.get_figheight()*25.4


def scale(fig, y, x, w, norm, cmap, name, ticks):
    bar = fig.colorbar(mpl.cm.ScalarMappable(norm, cmap), orientation="horizontal",
                       cax=fig.add_axes([x, 1-y/size(fig), w, 2.7/size(fig)]), ticks=ticks)
    bar.solids.set_rasterized(False)
    bar.solids.set_edgecolor('face')
    bar.solids.set_linewidth(.5)
    bar.ax.tick_params(pad=1.7)
    bar.set_label(name, labelpad=1.5)


def fields(small):
    fig = paper(small, 235 if small else 117)
    positions = ([(.172, top, .776, 17.46) for top in (12, 70, 135, 177)]
                 if small else [(left, top, .39, 17.55) for top in (11, 67) for left in (.09, .577)])
    mesh = Triangulation(*np.array(test.POINTS, dtype=float).T, triangles=test.CELLS)
    ref = [r["displacement"] for r in data("field")]
    it, = (r for r in data("trace") if r["omega"] == test.STEPS[0] and r["step"] == 4)
    candidate = [it.get("u"+str(i), Q(0)) for i in range(len(ref))]
    difference = [a-b for a, b in zip(ref, candidate, strict=True)]
    assert all(e >= 0 for e in difference) and max(difference) < Q(32, 1000)
    assert min(candidate) >= 0 and max(ref) < Q(16, 25)
    axes = []
    for i, (tag, title) in enumerate(zip("abcd", ("Mesh and shear moduli", "Absolute error",
                                                "Global solution", "Fourth iterate"), strict=True)):
        ax = panel(fig, small, positions[i], tag, title)
        axes.append(ax)
        if i == 0:
            for k, mu in enumerate(test.MODULI[::2]):
                color = "#84bec0" if mu == 5 else "#f8dfb2"
                ax.add_patch(Rectangle((k, 0), 1, 1, color=color, lw=0))
                ax.text(k+.5, .5, str(mu), ha="center", va="center",
                        size=11.6 if small else 10, zorder=5, bbox=dict(fc=color, ec="none", pad=.8))
        else:
            values = [None, difference, ref, candidate][i]
            cap = .032 if i == 1 else .64
            result = ax.tricontourf(mesh, np.array(values, dtype=float),
                                    np.linspace(0, cap, 99), cmap=DIFF if i == 1 else DISP)
            result.set_edgecolor("face")
            result.set_linewidth(.58)
        ax.triplot(mesh, color="#121e29", lw=.5, alpha=.72 if i == 0 else .48)
        ax.axvline(2, color="white", lw=1.9)
        ax.axvline(2, color="#151127", lw=1, ls=(0, (3, 2)))
        ax.set(xlabel="Length", ylabel="Height", xlim=(0, 4), ylim=(0, 1),
               xticks=range(5), yticks=[0, .5, 1])
        ax.tick_params(pad=1.9)
    for t in (0, 4):
        axes[0].plot([t, t], [0, 1], "k", lw=2.5, clip_on=False)
    handles = [Line2D([], [], color="black", lw=2.5, label="Clamped end"),
               Line2D([], [], color="#151127", lw=1.2, ls=(0,(3, 2)), label="Loaded interface")]
    axes[0].legend(handles=handles, loc="upper center", ncol=2, handlelength=1.25, handletextpad=.42,
                   columnspacing=1.08, frameon=False, borderaxespad=0, borderpad=0,
                   bbox_to_anchor=(.48, -.83 if small else -.81))
    scale(fig, 109 if small else 48, .16 if small else .577, .743 if small else .39,
          Normalize(0, .032), DIFF, "Absolute displacement error", np.linspace(0, .032, 5))
    scale(fig, 215 if small else 104, .16 if small else .29, .743 if small else .49,
          Normalize(0, .64), DISP, "Displacement", np.linspace(0, .64, 5))
    return fig


def double(small, titles):
    fig = paper(small, (176 if titles[0].startswith('Trace') else 169) if small else 81)
    pos = [(.212, y, .733, 52) for y in (11, 89)] if small else [(.102, 11, .371, 47), (.596, 11, .371, 47)]
    axes = []
    for j, title in enumerate(titles):
        ax = panel(fig, small, pos[j], "ab"[j], title)
        ax.spines[["right", "top"]].set_visible(False)
        ax.set_axisbelow(True)
        ax.grid(color="#d8e0e8", axis="y", linewidth=.46)
        axes.append(ax)
    return fig, axes


def histories(small):
    fig, axes = double(small, ("Trace displacement", "Force balance"))
    rows = data("trace")
    curves = [(side, t) for side, t in dict.fromkeys((r["receiver"], r["omega"]) for r in rows)]
    assert curves == [("left", t) for t in test.STEPS] + [("right", Q(1, 2))]
    for ax, y, title in zip(axes, ("relative_energy_squared", "relative_residual_squared"),
                             ("Relative energy error", "Relative force residual"), strict=True):
        for (side, t), color, marker, style in zip(curves, (BLUE, VIOLET, AMBER, TEAL),
                                                    "os^D", ("-", "--", "-.", (0, (5, 1, 1, 1))), strict=True):
            row = [r for r in rows if r["omega"] == t and r["receiver"] == side]
            assert all(r[y] > 0 for r in row) and len(row) == 13
            ax.semilogy(range(13), np.sqrt([float(r[y]) for r in row]), label=side.title()+"   "+str(t),
                        color=color, lw=1.15, marker=marker, ms=3.35, mfc="white", mew=.85, ls=style)
        ax.set(xlim=(-.25, 12.3), xticks=range(0, 13, 2), xlabel="Iteration", ylabel=title,
               ylim=(2e-7, 1100), yticks=10.**np.arange(-6, 3, 2))
        ax.minorticks_off()
    fig.legend(*axes[0].get_legend_handles_labels(), loc="lower center", ncol=2 if small else 4,
               frameon=False, columnspacing=1.24, handletextpad=.55, handlelength=2.3)
    return fig


def order(small):
    fig, axes = double(small, ("Left receiver", "Right receiver"))
    rows = data("contrast")
    for i, ax in enumerate(axes):
        for aspect, color, marker, style in zip((Q(1, 2), 1, 2), (BLUE, TEAL, AMBER), "os^",
                                               ("-", "--", "-."), strict=True):
            data1 = [r for r in rows if r["aspect"] == aspect]
            assert len(data1) == 91
            x = [float(r["contrast"]) for r in data1]
            y = [float(r[("left_factor", "right_factor")[i]]) for r in data1]
            ax.plot(x, y, color=color, label="Ratio "+str(aspect), marker=marker, markevery=10,
                    ms=3.7, lw=1.18, mfc="white", mew=.85, ls=style)
        ax.set(xlabel="Modulus contrast", ylabel="Convergence factor", xlim=(.78, 10.18),
               xticks=[1, 2, 4, 6, 8, 10])
        ax.set_ylim((-.08, 4.8) if i == 0 else (-.011, .53))
        bound = 1 if i == 0 else .5
        ax.axhline(bound, color="#222222", lw=.79, ls=(0, (2.75, 3)), zorder=1.9)
    fig.legend(*axes[0].get_legend_handles_labels(), loc="lower center", ncol=3,
               frameon=False, handletextpad=.39, handlelength=1.94 if small else 2.6,
               columnspacing=.86 if small else 2)
    return fig


def run():
    test.records()
    for name, chart in (("field", fields), ("trace", histories), ("order", order)):
        for small in (False, True):
            fig = chart(small)
            path = DEST / ("strip-"+name+("-mobile" if small else ""))
            svg = path.with_suffix(".svg")
            fig.savefig(svg, metadata={"Date": None})
            lines = svg.read_text(encoding="utf8").splitlines()
            svg.write_bytes(("\n".join(line.rstrip() for line in lines)+"\n").encode())
            fig.savefig(path.with_suffix(".pdf"), metadata={"CreationDate": None})
            plt.close(fig)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    run()
