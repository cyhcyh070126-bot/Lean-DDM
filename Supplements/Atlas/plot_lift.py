"""Reproduce the full-field and paired cost panels for the third suite."""
import csv
import sys
import nonlinear as nl
import numpy as np
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from Visualization import typography as paper

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.tri import Triangulation
RULES = ("picard2", "hybrid", "cubic_hybrid")
NAMES = ("Two Picard steps", "Network + Picard", "Constrained network + Picard")
COLORS = ("#496984", "#bd501a", "#00776f")
INK = "#162c42"


def mesh():
    m = nl.M
    x,y = np.meshgrid(np.arange(2*m+1)/m,np.arange(m+1)/m,indexing="ij")
    cells = []
    for i in range(2*m):
        for j in range(m):
            a = i*(m+1)+j
            b = a+m+1
            cells.extend([(a,b,b+1),(a,b+1,a+1)])
    def expand(v):
        u = np.zeros_like(x)
        u[1:m,1:m] = v[:nl.I].reshape(nl.N,nl.N)
        u[m+1:-1,1:m] = v[nl.I:2*nl.I].reshape(nl.N,nl.N)
        u[m,1:m] = v[2*nl.I:]
        return u.ravel()
    return Triangulation(x.ravel(),y.ravel(),cells),expand


def data():
    G,d2,ct,basis,_,_ = nl.coordinates()
    K,B,w = nl.physical_assembly()
    v = np.random.default_rng(751).normal(size=nl.N)
    b = .65*v/nl.norm(nl.solve(ct,v))
    f = nl.solve(ct,b)
    rhs = np.r_[np.zeros(2*nl.I),b]
    c,eta = .45,.075
    z = nl.reference(K,B,w,c,rhs)
    W = nl.fit(G,d2,c,625)
    with nl.OUT.open(encoding="utf8",newline="") as stream:
        rows = [r for r in csv.DictReader(stream) if r["strength"]=="0.45"]
    cost, totals = [], []
    for rule in RULES:
        log,calls,_ = nl.trajectory(G,d2,c,W,rule,eta,f)
        nl.audit((K,B,w,basis,rhs,z,f),c,eta,log)
        if rule=="cubic_hybrid":
            field = basis@log[-1][0]
        subset = [r for r in rows if r["policy"]==rule]
        match = [r for r in subset if r["seed"]=="625" and r["load"]=="random0"
                 and r["eta"]=="0.075" and r["amplitude"]=="0.65"]
        assert len(match)==1 and int(match[0]["local_solves"])==calls
        cost.append(np.cumsum([p[2] for p in log]))
        group = []
        for amp in (.03,.65,3.5):
            q = [int(r["local_solves"]) for r in subset if float(r["amplitude"])==amp]
            assert len(q)==96
            group.append(sum(q))
        totals.append(group)
    totals = np.array(totals)
    assert np.array_equal(totals.sum(axis=1), [952, 567, 562])
    assert np.array_equal(cost[1], cost[2])
    return z, field, cost, totals


def draw():
    ref, field, cost, totals = data()
    tri, expand = mesh()
    mpl.rcParams.update({
        "axes.linewidth": .8, "axes.edgecolor": "#53687a", "xtick.color": INK,
        "ytick.color": INK, "text.color": INK, "axes.labelcolor": INK,
        "svg.fonttype": "path", "svg.hashsalt": "nonlinear-lift",
        "xtick.labelsize": 12.5, "ytick.labelsize": 12.5,
    })
    paper.configure(export="--write" in sys.argv)
    fig = plt.figure(figsize=(10.5, 7.15), facecolor="white", dpi=110)
    z, u = expand(ref), expand(field)
    diff = np.abs(z-u)
    assert np.max(np.abs([z, u])) < .32 and 5.81e-8 < diff.max() < 5.83e-8

    def title(ax, letter, name):
        paper.header(ax, letter, name, pad=12)

    for i, (v, head) in enumerate(zip((z, u, diff*1e8),
                       ("Global FE", "Constrained hybrid", "Absolute nodal error"))):
        ax = fig.add_axes([.05 + i*.322, .721, .28, .28*10.5/7.15/2])
        # Interpolate nodal scalars on the actual P1 triangles before mapping
        # to colors. Keep the element edges, ticks and interface in vector form.
        cmap, lo, hi = ("RdBu_r", -.32, .32) if i < 2 else ("viridis", 0, 6)
        ax.set_rasterization_zorder(0)
        ax.tricontourf(tri, v, levels=np.linspace(lo, hi, 257), antialiased=False,
                       cmap=cmap, vmin=lo, vmax=hi, zorder=-1)
        ax.triplot(tri, lw=.36, color="#25374b" if i < 2 else "white", alpha=.24)
        ax.set(xlim=(0, 2), ylim=(0, 1), aspect="equal", xticks=(0, 1, 2), yticks=(0, .5, 1))
        ax.tick_params(pad=3, length=2.6)
        ax.set_yticklabels(["0", "0.5", "1"])
        title(ax, "abc"[i], head)
        if i:
            ax.axvline(1, color="white", lw=2)
            ax.axvline(1, color="#182532", lw=1.05, ls=(0,(3,2)))
        if i != 0:
            rect = [.09, .627, .522, .017] if i == 1 else [.694, .627, .28, .017]
            scale = mpl.cm.ScalarMappable(mpl.colors.Normalize(lo, hi), cmap)
            ticks = [-.32, -.16, 0, .16, .32] if i == 1 else [0, 2, 4, 6]
            cb = fig.colorbar(scale, cax=fig.add_axes(rect), orientation="horizontal", ticks=ticks)
            cb.ax.tick_params(length=2.6)
            cb.set_label(r"Displacement" if i == 1 else r"Absolute error", labelpad=2)

    ax = fig.add_axes([.072,.162,.368,.303])
    bx = fig.add_axes([.551,.162,.427,.303])
    title(ax, "d", "One load, amplitude 0.65")
    title(bx, "e", "96 runs per load amplitude")
    for a in (ax, bx):
        a.spines[["right","top"]].set_visible(False)
        a.grid(axis="y", lw=.65, color="#dce4eb")
        a.set_axisbelow(True)
        a.tick_params(length=3, pad=4)
    # The two hybrid paths agree at every update. Concentric symbols show
    # both observations at their true coordinates without a horizontal shift.
    for k, (col, symbol) in enumerate(zip(COLORS, ("s", "o", "o"))):
        ax.plot(cost[k], marker=symbol, color=col, mfc=col if k==2 else "white",
                mew=1.7 if k!=2 else .5, lw=[1.85, 2.9, 1.4][k],
                ms=[6, 9, 4.5][k], drawstyle="steps-post")
        bars = bx.bar(np.arange(3)+(k-1)*.266, totals[k], width=.234, color=col,
                      label=NAMES[k])
        labels = bx.bar_label(bars, padding=3, fontsize=12.8, color=INK)
        if k == 2:
            # Neighbouring three-digit counts share nearly the same height.
            for number in labels[1:]:
                number.set_position((0, 23))
    ax.set(xlabel="Trace update", ylabel="Cumulative Newton calls", xticks=range(0,11,2),
           yticks=range(6), ylim=(-.28,5.54), xlim=(-.4,10.4))
    ax.annotate("Both hybrids", (8.55,2), xytext=(7.95,.36), ha="center", fontsize=13,
                arrowprops={"arrowstyle":"-", "color":INK, "lw":.9, "shrinkB":6})
    bx.set(xlabel=r"Load amplitude", ylabel="Total Newton calls", xticks=range(3),
           xticklabels=["0.03","0.65","3.5"], yticks=range(0,501,100), ylim=(0,552))
    bx.set_xlim(-.49, 2.49)
    legend = fig.legend(*bx.get_legend_handles_labels(), loc="lower center",
                        bbox_to_anchor=(.51,.006), ncol=3, frameon=False,
                        columnspacing=2, fontsize=14, handlelength=1.6, handleheight=.75)
    paper.finish(fig)
    from Visualization.study_plates import compose
    compose(fig, 54, nl.HERE/"nonlinear-mobile.svg" if "--write" in sys.argv else None)
    legend, = fig.legends
    rd = fig.canvas.get_renderer()
    for a in fig.axes:
        box = a.get_tightbbox(rd)
        assert box.x0>0 and box.y0>0 and box.x1<fig.bbox.width and box.y1<fig.bbox.height
        assert not legend.get_window_extent(rd).overlaps(box)
    for i, t in enumerate(bx.texts[2:]):
        assert all(not t.get_window_extent(rd).overlaps(j.get_window_extent(rd))
                   for j in bx.texts[2:2+i])
    print("Maximum nodal error", diff.max(), "calls", [q[-1] for q in cost], totals.tolist())
    if "--write" in sys.argv:
        target = nl.HERE/"nonlinear.svg"
        fig.savefig(target, dpi=480, metadata={"Date": None})
        target.write_bytes(target.read_text(encoding="utf8").encode("utf8"))
    if "--preview" in sys.argv:
        fig.savefig(sys.argv[sys.argv.index("--preview")+1], dpi=150)
    plt.close(fig)


if __name__ == "__main__":
    draw()
