"""Render the paper figures from the checked experiment records and exact formulas."""
import argparse
from fractions import Fraction
from io import BytesIO
import json
from pathlib import Path
import re
import sys
import xml.etree.ElementTree as ET

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import trace_operator as fe
import matplotlib as mpl
import matplotlib.tri
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from overlap import experiment, WIDTHS

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
INK, GREY = "#182531", "#586874"
TEAL, PLUM, GOLD, BLUE = "#006f69", "#763e86", "#ba4a17", "#2858a2"
COLORS = (PLUM, BLUE, TEAL, GOLD)
MARKS = ("o", "s", "^", "D")
sys.path.insert(0, str(HERE.parents[1]))
from Visualization import typography as paper

mpl.rcParams.update({
    "axes.titlesize": 16, "axes.labelsize": 15, "axes.titlepad": 10,
    "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": .85,
    "axes.edgecolor": GREY, "axes.labelcolor": INK, "text.color": INK,
    "xtick.color": INK, "ytick.color": INK, "xtick.labelsize": 13, "ytick.labelsize": 13,
    "lines.linewidth": 2, "lines.markersize": 5.4, "lines.markeredgewidth": 1.25,
    "legend.fontsize": 13, "legend.frameon": False, "legend.handlelength": 1.9,
    "legend.borderaxespad": .35, "legend.labelspacing": .3, "legend.handletextpad": .5,
    "svg.hashsalt": "Lean-DDM", "svg.fonttype": "path", "figure.facecolor": "white",
})


def panels(top=2.75, gap=1.48, row_gap=1.55, shared=False):
    """Physical dimensions in inches. Reserve space for ticks, titles and legends."""
    width, lower = 3.78, 2.78
    x0, y0 = 1.0, 1.25 if shared else .80
    w = x0 + 2*width + gap + 1.0
    h = y0 + lower + row_gap + top + .55
    fig = plt.figure(figsize=(w, h))
    axes = []
    for y, height in ((y0 + lower + row_gap, top), (y0, lower)):
        for x in (x0, x0+width+gap):
            ax = fig.add_axes([x/w, y/h, width/w, height/h])
            ax.panel_letter = "abcd"[len(axes)]
            axes.append(ax)
    return fig, np.array(axes).reshape(2, 2)


def header(ax, title):
    paper.header(ax, ax.panel_letter, title, pad=20)


def scale(fig, ax, values, ticks, title):
    """Keep the color scale outside the plotting rectangle, flush with its edges."""
    p = ax.get_position()
    w = fig.get_figwidth()
    cax = fig.add_axes([p.x1+.13/w, p.y0, .14/w, p.height])
    bar = fig.colorbar(values, cax=cax, ticks=ticks)
    bar.outline.set_linewidth(.7)
    bar.ax.yaxis.set_minor_locator(mpl.ticker.NullLocator())
    bar.ax.tick_params(length=3, width=.7, pad=4)
    bar.set_label(title, labelpad=7)


def shared_key(fig, axes, prefix, indices):
    """Use one legend only when the two panels encode the same parameter."""
    handles = []
    for i, value in enumerate(indices):
        for ax in axes:
            matches = [line for line in ax.lines if line.get_marker() == MARKS[i]
                       and line.get_color() == COLORS[i]]
            if len(matches) != 1:
                raise ValueError("Inconsistent paired legend")
        handles.append(mpl.lines.Line2D([], [], color=COLORS[i], marker=MARKS[i],
                                       mfc="white", label="$"+prefix+str(value)+"$"))
    center = (axes[0].get_position().x0 + axes[1].get_position().x1)/2
    fig.legend(handles=handles, loc="lower center", ncol=4, columnspacing=2,
               bbox_to_anchor=(center, .035/fig.get_figheight()), borderaxespad=0)


def label(ax, title, xlabel, ylabel):
    header(ax, title)
    ax.set_xlabel(xlabel)
    ax.set_ylabel(ylabel)
    ax.grid(axis="y", color="#dbe2e6", lw=.65)
    ax.set_axisbelow(True)


def curve(ax, x, y, i, name, **opts):
    ax.plot(x, y, color=COLORS[i], marker=MARKS[i], mfc="white", label=name, **opts)


def overlap(data):
    fig, ((left, right), (rates, refinement)) = panels(top=3.36, gap=1.32, shared=True)
    fields = data[64, 8][1]
    for ax, field, start, end, cut, name in zip(
            (left, right), fields, (0, .875), (1.125, 2), (.875, 1.125), ("Left", "Right")):
        x, y = np.linspace(start, end, field.shape[1]), np.linspace(0, 1, field.shape[0])
        # Paint the filled level sets as one layer. Browser antialiasing of
        # adjacent SVG polygons otherwise produces spurious white contours.
        ax.set_rasterization_zorder(0)
        z = ax.contourf(x, y, field, levels=np.linspace(0, .9, 181),
                        cmap="viridis", antialiased=False, zorder=-1)
        ax.contour(x, y, field, levels=[.1, .2, .4, .6, .8], colors="white", linewidths=.6)
        ax.axvline(cut, color="white", ls="--", lw=1.7)
        ax.set(ylim=(0, 1), ylabel="$y$", xlabel="$x$", yticks=[0, .25, .5, .75, 1])
        ticks = [0, .25, .5, .875, 1.125] if start == 0 else [.875, 1.125, 1.5, 1.75, 2]
        ax.set_xticks(ticks, [f"{v:g}" for v in ticks])
        header(ax, name + r" subdomain error,  $n=0$")
        ax.set_aspect("equal")
    scale(fig, right, z, [0, .3, .6, .9], "Absolute nodal error")
    for i, den in enumerate(WIDTHS):
        rows = data[64, den][0]
        curve(rates, [r["n"]+1 for r in rows], [r["error"] for r in rows], i,
              f"$2d=1/{den//2}$", markevery=max(1, len(rows)//7))
        meshes = np.array(sorted(mesh for mesh, d in data if d == den))
        factors = np.array([data[mesh, den][0][0]["mode1_factor"] for mesh in meshes])
        exact = np.exp(2*log_r(1/den, np.pi))
        diff = abs(factors - exact)
        np.testing.assert_allclose(diff[:-1]/diff[1:], 4, rtol=.015)
        curve(refinement, 1/meshes, diff, i, f"$2d=1/{den//2}$")
    rates.axhline(1e-8, lw=1, ls="--", color=GREY)
    rates.set(yscale="log", xlim=(0, 50), ylim=(1e-9, 2))
    rates.set_yticks(10.**np.arange(-8, 1, 2))
    label(rates, "Effect of overlap", "Completed sweeps", "Maximum nodal error")
    shared_key(fig, (rates, refinement), "2d=1/", [den//2 for den in WIDTHS])
    refinement.set(xscale="log", yscale="log", xlim=(1/144, 1/28), ylim=(4e-6, 6e-4))
    refinement.set_xticks([1/128, 1/64, 1/32], ["1/128", "1/64", "1/32"])
    refinement.xaxis.set_minor_locator(mpl.ticker.NullLocator())
    h = np.array([.008, .015])
    refinement.plot(h, h*h*1.35, color=GREY, ls="--", lw=1.2)
    refinement.text(.0128, .00032, r"$h^2$", color=GREY)
    label(refinement, "First-mode factor error", "Mesh spacing",
          r"Absolute factor error")
    return fig


def log_r(d, m=1):
    # log(sinh(m(1-d))/sinh(m(1+d))) without cancellation for tiny d.
    return -2*np.arctanh(np.tanh(m*d)/np.tanh(m))


def stopping():
    fig, ((ax, budget), (field, sample)) = panels(gap=2.16)
    d = np.logspace(-7, -1, 301)
    decay = log_r(d)
    error = np.exp(10*decay)
    change = -np.expm1(2*decay)*error
    assert error[100] > .9997 and change[100] < 1e-4
    np.testing.assert_allclose(error[100], .999737, atol=5e-7)
    np.testing.assert_allclose(change[100], 5.2506e-5, atol=5e-10)
    ax.axhline(1e-4, color=GREY, lw=1.1, ls="--")
    ax.axvline(1e-5, color=GREY, lw=1, ls=":")
    for values, color, marker in ((error, PLUM, "o"), (change, TEAL, "s")):
        ax.loglog(d, values, color=color, marker=marker, markevery=[100], ms=6)
    ax.text(1.38e-7, .23, r"Error  $E_5$", color=PLUM)
    ax.text(8e-5, .038, r"Change  $D_5$", color=TEAL)
    ax.text(1.7e-7, 1.6e-4, r"$\tau=10^{-4}$", color=GREY)
    ax.set(xlim=(1e-7, .1), ylim=(1e-7, 2))
    ax.set_xticks(10.**np.arange(-7, 0, 2))
    label(ax, "A premature stop", "Half-overlap", "Maximum magnitude")
    j = np.arange(2, 12)
    d = 4.**(-j)
    for i, (n, name) in enumerate(((2**j, "2^j"), (4**(j-1), "4^{j-1}"),
                                   (j*4**(j-1), "j\\,4^{j-1}"))):
        curve(budget, j, np.exp(2*n*log_r(d)), (0, 3, 2)[i], "$n="+name+"$")
    budget.set(yscale="log", xticks=[2, 4, 6, 8, 10], ylim=(1e-7, 2.1))
    budget.axhline(np.exp(-1/np.tanh(1)), ls=":", lw=1, color=GREY, zorder=0)
    label(budget, "Three sweep budgets", r"Geometry index",
          r"First-mode error")
    budget.legend(loc="lower left")

    ax = sample
    d, n, m = 1e-5, 5, 6
    y = np.linspace(0, np.pi, 601)
    x = np.linspace(0, 1+d, 141)
    trace = np.exp(2*n*log_r(d, m))*np.sin(m*y)
    grid = y[::100]/np.pi
    np.testing.assert_allclose(trace[::100], 0, atol=1e-14)
    assert trace[50] > .998
    u = np.outer(np.sinh(m*x)/np.sinh(m*(1+d)), trace)
    field.set_rasterization_zorder(0)
    z = field.contourf(y/np.pi, x/(1+d), u, np.linspace(-1, 1, 51), cmap="RdBu_r",
                       antialiased=False, zorder=-1)
    field.contour(y/np.pi, x/(1+d), u, [-.5, -.1, .1, .5], colors=INK, linewidths=.5)
    scale(fig, field, z, [-1, -.5, 0, .5, 1], "Field value")
    header(field, "Harmonic field  $U_5$")
    field.set(xlabel="Normalized height", ylabel="Normalized position", yticks=[0, .5, 1])
    field.tick_params(axis='y', pad=6)
    field.plot(grid, np.ones_like(grid), "o", mfc="white", mec=INK, ms=6, clip_on=False)
    ax.tick_params(axis='y', pad=6)
    ax.plot(y/np.pi, trace, color=BLUE)
    ax.axhline(0, color=paper.INK, lw=1, ls="--")
    ax.plot(grid, trace[::100], "o", mfc="white", mec=INK, ms=6, clip_on=False)
    ax.set(ylim=(-1.16, 1.16), xlim=(0, 1), yticks=[-1, -.5, 0, .5, 1])
    label(ax, "Seven zero readings", "Normalized height", r"Incoming trace")
    for a in (field, ax):
        a.set_xticks(grid, ["0", "1/6", "1/3", "1/2", "2/3", "5/6", "1"])
    return fig


def relaxation():
    fig, ((ax, envelope), (geometry, norms)) = panels(row_gap=2.02)
    results = json.loads((EXP/"results.json").read_text(encoding="utf8"))
    left, right = map(Fraction, results["stiffness"])
    mu = left/right
    assert mu == 3
    n = np.arange(7)
    for w, i, key in ((2, 0, "boundary"), (8, 1, None), (4, 2, "exact")):
        values = [float((1-(1+mu)/w)**int(k)) for k in n]
        if key:
            ref = [1-4*Fraction(t) for t in results["bar"][key]["iterates"]]
            assert values == ref
        curve(ax, n, values, i, rf"$\omega=1/{w}$")
    ax.set(xticks=n, ylim=(-1.17, 1.16), yticks=[-1, -.5, 0, .5, 1])
    label(ax, r"Two rods,  $\mu=3$", "Interface updates", r"Normalized signed error")
    ax.legend(loc="upper center", ncol=3, columnspacing=.9, bbox_to_anchor=(.5, -.235))
    w = np.linspace(0, .6, 361)
    low, high = abs(1-2*w), abs(1-4*w)
    worst = np.maximum(low, high)
    np.testing.assert_allclose([w[worst.argmin()], worst.min()], [1/3]*2)
    envelope.plot(w, worst, color=INK, alpha=.22, lw=6, label="Worst case")
    envelope.plot(w, low, color=BLUE, ls="--", label=r"$\mu=1$")
    envelope.plot(w, high, color=PLUM, label=r"$\mu=3$")
    envelope.plot(1/3, 1/3, "o", color=GOLD, ms=7)
    envelope.annotate(r"$(1/3,\,1/3)$", xy=(1/3, 1/3), xytext=(.215, .88),
                      arrowprops=dict(arrowstyle="->", color=GOLD), color=GOLD)
    envelope.set(xlim=(0, .6), ylim=(0, 1.46))
    label(envelope, r"Uncertain contrast",
          r"Relaxation weight", "Absolute error factor")
    envelope.legend(loc="upper center", ncol=3, columnspacing=.9, bbox_to_anchor=(.5, -.235))

    ax = geometry
    N = np.array([[2, 1], [1, 1]])
    D = np.full((2, 2), 4)
    T = np.eye(2) - np.linalg.solve(N, N+D)/3
    n = np.arange(9)
    points = np.array([np.linalg.matrix_power(T, int(k))[:, 0] for k in n])
    energy = np.sum((points@N)*points, axis=1)
    euclidean = np.sum(points**2, axis=1)
    np.testing.assert_allclose(points[1], [2/3, -4/3])
    np.testing.assert_allclose(energy, 2*(4/9)**n)
    np.testing.assert_allclose(euclidean[1], 20/9)
    t = np.linspace(0, 2*np.pi, 361)
    circle = np.vstack((np.cos(t), np.sin(t)))
    ellipse = np.linalg.solve(np.linalg.cholesky(N).T, np.sqrt(2)*circle)
    ax.fill(*ellipse, color=TEAL, alpha=.08)
    ax.plot(*ellipse, color=TEAL)
    ax.plot(*circle, color=PLUM, ls="--")
    ax.plot(*points[:2].T, "o", color=INK, ms=5)
    ax.annotate("", xy=points[1], xytext=points[0],
                arrowprops=dict(arrowstyle="-|>", lw=1.5, color=INK, shrinkB=4))
    ax.text(1.10, .14, "$e_0$")
    ax.text(.83, -1.41, "$e_1$")
    ax.text(.08, 1.6, "$Q_N=2$", color=TEAL)
    ax.text(-1.77, -1.1, r"$\|e\|_2=1$", color=PLUM)
    ax.set(xlim=(-1.84, 1.84), ylim=(-2.17, 2.17), aspect="equal",
           xlabel="First coordinate", ylabel="Second coordinate")
    header(ax, "One optimal step")
    ax.axhline(0, lw=.9, color=paper.INK, zorder=0)
    ax.axvline(0, lw=.9, color=paper.INK, zorder=0)
    curve(norms, n, euclidean, 0, r"Euclidean  $\|e_n\|_2^2$", ls="--")
    curve(norms, n, energy, 2, r"Energy  $e_n^\top N e_n$")
    norms.set(yscale="log", xticks=n, ylim=(.001, 4))
    label(norms, "Energy and Euclidean error", "Interface updates", "Squared norm")
    norms.legend(loc="upper right")
    return fig


def projections():
    fig, ((plane, mix), (ax, decay)) = panels(shared=True)
    # U is horizontal. The first correction leaves f_2 unchanged.
    line = np.array([-.75, 1.05])
    plane.plot(line, 0*line, color=PLUM)
    plane.plot(line, .5*line, color=BLUE)
    plane.text(.87, -.18, "$U$", color=PLUM)
    plane.text(.76, .53, "$W$", color=BLUE)
    initial, after = np.array([0., 1.]), np.array([-.4, .8])
    np.testing.assert_allclose((initial-after)@after, 0, atol=1e-14)
    plane.plot([0, -.4], [1, .8], color=GREY, ls="--", lw=1.3)
    for point, color in ((initial, INK), (after, TEAL)):
        plane.annotate("", xy=point, xytext=(0, 0), arrowprops=dict(
            arrowstyle="-|>", lw=2.1, color=color, shrinkA=0, shrinkB=0))
    plane.text(.06, .96, r"$f_2$")
    plane.text(-.62, .82, r"$Tf_2$", color=TEAL)
    plane.set(xlim=(-.79, 1.08), ylim=(-.45, 1.12), aspect="equal",
              xticks=[-.5, 0, .5, 1], yticks=[0, .5, 1])
    plane.set_xlabel("First coordinate")
    plane.set_ylabel("Second coordinate")
    header(plane, "Projection for $k=2$")
    k = np.logspace(0, 2, 201)
    ax.loglog(k, 1/(1+k*k), color=GREY, lw=1.2)
    n = np.unique(np.geomspace(1, 100000, 600).astype(int))
    for i, mode in enumerate((1, 4, 16, 64)):
        t = mode / np.hypot(mode, 1.)
        w = np.array([t, 1/np.hypot(mode, 1.)])
        T = (np.eye(2)-np.outer(w, w)) @ np.diag([0, 1])
        for s in (1, 2, 10):
            np.testing.assert_allclose(np.linalg.norm(np.linalg.matrix_power(T, s)[:, 1]),
                                       t**(2*s-1))
        curve(ax, [mode], [1/(1+mode**2)], i, None)
        y = t**(2*n-1)
        curve(decay, n, y, i, f"$k={mode}$", markevery=[int(np.argmin(abs(y-.65)))])
    ax.text(1.65, 1.7e-3, r"$1/(1+k^2)$", color=INK, fontsize=16)
    label(ax, "Loss in the first sweep", "Plane index", r"Squared norm loss")
    label(decay, "Repeated projections", "Completed sweeps", r"Error norm")
    decay.set(xscale="log", xlim=(1, 1e5), ylim=(-.03, 1.05))
    shared_key(fig, (ax, decay), "k=", (1, 4, 16, 64))
    # Orthonormal plane coordinates allow a direct finite sum of squared norms.
    for i, K in enumerate((4, 16, 64, 256)):
        k = np.arange(1, K+1, dtype=float)
        weights = k**(-2)
        terms = np.exp(-np.outer(2*n-1, np.log1p(k**(-2))))
        y = np.sqrt((terms @ weights) / weights.sum())
        mix.plot(n, y, ls=("-", "--", "-.", ":")[i], lw=2.15,
                 color=("#182c47", "#54468d", "#097880", "#b46711")[i], label=f"$K={K}$")
    mix.set(xscale="log", yscale="log", xlim=(1, 1e5), ylim=(1.e-3, 1))
    label(mix, "Mixtures of the first $K$ planes", "Completed sweeps",
          r"Error norm")
    mix.legend(loc="upper right", ncol=1)
    return fig


def learned():
    fig, ((field, reaction), (ax, direct)) = panels(top=1.89, gap=2.08)
    reference = json.loads((EXP/"trace_results.json").read_text(encoding="utf8"))
    traces = reference["traces"]
    _, D, EL = fe.subdomain(True)
    _, N, ER = fe.subdomain(False)
    F = fe.features()
    P, score = fe.train(D, F, np.random.default_rng(fe.SEED))
    fe.compare(float(score), reference["test_relative_frobenius_error"])
    rerun = fe.simulate(D, N, F, P)
    fe.compare(fe.round_tree(rerun["traces"]), traces)
    z = F @ np.array([1.2, -.4, .8, .2, -.2, .3, -.15])
    fe.compare(float(np.linalg.norm((N+D)@z)), reference["true_reaction_norm"])
    m = fe.M
    u = np.zeros((2*m+1, m+1))
    u[1:m, 1:m] = (EL@z)[:(m-1)**2].reshape(m-1, m-1)
    u[m, 1:m] = z
    u[m+1:2*m, 1:m] = (ER@z)[:(m-1)**2].reshape(m-1, m-1)
    x, y = np.meshgrid(np.arange(2*m+1)/m, np.arange(m+1)/m, indexing="ij")
    a = np.arange(u.size).reshape(u.shape)[:-1, :-1].ravel()
    b, c, d = a+1, a+m+1, a+m+2
    cells = np.vstack((np.stack([a, c, d], 1), np.stack([a, d, b], 1)))
    tri = mpl.tri.Triangulation(x.ravel(), y.ravel(), cells)
    field.set_rasterization_zorder(0)
    colors = field.tricontourf(tri, u.ravel(), levels=np.linspace(0, 1.2, 97),
                               cmap="viridis", antialiased=False, zorder=-1)
    field.triplot(tri, lw=.44, color="white", alpha=.44)
    field.axvline(1, color=INK, lw=1.1)
    field.plot(np.ones(m-1), np.arange(1, m)/m, "o", mfc="white", mec=INK, ms=4.5)
    for x0, side in ((.26, "L"), (1.74, "R")):
        field.text(x0, .77, rf"$\Omega_{side}$", ha="center", va="center", fontsize=15,
                   color="white", bbox=dict(facecolor="#42165d", alpha=.7,
                                           edgecolor="none", pad=1.8))
    header(field, "Finite element reference field")
    field.set(xlabel="$x$", ylabel="$y$", xticks=[0, .5, 1, 1.5, 2], yticks=[0, .5, 1],
              aspect="equal", xlim=(0, 2), ylim=(0, 1))
    scale(fig, field, colors, [0, .3, .6, .9, 1.2], "Field value")
    defect = (fe.forward(P, z, F) - D@z) / np.linalg.norm(D@z)
    fe.compare(float(np.linalg.norm(defect)), reference["operator_error_at_root"])
    reaction.bar(np.arange(1, m), 100*defect, width=.64,
                 color=[TEAL if v >= 0 else PLUM for v in defect])
    reaction.axhline(0, color=paper.INK, lw=.85)
    reaction.set_xticks(np.arange(1, m))
    label(reaction, "Nodal reaction error", "Free interface node",
          r"Normalized reaction error")
    for key, name, i in (("FE-FE", "FE–FE", 1), ("FE-NO", "Direct FE–NO", 3),
                         ("guarded", "Guarded", 2), ("cached", "Cached", 0)):
        rows = traces[key]
        n = [r["k"] for r in rows]
        res = [r["residual"] for r in rows]
        curve(ax, n, res, i, name, markevery=(i, 4), ls=("--", "-", ":", "-")[i])
        assert (res[-1] < 1e-10) == (key != "FE-NO")
        if key == "FE-NO":
            steps = [r["increment"] for r in rows]
            assert steps[-1] < 2e-16 and res[-1] > .014
            curve(direct, n, res, 3, "True residual", markevery=4)
            curve(direct, n[1:], steps[1:], 1, "Update", markevery=4)
    for a in (ax, direct):
        a.set(yscale="log", xticks=np.arange(0, 33, 8), xlim=(-.5, 32.5))
        a.axhline(1e-10, color=GREY, ls="--", lw=.95)
    ax.set(ylim=(1e-11, 2.5), yticks=10.**np.arange(-10, 1, 2))
    direct.set(ylim=(1e-17, 3), yticks=10.**np.arange(-16, 1, 4))
    label(ax, "Four coupling rules", "Interface updates", "True relative residual")
    label(direct, "Direct FE–NO", "Interface updates", "Normalized magnitude")
    ax.legend(loc="center right", bbox_to_anchor=(1, .45))
    direct.legend(loc="lower left")
    return fig


def export(fig, slug, mode):
    for ax in fig.axes:
        if ax.get_xscale() == "log" and ax.get_yscale() == "log":
            ax.tick_params(axis="x", which="major", pad=9)
    paper.finish(fig, data_colors=COLORS)
    from Visualization.study_plates import compose
    index = {"overlap": 24, "stopping": 25, "relaxation": 26, "projections": 27, "learned": 44}
    compose(fig, index[slug], HERE/f"{slug}-mobile.svg" if mode != "test" else None,
            compare=mode == "check")
    for ax, letter in zip(fig.axes[:4], "abcd", strict=True):
        tag, title = [obj for obj in ax.texts if isinstance(obj, mpl.text.Annotation)
                      and obj.xycoords == "axes fraction"]
        if tag.get_text() != f"({letter})" or tag.get_window_extent().overlaps(title.get_window_extent()):
            raise ValueError(f'Invalid header {letter} in {slug}.')
        for text in (tag, title):
            if text.get_window_extent().y0 <= ax.bbox.y1:
                raise ValueError(f'Header inside the plot for {letter} in {slug}.')
    rd = fig.canvas.get_renderer()
    for legend in fig.legends:
        box = legend.get_window_extent(rd)
        for ax in fig.axes:
            bb = ax.get_tightbbox(rd)
            if max(bb.x0-box.x1, box.x0-bb.x1, bb.y0-box.y1, box.y0-bb.y1) < 4:
                raise ValueError(f"Legend too close to axes in {slug}.")
    for ax in fig.axes:
        bounds = ax.get_tightbbox(fig.canvas.get_renderer())
        if not (0 < bounds.x0 < bounds.x1 < fig.bbox.width and
                0 < bounds.y0 < bounds.y1 < fig.bbox.height):
            raise ValueError(f"Panel outside {slug} ({fig.bbox.width}, {fig.bbox.height}): {bounds}")
    for fmt in ("png", "svg"):
        out = HERE / f"{slug}.{fmt}"
        buf = BytesIO()
        fig.savefig(buf, format=fmt, dpi=600,
                    metadata={"Date": None} if fmt == "svg" else {})
        content = buf.getvalue()
        if fmt == "svg":
            # Keep one SVG path per line instead of a line for every vertex.
            content = re.sub(rb' d="([^"]*)"', lambda m: b' d="' +
                             b" ".join(m[1].split()) + b'"', content)
            content = b"\n".join(line.rstrip() for line in content.splitlines()) + b"\n"
            ET.fromstring(content)
        if mode == "check":
            if out.read_bytes() != content:
                raise ValueError(f"Rendering differs for {out.name}. Check package and font versions.")
        elif mode == "test":
            if not out.is_file() or out.stat().st_size == 0:
                raise FileNotFoundError(out)
            if fmt == "svg":
                ET.parse(out)
        else:
            out.write_bytes(content)
    plt.close(fig)
    print(slug, mode, "passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--check", action="store_const", const="check", dest="mode",
                         help="Verify the CSV and perform a byte-level graphics comparison.")
    choices.add_argument("--test", action="store_const", const="test", dest="mode",
                         help="Verify the data and render in memory across platforms.")
    parser.set_defaults(mode="render")
    mode = parser.parse_args().mode
    paper.configure(export=mode != "test")
    data = experiment(mode != "render")
    export(overlap(data), "overlap", mode)
    for plot in (stopping, relaxation, projections, learned):
        export(plot(), plot.__name__, mode)
