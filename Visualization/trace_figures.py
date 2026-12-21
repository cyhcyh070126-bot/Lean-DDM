"""Generate the README trace comparisons from the fixed P1 experiment.
Run python Visualization/trace_figures.py from the root to check in memory.
Use --write for the trace SVGs, or --out DIR for SVG, PDF and 600 dpi PNG.
"""
from pathlib import Path
import argparse
import csv
import io
import os
import sys
import xml.etree.ElementTree as ET

for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LogNorm, Normalize
from matplotlib.lines import Line2D
from matplotlib.patches import Patch
from matplotlib.ticker import NullLocator
import numpy as np
from scipy.sparse.linalg import splu

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from Experiments.TraceAudit import study as fe

INK, GRID = "#172f48", "#d8e1ea"
BLUE, RUST, GREEN = "#255a9b", "#b54611", "#007365"
SLATE = "#45617b"
METHODS = ("FE–FE", "Direct FE–NO", "Guarded FE–NO")
COLORS = (BLUE, RUST, GREEN)
PROBES = ("original", "mode1", "mode15", "mode31")
mpl.rcParams.update({
    "font.family": "STIXGeneral", "font.size": 14, "mathtext.fontset": "stix",
    "axes.labelsize": 14.5, "axes.linewidth": .82, "axes.edgecolor": "#566d82",
    "xtick.color": INK, "ytick.color": INK, "text.color": INK, "axes.labelcolor": INK,
    "xtick.labelsize": 12.8, "ytick.labelsize": 12.8, "figure.facecolor": "white",
    "svg.fonttype": "path", "svg.hashsalt": "ddm-trace-audit",
})


def records(path):
    with (ROOT / path).open(newline="", encoding="utf8") as f:
        return list(csv.DictReader(f))


def title(ax, letter, text, height=12):
    a = ax.annotate("("+letter+")", (0, 1), (0, height), xycoords="axes fraction",
                    textcoords="offset points", weight="bold", fontsize=15)
    b = ax.annotate(text, (.56, 1), (0, height), xycoords="axes fraction",
                    textcoords="offset points", ha="center", fontsize=15)
    ax.header = (a, b)


def audit_loads():
    rows = records("Experiments/TraceAudit/runs.csv")
    index = {(r["probe"], float(r["scale"]), r["policy"], r["seed"]): r for r in rows}
    assert len(index) == len(rows) == 192
    fig = plt.figure(figsize=(11.1, 6.8))
    axes = [fig.add_axes([left, .207, width, .705])
            for left, width in ((.166,.238), (.46,.238), (.755,.226))]
    a, b, c = axes
    for ax, letter, label in zip(axes, "abc", ("Error at first small step", "FE residual at step 64",
                                              "FE fallback count")):
        title(ax, letter, label, 17)
        ax.set(ylim=(11.55,-.55), yticks=[])
        ax.spines[["top", "left", "right"]].set_visible(False)
        ax.set_axisbelow(True)
        ax.grid(axis="x", color=GRID, linewidth=.7)
        for k in (2.5,5.5,8.5):
            ax.axhline(k, color="#b3c3d1", lw=.78, clip_on=False)
        for k in (1,3):
            ax.axhspan(3*k-.5,3*k+2.5,color="#f2f6f9",zorder=-3,lw=0)
        ax.tick_params(axis="x", length=3, pad=4)
    a.set(xscale="log", xlim=(.00072, 3.65), xlabel=r"Maximum nodal error  $E_k$")
    a.set_xticks([1e-3,1e-2,1e-1,1])
    b.set(xscale="log", xlim=(.32,258), xlabel=r"Relative force imbalance  (%)")
    b.set_xticks([.5,2,10,50,200], ["0.5","2","10","50","200"])
    for ax in (a, b):
        ax.xaxis.set_minor_locator(NullLocator())
    c.set(xlim=(0,180), xlabel="Updates across five fits", xticks=[0, 45, 90, 135, 180])
    tr = a.get_yaxis_transform()
    for x, label in ((-.49,"Load"),(-.16,"Scale")):
        a.annotate(label, (x,1), (0,17), xycoords="axes fraction",
                   textcoords="offset points", ha="center", fontsize=14.5)
    seen = passed = fallen = taken = 0
    for group, (probe, label) in enumerate(zip(PROBES, ("Smooth", "Mode 1", "Mode 15", "Mode 31"))):
        a.text(-.49, group*3+1, label, transform=tr, ha="center", va="center", fontsize=14.2)
        for j, scale in enumerate((.01,1.,10.)):
            pos = group*3+j
            a.text(-.16, pos, f"{scale:g}", transform=tr, ha="center", va="center", fontsize=13.6)
            baseline = index[probe,scale,"FE-FE",""]
            assert float(baseline["final_bound"]) <= fe.TOL
            hits, ratios = [], []
            fallback = accepted = 0
            for seed in range(617,622):
                d, g, linear = [index[probe,scale,policy,str(seed)]
                                for policy in ("direct", "guarded", "linear")]
                assert int(d["updates"]) == 64 and float(d["final_bound"]) > fe.TOL
                assert float(g["final_bound"]) <= fe.TOL and float(linear["final_bound"]) <= fe.TOL
                assert int(g["updates"]) == int(g["fallback"])+int(g["accepted"])
                fallback += int(g["fallback"])
                accepted += int(g["accepted"])
                if d["first_step_l2"]:
                    assert int(d["first_step_l2"]) <= 64 and float(d["error_at_l2"]) > .001
                    hits.append(float(d["error_at_l2"]))
                else:
                    assert not d["error_at_l2"]
                ratios.append(float(d["relative_force"])*100)
            # Each location has a fixed vertical slot by seed. No x-jitter.
            assert len(hits) in (0,5)
            yy = pos + np.linspace(-.29,.29,5)
            for ax, xx in ((a,hits),(b,ratios)):
                if xx:
                    assert ax.get_xlim()[0] < min(xx) <= max(xx) < ax.get_xlim()[1]
                    ax.scatter(xx, yy, s=22, c=RUST, edgecolors="white", linewidths=.5, zorder=4)
                else:
                    ax.text(.5,pos,"No hit by step 64",transform=ax.get_yaxis_transform(),
                            va="center",ha="center",fontsize=12.8,style="italic",color=SLATE)
            c.barh(pos,fallback,color=SLATE,height=.67)
            c.barh(pos,accepted,left=fallback,color="#38b7a1",height=.67)
            c.text(5,pos,f"{fallback} / {fallback+accepted}",ha="left",va="center",
                   color="white",fontsize=12.5)
            seen += len(hits)
            passed += len(ratios)
            taken += accepted
            fallen += fallback
    assert (seen, passed, taken, fallen) == (50,60,173,1566)
    legend = [Line2D([],[],color=RUST,marker="o",ls="none",label="Direct FE–NO, one point per fit"),
              Patch(color=SLATE,label="FE fallback"), Patch(color="#38b7a1",label="Network accepted")]
    fig.legend(handles=legend,loc="lower center",bbox_to_anchor=(.525,.012),
               ncol=3,frameon=False,handlelength=1.6,fontsize=14,columnspacing=2.25)
    return fig


def recover():
    """Independently solve the full system and recover both interiors at k=27."""
    from matplotlib.tri import Triangulation
    m = fe.M
    assert m == 32
    D, modal, F, cases = fe.reference()
    g, z = cases["original"]
    predict, _, _, _ = fe.fit(617, modal, F)
    saved = {(r["method"], r["seed"], int(r["update"])):r
             for r in records("assets/readme/matched.csv") if r["seed"] in ("", "617")}
    K, ids = fe.assemble(2*m)
    x, y = np.meshgrid(np.arange(2*m+1)/m, np.arange(m+1)/m, indexing="ij")
    f = np.zeros_like(x)
    for p, q, coeff in ((1,1,1.), (1,2,.22), (2,1,.16)):
        a, b = p*np.pi/2, q*np.pi
        f += (a*a+b*b)*coeff*np.sin(a*x)*np.sin(b*y)
    load = f.ravel()/m**2
    free = ids[1:-1,1:-1].ravel()
    cut = ids[m,1:-1]
    ref = np.zeros(x.size)
    ref[free] = splu(K[free][:,free]).solve(load[free])
    np.testing.assert_allclose(ref[cut], z, atol=1e-13, rtol=0)
    halves = [ids[1:m,1:-1].ravel(), ids[m+1:-1,1:-1].ravel()]
    outputs = []
    for method, seed in (("FE-FE",""), ("direct","617"), ("guarded","617")):
        hist = fe.trial(D, g, z, predict, method)
        fe.check_original(method, seed, hist, saved)
        trace = np.zeros(m-1)
        for k in range(27):
            # Follow the checked decisions. The volume contribution stays exact.
            action = hist[k][5]
            assert action in ("FE", "network", "fallback")
            error = predict(trace)-D@trace if action == "network" else 0.
            trace -= .25 * np.linalg.solve(D, 2*D@trace-g+error)
        u = np.zeros_like(ref)
        u[cut] = trace
        for h in halves:
            rhs = load[h] - K[h][:,cut]@trace
            u[h] = splu(K[h][:,h]).solve(rhs)
            assert np.max(np.abs((K@u-load)[h])) < 2e-13
        np.testing.assert_allclose((K@u-load)[cut], 2*D@trace-g, atol=2e-13, rtol=0)
        np.testing.assert_allclose(np.max(abs(u-ref)), hist[27][1], atol=3e-12, rtol=2e-5)
        outputs.append(u)
    assert not saved
    a, b, c, d = (arr.ravel() for arr in (ids[:-1,:-1], ids[1:,:-1], ids[1:,1:], ids[:-1,1:]))
    cells = np.vstack([np.column_stack([a,b,c]),np.column_stack([a,c,d])])
    assert len(cells) == 4096
    return Triangulation(x.ravel(), y.ravel(), cells), cut, ref, np.array(outputs)


def fields():
    tri, cut, ref, fields = recover()
    fig = plt.figure(figsize=(11.1, 9.7))
    errors = np.abs(fields-ref)
    field_scale, error_scale = Normalize(0,1.2), LogNorm(1e-10,1e-1)
    assert min(ref.min(), fields.min()) >= 0 and max(ref.max(), fields.max()) < 1.2
    assert errors.max() < error_scale.vmax

    def field(rect, letter, label, values, err=False):
        ax = fig.add_axes(rect)
        # Interpolate the nodal scalar on the P1 mesh. The floor affects the
        # displayed colors only. Extrema and profiles use unmodified nodal data.
        cmap, norm = ("magma", error_scale) if err else ("viridis", field_scale)
        levels = np.geomspace(1e-10,1e-1,257) if err else np.linspace(0,1.2,257)
        ax.set_rasterization_zorder(0)
        ax.tricontourf(tri, np.maximum(values, norm.vmin), levels=levels,
                       cmap=cmap, norm=norm, antialiased=False, zorder=-1)
        if not err:
            ax.axvline(1, color="white", ls=(0,(3,3)), lw=1.05)
        ax.set(aspect="equal", xlim=(0,2), ylim=(0,1), yticks=[0,.5,1], xticks=[0, .5, 1, 1.5, 2])
        ax.set_yticklabels(["0","0.5","1"])
        ax.set_xticklabels(["0","0.5","1","1.5","2"])
        ax.tick_params(length=2.7, pad=2.8)
        title(ax,letter,label)

    field([.065,.715,.398,.228],"a","Global FE solution",ref)
    ax = fig.add_axes([.566,.715,.405,.228])
    title(ax,"b","Absolute trace error at update 27")
    ax.set_yscale("log")
    ax.set(xlim=(-.01,1.01), ylim=(1e-12, .15), xticks=[0,.25,.5,.75,1],
           yticks=10.**np.arange(-12,-1,3), xlabel=r"Interface coordinate  $y$  at  $x=1$")
    ax.set_xticklabels(["0","0.25","0.5","0.75","1"])
    ax.yaxis.set_minor_locator(NullLocator())
    ax.spines[["top","right"]].set_visible(False)
    ax.grid(axis="y", color=GRID, linewidth=.68)
    for i, (e, marker, color, name) in enumerate(zip(errors, ("s","o","^"), COLORS, METHODS)):
        v = e[cut]
        assert v.min() > ax.get_ylim()[0] and v.max() < ax.get_ylim()[1], v.min()
        ax.plot(tri.y[cut],v,color=color,lw=1.8,marker=marker,ms=5.5,mfc="white",mew=1.15,
                markevery=(i,4),ls=("-","-","--")[i],label=name)
    ax.legend(loc="center",bbox_to_anchor=(.5,.645),ncol=3,columnspacing=.88,
              handletextpad=.38,handlelength=1.4,fontsize=12,frameon=True,
              facecolor="white",framealpha=1,edgecolor="none")
    for i, (v, e, label) in enumerate(zip(fields, errors, METHODS)):
        x0 = .051+i*.324
        field([x0,.427,.277,.1585],"cde"[i],label,v)
        peak, exponent = f"{e.max():.2e}".split("e")
        field([x0,.125,.277,.1585],"fgh"[i],
              r"Max. error  $"+peak+r"\times10^{"+str(int(exponent))+"}$",e,True)
    for y, cmap, norm, ticks, name in (
            (.361, "viridis", field_scale, [0,.3,.6,.9,1.2], r"Field value  $u_h$"),
            (.055, "magma", error_scale, [1e-10,1e-7,1e-4,1e-1], "Absolute error")):
        cb = fig.colorbar(mpl.cm.ScalarMappable(norm,cmap),
                          cax=fig.add_axes([.276,y,.58,.014]),orientation="horizontal",ticks=ticks)
        cb.ax.xaxis.set_minor_locator(NullLocator())
        cb.ax.tick_params(length=2.4)
        fig.text(.235,y+.003,name,ha="right",va="center",fontsize=14.5)
    print("Nodal maxima",errors.max(axis=1), "at update 27")
    return fig


def tube_section(path):
    """Draw the static P2 run after section.py has sampled z=2 in each mesh."""
    with np.load(path, allow_pickle=False) as archive:
        data = [archive[k] for k in ("0","1")]
    for part, lo, hi in zip(data, (1.003,2.003), (1.997,3.985)):
        assert part.shape == (5,181,85) and np.isfinite(part).all()
        x,y,u,v,e = part
        assert np.min(part[2:]) >= 0
        np.testing.assert_allclose(np.hypot(x,y), np.tile(np.linspace(lo,hi,85),(181,1)),atol=1e-12)
        assert np.max(np.abs(u-v)-e) < 1e-13
        assert np.max([u,v]) < .024 and e.max() < .00018
    np.testing.assert_allclose([d[4].max() for d in data], [.00016803, .00011334],
                               atol=1e-8, rtol=0)
    fig = plt.figure(figsize=(10.9, 8.45))
    headings = ("Tied FE reference", "FE–DeepONet", "Pointwise error")
    for i in range(3):
        ax = fig.add_axes([.064+.325*i,.628,.248,.32])
        ax.set(aspect="equal", xlim=(0,4.06), ylim=(0,4.06), xticks=range(5), yticks=range(5))
        ax.spines[["right","top"]].set_visible(False)
        ax.tick_params(pad=3, length=3)
        title(ax, "abc"[i], headings[i])
        ax.set_rasterization_zorder(0)
        cmap = "viridis" if i < 2 else "magma_r"
        norm = Normalize(0, 24 if i<2 else .18)
        for x,y,u,v,e in data:
            ax.contourf(x,y,(u,v,e)[i]*1000,levels=np.linspace(0,norm.vmax,241),
                        cmap=cmap,norm=norm,antialiased=False,zorder=-1)
        t = np.linspace(0,np.pi/2,240)
        for radius in (1,2,4):
            xx,yy = radius*np.cos(t),radius*np.sin(t)
            if radius == 2:
                ax.plot(xx,yy,color="white",lw=2.6)
            ax.plot(xx,yy,color=INK,ls=(0,(3,3)) if radius==2 else "-",lw=.86)
        ax.set_xlabel("$x$",labelpad=2)
        ax.set_ylabel("$y$",labelpad=7,rotation=0,va="center")
        ax.text(.45,.28,r"$z=2$",ha="center",fontsize=12.4)
        if i != 0:
            rect = [.112,.519,.47,.017] if i==1 else [.714,.519,.248,.017]
            cb = fig.colorbar(mpl.cm.ScalarMappable(norm, cmap),cax=fig.add_axes(rect),
                              orientation="horizontal",ticks=[0,6,12,18,24] if i==1 else [0,.06,.12,.18])
            cb.ax.tick_params(length=2.6)
            cb.set_label(r"Displacement  $10^3\,\Vert u\Vert_2$" if i==1 else
                         r"$10^3\,\Vert u-u_{\mathrm{FE}}\Vert_2$",labelpad=2)
    a = fig.add_axes([.092,.152,.365,.226])
    b = fig.add_axes([.604,.152,.367,.226])
    title(a,"d","Fixed-point residual")
    title(b,"e","Interface displacement error")
    for ax in (a,b):
        ax.set(xlim=(-3,124), yscale="log", xticks=range(0,121,20), xlabel="Interface updates")
        ax.spines[["right","top"]].set_visible(False)
        ax.yaxis.set_minor_locator(NullLocator())
        ax.grid(axis="y",color=GRID,lw=.67)
    a.set(ylim=(1.35e-8,15),yticks=[1e-7,1e-5,1e-3,1e-1,10],
          ylabel=r"$\Vert T(x)-x\Vert_2\,/\,\Vert x_*\Vert_2$")
    a.axhline(1.e-7,color="#526882",ls=":",lw=1.3)
    b.set(ylim=(.009,1.5),yticks=[.01,.03,.1,.3,1],yticklabels=["1%","3%","10%","30%","100%"],
          ylabel=r"$\Vert x-x_*\Vert_2\,/\,\Vert x_*\Vert_2$")
    rows = records("assets/readme/tube_p2.csv")
    assert len(rows) == 144
    for policy, stop, label, color, ls, mark in (
        ("relaxation",118,"Relaxation (0.1)",BLUE,"-","s"),
        ("IQN-ILS",24,"IQN-ILS, depth 8",RUST,"--","o")):
        run = [r for r in rows if r["method"]==policy]
        assert [int(r["update"]) for r in run] == list(range(stop+1))
        assert all(float(r["relative_fixed_point_residual"])>=1e-7 for r in run[:-1])
        assert float(run[-1]["relative_fixed_point_residual"]) < 1e-7
        assert f'{float(run[-1]["relative_trace_error"]):.2%}' == "2.09%"
        for ax,key in [(a,"relative_fixed_point_residual"),(b,"relative_trace_error")]:
            ys = [float(r[key]) for r in run]
            assert ax.get_ylim()[0] < min(ys) <= max(ys) < ax.get_ylim()[1]
            ax.plot(range(stop+1),ys,color=color,ls=ls,lw=2,marker=mark,
                    ms=6.5,mew=1.5,mfc="white",markevery=[stop],label=label)
        a.annotate(str(stop), (stop,float(run[-1]["relative_fixed_point_residual"])),
                   xytext=(-9, 15) if policy=="relaxation" else (9,9),
                   textcoords="offset points",color=color,ha="center",size=13)
    b.text(72,.036,"2.09% at both exits",ha="center",size=13.5)
    fig.legend(*a.get_legend_handles_labels(),loc="lower center",bbox_to_anchor=(.51,.004),
               ncol=2,frameon=False,columnspacing=3,handlelength=2.6)
    return fig


def export(fig, name, directory=None, extras=False):
    fig.canvas.draw()
    rd = fig.canvas.get_renderer()
    for ax in fig.axes:
        if hasattr(ax, "header"):
            t1, t2 = [t.get_window_extent(rd) for t in ax.header]
            assert not t1.overlaps(t2), (name, ax.header[1].get_text())
        box = ax.get_tightbbox(rd)
        assert box.x0>=0 and box.y0>=0 and box.x1<fig.bbox.width and box.y1<fig.bbox.height
        for legend in fig.legends:
            assert not legend.get_window_extent(rd).overlaps(box)
    options = {"svg": {"Date":None}, "pdf":{"CreationDate":None}, "png":{}}
    for ext in (options if extras else ("svg",)):
        buf = io.BytesIO()
        fig.savefig(buf, format=ext, dpi=600 if ext=="png" else 460, metadata=options[ext])
        data = buf.getvalue()
        if ext == "svg":
            data = data.replace(b"\r\n",b"\n")
            ET.fromstring(data)
        if directory:
            target = directory / (name+"."+ext)
            target.write_bytes(data)
        print(name, ext, len(data), "bytes")
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true")
    group.add_argument("--out", type=Path)
    parser.add_argument("--section", type=Path, help="section.npz from the P2 tube experiment")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions are required")
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
    directory = ROOT/"assets/readme" if args.write else args.out
    export(audit_loads(), "trace-loads", directory, bool(args.out))
    export(fields(), "trace-fields", directory, bool(args.out))
    if args.section:
        export(tube_section(args.section), "tube-section", directory, bool(args.out))
