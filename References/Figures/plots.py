"""Render the three pairs of analytic examples with embedded Times New Roman."""
import argparse
import csv
from hashlib import sha256
from pathlib import Path

import matplotlib as mpl
mpl.use("Agg")
from matplotlib import font_manager, pyplot as plt
from matplotlib.backends.backend_pdf import PdfPages
from matplotlib.ticker import NullFormatter, NullLocator
import numpy as np

HERE = Path(__file__).resolve().parent
BLUE, RED, TEAL, VIOLET = "#164972", "#b5440d", "#006e6a", "#714185"
GRAY = "#596875"
NAMES = ("increments", "transmission", "sampling")
PT = 13.5


def configure():
    for wt in ("normal", "bold"):
        font_manager.findfont(font_manager.FontProperties(family="Times New Roman", weight=wt),
                              fallback_to_default=False)
    mpl.rcParams.update({
        "font.family": "Times New Roman", "font.size": 12.5, "legend.fontsize": 12.5,
        "axes.labelsize": PT, "axes.labelpad": 6, "axes.linewidth": 1,
        "axes.edgecolor": "black", "axes.labelcolor": "black", "text.color": "black",
        "xtick.color": "black", "ytick.color": "black", "xtick.major.width": 1,
        "ytick.major.width": 1, "axes.spines.right": False, "axes.spines.top": False,
        "lines.linewidth": 2.1, "lines.solid_capstyle": "round",
        "pdf.fonttype": 42, "svg.fonttype": "path", "svg.hashsalt": "ddm-probes-v1",
        "path.simplify": False, "savefig.facecolor": "white",
    })


def plate(titles):
    fig = plt.figure(figsize=(12, 4.96), facecolor="white")
    axes = []
    for i, title in enumerate(titles):
        left = .086 + i*.502
        ax = fig.add_axes([left, .279, .384, .57])
        axes.append(ax)
        for x, label in [(left-.064, "ab"[i]), (left, title)]:
            fig.text(x, .937, f"({label})" if len(label) == 1 else label, fontsize=17,
                     fontweight="bold", va="center", ha="left", color="black")
        ax.set_axisbelow(True)
        ax.yaxis.grid(True, color="#dde5ec", linewidth=.65)
        ax.tick_params(length=4, pad=4)
    return fig, axes


def logx(ax, base, ticks):
    ax.set_xscale("log", base=base)
    ax.set_xticks(ticks, [f"{n:g}" for n in ticks])
    ax.xaxis.set_minor_locator(NullLocator())
    ax.xaxis.set_minor_formatter(NullFormatter())


def key(ax, n, y=.046):
    ax.legend(ncol=n, loc="center", bbox_to_anchor=(ax.get_position().x0+.192, y),
              bbox_transform=ax.figure.transFigure, frameon=False, handlelength=1.72,
              handletextpad=.47, columnspacing=1.25, labelspacing=.46, borderpad=0)


def data(name, fields, arrays):
    with (HERE / (name+".csv")).open("w", newline="", encoding="utf-8") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(fields.split())
        out.writerows(zip(*arrays, strict=True))


def increments():
    fig, (a, b) = plate(["A shrinking element", "Stiffening the interface"])
    n = 2.**np.arange(0, 13)
    mass = np.sqrt(1/(3*n))
    a.plot(n, np.ones_like(n), color=BLUE, marker="s", markersize=4.8,
           markerfacecolor="white", label="Trace error")
    a.plot(n, 2*mass, color=RED, marker="o", markersize=5.1, label="Sum of field increments")
    logx(a, 2, [1, 4, 16, 64, 256, 1024, 4096])
    a.set(xlabel="Reciprocal element length, 1/h", ylabel="Magnitude", ylim=(-.03, 1.23))
    a.set_yticks(np.arange(0, 1.21, .3))
    key(a, 2)
    inc = np.diff(np.eye(9), axis=0)[:, 1:-1]
    v = np.array([0, 1, 0, -2, 0, 1, 0])
    k = np.logspace(-3, 3, 181)
    lam = np.array([np.linalg.eigvalsh(2*inc.T@inc + t*np.outer(v, v))[0] for t in k])
    limit = 4-np.sqrt(40/3)
    b.plot(k, lam, color=TEAL, label="Best coefficient")
    b.axhline(limit, color=VIOLET, ls=(0, (5, 3)), lw=1.7, label="Strict ceiling")
    b.scatter([1], [lam[90]], s=48, c=TEAL, zorder=5, edgecolor="white")
    b.annotate("0.3337", (1,lam[90]), xytext=(18,-23), textcoords="offset points",
               color=TEAL, weight="bold", arrowprops=dict(arrowstyle="-", color=TEAL, lw=.9))
    logx(b, 10, [.001, .01, .1, 1, 10, 100, 1000])
    b.set(xlabel="Curvature penalty, k", ylabel="Residual coefficient, s", ylim=(.300, .356))
    b.set_yticks([.30,.31,.32,.33,.34,.35])
    key(b, 2)
    data("trace", "reciprocal_h trace_error sum_increment", (n, np.ones_like(n),2*mass))
    data("penalty", "penalty eigenvalue ceiling", (k,lam,np.full_like(k,limit)))
    return fig


def transmission():
    fig, axes = plate(["Exact reflections", "Unequal error budgets"])
    p = np.arange(20, 321)/40
    columns = [p]
    for i, ax in enumerate(axes):
        u = (np.abs((p-1)/(p+1)) + (4/9 if i else 0))**2
        v = ((p-16)/(p+16))**2
        y = np.maximum(u, v)
        columns.extend([u,v,y])
        ax.plot(p, u, color=RED, lw=2, label="Impedance 1")
        ax.plot(p, v, color=BLUE, ls=(0,(5,2.7)), label="Impedance 16")
        ax.axhline(1, color=GRAY, ls=(0,(1.2,2.3)), lw=1.65, label="Unit factor")
        star = [4,2][i]
        height = y[40*star-20]
        ax.vlines(star, 0, height, color=TEAL, ls="--", lw=1)
        ax.scatter([star],[height], marker="o", s=67, edgecolors="white", zorder=5,
                   facecolors=TEAL, label="Best common parameter")
        ax.annotate(["p = 4", "p = 2"][i], (star,height), xytext=(9,-33 if i else -22), color=TEAL,
                    weight="bold", textcoords="offset points")
        if i:
            val = y[140]
            ax.scatter([4],[val], marker="s", s=39, edgecolors=RED, zorder=5, facecolors="white")
            ax.annotate("1.091 at p = 4", (4,val), xytext=(-9,18), ha="right",
                        color=RED, weight="bold", textcoords="offset points",
                        arrowprops=dict(arrowstyle="-", color=RED, lw=.85))
        ax.set(xlabel="Robin parameter, p", ylabel="Worst return factor", xlim=(.38,8.12),
               ylim=(0,1.62), xticks=[1,2,3,4,5,6,7,8], yticks=[0,.25,.50,.75,1,1.25,1.5])
    fig.legend(*axes[0].get_legend_handles_labels(), loc="center", ncol=4,
               bbox_to_anchor=(.5,.05), frameon=False, handlelength=2, handletextpad=.55,
               columnspacing=2.25)
    data("transmission", "p exact_low exact_high exact_max defect_low defect_high defect_max",
         columns)
    return fig


def sampling():
    fig, (a,b) = plate(["A fixed nonnormal map", "A rotating rank-one map"])
    n = np.arange(1,129)
    T = np.array([[.6,1.2],[0,.6]])
    z = np.array([np.linalg.norm(np.linalg.matrix_power(T,j),2)**(1/j) for j in n])
    w = np.cumsum(z*np.exp(z))/np.cumsum(np.exp(z))
    a.plot(n, z, color=BLUE, label="Power root")
    a.plot(n, w, color=RED, ls=(0,(5,2.7)), label="Weighted mean")
    a.axhline(.6,color=TEAL,ls=(0,(1.4,2.4)),lw=1.8,label="Limit")
    a.set(xlabel="Power horizon, K",ylabel="Growth estimate",ylim=(.52,1.56))
    a.set_yticks([.6,.8,1,1.2,1.4])
    logx(a,2,[1,2,4,8,16,32,64,128])
    key(a,3)
    phi = np.linspace(0,90,181)
    one = 1.2*np.cos(np.deg2rad(phi))
    two = np.maximum(one,1.2*np.sin(np.deg2rad(phi)))
    upper = np.sqrt(2)*two
    b.plot(phi,two,color=RED,label="Two probes")
    b.plot(phi,upper,color=TEAL,ls=(0,(5,2.7)),label="Certified upper bound")
    b.axhline(1.2,color=BLUE,ls=(0,(1.4,2.4)),lw=1.8,label="True norm")
    b.axhline(1, color=GRAY, lw=.95)
    b.text(2, .985, "Unit factor", va="top", fontsize=12.5)
    b.scatter([45],[two[90]],c=RED,s=44,zorder=5,edgecolor="white")
    b.set(xlabel="Direction of the projection (degrees)",ylabel="Amplification",ylim=(.72,1.78),
          xlim=(-1,91),xticks=[0,15,30,45,60,75,90],yticks=[.8,1,1.2,1.4,1.6])
    key(b,3)
    data("powers","K root weighted limit",(n,z,w,np.full_like(z,.6)))
    data("directions","angle two_probes certified norm",(phi,two,upper,np.full_like(two,1.2)))
    return fig


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--preview",type=Path,help="Optional directory for raster review copies")
    args=ap.parse_args()
    configure()
    with PdfPages(HERE / "examples.pdf", metadata={"CreationDate":None, "ModDate":None,
                                                 "Title":"Transmission and operator tests"}) as pdf:
        for name, render in zip(NAMES, (increments,transmission,sampling), strict=True):
            fig=render()
            fig.savefig(HERE / (name+".svg"),metadata={"Date":None})
            svg=HERE / (name+".svg")
            svg.write_bytes(svg.read_bytes().replace(b"\r\n",b"\n"))
            pdf.savefig(fig)
            if args.preview:
                args.preview.mkdir(parents=True,exist_ok=True)
                fig.savefig(args.preview/(name+".png"),dpi=100)
            plt.close(fig)
    files = sorted(p for p in HERE.iterdir() if p.suffix in {".py",".svg",".pdf",".csv"})
    (HERE / "SHA256SUMS").write_bytes("".join(
        f"{sha256(p.read_bytes()).hexdigest()}  {p.name}\n" for p in files).encode())


if __name__=="__main__":
    main()
