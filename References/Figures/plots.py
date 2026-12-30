"""Render the nine pairs of analytic examples with embedded Times New Roman."""
import argparse
import sys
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
sys.path.insert(0, str(HERE.parents[1] / "Visualization"))
from plate_layout import arrange, metadata

BLUE, RED, TEAL, VIOLET = "#164972", "#b5440d", "#006e6a", "#714185"
GRAY = "#596875"
NAMES = ("increments", "transmission", "sampling", "parallel", "weighted", "newton", "unpaired", "retained", "cuts")
PT = 16.0


def configure():
    for wt in ("normal", "bold"):
        font_manager.findfont(font_manager.FontProperties(family="Times New Roman", weight=wt),
                              fallback_to_default=False)
    mpl.rcParams.update({
        "mathtext.fontset": "stix", "font.family": "Times New Roman", "font.size": 14.5, "legend.fontsize": 14.5,
        "axes.labelsize": PT, "axes.labelpad": 6, "axes.linewidth": 1.2,
        "axes.edgecolor": "black", "axes.labelcolor": "black", "text.color": "black",
        "xtick.color": "black", "ytick.color": "black", "xtick.major.width": 1.1,
        "ytick.major.width": 1.1, "axes.spines.right": False, "axes.spines.top": False,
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
        box = ax.get_position()
        style = dict(fontsize=17, va="center", color="black")
        fig.text(box.x0-.012, .937, f"({'ab'[i]})", ha="right", fontweight="bold", **style)
        fig.text((box.x0+box.x1)/2, .937, title, ha="center", **style)
        ax.set_axisbelow(True)
        ax.yaxis.grid(True, color="#dde5ec", linewidth=.65)
        ax.tick_params(length=4, pad=4)
    return fig, axes


def logx(ax, base, ticks):
    ax.set_xscale("log", base=base)
    ax.set_xticks(ticks, [f"{n:g}" for n in ticks])
    ax.xaxis.set_minor_locator(NullLocator())
    ax.xaxis.set_minor_formatter(NullFormatter())


def key(ax, n, y=.046, shift=0):
    ax.legend(ncol=n, loc="center", bbox_to_anchor=(ax.get_position().x0+.192+shift, y),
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
    a.set(xlabel="Reciprocal element length", ylabel="Magnitude", ylim=(-.03, 1.23))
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
    b.set(xlabel="Curvature penalty", ylabel="Residual coefficient", ylim=(.300, .356))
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
        ax.annotate(["$\\mathbfit{p}$ = 4", "$\\mathbfit{p}$ = 2"][i], (star,height), xytext=(10,-39 if i else -36), color=TEAL,
                    weight="bold", textcoords="offset points")
        if i:
            val = y[140]
            ax.scatter([4],[val], marker="s", s=39, edgecolors=RED, zorder=5, facecolors="white")
            ax.annotate("1.091 at $\\mathbfit{p}$ = 4", (4,val), xytext=(-9,18), ha="right",
                        color=RED, weight="bold", textcoords="offset points",
                        arrowprops=dict(arrowstyle="-", color=RED, lw=.85))
        ax.set(xlabel="Robin parameter", ylabel="Worst return factor", xlim=(.38,8.12),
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
    a.set(xlabel="Power horizon",ylabel="Growth estimate",ylim=(.52,1.56))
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
    b.set(xlabel="Projection angle",ylabel="Amplification",ylim=(.72,1.78),
          xlim=(-1,91),xticks=[0,15,30,45,60,75,90],yticks=[.8,1,1.2,1.4,1.6])
    key(b,3,shift=-.028)
    data("powers","K root weighted limit",(n,z,w,np.full_like(z,.6)))
    data("directions","angle two_probes certified norm",(phi,two,upper,np.full_like(two,1.2)))
    return fig


def parallel():
    fig, (a, b) = plate(["Error on four Poisson sites", "Counting parallel updates"])
    # Interior points 1..4. Compute both corrections from the same residual.
    H = 2*np.eye(4) - np.eye(4, k=1) - np.eye(4, k=-1)
    loc = np.array([[0,1,2],[1,2,3]])
    z = np.array([.5,1.,1.,.5])
    errors = [z.copy()]
    for _ in range(5):
        r = H @ z
        u, v = [np.linalg.solve(H[np.ix_(i,i)], r[i]) for i in loc]
        z = z - np.r_[u[:2], v[1:]]
        errors.append(z.copy())
    sites = np.arange(6)
    traces = [np.r_[0.,x,0.] for x in errors[:3]]
    for values, name, color, marker in zip(traces, ("Initial","One update","Two updates"),
                                            (BLUE, RED, TEAL), ("o","s","^"), strict=True):
        a.plot(sites, values, label=name, c=color, marker=marker, markersize=5.8,
               markeredgewidth=.65, markeredgecolor="white")
    a.set(xlabel="Site index", ylabel="Error", xticks=sites,
          xlim=(-.12,5.12), ylim=(-.055,1.07), yticks=np.arange(0,1.01,.25))
    key(a,3)
    n = np.arange(6)
    actual = -np.log2(np.max(np.abs(errors),axis=1))
    prediction = 4*n
    b.plot(n, actual, color=BLUE, marker="o", label="Measured on the mode")
    b.plot(n, prediction, color=RED, marker="s", ls=(0,(5,2.7)), markerfacecolor="white",
           label="Pair counted as one")
    b.set(xlabel="Parallel updates",ylabel="Number of error halvings",
          xticks=n, xlim=(-.10,5.10), ylim=(-.6,21), yticks=np.arange(0,21,4))
    key(b,2)
    data("sites","site initial once twice",(sites,*traces))
    data("halvings","step actual pair_misread",(n,actual,prediction))
    return fig


def paired_legend(fig, ax):
    fig.legend(*ax.get_legend_handles_labels(), ncol=3, loc="center",
               bbox_to_anchor=(.518,.046), frameon=False, handlelength=2.4,
               handletextpad=.65, columnspacing=2.1, borderpad=0)


def weighted():
    fig, axes = plate(["Additive Schwarz", "Multiplicative Schwarz"])
    A = 1.3*np.eye(3) - .3*np.ones((3,3))
    I = np.eye(3)
    eps = np.arange(101) / 200
    vals = []
    for t in eps:
        steps = []
        for indices in ([0,1],[1,2]):
            J = I[indices]
            steps.append(I - J.T @ np.linalg.solve(J@A@J.T, J@(A-t*I)))
        left,right = steps
        vals.append([np.linalg.norm(P, np.inf) for P in ((left+right)/2, right@left)])
    vals = np.array(vals)
    for i, ax in enumerate(axes):
        factor = (.8+.5*eps, .6+eps)[i]
        ax.axhline(1, color=GRAY, ls=(0,(1.5,2.5)), lw=1.45, label="Unit factor")
        ax.plot(eps, vals[:,i], color=BLUE, label="Computed maximum norm",
                marker="o", markevery=10, markersize=4.5, zorder=4)
        ax.plot(eps[:81], factor[:81], color=RED, ls=(0,(5,2.7)),
                label="Row estimate up to the endpoint")
        ax.vlines(.4,.35,1, color=GRAY, ls=":", lw=1.1)
        ax.annotate("Stagnation", (.4,1), xytext=(-26,25), ha="right",
                    color=TEAL, weight="bold", textcoords="offset points",
                    arrowprops=dict(arrowstyle="-",color=TEAL,lw=.9))
        ax.scatter([.4],[1],c=TEAL,s=66,edgecolor="white",zorder=5)
        ax.set(xlabel="Relative row allowance",ylabel="Factor per sweep",
               xticks=np.arange(0,.51,.1),xlim=(-.008,.508),ylim=(.35,1.37),
               yticks=np.arange(.4,1.31,.1))
    paired_legend(fig,axes[0])
    data("three_sites","epsilon additive successive",(eps,*vals.T))
    data("row_bound","epsilon additive successive",(eps[:81],.8+.5*eps[:81],.6+eps[:81]))
    return fig


def newton():
    fig, (a,b) = plate(["Agreement at one state", "Distance between Newton updates"])
    x = np.arange(-125,51)/100
    a.axhline(0, color=GRAY, lw=1.05)
    a.plot(x,1+x,c=BLUE,label="Full residual")
    a.plot(x,1+2*x,c=RED,ls=(0,(5,2.7)),label="Reduced residual")
    a.scatter([-1,-.5,0],[0,0,1],c=[BLUE,RED,TEAL],s=56,zorder=5,edgecolor="white")
    a.annotate("Start", (0,1),xytext=(23,-20),color=TEAL,weight="bold",
               textcoords="offset points",arrowprops=dict(arrowstyle="-",color=TEAL,lw=.85))
    a.set(xlabel="State",ylabel="Residual",xlim=(-1.25,.5),ylim=(-1.62,2.15),
          xticks=[-1.25,-1,-.75,-.5,-.25,0,.25,.5],
          xticklabels=["−1.25","−1","−0.75","−0.5","−0.25","0","0.25","0.5"],yticks=np.arange(-1.5,2.01,.5))
    key(a,2)
    e = np.arange(101)/200
    wrong = 1+e - (1-e)/2
    b.plot(e,wrong,c=RED,ls=(0,(5,2.7)), marker="s", markevery=20, markersize=4.6, label="Slope doubled")
    b.plot(e,2*e,c=BLUE,label="Same slope")
    b.plot(e,0*e,c=TEAL,ls=(0,(1.4,2.3)),label="Matched solves")
    b.set(xlabel="Relative solve tolerance",ylabel="Absolute difference",
          xlim=(-.008,.508),ylim=(-.045,1.32),xticks=np.arange(0,.51,.1),
          yticks=np.arange(0,1.26,.25))
    key(b,3)
    data("slopes","state full reduced",(x,1+x,1+2*x))
    data("gaps","tolerance slope_two slope_one matched",(e,wrong,2*e,0*e))
    return fig


def unpaired():
    fig, (a,b) = plate(["Aligned spectra", "Unequal spectra"])
    p = np.arange(60,321)/20
    low = (p-1)/(p+1)
    aligned = (16-p)/(p+16)
    other = (16-p)/(p+1)
    for i,ax in enumerate([a,b]):
        ax.axhline(1,color=GRAY,ls=(0,(1.5,2.5)),lw=1.45,label="Unit factor")
        ax.plot(p,low,c=BLUE,label="Pair (1, 1)")
        ax.plot(p,[aligned,other][i],color=RED,ls=(0,(5,2.7)),
                label=["Pair (16, 16)", "Pair (1, 16)"][i])
        px,py = [(4,.6),(8.5,15/19)][i]
        ax.scatter([px],[py],s=69,c=TEAL,edgecolor="white",zorder=5)
        ax.annotate(["$\\mathbfit{p}$ = 4","$\\mathbfit{p}$ = 8.5"][i],(px,py),xytext=[(8,-65),(-6,42)][i],
                    color=TEAL,weight="bold",textcoords="offset points",
                    arrowprops=dict(arrowstyle="-",color=TEAL,lw=.9))
        ax.set(xlabel="Robin parameter",ylabel="Factor per update",xlim=(2.82,16.18),
               ylim=[(-.027,1.09),(-.093,3.51)][i],xticks=[3,4,6,8,10,12,14,16])
        key(ax,3)
    b.scatter([4],[2.4],s=44,marker="s",facecolor="white",edgecolor=RED,zorder=5)
    b.annotate("2.4 at $\\mathbfit{p}$ = 4",(4,2.4),xytext=(29,13),color=RED,weight="bold",
               textcoords="offset points",arrowprops=dict(arrowstyle="-",color=RED,lw=.9))
    data("pairing","p low aligned mismatched",(p,low,aligned,other))
    return fig


def retained():
    """One pair of updates before and after the first reconstruction, with the same axes."""
    fig, axes = plate(["First pair of parallel updates", "Pair after one reconstruction"])
    j = np.arange(13)
    steps = [np.r_[0.,np.ones(11),0.]]
    for _ in range(3):
        e = steps[-1]
        steps.append(np.where(j <= 5, j*e[8]/8, (12-j)*e[2]/10))
    for i, ax in enumerate(axes):
        for t in [2,8]:
            ax.axvline(t,lw=1.05,ls=(0,(3,3)),color=GRAY,zorder=1)
        ax.plot(j, steps[i], marker="o", color=BLUE, markersize=7.4,
                markerfacecolor="white", markeredgewidth=1.35, label="Error before the pair")
        ax.plot(j, 10*steps[i+2], marker="s", color=RED, markersize=3.4,
                ls=(0,(3,2)), lw=1.7, label="10 × error after the pair")
        ax.set(xlim=(-.38,12.38),ylim=(-.10,2.74),xlabel="Grid site",ylabel="Nodal error",
               xticks=range(0,13,2),yticks=np.arange(0,2.6,.5))
    axes[0].annotate("2.5 at site 5",(5,2.5),xytext=(-12,0),ha="right",va="center",
                     textcoords="offset points",fontsize=12.5,
                     bbox=dict(facecolor="white",edgecolor="none",pad=2),
                     arrowprops=dict(arrowstyle="-",color="black",lw=.8))
    axes[1].text(5,1.43,"Both profiles coincide",ha="center",va="center",
                 bbox=dict(facecolor="white",edgecolor="none",pad=1.5))
    from matplotlib.lines import Line2D
    handles, labels = axes[0].get_legend_handles_labels()
    handles.append(Line2D([0],[0],color=GRAY,lw=1.05,ls=(0,(3,3))))
    fig.legend(handles,labels+["Exchanged sites"],ncol=3,loc="center",
               bbox_to_anchor=(.5,.054),frameon=False,handlelength=2.7,columnspacing=2.4)
    data("retained", "site e0 scaled_e2 e1 scaled_e3", (j,steps[0],10*steps[2],steps[1],10*steps[3]))
    return fig


def cuts():
    """Vary ownership with both exchange sites fixed. Store the entire finite sweep."""
    rows = []
    for L in range(3, 13):
        for a in range(2, L):
            for b in range(1, a):
                for m in range(b, a):
                    den = a*(L-b)
                    left, right = m*(L-a)/den, (L-1-m)*b/den
                    rows.append((m, L, a, b, left, right, b*(L-a)/den, max(left,right)))
    data("cuts", "m L a b left right trace peak", zip(*rows, strict=True))
    fig, axes = plate(["Exchange at sites 2 and 8", "Exchange at sites 1 and 7"])
    for ax, b in zip(axes, (2, 1), strict=True):
        block = [r for r in rows if r[1:4] == (12, b+6, b)]
        m, _, _, _, left, right, trace, peak = np.transpose(block)
        ax.plot(m, left, marker="o", color=BLUE, markersize=6.0,
                markerfacecolor="white", markeredgewidth=1.5, label="Left peak")
        ax.plot(m, right, marker="s", color=RED, markersize=4.8,
                ls=(0,(4,2)), label="Right peak")
        ax.plot(m, trace, lw=1.55, ls=(0,(1.4,2)), color=GRAY, label="Trace factor", zorder=1)
        # The intersection is a real number. Only integer cuts are feasible.
        from fractions import Fraction
        crossing = Fraction(11*b, 12-(b+6)+b)
        ax.axvline(float(crossing), color=GRAY, lw=1.05, ls=(0,(4,3)), zorder=0,
                   gid="crossing-" + str(b))
        ax.annotate(f"x = {crossing}", (float(crossing), .37), xytext=(6,0),
                    textcoords="offset points", fontsize=13.5, va="center",
                    bbox=dict(facecolor="white",edgecolor="none",pad=1))
        best = peak == peak.min()
        ax.scatter(m[best], peak[best], s=158, facecolors="none", edgecolors=TEAL,
                   linewidths=1.55, zorder=4, label="Minimum of the larger peak")
        ax.set(xlim=(b-.25,b+5.25), ylim=(0,.42), xticks=m, yticks=np.arange(0,.41,.1),
               xlabel="Last site kept on the left", ylabel="Two-step gain")
    fig.legend(*axes[0].get_legend_handles_labels(), ncol=4, loc="center",
               bbox_to_anchor=(.5,.054), frameon=False, handlelength=2.5, columnspacing=2.2)
    return fig


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--preview",type=Path,help="Optional directory for raster review copies")
    args=ap.parse_args()
    configure()
    with PdfPages(HERE / "examples.pdf", metadata={"CreationDate":None, "ModDate":None,
                                                 "Title":"Domain decomposition: exact and approximate interface solves"}) as pdf:
        for name, render in zip(NAMES, (increments,transmission,sampling,parallel,weighted,newton,unpaired,retained,cuts), strict=True):
            fig=render()
            arrange(fig, NAMES.index(name)+5)
            fig.savefig(HERE / (name+".svg"),metadata=metadata(fig))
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
