"""Reproduce the full-field and paired cost panels for the third suite."""
import csv
import sys
import nonlinear as nl
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.tri import Triangulation
from matplotlib.ticker import MaxNLocator

RULES = ("tangent","picard2","cubic_hybrid")
NAMES = ("Network tangent", "Two Picard steps", "Constrained network + Picard")
INK = ("#6d7383","#b14c12","#006c8c")
MARKS = ("s","^","o")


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
    cost,means = [],[]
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
            group.append(np.mean(q))
        means.append(group)
    return z,field,cost,np.array(means)


def draw():
    ref,field,cost,means = data()
    tri,expand = mesh()
    mpl.rcParams.update({"font.family":"DejaVu Sans","font.size":10.5,"axes.labelsize":11,
        "axes.linewidth":.75,"axes.edgecolor":"#35414c","xtick.color":"#293746",
        "ytick.color":"#293746","text.color":"#162332","axes.labelcolor":"#162332",
        "svg.fonttype":"none","svg.hashsalt":"nonlinear-lift","mathtext.fontset":"dejavusans"})
    fig = plt.figure(figsize=(11.7,6.85),facecolor="white")
    fig.set_dpi(110)
    axes = [fig.add_axes([.054+i*.325,.683,.274,.234]) for i in range(3)]
    z,u = expand(ref),expand(field)
    vmax = np.max(np.abs(np.r_[z,u]))
    diff = np.abs(z-u)
    exp = int(np.floor(np.log10(diff.max())))
    def title(ax,key,label):
        ax.text(0,1.098,"("+key+")",weight="bold",fontsize=12,transform=ax.transAxes)
        ax.text(.125 if key<"d" else .088,1.098,label,fontsize=11.7,transform=ax.transAxes)
    for i,(ax,v,head) in enumerate(zip(axes,(z,u,diff/10.**exp),
                                       ("Monolithic FE","Hybrid field","Absolute nodal error"))):
        image = ax.tripcolor(tri,v,shading="gouraud",rasterized=True,
                             cmap="RdBu_r" if i<2 else "viridis",
                             vmin=-vmax if i<2 else 0,vmax=vmax if i<2 else v.max())
        ax.triplot(tri,lw=.25,color="#172434" if i<2 else "white",alpha=.24)
        ax.set(xlim=(0,2),ylim=(0,1),aspect="equal",xticks=(0,1,2),yticks=(0,.5,1))
        ax.tick_params(labelsize=9.5,pad=3,length=2.7)
        title(ax,"abc"[i],head)
        if i>0:
            ax.axvline(1,color="white",lw=2.)
            ax.axvline(1,color="#182532",lw=1.05,ls=(0,(3,2)))
        if i==1:
            main=image
    def scale(obj,rect,label):
        cb = fig.colorbar(obj,cax=fig.add_axes(rect),orientation="horizontal")
        cb.locator = MaxNLocator(nbins=5)
        cb.update_ticks()
        cb.ax.tick_params(labelsize=9.5,length=2.5)
        cb.set_label(label,fontsize=10.5,labelpad=2.5)
    scale(main,[.106,.597,.496,.016],"Displacement  $u$")
    scale(image,[.715,.597,.252,.016],r"$|u-u_\star|\ \ (\times 10^{"+str(exp)+r"})$")
    ax = fig.add_axes([.081,.158,.386,.275])
    bx = fig.add_axes([.585,.158,.385,.275])
    title(ax,"d","Reference calls along one solve")
    title(bx,"e","Mean cost across paired tests")
    for a in [ax,bx]:
        a.spines[["right","top"]].set_visible(False)
        a.grid(axis="y",lw=.6,color="#d9dfe6")
        a.set_axisbelow(True)
        a.tick_params(length=3,pad=4,labelsize=10)
    for k,(label,col,symbol) in enumerate(zip(NAMES,INK,MARKS)):
        ax.plot(cost[k],marker=symbol,color=col,markerfacecolor="white",markeredgewidth=1.4,
                lw=1.75,ms=5.7,drawstyle="steps-post",label=label)
        bx.bar(np.arange(3)+(k-1)*.236,means[k],width=.216,color=col)
    ax.set(xlabel="Trace update",ylabel="Cumulative solves",xticks=range(0,11,2),
           yticks=range(0,11,2),ylim=(-.42,10.6),xlim=(-.28,10.35))
    bx.set(xlabel=r"Load amplitude  $\|f\|$",ylabel="Solves per trajectory",xticks=range(3),
           xticklabels=["0.03","0.65","3.5"],yticks=range(0,13,3),ylim=(0,12))
    fig.legend(*ax.get_legend_handles_labels(),loc="lower center",bbox_to_anchor=(.52,.006),
               ncol=3,frameon=False,columnspacing=2.8,fontsize=10.8,handlelength=2.2)
    fig.canvas.draw()
    for a in fig.axes:
        box = a.get_tightbbox(fig.canvas.get_renderer())
        assert box.x0>0 and box.y0>0 and box.x1<fig.bbox.width and box.y1<fig.bbox.height
    print("Field maximum, maximum nodal error",vmax,diff.max())
    print("Calls",*[q[-1] for q in cost], "means",means.tolist())
    if "--write" in sys.argv:
        target = nl.HERE/"nonlinear.svg"
        fig.savefig(target,dpi=330,metadata={"Date":None})
        target.write_bytes(target.read_text(encoding="utf8").encode("utf8"))
    if "--preview" in sys.argv:
        fig.savefig(sys.argv[sys.argv.index("--preview")+1],dpi=110)
    plt.close(fig)


if __name__=="__main__":
    draw()
