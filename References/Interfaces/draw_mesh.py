"""Reflected P1 mesh, coarse functions, and independently measured spectra."""
from pathlib import Path
from hashlib import sha256
import argparse
import csv
import numpy as np
from mesh import HERE, square, corner_basis, table, correction
from draw import arrange, metadata, configure, pair, plt, PdfPages, BLUE, TEAL, RED, Line2D
from matplotlib.colors import LinearSegmentedColormap, Normalize
from matplotlib.cm import ScalarMappable

VIOLET = "#704675"


def mesh_axes(ax):
    ax.set(xlim=(-1, 1), ylim=(0, 1), xticks=[-1, -.5, 0, .5, 1],
           yticks=[0, .25, .5, .75, 1], xlabel="Horizontal position", ylabel="Height")
    ax.set_aspect("equal", adjustable="box", anchor="C")
    for spine in ax.spines.values():
        spine.set_visible(True)


def grid():
    n = 4
    fig, (ax, bx) = pair(["Reflected triangulations", "Partial assembly"], 5.2)
    mesh_axes(ax)
    xy, tri, *_ = square(n)
    for s, fill in [(-1, "#d7ebf2"), (1, "#f7dfc8")]:
        u = xy[:, 0]*s
        v = xy[:, 1]
        ax.fill_between([min(0,s),max(0,s)],0,1,color=fill)
        ax.triplot(u,v,tri,color="#506679",lw=.95)
        ax.scatter(u,v,facecolors="white",edgecolor="#506679",s=17,zorder=3)
        ax.plot([s]*2,[0,1],color="black",lw=3,clip_on=False,zorder=6)
    y = np.linspace(0,1,n+1)
    ax.plot(np.zeros(n+1),y,color=TEAL,marker="o",mfc="white",ms=7,mew=1.6,zorder=5)
    ax.plot([0,0],[0,1],ls="none",marker="s",color=RED,ms=9,mec="white",zorder=7,clip_on=False)
    bx.set(xlim=(-.6,1.6),ylim=(-.09,1.09))
    bx.set_axis_off()
    for xpos in [0,1]:
        bx.plot([.5,xpos,xpos,.5],[0,.25,.75,1],lw=1.9,color=TEAL,zorder=2)
        bx.plot([xpos]*3,y[1:-1],"o",ms=8,mfc="white",mew=1.8,color=TEAL,zorder=3)
    bx.plot([.5,.5],[0,1],ls="none",marker="s",color=RED,ms=10,zorder=5)
    for j in (1,2,3):
        bx.text(-.13,j/4,f"Left {j}",ha="right",va="center")
        bx.text(1.13,j/4,f"Right {j}",ha="left",va="center")
    for j, title in [(0,"Lower corner"),(1,"Upper corner")]:
        bx.text(.62,j,title,ha="left",va="center")
    bx.text(.5,.5,"6 local\nunknowns",ha="center",va="center")
    keys=[Line2D([],[],lw=2.3,color="black",label="Fixed boundary"),
          Line2D([],[],ls="none",marker="s",ms=9,color=RED,label="Shared corner"),
          Line2D([],[],ls="none",marker="o",mfc="white",mew=1.6,ms=7,color=TEAL,
                 label="Local trace node")]
    fig.legend(handles=keys,loc="lower center",ncol=3,frameon=False,bbox_to_anchor=(.5,.015))
    return fig


def functions():
    n = 12
    fig, axes = pair(["Lower corner function","Upper corner function"],5.55)
    cm = LinearSegmentedColormap.from_list("values",["#f6f8f4","#a9d8cd","#30878c","#164663","#20223f"])
    scale = Normalize(0,1)
    levels = np.linspace(0,1,81)
    for j,ax in enumerate(axes):
        mesh_axes(ax)
        ax.set_position([.084+.501*j,.32,.385,.59])
        for side in [-1,1]:
            xy, tri, _, ext, S = square(n,side)
            phi = np.r_[ext@corner_basis(S)[:,j],np.zeros(n+1)]
            assert min(phi)>-1e-13 and max(phi)<=1+1e-13
            xx, yy = xy.T
            fill = ax.tricontourf(xx,yy,tri,phi,levels=levels,cmap=cm,norm=scale)
            # Adjacent vector faces share an edge. Cover antialiasing seams
            # with the face color before drawing the mesh and white contours.
            fill.set_edgecolor("face")
            fill.set_linewidth(.36)
            ax.triplot(xx,yy,tri,color="#23485f",lw=.38,alpha=.35)
            ax.tricontour(xx,yy,tri,phi,levels=[.1,.25,.5,.75],colors=["white"],linewidths=.79)
        ax.plot([0,0],[0,1],color="black",lw=.9,ls="--")
        ax.plot([0],[j],marker="s",color=RED,ms=8,mec="white",clip_on=False,zorder=4)
    bar=fig.colorbar(ScalarMappable(norm=scale,cmap=cm),cax=fig.add_axes([.244,.163,.55,.033]),
                     orientation="horizontal",ticks=np.linspace(0,1,6))
    bar.set_label("Coarse basis value")
    bar.solids.set_rasterized(False)
    bar.solids.set_edgecolor("face")
    bar.solids.set_linewidth(.38)
    return fig


def ratios():
    fig,(ax,bx)=pair(["Refinement at fixed contrast","Choice of averaging weight"],6.28)
    with (HERE/"refinement.csv").open(encoding="utf8") as f:
        rows=list(csv.DictReader(f))
    def series(b,rule):
        values=[r for r in rows if r["rule"]==rule and int(r["contrast"])==b]
        key="left_weight" if rule=="sweep" else "n"
        return (np.array([float(r[k]) for r in values]) for k in (key,"measured_ratio"))
    for axis in [ax,bx]:
        axis.set_ylabel("Spectral condition number")
        axis.yaxis.grid(True,color="#dce5e9",lw=.75)
        axis.set_axisbelow(True)
    ax.set_xscale("log",base=2)
    ax.set_yscale("log",base=2)
    ax.set(xlim=(1.75,74),ylim=(.72,100),xlabel="Intervals per side")
    ax.set_xticks([2,4,8,16,32,64],["2","4","8","16","32","64"])
    ax.set_yticks([1,2,4,8,16,32,64],["1","2","4","8","16","32","64"])
    for b,rule,col,m,lab in [(256,"equal",VIOLET,"s","Equal, contrast 256"),
                              (16,"equal",BLUE,"o","Equal, contrast 16"),
                              (16,"coefficient",TEAL,"D","Weighted, contrast 16")]:
        x,y=series(b,rule)
        ax.plot(x,y,color=col,marker=m,ms=6.5,mfc="white",mew=1.6,label=lab)
    ax.legend(loc="upper center",bbox_to_anchor=(.5,-.184),ncol=2,columnspacing=1,
              handlelength=1.45,frameon=False,handletextpad=.45)
    x,y=series(16,"sweep")
    v=np.linspace(0,1,501)
    bx.plot(v,1+(17*v-1)**2/16,color=BLUE,lw=1.8,label="Formula")
    bx.plot(x,y,"o",color=BLUE,ms=4.6,mfc="white",mew=1,label="Matrix solve")
    for xx,yy,lab,pos,color in [(1/17,1,"Weighted",(0.085,4.3),TEAL),(.5,4.515625,"Equal",(0.37,9.1),RED)]:
        bx.scatter([xx],[yy],c=[color],edgecolor="white",linewidth=1.3,s=82,zorder=4)
        bx.annotate(lab,xy=(xx,yy),xytext=pos,ha="left",va="center",
                    arrowprops=dict(arrowstyle="-",color=color,lw=1.15,shrinkB=5))
    bx.set(xlim=(-.035,1.035),ylim=(0,18),xticks=[0,.25,.5,.75,1],yticks=range(0,19,3),
           xlabel="Weight on the left trace")
    bx.legend(loc="upper center",bbox_to_anchor=(.5,-.184),ncol=2,frameon=False)
    return fig


def trace():
    from mesh import correction
    from io import StringIO
    data=np.loadtxt(StringIO(correction()),delimiter=",",skiprows=1)
    y,c,f,u,eq,wt=data.T
    fig,(ax,bx)=pair(["Coarse and fine components","One preconditioner application"],5.85)
    for axis in [ax,bx]:
        axis.set(xlim=(-.025,1.025),xticks=[0,.25,.5,.75,1],xlabel="Interface height",
                 ylabel="Trace value")
        axis.yaxis.grid(True,color="#dce5e9",lw=.75)
        axis.set_axisbelow(True)
        axis.plot(y,u,color=BLUE,lw=2.3,label="Reference")
    ax.plot(y,c,color=VIOLET,marker="s",ms=5,mfc="white",mew=1.25,label="Coarse")
    ax.plot(y,f,color=RED,ls="--",marker="^",ms=5,mfc="white",mew=1.1,label="Fine")
    bx.plot(y,eq,color=RED,ls="--",marker="s",ms=5,mfc="white",mew=1.2,label="Equal")
    bx.plot(y,wt,color=TEAL,ls="none",marker="o",ms=6,mfc="white",mew=1.6,label="Weighted")
    for axis in [ax,bx]:
        axis.legend(loc="upper center",bbox_to_anchor=(.5,-.214),ncol=3,frameon=False,
                    columnspacing=.92,handlelength=1.65,handletextpad=.42)
    return fig


def weight_detail():
    """A local view of the 41-point sweep and the signed discrepancy on the same load."""
    fig, (ax, bx) = pair(["Near the minimum", "Error after one application"], 5.95)
    with (HERE / "refinement.csv").open(encoding="utf8", newline="") as src:
        rows = [r for r in csv.DictReader(src) if r["rule"] == "sweep"]
    t, k = np.array([(float(r["left_weight"]), float(r["measured_ratio"])) for r in rows]).T
    np.testing.assert_allclose(t, np.arange(41) / 40)
    assert np.argmin(k) == 2
    np.testing.assert_allclose(k[2], 1 + 9 / 6400, atol=5e-9, rtol=0)
    grid = np.linspace(.032, .087, 801)
    ax.plot(grid, 1 + (17*grid - 1)**2 / 16, color=BLUE, lw=2.1, label="Formula")
    inside = (.032 <= t) & (t <= .087)
    ax.plot(t[inside], k[inside], "o", color=RED, mfc="white", ms=7, mew=1.8, label="Sample")
    ax.plot(1/17, 1, "D", color=TEAL, ms=6, label="Minimum")
    ax.set(xlim=(.032, .087), ylim=(.998, 1.016), xticks=[.04,.05,.06,.07,.08],
           yticks=[1,1.005,1.010,1.015], xlabel="Weight on the left trace",
           ylabel="Spectral condition number")
    ax.ticklabel_format(axis="y", useOffset=False)
    for x,y,pos,label,color in [(.05,k[2],(.0475,1.0077),"0.05",RED),
                               (1/17,1,(.065,1.0030),"1/17",TEAL)]:
        ax.annotate(label, (x,y), pos, color=color, ha="center", va="center",
                    arrowprops=dict(arrowstyle="-", lw=1.1, color=color, shrinkB=6))
    with (HERE / "correction.csv").open(encoding="utf8", newline="") as src:
        nodes = list(csv.DictReader(src))
    x,u,eq,wt = np.array([[float(row[key]) for key in
                          ("height","reference","equal_average","coefficient_average")]
                         for row in nodes]).T
    err = eq-u
    np.testing.assert_allclose(err, (495/256)*np.sin(2*np.pi*x), atol=1.1e-10, rtol=0)
    np.testing.assert_allclose(wt, u, atol=1.1e-10, rtol=0)
    bx.plot(x, err, "--s", color=RED, lw=1.8, ms=5, mfc="white", mew=1.4, label="Equal")
    bx.plot(x, wt-u, "-o", color=TEAL, lw=1.7, ms=5, mfc="white", mew=1.4, label="Weighted")
    bx.set(xlim=(-.025,1.025), ylim=(-2.37,2.37), xticks=[0,.25,.5,.75,1],
           yticks=[-2,-1,0,1,2], xlabel="Interface height", ylabel="Signed trace error")
    for axis,num in [(ax,3),(bx,2)]:
        axis.legend(loc="upper center", bbox_to_anchor=(.5,-.205), ncol=num, frameon=False,
                    handlelength=1.5, handletextpad=.45, columnspacing=1.2)
    return fig


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--preview",type=Path)
    opt=p.parse_args()
    if (HERE/"refinement.csv").read_text("utf8")!=table():
        raise ValueError("The refinement table differs from the matrix experiment")
    if (HERE/"correction.csv").read_text("utf8") != correction():
        raise ValueError("The trace table differs from the matrix experiment")
    configure()
    files=["correction.csv","mesh.py","draw_mesh.py","refinement.csv","mesh.pdf"]
    with PdfPages(HERE/"mesh.pdf",metadata={"CreationDate":None,"ModDate":None,
                  "Title":"Vertex BDDC on two reflected P1 meshes"}) as book:
        for name,fig in [("assembly",grid()),("coarse",functions()),("refinement",ratios()),("correction",trace()),
                         ("weight_detail",weight_detail())]:
            arrange(fig, 67 + ("assembly", "coarse", "refinement", "correction", "weight_detail").index(name))
            book.savefig(fig)
            dest = HERE/(name+".svg")
            fig.savefig(dest,metadata=metadata(fig))
            art = dest.read_bytes().replace(b"\r\n",b"\n")
            art = art.replace(b'<g id="QuadMesh_1">', b'<g id="QuadMesh_1" shape-rendering="crispEdges">')
            dest.write_bytes(art)
            files.append(dest.name)
            if opt.preview:
                opt.preview.mkdir(exist_ok=True,parents=True)
                fig.savefig(opt.preview/(name+".png"),dpi=90)
            plt.close(fig)
    (HERE/"mesh.sha256").write_bytes("".join(
        f"{sha256((HERE/f).read_bytes()).hexdigest()}  {f}\n" for f in files).encode())


if __name__ == "__main__":
    main()
