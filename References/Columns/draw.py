"""Rebuild the static vector plates from certified intervals and Lean references."""
import argparse
from pathlib import Path
from hashlib import sha256
import re
import csv
import sys

import numpy as np
from verify import HERE, H, a, b, N, CUTS, audit, profiles_by_cut, chain
sys.path.insert(0, str(HERE.parent / "Figures"))
from plots import arrange, metadata, configure, plt, PdfPages, BLUE, RED, TEAL, VIOLET, GRAY
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.lines import Line2D
from matplotlib.ticker import NullLocator
from matplotlib import patheffects

CM = LinearSegmentedColormap.from_list("amount",
    ["#f7f6e9","#f6d793","#f2a465","#d45b43","#8a2b49","#401e48"])
RING = dict(s=145,facecolors="none",edgecolors=TEAL,linewidths=1.9,zorder=6)
WHITE = [patheffects.withStroke(linewidth=4.6,foreground="white")]


def title(fig, left, width, y, tag, name, size=17):
    style = dict(fontsize=size, va="center", color="black")
    fig.text(left-.012, y, f"({tag})", ha="right", fontweight="bold", **style)
    fig.text(left + width/2, y, name, ha="center", **style)


def pair(titles):
    fig = plt.figure(figsize=(12,5.15))
    axes = []
    for i,label in enumerate(titles):
        left = .086+i*.501
        ax=fig.add_axes([left,.255,.385,.60])
        title(fig,left,ax.get_position().width,.935,"ab"[i],label)
        ax.set_axisbelow(True)
        ax.yaxis.grid(True,color="#dce4e8",linewidth=.7)
        axes.append(ax)
    return fig,axes


def legend(fig,handles,n,at=.046):
    fig.legend(handles=handles,loc="center",ncol=n,frameon=False,bbox_to_anchor=(.5,at),
               handlelength=2.25,columnspacing=2.0,handletextpad=.6,fontsize=14.5)


def ringkey(text):
    return Line2D([],[],marker="o",ls="",markeredgecolor=TEAL,markerfacecolor="none",
                  markeredgewidth=1.8,markersize=10,label=text)


def graded():
    X,y,values = chain()
    fig,(p,q) = pair(["Unequal edge resistances","Error after two updates"])
    p.set(xlim=(-.7,19.8),ylim=(0,3.5),yticks=[],xlabel="Cumulative resistance",xticks=[0,3,6,9,12,15,19])
    p.spines["left"].set_visible(False)
    p.tick_params(axis="y",left=False)
    for height,k,color,lab in [(2.6,4,TEAL,"Resistance rule"),(1.08,6,RED,"Index rule (cut 6)")]:
        p.plot(X,[height]*len(X),"-o",color=BLUE,lw=1.7,mfc="white",zorder=2)
        p.plot(X[k:k+2],[height,height],lw=6.5,color=color,zorder=1)
        p.scatter(X[k:k+2],[height,height],s=45,c=color,zorder=4)
        for j,x in enumerate(X):
            p.text(x,height-.16-(.32 if j in (9,11) else 0),str(j),fontsize=13,va="top",ha="center")
        p.text(0,height+.29,lab,color=color,fontsize=14,weight="bold")
    p.axvline(float(y),ymin=.158,color="black",ls=(0,(3,3)),lw=1.15)
    p.text(float(y)+.35,1.82,"Target 9.5",fontsize=13,va="center")
    p.text(0,.14,"Node indices below each line",fontsize=13.5)
    m=np.array(list(values))
    peak=np.array(list(values.values()),float)
    q.set(xlabel="Last node retained on the left",ylabel="Worst two-step gain",xticks=m,
          xlim=(2.76,8.24),ylim=(.091,.191),yticks=np.arange(.10,.20,.02))
    q.plot(m,peak,"o-",color=BLUE,mfc="white",mew=1.5)
    q.scatter([4],[float(values[4])],**RING)
    q.scatter([5,6],[float(values[5]),float(values[6])],marker="s",s=70,
              facecolors="white",edgecolors=RED,linewidths=1.7,zorder=4)
    q.text(4.05,.096,"27/256",ha="center",color=TEAL)
    q.text(5.95,.154,"Index rule",color=RED,ha="right")
    legend(fig,[Line2D([],[],color=BLUE,marker="o",mfc="white",label="Legal cut"),
         ringkey("Optimal cut"),Line2D([],[],marker="s",color=RED,ls="",mfc="white",mew=1.6,
                                       label="Uniform-grid predictions")],3)
    return fig


def mid(field):
    return {p: (v+field[1][p])/2 for p,v in field[-1].items()}


def heat(ax,case,sequence,vmax):
    _,t,L,R,_,_,_ = case
    l,r = mid(L),mid(R)
    pixels=np.array([[float((l if i<=sequence[j-1] else r)[i,j]/t)
                      for i in range(1,N)] for j in range(1,H+1)])
    im=ax.pcolormesh(np.arange(.5,N+.5),np.arange(.5,H+1.5),pixels,cmap=CM,vmin=0,
                     vmax=vmax,edgecolors="face",linewidth=.18)
    for x in (a,b):
        ax.axvline(x,color=BLUE,ls=(0,(3,2)),lw=1.4,path_effects=WHITE)
    ax.stairs(np.array(sequence)+.5,np.arange(.5,H+1.5),baseline=None,
              orientation="horizontal",color="black",lw=2,path_effects=WHITE)
    ax.set(xlim=(.5,N-.5),ylim=(.5,H+.5),xticks=[1,3,5,7,9,11,13,15],
           yticks=[1,3,5,7,9],xlabel="Column",ylabel="Row")
    ax.spines[["top","right"]].set_visible(True)
    return im


def maps(studies, nonlinear=False):
    if nonlinear:
        pairs=[(e,[e[4]]*H) for e in studies if e[0] and e[1] in (1,4,16)]
        titles=[f"Radius {t[1]}, cut {t[4]}" for t,_ in pairs]
    else:
        s=studies[0]
        pairs=[(s,[s[4]]*H),(s,s[5])]
        titles=["Best straight cut","One cut per row"]
    n=len(pairs)
    fig=plt.figure(figsize=(12,4.65 if nonlinear else 5.44))
    cmax=.045 if nonlinear else .06
    for i,((case,ks),label) in enumerate(zip(pairs,titles,strict=True)):
        left=(.067 if nonlinear else .082)+i/n
        width=.256 if nonlinear else .395
        title(fig,left,width,.927,"abc"[i],label)
        ax=fig.add_axes([left,.366,width,.457 if nonlinear else .47])
        im=heat(ax,case,ks,cmax)
        if nonlinear:
            ax.tick_params(labelsize=14.5)
        _,t,L,R,_,_,_=case
        val=max(max(x) for x in profiles_by_cut(mid(L),mid(R),ks))/t
        ax.text(.5,1.04,f"Peak gain  {float(val):.5f}",ha="center",va="bottom",
                transform=ax.transAxes,fontsize=13.2)
    ticks = np.linspace(0, cmax, 5)
    bar=fig.colorbar(im,cax=fig.add_axes([.254,.141,.49,.029]),orientation="horizontal",
                     ticks=ticks)
    bar.set_ticks(ticks, labels=[f"{value:.6g}" for value in ticks])
    bar.solids.set_rasterized(False)
    bar.solids.set_edgecolor('face')
    bar.solids.set_linewidth(.35)
    bar.set_label("Normalized two-step error",labelpad=2)
    legend(fig,[Line2D([],[],color=BLUE,ls=(0,(3,2)),label="Exchange column"),
                Line2D([],[],color="black",label="Boundary between retained fields")],2,.211 if nonlinear else .228)
    return fig

def increments(studies):
    fig,(p,q)=pair(["Selecting the straight cut","The minimum moves with input size"])
    sel=[s for s in studies if s[0] and s[1] in (1,4,16)]
    handles=[]
    for s,style,color in zip(sel,("o-","s--", "^-."),(BLUE,RED,VIOLET),strict=True):
        _,t,_,_,k,_,B=s
        gain=np.array([float((max(lo)+max(hi))/2/t) for lo,hi in zip(B[-1],B[1],strict=True)])
        line,=p.plot(CUTS,gain,style.strip(),color=color,mfc="white",mew=1.4,label=f"Radius {t}")
        handles.append(line)
        p.scatter([k],[gain[k-b]],**RING)
    p.set(xlim=(2.6,12.4),xticks=list(CUTS),ylim=(.005,.20),xlabel="Last column retained on the left",
          ylabel="Worst two-step gain")
    p.set_yscale("log")
    p.set_yticks([.005,.01,.02,.05,.1,.2],["0.005","0.01","0.02","0.05","0.1","0.2"])
    p.yaxis.set_minor_locator(NullLocator())
    x=np.arange(-4,7)
    y=[s[4] for s in studies[1:]]
    q.scatter(x,y,c=TEAL,s=52,zorder=4)
    q.set(ylim=(8.56,11.62),xlim=(-4.5,6.5),yticks=[9,10,11],xlabel="Input radius",
          ylabel="Optimal column")
    q.set_xticks(x,["1/16","1/8","1/4","1/2","1","2","4","8","16","32","64"])
    q.tick_params(axis="x",labelsize=14.5)
    q.text(.04,.92,"Dots denote certified samples.",transform=q.transAxes,fontsize=12.3)
    legend(fig,[*handles,ringkey("Minimizer")],4)
    return fig


def linear(studies):
    _,_,L,R,k,_,B=studies[0]
    fig,(p,q)=pair(["Two competing peaks","Which cuts meet the tolerance?"])
    A,D=np.array(B[1],float).T
    p.plot(CUTS,A,"o-",color=BLUE,mfc="white",mew=1.6,label="Left peak")
    p.plot(CUTS,D,"s--",color=RED,mfc="white",mew=1.6,label="Right peak")
    p.scatter([k],[max(A[k-b],D[k-b])],**RING)
    p.set(xlim=(2.6,12.4),xticks=list(CUTS),ylim=(0,.2),xlabel="Last column retained on the left",
          ylabel="Worst two-step gain")
    from fractions import Fraction
    for i,tol in enumerate(map(Fraction,("0.050","0.056","0.061","0.070","0.100","0.160"))):
        for m in CUTS:
            assert max(B[1][m-b]) <= tol or max(B[-1][m-b]) > tol
        accepted=[m for m in CUTS if max(B[1][m-b]) <= tol]
        if accepted:
            q.plot(accepted,[i]*len(accepted),"-o",color=TEAL,ms=6)
        else:
            q.text(3,i,"No legal straight cut",color=RED,va="center",fontsize=13)
    q.set(xlim=(2.6,12.4),xticks=list(CUTS),ylim=(-.5,5.5),xlabel="Accepted column",ylabel="Tolerance")
    q.set_yticks(range(6),["0.050","0.056","0.061","0.070","0.100","0.160"])
    legend(fig,[*p.get_legend_handles_labels()[0],ringkey("Minimizer"),
                Line2D([],[],color=TEAL,marker="o",label="Accepted cut")],4)
    return fig


def diagram():
    # Only draw arrows corresponding to immediate proof-body references.
    edges={r["declaration"]:set(r["body_inputs"].split()) for r in
           csv.DictReader((HERE/"column_graph.csv").read_text(encoding="utf8").splitlines())}
    fig=plt.figure(figsize=(12,6.45))
    ax=fig.add_axes([0,0,1,1])
    ax.set_xlim(0,12)
    ax.set_ylim(0,6.45)
    ax.axis("off")
    blocks=[
        ("Graded chain",BLUE,[
            ("Chain.constants","Positive scales",2.0,5.26),
            ("Chain.location","Target in range",1.13,4.14),
            ("Chain.twice","Two steps",3.05,4.14),
            ("Chain.bracket","Bracket",.75,2.57),
            ("Chain.crossing_iff","All cuts",1.98,2.57),
            ("Chain.sharp","Peak gain",3.25,2.57),
            ("Chain.optimal","Optimal interval",1.98,.62)]),
        ("Finite error tables",TEAL,[
            ("admissible","Legal cut",6.88,5.26),
            ("transfer","Cost transfer",4.86,5.26),
            ("minimizes","Minimum",5.82,3.86),
            ("staircase","Rows",4.74,3.86),
            ("all_cuts","Ties",4.64,2.54),
            ("arbitrary_cut","Suprema",7.28,2.32),
            ("box_bound","Corner bound",4.96,1.49),
            ("optimal_box","Optimal column",6.18,.62)]),
        ("Nonlinear solves",VIOLET,[
            ("compare","Comparison",10.05,5.26),
            ("unique","Uniqueness",9.12,4.14),
            ("between","Existence",11.03,3.4),
            ("solve_uses","Trace",8.74,2.95),
            ("solve_mono","Order",9.89,2.95),
            ("rectangle","Rectangle",9.12,1.79),
            ("homogeneous","Zero source",11.05,1.79),
            ("grounded_cut","Network optimum",10.04,.62)])]
    painted=0
    for j,(header,col,items) in enumerate(blocks):
        style = dict(fontsize=17, va="center", color="black")
        fig.text(j/3+.016, .934, f"({'abc'[j]})", ha="left", fontweight="bold", **style)
        fig.text((j+.5)/3, .934, header, ha="center", **style)
        if j:
            ax.plot([4*j]*2,[.24,6.24],color="#ced9df",lw=.75)
        for name,label,x,y in items:
            ax.text(x,y,label,ha="center",va="center",fontsize=13.1,color=col,
                    weight="bold" if y<1 else "normal",zorder=4,
                    bbox=dict(facecolor="white",edgecolor="none",pad=.8))
            for prev,_,px,py in items:
                if "ColumnCut."+prev not in edges["ColumnCut."+name]:
                    continue
                assert y<py
                ax.annotate("",xy=(x,y+.16),xytext=(px,py-.16),arrowprops=dict(
                    arrowstyle="-|>",lw=1.12,color=col,mutation_scale=11),zorder=1)
                painted+=1
    assert painted==31
    print("Drawn direct references",painted)
    return fig


def movement(studies):
    from movement import evaluate
    records = evaluate(studies)
    fig,(p,q) = pair(["Linear diffusion", "Cubic reaction"])
    radii = [t for g,t,s,*_ in records if g and not s]
    handles = []
    for s,color,marker in zip((0,1,2),(BLUE,RED,TEAL),("o","s","^"),strict=True):
        _,_,_,lo,hi,_,_,_ = records[s]
        y = float((lo+hi)/2)
        assert f"{float(lo):.5f}" == f"{float(hi):.5f}"
        mark, = p.plot(s,y,marker=marker,color=color,ls="none",ms=9,
                       label=("Straight cut","One column","Two columns")[s])
        handles.append(mark)
        p.annotate(f"{y:.5f}",(s,y),xytext=(0,13),textcoords="offset points",
                   ha="center",color=color,weight="bold",fontsize=14.5)
        pos = [radii.index(r) for g,r,step,*_,budget in records if g and step==0 and budget==s]
        q.scatter(pos,[s]*len(pos),color=color,marker=marker,s=83,zorder=5)
    p.set(xlabel="Step allowance",ylabel="Worst two-step gain",xticks=[0,1,2],
          xlim=(-.40,2.4),yticks=[.046,.048,.050,.052,.054,.056],ylim=(.045,.0576))
    q.set(xlabel="Input radius",ylabel="Minimum step allowance",
          xlim=(-.60,len(radii)-.40),ylim=(-.2,2.2),yticks=[0,1,2])
    q.set_xticks(range(len(radii)),[str(t) for t in radii])
    legend(fig,handles,3)
    return fig


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--preview",type=Path)
    args=ap.parse_args()
    assert __debug__
    csvtext,studies=audit((HERE/"witnesses.json").read_bytes())
    assert csvtext==(HERE/"gains.csv").read_text(encoding="utf8")
    configure()
    names=("graded","straight","limits","reacting","amplitude","proof","movement")
    plates=(graded(),maps(studies),linear(studies),maps(studies,True),increments(studies),diagram(),movement(studies))
    with PdfPages(HERE/"columns.pdf",metadata={"CreationDate":None,"ModDate":None,
                  "Title":"Optimal retained columns after two parallel updates"}) as pdf:
        for name,fig in zip(names,plates,strict=True):
            arrange(fig, names.index(name)+58)
            pdf.savefig(fig)
            path=HERE/(name+".svg")
            fig.savefig(path,metadata=metadata(fig))
            art = path.read_bytes().replace(b"\r\n",b"\n")
            if name in ("straight", "reacting"):
                art = re.sub(rb'[ \t]+\n', b'\n', art)
            # Rectangular cells and color strips must meet without hairline gaps.
            path.write_bytes(re.sub(rb'<g id="(QuadMesh_\d+)">', rb'<g id="\1" shape-rendering="crispEdges">', art))
            if args.preview:
                args.preview.mkdir(exist_ok=True,parents=True)
                fig.savefig(args.preview/(name+".png"),dpi=92)
            plt.close(fig)
    files = [HERE/(n+".svg") for n in names]+[HERE/x for x in (
        "columns.pdf","draw.py","movement.py","movement.csv","solve.py","verify.py","column_graph.csv","witnesses.json","gains.csv")]
    (HERE/"SHA256SUMS").write_bytes("".join(
        f"{sha256(p.read_bytes()).hexdigest()}  {p.name}\n" for p in files).encode())


if __name__=="__main__":
    main()
