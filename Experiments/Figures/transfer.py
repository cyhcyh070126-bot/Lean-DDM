"""Render the two overlap schedules from verified rational examples. Matplotlib 3.10.6."""
import argparse
import csv
from fractions import Fraction as Q
from io import BytesIO
from pathlib import Path
import xml.etree.ElementTree as ET

import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from Visualization import typography as paper

import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import FixedLocator, FuncFormatter, NullLocator

HERE=Path(__file__).resolve().parent
DATA=HERE.parent.parent/"Supplements/Atlas/overlap.csv"
INK,GRAY,GRID="#162635","#516573","#d9e2e6"
LOADS=[((1,1),"#00766d","o","-",r"Symmetric  $(1,1)$"),
       ((1,0),"#9b4f13","s",(0,(4,2)),r"One-sided  $(1,0)$"),
       ((1,-1),"#694692","^",(0,(5,2,1,2)),r"Antisymmetric  $(1,-1)$")]
mpl.rcParams.update({
 "axes.spines.right":False,"axes.spines.top":False,"axes.edgecolor":GRAY,"axes.linewidth":.8,
 "text.color":INK,"axes.labelcolor":INK,"xtick.color":INK,"ytick.color":INK,
 "xtick.labelsize":13,"ytick.labelsize":13,"legend.fontsize":14,
 "svg.fonttype":"path","svg.hashsalt":"Lean-DDM-RAS-66","figure.facecolor":"white"})

def schedule(m,i):
    return m-1 if i==0 else m//2

def ratio(m,k,b):
    L=2*m+1-k
    u,v=b
    d=(L*u-k*v)**2+(L*v-k*u)**2
    h=m*(m+1)*(2*m+1)//6-k*k
    return Q(d,d+h*(u*u+v*v))

def read():
    result={}
    with DATA.open(encoding="utf-8",newline="") as f:
        for row in csv.DictReader(f):
            m,k=int(row["half_size"]),int(row["transfer_index"])
            b=int(row["left"]),int(row["right"])
            q=Q(row["step_ratio"])
            assert q==Q(row["full_step"])/Q(row["trace_step"])==ratio(m,k,b)
            assert int(row["shared_nodes"])==2*(m-k)
            result[m,k,b]=q
    assert len(result)==775
    return result

def geometry(ax,i):
    m=8
    k=schedule(m,i)
    L=2*m+1-k
    ax.set_xlim(-2.1,17.55)
    ax.set_ylim(-.58,1.64)
    ax.axis("off")
    ax.axvspan(k+.5,L-.5,ymin=.11,ymax=.875,color="#e0e9ed",lw=0)
    for y,label,indices in [(1,"Left",range(1,L)),(0,"Right",range(k+1,17))]:
        lo,hi=min(indices),max(indices)
        ax.text(-.35,y,label,va="center",ha="right",fontsize=12.8)
        ax.plot([lo,hi],[y,y],lw=1.3,color=INK)
        ax.plot(list(indices),[y]*len(indices),ls="none",marker="o",color=INK,ms=4.75)
    for x,y0,y1 in [(k,1,0),(L,0,1)]:
        ax.scatter([x],[y0],marker="D",s=33,lw=1.2,edgecolor=INK,facecolor="white",zorder=3)
        ax.plot([x,x],[y0,y1],color=GRAY,lw=.95,ls=(0,(1.7,1.5)),zorder=0)
        ax.scatter([x],[y1],marker="D",s=33,lw=1.1,edgecolor=INK,facecolor="white",zorder=3)

paper.configure(export="--write" in sys.argv)

def draw():
    data=read()
    fig=plt.figure(figsize=(11.3,6.08))
    handles=[]
    for i,x0 in enumerate([.092,.589]):
        w=.381
        fig.text(x0-.032,.937,"("+("ab"[i])+")",weight="bold",size=paper.size(fig, paper.HEADING))
        fig.text(x0+w/2,.937,["Two shared nodes","Half of the nodes shared"][i],ha="center",size=paper.size(fig, paper.HEADING))
        geometry(fig.add_axes([x0-.020,.753,w+.04,.144]),i)
        ax=fig.add_axes([x0,.226,w,.474])
        ax.set_xscale("log",base=2)
        ax.set_yscale("log")
        ax.set_xlim(6.7,1230)
        ax.set_ylim((1.0e-7,1.65) if not i else (.0035,1.15))
        ax.xaxis.set_major_locator(FixedLocator([8,16,32,64,128,256,512,1024]))
        ax.xaxis.set_major_formatter(FuncFormatter(lambda v,_:str(int(v))))
        ax.yaxis.set_major_locator(FixedLocator([1,1e-2,1e-4,1e-6] if not i else [1,.1,.01]))
        ax.yaxis.set_minor_locator(NullLocator())
        ax.grid(axis="y",lw=.68,color=GRID)
        ax.tick_params(pad=5,length=3)
        ax.set_xlabel(r"Interior nodes",labelpad=6,fontsize=14)
        ax.set_ylabel(r"Step ratio",labelpad=7,fontsize=14)
        sizes=[2**j for j in range(2,10)]
        dense=list(range(4,513,2))
        for b,c,mark,ls,label in LOADS:
            samples=[float(data[m,schedule(m,i),b]) for m in sizes]
            curve=[float(ratio(m,schedule(m,i),b)) for m in dense]
            ax.plot([2*m for m in dense],curve,color=c,lw=1.85,ls=ls)
            # At the left of (a) the upper two series nearly coincide.
            # Scale their markers to the actual vertical separation in points.
            for m,value in zip(sizes,samples):
                size=6.4
                if not i and b!=(1,1):
                    other=(1,0) if b==(1,-1) else (1,-1)
                    y2=float(data[m,schedule(m,i),other])
                    coords=ax.transData.transform([(2*m,value),(2*m,y2)])
                    gap=abs(coords[0,1]-coords[1,1])*72/fig.dpi
                    size=min(size,.76*gap)
                ax.plot([2*m],[value],color=c,marker=mark,mfc=c if size<3.9 else "white",
                        ms=size,ls="none",mew=min(1.4,.21*size))
            if not i:
                handles.append(Line2D([],[],color=c,lw=1.85,marker=mark,ls=ls,ms=6.4,
                                      mew=1.4,mfc="white",label=label))
    legend=fig.legend(handles=handles,ncol=3,loc="lower center",bbox_to_anchor=(.507,.015),
                      frameon=False,columnspacing=2.65,handlelength=2.6,handletextpad=.6)
    paper.finish(fig)
    from Visualization.study_plates import compose
    compose(fig, 28, HERE/"transfer-mobile.svg", check_viewbox="--write" not in sys.argv)
    legend, = fig.legends
    renderer=fig.canvas.get_renderer()
    for ax in fig.axes:
        if not ax.axison:
            continue
        assert ax.get_tightbbox(renderer).y0>legend.get_window_extent(renderer).y1+4
        for a,b in zip(ax.get_xticklabels(),ax.get_xticklabels()[1:]):
            assert a.get_window_extent(renderer).x1 < b.get_window_extent(renderer).x0
    return fig

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    p.add_argument("--preview",type=Path)
    args=p.parse_args()
    fig=draw()
    if args.preview:
        fig.savefig(args.preview,dpi=130)
    pth=HERE/"transfer.svg"
    buf=BytesIO()
    fig.savefig(buf,format="svg",metadata={"Date":None,"Title":"First-step ratios for two overlap schedules"})
    if args.write:
        pth.write_bytes(buf.getvalue())
        fig.savefig(HERE/"transfer.png",dpi=600)
    expected = ET.parse(pth).getroot().attrib["viewBox"]
    actual = ET.fromstring(buf.getvalue()).attrib["viewBox"]
    assert actual == expected, (actual, expected)
    print("All 775 source ratios, 48 displayed points and figure bounds verified.")
