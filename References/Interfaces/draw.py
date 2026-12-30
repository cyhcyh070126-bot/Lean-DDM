"""Generate both interface plates from the exact checks in check.py."""
from hashlib import sha256
from pathlib import Path
import argparse
import csv
from fractions import Fraction
import math
import sys

from check import HERE, distances, samples
sys.path.insert(0, str(HERE.parent / "Figures"))
from plots import arrange, metadata, configure, plt, PdfPages, BLUE, TEAL, RED
from matplotlib.lines import Line2D
from matplotlib.patches import Patch, Rectangle


def pair(titles, height):
    fig = plt.figure(figsize=(12,height))
    axes = []
    for i, title in enumerate(titles):
        ax = fig.add_axes([.084+.501*i,.255,.385,.60])
        bounds = ax.get_position()
        style = dict(fontsize=17, color="black", va="center")
        fig.text(bounds.x0-.013,.938,f"({'ab'[i]})",ha="right",fontweight="bold",**style)
        fig.text((bounds.x0+bounds.x1)/2,.938,title,ha="center",**style)
        axes.append(ax)
    return fig, axes


def grounding():
    palette = ["#e6f3f3","#b2dddc","#68bab7","#217e86","#104962"]
    fig, axes = pair(["Grounded patch","Isolated block"],5.78)
    for ax, island in zip(axes,(False,True)):
        d = distances(True,island)
        for i in range(1,13):
            for j in range(1,10):
                color = palette[d[i,j]] if (i,j) in d else RED
                ax.add_patch(Rectangle((i-.5,j-.5),1,1,facecolor=color,
                                       edgecolor="white",linewidth=.9))
        ax.set(xlim=(.5,12.5),ylim=(.5,9.5),xticks=range(1,13),yticks=range(1,10,2),
               xlabel="Column",ylabel="Row")
        for edge in ax.spines.values():
            edge.set_visible(True)
        if island:
            ax.add_patch(Rectangle((4.5,3.5),4,3,facecolor="none",edgecolor="black",lw=1.45))
        else:
            for j in range(5,9):
                assert d[6,j] == d[6,j+1]+1
            ax.plot([6,6],[5,9],color="white",lw=4.8)
            ax.plot([6,6],[5,9],color=BLUE,lw=2)
            ax.scatter([6]*5,range(5,10),facecolor="white",edgecolor=BLUE,linewidth=1.5,s=50,zorder=4)
    keys = [Patch(facecolor=c,edgecolor="#526b77",lw=.6,label=str(i)) for i,c in enumerate(palette)]
    keys.append(Patch(facecolor=RED,label="Unreachable"))
    fig.legend(handles=keys,ncol=6,frameon=False,title="Distance to a pinned site",
               loc="center",bbox_to_anchor=(.5,.068),handlelength=1.3,columnspacing=1.6,
               handletextpad=.5,title_fontsize=14.5,fontsize=14.5,labelspacing=.28)
    return fig


def roots(row):
    trace, det = map(Fraction, (row["trace"],row["determinant"]))
    mid = float(trace / 2)
    rad = math.sqrt(float(trace**2 / 4 - det))
    return mid-rad, mid+rad


def spectra():
    fig,axes = pair(["Complementary projections","Varying the dual lift"],5.28)
    with (HERE/"samples.csv").open(encoding="utf8") as stream:
        data = list(csv.DictReader(stream))
    for n,ax in enumerate(axes):
        rows = data[:32] if n == 0 else sorted(
            [r for r in data if r["contrast"]=="8"],key=lambda r:Fraction(r["dual_weight"]))
        x = [float(Fraction(r["dual_weight" if n else "contrast"])) for r in rows]
        low, high = zip(*(roots(r) for r in rows))
        ax.set_axisbelow(True)
        ax.yaxis.grid(color="#dce4e8",lw=.7)
        for y,color,marker in [(low,TEAL,"o"),(high,BLUE,"s")]:
            ax.plot(x,y,color=color,marker=marker,ms=5,mfc="white",mew=1.3,markevery=4,lw=2)
        ax.set_ylabel("Eigenvalue")
        if n == 0:
            ax.axhline(1,color=RED,ls="--",lw=1.8,zorder=1)
            ax.set(xlim=(0,33),ylim=(0,14.5),xticks=[1,8,16,24,32],yticks=range(0,15,2),
                   xlabel="Stiffness ratio")
        else:
            ax.set(xlim=(-.026,1.026),ylim=(0,14.5),xticks=[0,.25,.5,.75,1],yticks=range(0,15,2),
                   xlabel="Dual weight")
            ax.axvline(.5,color="black",lw=1.05,ls=":",zorder=0)
            ax.text(.5,13.33,"Matched lift",color="black",ha="center",va="center",
                    fontsize=14.5,bbox=dict(facecolor="white",edgecolor="none",pad=1.6))
        assert max(high)<14.5 and min(low)>1
    keys=[Line2D([],[],marker=m,color=c,mfc="white",mew=1.3,label=l) for m,c,l in
          [("s",BLUE,"Larger dual eigenvalue"),("o",TEAL,"Smaller dual eigenvalue")]]
    keys.append(Line2D([],[],color=RED,ls="--",lw=1.8,label="Primal unit eigenvalue"))
    fig.legend(handles=keys,loc="center",ncol=3,bbox_to_anchor=(.5,.055),
               handlelength=2.0,frameon=False,fontsize=14.5,columnspacing=1.6)
    return fig


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preview",type=Path)
    args = parser.parse_args()
    assert samples() == (HERE/"samples.csv").read_text(encoding="utf8")
    configure()
    with PdfPages(HERE/"interfaces.pdf",metadata={"CreationDate":None,"ModDate":None,
                  "Title":"Grounded patches and complementary projections"}) as book:
        for name,figure in (("grounding",grounding()),("spectra",spectra())):
            arrange(figure, 65 if name=="grounding" else 66)
            book.savefig(figure)
            target = HERE/(name+".svg")
            figure.savefig(target,metadata=metadata(figure))
            target.write_bytes(target.read_bytes().replace(b"\r\n",b"\n"))
            if args.preview:
                args.preview.mkdir(exist_ok=True,parents=True)
                figure.savefig(args.preview/(name+".png"),dpi=90)
            plt.close(figure)
    files = ("grounding.svg","spectra.svg","interfaces.pdf","samples.csv","check.py","draw.py")
    (HERE/"SHA256SUMS").write_bytes("".join(
        f"{sha256((HERE/f).read_bytes()).hexdigest()}  {f}\n" for f in files).encode())


if __name__ == "__main__":
    main()
