"""Vector plates for the scalar BDDC experiments. Run scaling.py first."""
import argparse
from fractions import Fraction
from pathlib import Path
from hashlib import sha256

import numpy as np
from matplotlib.patches import Patch, Rectangle
from draw import configure, pair, plt, PdfPages, BLUE, TEAL, RED, Line2D
from scaling import HERE, gain, tables, wire, patch, ROBUST
from matplotlib.ticker import NullLocator

PURPLE = "#6B4381"
FAINT = "#DEE6EC"
INK = "#253F53"
HEIGHT = 5.6


def axes(names):
    fig, panels = pair(names, 4.96)
    for ax in panels:
        p = ax.get_position()
        ax.set_position([p.x0, .201, p.width, .649])
    for ax in panels:
        ax.set_axisbelow(True)
        ax.grid(axis="y", color=FAINT, lw=.8)
        ax.tick_params(pad=5)
    return fig, panels


def key(fig, items):
    fig.legend(handles=items, ncol=len(items), frameon=False, loc="center",
               bbox_to_anchor=(.5, .052), handlelength=1.8, columnspacing=1.35, handletextpad=.45)


def dot(ax, x, y, color=INK):
    ax.scatter(x, y, s=80, ec="white", fc=color, lw=1.45, zorder=7, clip_on=False)


def label(ax, x, y, text, dx, dy):
    ax.annotate(text, (x, y), xytext=(dx, dy), textcoords="offset points",
                ha="center", va="center", fontsize=14.5,
                arrowprops=dict(arrowstyle="-", lw=.95, shrinkA=4, shrinkB=6, color=INK))


def series(data):
    return [line.split(",") for line in data.strip().splitlines()[1:]]


def envelope(data):
    fig, (ax, bx) = axes(["Two extremal materials", "Mixed triangle coefficients"])
    t = np.linspace(.36, .97, 420)
    ax.plot(t, gain(.25, t), c=BLUE)
    ax.plot(t, gain(16, t), c=RED, ls="--")
    ax.set(xlim=(.36,.97), xticks=[.4,.5,.6,.7,.8,.9], ylabel="Condition number",
           xlabel="Left weight", ylim=(.8,7.32), yticks=[1,2,3,4,5,6,7])
    ax.text(.48, 5.61, "Ratio 16", ha="left")
    ax.text(.89, 2.63, "Ratio 0.25", ha="center")
    dot(ax, ROBUST, 85/36)
    label(ax, ROBUST, 85/36, "2.3611", 0, 75)
    rows = np.array([r[1:] for r in series(data["contrast"]) if r[0]=="mixed"], float)
    n, _, best, fixed, equal = rows.T
    styles = [(equal, "Equal", RED, "s", "--"), (fixed, "Robust", BLUE, "^", "-."),
              (best, "Pair optimum", TEAL, "o", "-")]
    for v, name, color, marker, line in styles:
        bx.plot(n,v,marker=marker,c=color,ls=line,ms=7,mfc="white",mew=1.6)
        bx.text(82, v[-1], name, va="center", ha="left", fontsize=14)
    bx.set_xscale("log", base=2)
    bx.set(xlim=(1.7,420), ylim=(.7,5), yticks=[1,2,3,4,5], xlabel="Edge intervals",
           ylabel="Condition number",xticks=[2,4,8,16,32,64],xticklabels=["2","4","8","16","32","64"])
    return fig


def patches(data):
    fig, panels = pair(["Soft inclusion", "Stiff inclusion"], 4.76)
    colors = {0.25:"#f6c383", 1.:"#e8eff2", 16.:"#438899"}
    for hard, ax in zip([False, True],panels):
        ax.set_position([ax.get_position().x0,.305,.385,.54])
        ax.grid(False)
        a = patch(hard)
        for sign in (-1,1):
            for i in range(3):
                for j in range(3):
                    x, y = sign*i/3, j/3
                    dx, dy = sign/3, 1/3
                    color = colors[a[i,j,0] if sign < 0 else 1.]
                    ax.add_patch(Rectangle((x,y),dx,dy,ec=INK,lw=.8,fc=color))
                    ax.plot([x+dx,x],[y,y+dy],color=INK,lw=.8)
        ax.plot([0,0],[0,1],c=INK,lw=2.6)
        for y in [0,1]:
            ax.plot(0,y,"s",ms=8,markerfacecolor="black",markeredgecolor="white",clip_on=False)
        for y in [1/3,2/3]:
            ax.plot(0,y,"o",ms=7.8,markerfacecolor="white",markeredgewidth=1.6,markeredgecolor=INK)
        ax.set(xlabel="Horizontal position", ylabel="Height", xlim=(-1,1), ylim=(0,1),
               yticks=[0,.5,1], xticks=[-1,-.5,0,.5,1])
        ax.set_aspect("equal", adjustable="box")
    key(fig,[Patch(facecolor=fc,ec=INK,lw=.8,label=str(float(v)).removesuffix(".0"))
             for v,fc in colors.items()]+
            [Line2D([],[],ls="",marker="s",color="black",ms=7,label="Shared"),
             Line2D([],[],ls="",marker="o",color=INK,ms=7,mfc="white",mew=1.4,label="Free")])
    return fig


def saddle(data):
    fig, panels = pair(["Soft inclusion", "Stiff inclusion"], HEIGHT)
    for i, ax in enumerate(panels):
        _,t,c,_,_,_,z = series(data["patches"])[i]
        t,c,z = map(float,(t,c,z))
        coeff = np.array([[float(Fraction(v)) for v in r[2:]]
                          for r in series(data["parity"])[2*i:2*i+2]])
        (a,b,j),(d,e,k) = coeff
        s = np.linspace(*[(.787,.987),(.545,.795)][i],451)
        even = (a*(1-s)**2+b*s**2)/j
        odd = (d*(1-s)**2+e*s**2)/k
        mix = (j*even+z*z*k*odd)/(j+z*z*k)
        ax.set_axisbelow(True)
        ax.grid(axis="y", color=FAINT, lw=.8)
        ax.plot(s,even,color=BLUE,lw=2.25)
        ax.plot(s,odd,color=RED,ls="--",lw=2.25)
        ax.plot(s,mix,color=TEAL,ls=":",lw=2.8)
        dot(ax,t,c)
        ax.set(xlabel="Left weight",ylabel="Jump quotient",xlim=(s[0],s[-1]),
               xticks=([.80,.85,.90,.95] if not i else [.55,.60,.65,.70,.75]),
               ylim=([.985,1.35] if not i else [1,3.25]))
        label(ax,t,c,f"{t:.4f}",-12,82)
    key(fig,[Line2D([],[],color=BLUE,label="Even"),Line2D([],[],color=RED,ls="--",label="Odd"),
             Line2D([],[],color=TEAL,ls=":",lw=2.8,label="Stationary"),
             Line2D([],[],color=INK,ls="",marker="o",ms=7,label="Optimum")])
    return fig


def conductance(data):
    fig, (ax,bx) = axes(["Optimal scalar weight", "Cost of one common weight"])
    w = np.linspace(0,4,81)
    pairs = [wire(v) for v in w]
    t,c = np.array([pair.optimum() for pair in pairs]).T
    s = 1/(1+np.sqrt(7/20))
    excess = np.array([pair.test(s) for pair in pairs])/c
    ax.axhline(s,c=PURPLE,ls="--",lw=1.7)
    ax.plot(w,t,c=BLUE)
    ax.text(.17,s-.009,"Common weight",va="top")
    ax.set(xlabel="Conductance",ylabel="Left weight",xlim=(-.07,4.07),ylim=(.48,.69),
           yticks=[.50,.55,.60,.65])
    bx.plot(w,excess,c=TEAL)
    bx.set(xlabel="Conductance",ylabel="Relative cost",xlim=(-.07,4.07),ylim=(.99,1.085),
           yticks=[1,1.02,1.04,1.06,1.08])
    bx.axhline(gain(1,s),c=PURPLE,ls="--",lw=1.7)
    for j in [0,-1]:
        dot(ax,w[j],t[j],BLUE)
        dot(bx,w[j],excess[j],TEAL)
    ax.text(3.27,.502,"0.5000",ha="right")
    bx.text(2,1.0707,f"Worst factor  {excess[0]:.4f}",ha="center")
    ax.text(.08,.676,"0.6667",ha="left")
    return fig


def blocks(data):
    from scaling import twin
    fig, panels = pair(["Coupling on the left", "Coupling on the right"], 4.12)
    fills = ("#dae9f5","#f8c894","#e4efeb")
    for i, ax in enumerate(panels):
        ax.set_axis_off()
        ax.set_xlim(-.3,9.25)
        ax.set_position([ax.get_position().x0,.165,.385,.66])
        ax.set_ylim(-.15,4.85)
        ax.set_aspect("equal")
        ab = twin(4, i==0)
        for shift,M,side in [(0,ab.A,"Left"),(4.9,ab.B,"Right")]:
            ax.text(shift+2,4.5,side,ha="center")
            for r,c in np.ndindex(4,4):
                val = M[r,c]
                face = (fills[0] if r < 2 else fills[2]) if r==c else (fills[1] if val else "#f9f9f9")
                ax.add_patch(Rectangle((shift+c,3-r),1,1,fc=face,ec="white",lw=1))
                if val != 0:
                    ax.text(shift+c+.5,3.5-r,f"{val:g}".replace("-","−"),ha="center",va="center",fontsize=14.5)
            ax.plot([shift+2]*2,[0,4],lw=.9,c=INK)
            ax.plot([shift,shift+4],[2,2],lw=.9,c=INK)
            ax.add_patch(Rectangle((shift,0),4,4,fill=False,ec=INK,lw=.95))
    key(fig,[Patch(facecolor=fills[j],ec="none",label=title) for j,title in
             [(0,"Dual block"),(2,"Primal block"),(1,"Coupling")]])
    return fig


def price(data):
    fig, (ax,bx) = axes(["Opposite optimal weights", "Worst relative cost"])
    t = np.linspace(0,1,401)
    p = 4
    left = np.maximum(gain(p,t), gain(p,1-t)/(p+1))
    right = left[::-1]
    ax.plot(t,left,c=BLUE)
    ax.plot(t,right,c=RED,ls="--")
    ax.set(xlim=(0,1),ylim=(.75,5.2),xlabel="Left weight",ylabel="Relative cost",
           xticks=[0,.2,.4,.6,.8,1],yticks=[1,2,3,4,5])
    dot(ax,.5,25/16)
    dot(ax,.2,1,RED)
    dot(ax,.8,1,BLUE)
    label(ax,.5,25/16,"1.5625",0,63)
    ax.text(.16,4.25,"Left link",ha="left")
    ax.text(.84,4.25,"Right link",ha="right")
    ratios = np.array(series(data["penalty"]),float)
    p = np.geomspace(1,256,180)
    bx.plot(p,(p+1)**2/(4*p),c=TEAL)
    bx.plot(ratios[:,0],ratios[:,-1],marker="o",mec=TEAL,mfc="white",mew=1.6,ls="",ms=7)
    bx.set_xscale("log", base=2)
    bx.set_yscale("log", base=2)
    bx.set(xlim=(.78,330),ylim=(.77,90),xlabel="Contrast",ylabel="Relative cost",
           xticks=[1,4,16,64,256],xticklabels=["1","4","16","64","256"],
           yticks=[1,2,4,8,16,32,64],yticklabels=["1","2","4","8","16","32","64"])
    bx.yaxis.set_minor_locator(NullLocator())
    label(bx,64,65**2/256,"16.5039",-77,16)
    return fig


def deluxe(data):
    """The shared update, two realizations of its correction and a controlled sweep."""
    from matplotlib.patches import FancyBboxPatch, Circle, Polygon
    fig = plt.figure(figsize=(12, 7.8))
    width, height = 864., 561.6
    for i, name in enumerate(("Interface update", "Two correction rules",
                              "Optimal scalar weight", "Cost relative to deluxe")):
        cy = 1-(22+219*(i//2))/height
        x = .084+.501*(i%2)
        kw = dict(fontsize=17, weight="bold", va="center", color="black")
        fig.text(x-.013,cy,f"({'abcd'[i]})",ha="right",**kw)
        fig.text(x+.385/2,cy,name,ha="center",**kw)
    blue, mint, sand = "#E6F0F8", "#E0F3EA", "#FDEEDB"

    def frame(i):
        a = fig.add_axes([(15+i*432)/width, 1-206/height, 402/width, 154/height])
        a.set(xlim=(0,402),ylim=(0,154))
        a.set_axis_off()
        return a

    def caption(ax,x,y,label,bold=False,math=False):
        ax.text(x,y,label,ha="center",va="center",fontsize=17 if math else 15.4,
                weight="bold" if bold else "regular",zorder=6)

    def block(ax,x,y,w,h,text,color):
        ax.add_patch(FancyBboxPatch((x-w/2,y-h/2),w,h,boxstyle="round,pad=0,rounding_size=6",
                                    fc=color,ec="black",lw=1.1,zorder=3))
        if isinstance(text,tuple):
            caption(ax,x,y+12,text[0],bold=True)
            caption(ax,x,y-11,text[1],math=True)
        else:
            caption(ax,x,y,text,math=True)

    def arrow(ax, *points):
        u,v = points[-2:]
        vec = np.asarray(v)-np.asarray(u)
        vec = vec / np.linalg.norm(vec)
        base = v-8*vec
        side = np.array([-vec[1],vec[0]])*3.2
        ax.plot(*zip(*points[:-1],base),c="black",lw=1.18,solid_joinstyle="round",zorder=2)
        ax.add_patch(Polygon([base-side,v,base+side],closed=True,fc="black",ec="none",zorder=5))

    a, b = frame(0), frame(1)
    block(a,23,132,38,32,"$x$",blue)
    block(a,23,23,38,32,"$y$",blue)
    block(a,125,73,92,64,("Jump","$d=x-y$"),mint)
    block(a,253,73,108,64,("Correction","$w=Wd$"),sand)
    block(a,364,73,66,42,"$x-w$",blue)
    arrow(a,(42,132),(59,132),(59,88),(79,88))
    arrow(a,(42,23),(59,23),(59,58),(79,58))
    arrow(a,(171,73),(199,73))
    arrow(a,(307,73),(331,73))
    arrow(a,(59,132),(364,132),(364,94))
    a.add_patch(Circle((59,132),2.6,fc="black",ec="none",zorder=5))
    block(b,39,77,60,42,"$d$",mint)
    block(b,239,118,226,61,("Scalar","$w=(1-t)d$"),sand)
    block(b,239,36,226,61,("Deluxe","$(A_D+B_D)w=B_Dd$"),sand)
    arrow(b,(69,77),(95,77),(95,118),(126,118))
    arrow(b,(95,77),(95,36),(126,36))
    b.add_patch(Circle((95,77),2.6,fc="black",ec="none",zorder=5))
    for y in (36,118):
        arrow(b,(352,y),(379,y))
        caption(b,390,y,"$w$",math=True)

    c,d = [fig.add_axes([.084+.501*i,.163,.385,.36]) for i in range(2)]
    share, t, best, scalar, equal, ratio = np.array(series(data["corrections"]),float).T
    for ax in (c,d):
        ax.set_axisbelow(True)
        ax.grid(axis="y",color=FAINT,lw=.8)
        ax.tick_params(pad=5)
        ax.set(xlim=(-.035,1.035),xticks=[0,.25,.5,.75,1],xlabel="Left coupling share")
    c.set(ylim=(.125,.875),yticks=[.2,.4,.6,.8],ylabel="Left weight")
    d.set(ylim=(.92,1.68),yticks=[1,1.2,1.4,1.6],ylabel="Condition number ratio")
    c.plot(share,t,c=BLUE)
    c.plot(share[::40],t[::40],"o",ms=6,mfc="white",mew=1.5,mec=BLUE)
    label(c,.5,.5,"0.5",0,44)
    d.plot(share,equal/best,c=RED,ls="--")
    d.plot(share,np.ones_like(share),c=TEAL,ls="-.")
    d.plot(share,ratio,c=BLUE)
    d.plot(share[::40],ratio[::40],"o",ms=6,mfc="white",mew=1.5,mec=BLUE)
    label(d,.5,25/16,"1.5625",0,-61)
    key(fig,[Line2D([],[],c=BLUE,marker="o",mfc="white",mew=1.5,label="Optimal scalar"),
             Line2D([],[],c=RED,ls="--",label="Equal weights"),
             Line2D([],[],c=TEAL,ls="-.",label="Deluxe")])
    return fig


def links(data):
    """Each tile is one tested pair, ordered with the left parameter increasing rightward."""
    from matplotlib.colors import LinearSegmentedColormap
    fig, panels = pair(["Optimal left weight", "Scalar cost relative to deluxe"], 7.42)
    a = np.array(series(data["links"]),float)
    choices = [a[:,2].reshape(41,41),a[:,5].reshape(41,41)]
    colors = [("#873712","#E59D55","#FFF6DA","#62B7B7","#07455C"),
              ("#FFF7DA","#F4CB83","#DF8155","#AB4051","#602657")]
    ticks = [[.20,.35,.50,.65,.80],[1,1.15,1.30,1.45,1.60]]
    for i,ax in enumerate(panels):
        left = .084+.501*i
        ax.set_position([left,.281,.385,.385*12/7.42])
        ax.set(xlim=(-.05,4.05),ylim=(-.05,4.05),xticks=range(5),yticks=range(5),
               xlabel="Left link strength",ylabel="Right link strength")
        ax.tick_params(pad=5)
        chart = LinearSegmentedColormap.from_list("links", colors[i], N=1025)
        low,high = ticks[i][0],ticks[i][-1]
        for row,col in np.ndindex(41,41):
            value = choices[i][row,col]
            assert low <= value <= high
            ink = chart((value-low)/(high-low))
            ax.add_patch(Rectangle((col/10-.05,row/10-.05),.1,.1,
                                   fc=ink,ec=ink,lw=.32,antialiased=True))
        for edge in ax.spines.values():
            edge.set_visible(True)
        for color, width in (("white",3.5),("black",1.35)):
            ax.plot([0,4],[4,0],color=color,lw=width,ls="-" if color=="white" else (0,(5,4)))
        ax.scatter([2],[2],fc="white",ec="black",lw=1.55,s=74,zorder=6)
        # Use a separate continuous scale for each quantity.
        cb = fig.add_axes([left,.134,.385,.028])
        cb.set(xlim=(low,high),ylim=(0,1),xticks=ticks[i],yticks=[],
               xticklabels=[f"{v:.2f}" for v in ticks[i]],
               xlabel=["Left weight","Condition number ratio"][i])
        for j in range(256):
            ink = chart((j+.5)/256)
            cb.add_patch(Rectangle((low+j*(high-low)/256,0),(high-low)/256,1,
                                   fc=ink,ec=ink,lw=.32))
        for edge in cb.spines.values():
            edge.set_visible(True)
    return fig


def gap(data):
    fig,(a,b) = axes(["One pair for all jumps", "A new pair for each jump"])
    fig.set_size_inches(12,5.52)
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
    s,plus,minus,peak,deg,value,limit = np.array(series(data["gap"]),float).T
    a.plot(s,plus,color=TEAL,lw=2.1)
    a.plot(s,minus,color=BLUE,ls="--",lw=2.1)
    a.plot([.625],[1.75],"o",ms=7,mfc="white",mec=RED,mew=1.8,zorder=4)
    a.set(xlim=(.48,.77),ylim=(1.27,2.46),xlabel="Common correction weight",
          ylabel="Jump quotient",xticks=[.50,.55,.60,.65,.70,.75],
          yticks=[1.4,1.6,1.8,2.,2.2,2.4])
    label(a,.625,1.75,"7/4",0,77)
    b.plot([0,180],[1.75,1.75],color=RED,ls="--",lw=1.75)
    b.plot(deg,limit,color=INK,lw=2.1)
    # The open values are excluded limits. Plot the two independent axes
    # at all three chart endpoints, including the repeated direction at 180.
    b.plot(deg[::90],limit[::90],"o",mew=1.6,mfc="white",mec=INK,ms=7)
    b.plot(deg[::90],value[::90],"o",mew=.7,mfc=INK,mec=INK,ms=7)
    b.set(xlim=(-6,186),ylim=(.9,1.84),xlabel="Jump angle",ylabel="Minimum jump quotient",
          xticks=[0,45,90,135,180],yticks=[1.,1.2,1.4,1.6,1.8])
    b.text(136,1.697,"Fixed optimum",ha="center",va="center",fontsize=14.5)
    label(b,90,28/17,"28/17",42,-19)
    key(fig,[Line2D([],[],color=TEAL,lw=2,label="Equal components"),
             Line2D([],[],color=BLUE,lw=2,ls="--",label="Opposite components"),
             Line2D([],[],color=INK,marker="o",lw=0,ms=7,label="Axis value"),
             Line2D([],[],color=INK,marker="o",mfc="white",mew=1.4,lw=0,ms=7,label="Excluded limit")])
    return fig


PLATES = (("envelope",envelope), ("patches",patches), ("saddle",saddle),
          ("conductance",conductance), ("blocks",blocks), ("price",price), ("deluxe",deluxe), ("links",links), ("gap",gap))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preview", type=Path)
    opt = parser.parse_args()
    data = tables()
    for stem, rows in data.items():
        if (HERE/(stem+".csv")).read_text("utf8") != rows:
            raise ValueError("Recompute "+stem+".csv")
    configure()
    plt.rcParams.update({"axes.labelweight":"bold", "mathtext.fontset":"stix"})
    files = ["scaling.py", "draw_scaling.py", "scaling.pdf", *(k+".csv" for k in data)]
    with PdfPages(HERE/"scaling.pdf",metadata={"CreationDate":None,"ModDate":None,
                  "Title":"Scalar weights and primal coupling in BDDC"}) as book:
        for stem, make in PLATES:
            fig = make(data)
            for t in fig.texts:
                if abs(t.get_position()[1]-.938) < .00001:
                    t.set_fontweight("bold")
            book.savefig(fig)
            dest = HERE/(stem+".svg")
            fig.savefig(dest,metadata={"Date":None})
            # Keep the exported SVG independent of line endings and trailing spaces.
            dest.write_bytes(b"\n".join(row.rstrip() for row in dest.read_bytes().splitlines())+b"\n")
            files.append(dest.name)
            if opt.preview:
                opt.preview.mkdir(exist_ok=True,parents=True)
                fig.savefig(opt.preview/(stem+".png"),dpi=90)
            plt.close(fig)
    (HERE/"scaling.sha256").write_bytes("".join(
        f"{sha256((HERE/f).read_bytes()).hexdigest()}  {f}\n" for f in files).encode())


if __name__ == "__main__":
    main()
