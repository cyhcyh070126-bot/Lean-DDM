"""Vector plates for interface operators and probe design. Run scaling.py first."""
import argparse
from fractions import Fraction
from pathlib import Path
from hashlib import sha256

import numpy as np
from matplotlib.patches import Patch, Rectangle
from draw import arrange, metadata, configure, pair, plt, PdfPages, BLUE, TEAL, RED, Line2D
from scaling import HERE, data_name, gain, tables, wire, patch, ROBUST, STIFFNESSES, FAN_RATIOS, sharp_maximum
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


def bounded(data):
    fig,(a,b) = axes(["Worst energy quotient", "Maximizing jump direction"])
    fig.set_size_inches(12,5.52)
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.set(xlim=(-.012,.512), xlabel="Weight half-width",
                  xticks=[0,1/8,4/17,3/8,1/2], xticklabels=["0","1/8","4/17","3/8","1/2"])
        for h in (1/8,4/17):
            panel.axvline(h, color="#7B8991", dashes=(3,3), lw=.95, zorder=1)
    h,_,fixed,adaptive,lo,hi = np.array(series(data["bounded"]),float).T
    split, = np.flatnonzero(lo != hi)
    left, right = slice(None,split+1), slice(split,None)
    a.plot(h[left],fixed[left],color=INK,lw=2.4)
    a.plot(h[right],fixed[right],color=BLUE,lw=2.2)
    a.plot(h[right],adaptive[right],color=RED,lw=2.2,ls="--")
    a.plot([1/8],[7/4],"o",mfc=BLUE,ms=8,mec="white",mew=1.1,zorder=4)
    a.plot([4/17],[28/17],"o",mfc=RED,ms=8,mec="white",mew=1.1,zorder=4)
    a.set(ylim=(1.60,2.195), ylabel="Energy quotient", yticks=[1.65,1.8,1.95,2.1])
    for value,text in [(7/4,"7/4"),(28/17,"28/17")]:
        a.text(.46,value+.016,text,ha="right",va="bottom",fontsize=14.5)
    # A vertical continuum of tied maximizers at 1/8, not an interpolant.
    b.plot(h[left],hi[left],color=TEAL,lw=2.2)
    b.plot(h[right],lo[right],color=TEAL,lw=2.2)
    b.plot([h[split]]*2,[lo[split],hi[split]],color=TEAL,lw=4.5)
    b.plot([1/8,1/8,4/17],[1,.5,0],"o",mfc=TEAL,mec=TEAL,ms=6.5,zorder=4)
    b.set(ylim=(-.05,1.06), ylabel="Component ratio",
          yticks=[0,.25,.5,.75,1], yticklabels=["0","0.25","0.50","0.75","1"])
    b.annotate("All ratios from 1/2 to 1",(.125,.725),xytext=(.245,.847),
               fontsize=14.5,ha="left",va="center",
               arrowprops=dict(arrowstyle="-",color=TEAL,lw=1.05,shrinkB=3))
    key(fig,[Line2D([],[],color=INK,lw=2.4,label="Shared value"),
             Line2D([],[],color=BLUE,lw=2.2,label="Fixed weights"),
             Line2D([],[],color=RED,lw=2.2,ls="--",label="Adaptive weights"),
             Line2D([],[],color=TEAL,lw=2.2,label="Worst direction")])
    return fig


def excess(data):
    fig,(a,b) = axes(["Approach to the axis", "Fixed jump directions"])
    fig.set_size_inches(12,5.52)
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.set(ylim=(-.04,.584), ylabel="Excess quotient",
                  yticks=[0,.1,.2,.3,.4,.5], yticklabels=["0","0.1","0.2","0.3","0.4","0.5"])
    rows = series(data["excess"])
    table = np.array([r[:10] for r in rows],float).T
    t, widths, ratios, sup, attained = table[0],table[1:5],table[5:8],table[8],table[9]
    styles = [(BLUE,"-"), (TEAL,"--"), (RED,"-."), (PURPLE,":")]
    # All four positive-slope branches approach the same excluded limit.
    # Their common point at the axis is drawn separately, with no joining line.
    for values,(col,ls) in zip(widths,styles,strict=True):
        end = np.flatnonzero(values)[-1]+2
        a.plot(t[:end],np.r_[7/17,values[1:end]],color=col,ls=ls,lw=2.25)
    a.plot([.125,1],[0,0],color=INK,lw=1.5)
    for x,col in [(.125,PURPLE),(.5,RED)]:
        a.plot([x],[0],"o",ms=7,mfc=col,mec="white",mew=.9,zorder=4)
    a.plot([0],[7/17],"o",ms=8,mew=1.7,mfc="white",mec=INK,zorder=5)
    a.plot([0],[0],"o",ms=8,mew=.6,mfc=INK,mec=INK,zorder=5)
    a.set(xlim=(-.03,1.026),xlabel="Component ratio",
          xticks=[0,.25,.5,.75,1],xticklabels=["0","0.25","0.50","0.75","1"])
    label(a,0,7/17,"7/17",27,43)
    # Give the two short initial regimes room, retaining the untransformed
    # tick values. The negative lower margin leaves the zero sample visible.
    b.set_xscale("function", functions=(lambda x:np.sign(x)*np.sqrt(abs(x)), lambda x:x*abs(x)))
    b.set(xlim=(-.0009,1.052676), xlabel="Weight half-width",
          xticks=[0,1/17,1/4,1/2,1], xticklabels=["0","1/17","1/4","1/2","1"])
    for values,(col,ls),r in zip(ratios,styles[:3],(1.,.5,.25),strict=True):
        end = np.flatnonzero(values)[-1]+2
        b.plot(t[:end],values[:end],color=col,ls=ls,lw=2.15)
        b.plot([1/(4*r)],[0],"o",mfc=col,mec="white",mew=1,ms=7.5,zorder=4)
    b.plot([.25,1],[0,0],color=INK,lw=1.5)
    start = np.flatnonzero(attained == 0)[0]
    switch, = [i for i,r in enumerate(rows) if r[10] != r[11]]
    b.plot(t,sup,color="black",lw=2.25)
    b.plot([t[switch]],[sup[switch]],"D",ms=6.5,mfc="black",mec="white",mew=1,zorder=4)
    label(b,t[switch],sup[switch],"Switch at 0.02983",74,42)
    b.plot([t[start]],[sup[start]],"o",ms=7,mfc="black",mec="white",mew=1,zorder=4)
    b.text(.824,.432,"7/17",ha="center",va="bottom",fontsize=14.5)
    keys = [Line2D([],[],color=col,ls=ls,lw=2.25,label="Width "+name)
            for (col,ls),name in zip(styles,("0","1/17","1/2","2"),strict=True)]
    keys.extend([Line2D([],[],color=col,ls=ls,lw=2.15,marker="o",ms=5,label="Ratio "+name)
                 for (col,ls),name in zip(styles[:3],("1","1/2","1/4"),strict=True)])
    keys.append(Line2D([],[],color="black",lw=2.25,label="Supremum"))
    fig.legend(handles=keys,ncol=8,frameon=False,loc="center",bbox_to_anchor=(.5,.052),
               handlelength=1.65,columnspacing=1.15,handletextpad=.4)
    return fig


def layer(data):
    fig,(a,b) = axes(["Near a coordinate axis", "First-order correction"])
    fig.set_size_inches(12,5.52)
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.set(xlim=(-.03,1.026),xlabel="Rescaled ratio",
                  xticks=[0,.25,.5,.75,1],xticklabels=["0","0.25","0.50","0.75","1"])
    a.set(ylim=(-.024,.465),ylabel="Excess quotient",
          yticks=[0,.1,.2,.3,.4],yticklabels=["0","0.1","0.2","0.3","0.4"])
    b.set(ylim=(-.00045,.0086),ylabel="Scaled discrepancy",
          yticks=[0,.002,.004,.006,.008],yticklabels=["0","0.002","0.004","0.006","0.008"])
    table = np.array(series(data["layer"]),float).T
    t,excess,scaled = table[0],table[1:5],table[5:]
    styles = [(RED,"-."),(TEAL,"--"),(BLUE,"-"),(PURPLE,"--"),("#986300","-."),("black",":")]
    # The inset uses the same data points as the full layer plot.
    zoom = fig.add_axes([.283,.592,.162,.235])
    zoom.set(xlim=(.18,.20),ylim=(.26,.296),xticks=[.18,.20],xticklabels=["0.18","0.20"],
             yticks=[.27,.29],yticklabels=["0.27","0.29"])
    for spine in zoom.spines.values():
        spine.set_visible(True)
        spine.set_linewidth(.9)
    a.add_patch(Rectangle((.18,.26),.02,.036,fill=False,edgecolor=INK,lw=.95,zorder=5))
    a.plot([.20,.516],[.296,.344],lw=.85,color="#738491")
    for values,i in zip(excess,[0,1,2,5],strict=True):
        color,ls = styles[i]
        a.plot(t,np.r_[7/17,values[1:]],color=color,ls=ls,lw=1.65)
        zoom.plot(t[108:121],values[108:121],color=color,ls=ls,lw=1.85)
    a.plot([0],[7/17],"o",ms=8,mew=1.7,mfc="white",mec=INK,zorder=5)
    a.plot([0],[0],"o",ms=8,mew=.6,mfc=INK,mec=INK,zorder=5)
    label(a,0,7/17,"7/17",40,9)
    for values,i in zip(scaled,[2,3,4,5],strict=True):
        color,ls = styles[i]
        b.plot(t,values,color=color,ls=ls,lw=2.)
    b.plot([1/3],[56/7803],"o",ms=7,mfc="black",mec="white",mew=1,zorder=5)
    label(b,1/3,56/7803,"56/7803",81,7)
    keys = [Line2D([],[],color=col,ls=ls,lw=2,label=name) for (col,ls),name in
            zip(styles,["Width 1/4","Width 1/2","Width 1","Width 2","Width 4","Limit"],strict=True)]
    key(fig,keys)
    return fig


def finite(data):
    fig,(a,b) = axes(["Location of the peak", "Shift from one third"])
    fig.set_size_inches(12,5.52)
    h,t,shift,_ = np.array(series(data["finite"])[:321],float).T
    ticks = [1,2,4,8,16,32]
    for panel,values,limit in [(a,t,1/3),(b,shift,25/816)]:
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.set_xscale("log",base=2)
        panel.set(xlim=(.90,35.6),xlabel="Weight half-width",
                  xticks=ticks,xticklabels=[str(k) for k in ticks])
        panel.xaxis.set_minor_locator(NullLocator())
        panel.plot([1,32],[limit,limit],color="black",ls="--",lw=1.65)
        panel.plot(h,values,color=BLUE,lw=2.2)
        panel.plot(h[::64],values[::64],"o",ms=7.3,mfc=BLUE,mec="white",mew=.95)
    a.set(ylim=(.291,.340),ylabel="Maximizing ratio",yticks=[.30,.31,.32,.33])
    b.set(ylim=(.0293,.03875),ylabel="Scaled shift",yticks=[.030,.032,.034,.036,.038])
    a.text(1.18,.3347,"1/3",ha="left",va="bottom",fontsize=14.5)
    b.text(1.18,.03090,"25/816",ha="left",va="bottom",fontsize=14.5)
    label(a,1,t[0],f"{t[0]:.5f}",70,12)
    label(b,1,shift[0],f"{shift[0]:.5f}",74,-9)
    key(fig,[Line2D([],[],color=BLUE,marker="o",ms=7.3,mfc=BLUE,mec="white",mew=.95,
                    lw=2.2,label="Finite half-width"),
             Line2D([],[],color="black",ls="--",lw=1.65,label="Limit")])
    return fig


def phase(data):
    fig,(a,b) = axes(["Two threshold curves","Gap at saturation"])
    fig.set_size_inches(12,5.52)
    x,tau,low,high,_,_,gap,*_ = np.array(series(data["phase"]),float).T
    original, = np.flatnonzero(tau == 28)
    cusp, = np.flatnonzero(x == .25)
    stop, = np.flatnonzero(x == .4)
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.tick_params(axis="y",pad=12)
        panel.set(xlim=(.05,.48), xlabel="Coupling parameter",
                  xticks=[.05,.10,.15,.20,.25,.30,.35,.40,.45])
    a.set(ylim=(0,.31),ylabel="Weight half-width",yticks=[0,.05,.10,.15,.20,.25,.30])
    # The plateau is a strict gap only up to the intersection at 2/5.
    q = slice(None,stop+1)
    a.grid(False)
    a.fill_between(x[q],low[q],high[q],facecolor="#DFEFF5",edgecolor="none")
    a.fill_between(x[q],high[q],.31,facecolor="#FCEDD6",edgecolor="none")
    a.plot([.4,.4],[.25,.31],color=INK,lw=1.,ls=":")
    a.plot(x,low,color=BLUE,lw=2.1)
    a.plot(x,high,color=RED,lw=2.1,ls="--")
    a.plot([x[original]]*2,[low[original],high[original]],"o",
           ms=7.8,mfc="black",mec="white",mew=1,zorder=5)
    a.text(.122,.214,"Saturated gap",ha="center",va="center")
    a.text(.255,.181,"Growing\ngap",linespacing=.96,ha="center",va="center")
    a.text(.376,.051,"Equal values",ha="center",va="center")
    label(a,x[original],high[original],"4/17",-28,34)
    label(a,x[original],low[original],"1/8",40,-25)
    b.set(ylim=(-.006,.143),ylabel="Difference of energy quotients",
          yticks=[0,.03,.06,.09,.12])
    b.plot(x,gap,color=TEAL,lw=2.25)
    b.plot([x[original]],[gap[original]],"o",ms=7.8,mfc="black",mec="white",mew=1,zorder=5)
    b.plot([x[cusp]],[gap[cusp]],"D",ms=7,mfc=TEAL,mec="white",mew=1,zorder=5)
    label(b,x[original],gap[original],"7/68",-63,-7)
    label(b,x[cusp],gap[cusp],f"{gap[cusp]:.5f} at 1/4",88,8)
    key(fig,[Line2D([],[],color=BLUE,lw=2.1,label="Fixed threshold"),
             Line2D([],[],color=RED,lw=2.1,ls="--",label="Fitted threshold"),
             Line2D([],[],color=TEAL,lw=2.25,label="Saturated gap"),
             Line2D([],[],color="black",ls="none",marker="o",ms=7,label="Original pair")])
    return fig


def primal(data):
    fig,(a,b) = axes(["Assembled operator","Tests on individual jumps"])
    fig.set_size_inches(12,5.52)
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
    table = np.array(series(data["phase"]),float).T
    tau = table[1]
    select = (17 <= tau) & (tau <= 48)
    tau,fixed,fitted,assembled = table[[1,4,5,7]][:,select][:,::-1]
    a.set_xscale("log",base=2)
    ticks = [17,20,24,28,32,40,48]
    a.set(xlim=(16.55,49.4),xlabel="Primal stiffness",xticks=ticks,xticklabels=[str(v) for v in ticks],
          ylim=(1.345,2.77),ylabel="Energy quotient",yticks=[1.5,1.8,2.1,2.4,2.7])
    a.xaxis.set_minor_locator(NullLocator())
    a.plot(tau,fixed,color=BLUE,lw=2.05)
    a.plot(tau,fitted,color=RED,lw=2.05,ls="--")
    dots = [np.argmin(abs(tau-float(s))) for s in STIFFNESSES]
    a.plot(tau[dots],assembled[dots],"o",ms=6.6,mfc=BLUE,mec="white",mew=.85)
    original, = np.flatnonzero(tau == 28)
    label(a,28,fixed[original],"1.75",42,39)
    label(a,28,fitted[original],"28/17",-56,-23)
    b.set(xlim=(-.027,1.027),xlabel="Component ratio",xticks=[0,.25,.5,.75,1],
          ylim=(.86,1.098),ylabel="Relative quotient",yticks=[.9,.95,1.,1.05])
    r,*tests = np.array(series(data["primal"]),float).T
    styles = [(TEAL,"-","Coupling 0.20"),("black",":","Coupling 0.25"),
              (PURPLE,"--","Coupling 0.30"),("#986300","-.","Wider interval")]
    for val,(color,ls,_) in zip(tests,styles,strict=True):
        b.plot(r,val,color=color,ls=ls,lw=2.15)
    b.plot([0,1],[1,1],"o",ms=7,mfc="#986300",mec="white",mew=1,zorder=4)
    keys = [Line2D([],[],color=BLUE,lw=2.05,marker="o",ms=5.5,label="Fixed"),
            Line2D([],[],color=RED,lw=2.05,ls="--",label="Fitted")]
    keys.extend(Line2D([],[],color=c,lw=2.15,ls=ls,label=name) for c,ls,name in styles)
    fig.legend(handles=keys,ncol=6,frameon=False,loc="center",bbox_to_anchor=(.5,.052),
               handlelength=1.8,columnspacing=1.20,handletextpad=.40)
    return fig


def fan(data):
    fig,(a,b) = axes(["Paths to a common tie","Maximizing jump directions"])
    fig.set_size_inches(12,5.52)
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.set(xlim=(.178,.2545),xlabel="Weight half-width",
                  xticks=[.18,.19,.20,.21,.22,.23,.24,.25])
    a.set(ylim=(.179,.322),ylabel="Coupling parameter",yticks=[.19,.22,.25,.28,.31])
    b.set(ylim=(-.045,1.045),ylabel="Component ratio",yticks=[0,.2,.4,.6,.8,1])
    table = np.array(series(data["fan"]),float).T
    h,paths,fixed = table[0],table[1:5],table[5]
    styles = [(BLUE,"-"),(TEAL,"--"),(RED,"-."),(PURPLE,"-")]
    b.plot([.25,.25],[0,1],color=INK,lw=3.2)
    for val,r,(color,ls) in zip(paths,FAN_RATIOS,styles,strict=True):
        a.plot(h,val,color=color,ls=ls,lw=2.15)
        b.plot([.18,.25],[r,r],color=color,ls=ls,lw=2.15)
        b.plot([.25],[r],"o",ms=7,mfc=color,mec="white",mew=1,zorder=4)
    a.plot([.18,.25],[.25,.25],color="black",ls=":",lw=2.25)
    a.plot([.25],[.25],"o",ms=8,mfc=INK,mec="white",mew=1,zorder=4)
    b.plot(h,fixed,color="black",ls=":",lw=2.25)
    b.plot([.25],[fixed[-1]],"o",ms=7,mfc="black",mec="white",mew=1,zorder=4)
    b.plot([.25,.25],[0,1],"o",ms=6,mfc=INK,mec=INK)
    label(a,.25,.25,"Both equal 0.25",-62,78)
    label(b,.25,.91,"All ratios tie",-92,0)
    label(b,.25,fixed[-1],f"Limit {fixed[-1]:.5f}",-89,-19)
    b.texts[-1].set_bbox(dict(facecolor="white",edgecolor="none",pad=1.8))
    keys = [Line2D([],[],color=c,ls=ls,lw=2.15,label=f"Ratio {r:.2f}")
            for (c,ls),r in zip(styles,FAN_RATIOS,strict=True)]
    keys.append(Line2D([],[],color="black",ls=":",lw=2.25,label="Coupling 0.25"))
    key(fig,keys)
    return fig


def mixed(data):
    fig,(a,b) = axes(["Two normalized jumps","Best fit to a mixture"])
    fig.set_size_inches(12,5.52)
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.set_ylabel("Energy quotient")
    a.set(xlim=(-1.04,1.04),ylim=(.9,3.94),xlabel="Common offset",
          xticks=[-1,-.5,0,.5,1],yticks=[1,1.5,2,2.5,3,3.5])
    b.set(xlim=(-.02,1.02),ylim=(.96,1.92),xlabel="Probability of the aligned jump",
          xticks=[0,.25,.5,.75,1],yticks=[1,1.2,1.4,1.6,1.8])
    u,plus,minus,mix,p,_,cost,single = np.array(series(data["mixed"]),float).T
    a.plot([.5,.5],[.9,7/4],color=INK,ls=":",lw=1.3)
    a.plot(u,plus,color=BLUE,lw=2.15)
    a.plot(u,minus,color=RED,ls="-.",lw=2.15)
    a.plot(u,mix,color=TEAL,ls="--",lw=2.4)
    a.plot([.5],[7/4],"o",ms=8,mfc=INK,mec="white",mew=1,zorder=4)
    b.plot([.65,.65],[.96,7/4],color=INK,ls=":",lw=1.3)
    b.plot(p,cost,color=PURPLE,lw=2.35)
    b.plot(p,single,color=INK,ls="--",lw=1.9)
    b.plot([.65],[7/4],"o",ms=8,mfc=PURPLE,mec="white",mew=1,zorder=4)
    label(a,.5,7/4,"Minimum mean 7/4",-47,88)
    label(a,.5,1.25,"1/2",42,0)
    label(b,.65,7/4,"Peak 7/4",-75,23)
    label(b,.65,1.1,"13/20",46,0)
    label(b,.86,28/17,"28/17",0,-31)
    key(fig,[Line2D([],[],color=BLUE,lw=2.15,label="Aligned"),
             Line2D([],[],color=RED,ls="-.",lw=2.15,label="Opposed"),
             Line2D([],[],color=TEAL,ls="--",lw=2.4,label="Fixed mixture"),
             Line2D([],[],color=PURPLE,lw=2.35,label="Optimal fit"),
             Line2D([],[],color=INK,ls="--",lw=1.9,label="Worst single jump")])
    return fig


def sharp(data):
    fig,(a,b) = axes(["Dependence on coupling","Approach along the sharp ray"])
    fig.set_size_inches(12,5.52)
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
    a.set(xlim=(-.01,.41),ylim=(-.012,.389),xlabel="Coupling parameter",
          ylabel="Sharp slope",xticks=[0,.1,.2,.3,.4],yticks=[0,.1,.2,.3])
    b.set(xlim=(-.012,.512),ylim=(.277,.598),xlabel="Offset distance",
          ylabel="Excess per unit distance",xticks=[0,.1,.2,.3,.4,.5],
          yticks=[.30,.35,.40,.45,.50,.55])
    _,coupling,_,slope,d,ray,low,high = np.array(series(data["sharp"]),float).T
    a.plot([4/17,4/17],[0,7/23],color=INK,ls=":",lw=1.3)
    a.plot(coupling,slope,color=BLUE,lw=2.3)
    a.plot([0,.4],[0,0],"o",ms=7,mfc="white",mec=BLUE,mew=1.5,zorder=4)
    peak,value = sharp_maximum()
    a.plot([peak],[value],"o",ms=8,mfc=PURPLE,mec="white",mew=1,zorder=4)
    a.plot([4/17],[7/23],"o",ms=8,mfc=BLUE,mec="white",mew=1,zorder=4)
    b.plot(d,low,color=BLUE,lw=2.3)
    b.plot(d,ray,color=TEAL,lw=2.35)
    b.plot(d,high,color=RED,ls="--",lw=2.0)
    b.plot([0],[7/23],"o",ms=7,mfc="white",mec=TEAL,mew=1.5,zorder=4)
    label(a,peak,value,f"Peak {value:.6f}",-76,23)
    label(a,4/17,7/23,"Slope 7/23",42,-71)
    label(a,4/17,.063,"4/17",46,0)
    label(b,0,7/23,"Limit 7/23",53,88)
    key(fig,[Line2D([],[],color=BLUE,lw=2.3,label="Sharp slope"),
             Line2D([],[],color=TEAL,lw=2.35,label="Secant slope"),
             Line2D([],[],color=RED,ls="--",lw=2.0,label="Upper bound")])
    return fig


def contact(data):
    fig,(a,b) = axes(["Quadratic lower bound","Two points of equality"])
    fig.set_size_inches(12,5.52)
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.set_xlabel("Offset distance")
    a.set(xlim=(-.026,1.026),ylim=(-.018,.565),ylabel="Increase in the quotient",
          xticks=[0,.2,.4,.6,.8,1],yticks=[0,.1,.2,.3,.4,.5])
    b.set(xlim=(-.01,.41),ylim=(-.000011,.000315),ylabel="Excess above the bound",
          xticks=[0,.1,.2,.3,.4],yticks=[0,.0001,.0002,.0003])
    d,excess,bound,slack = np.array(series(data["contact"]),float).T
    a.plot(d,excess,color=BLUE,lw=2.5)
    a.plot(d,bound,color=RED,ls="--",lw=2.0)
    b.plot(d[d<=.4],slack[d<=.4],color=TEAL,lw=2.25)
    for panel,values in ((a,excess),(b,slack)):
        panel.plot(d[[0,140]],values[[0,140]],"o",ms=8,mfc=PURPLE,mec="white",mew=1,zorder=4)
    label(a,7/24,91/864,"91/864",-20,56)
    label(b,7/24,0,"7/24",0,53)
    key(fig,[Line2D([],[],color=BLUE,lw=2.5,label="Excess"),
             Line2D([],[],color=RED,ls="--",lw=2.0,label="Quadratic bound"),
             Line2D([],[],color=TEAL,lw=2.25,label="Slack"),
             Line2D([],[],color=PURPLE,ls="",marker="o",ms=7,label="Equality")])
    return fig


def tilt(data):
    fig,(a,b) = axes(["Curvature along the ray","Approach to the sharp limit"])
    fig.set_size_inches(12,5.52)
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.set_xlabel("Offset distance")
    a.set(xlim=(-.013,.513),ylim=(.094,.17),ylabel="Curvature ratio",
          xticks=[0,.1,.2,.3,.4,.5],yticks=[.10,.12,.14,.16])
    b.set_xscale("log")
    b.set_yscale("log")
    b.set(xlim=(4e-13,1.),ylim=(1e-14,1.),ylabel="Excess over the sharp limit",
          xticks=[1e-12,1e-9,1e-6,1e-3,1],xticklabels=["10⁻¹²","10⁻⁹","10⁻⁶","10⁻³","1"],
          yticks=[1e-14,1e-10,1e-6,1e-2],yticklabels=["10⁻¹⁴","10⁻¹⁰","10⁻⁶","10⁻²"])
    b.xaxis.set_minor_locator(NullLocator())
    b.yaxis.set_minor_locator(NullLocator())
    d,ratio,witness,sharp,delta,upper = np.array(series(data["tilt"]),float).T
    a.plot(d,witness,color=PURPLE,lw=2.15,ls="-.")
    a.plot(d,sharp,color=TEAL,lw=2.1,ls="--")
    a.plot(d,ratio,color=BLUE,lw=2.3)
    a.plot([0],[sharp[0]],"o",ms=7,mfc="white",mec=BLUE,mew=1.6,zorder=4)
    label(a,0,sharp[0],"5075/36501",65,-33)
    label(a,.36,witness[0],"7/69",0,24)
    label(a,.5,ratio[-1],f"{ratio[-1]:.5f}",-36,-29)
    b.plot(d[1:],delta[1:],color=INK,lw=2.2)
    b.plot(d[1:],upper[1:],color=RED,lw=2.,ls="--")
    chosen = np.isin(d,[2.**(-i) for i in (40,32,24,16,8,1)])
    b.plot(d[chosen],delta[chosen],"o",ms=6.2,mfc=INK,mec="white",mew=.85)
    key(fig,[Line2D([],[],color=BLUE,lw=2.3,label="Curvature ratio"),
             Line2D([],[],color=TEAL,lw=2.1,ls="--",label="Sharp bound"),
             Line2D([],[],color=PURPLE,lw=2.15,ls="-.",label="Fixed jump"),
             Line2D([],[],color=INK,lw=2.2,marker="o",ms=5.5,label="Excess"),
             Line2D([],[],color=RED,lw=2.,ls="--",label="Upper bound")])
    return fig


def blocktest(data):
    fig,(a,b) = axes(["One test direction","Worst fitted squared loss"])
    fig.set_size_inches(12,5.52)
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
    a.set(xlim=(-.025,1.025),ylim=(-1.12,1.12),ylabel="Matrix entry",
          xlabel="Direction angle",xticks=[0,.25,.5,.75,1],
          xticklabels=["0","0.25","0.50","0.75","1"],yticks=[-1,-.5,0,.5,1])
    b.set(xlim=(.45,8.55),ylim=(.45,8.55),ylabel="Dimension",
          xlabel="Number of test vectors",xticks=range(1,9),yticks=range(1,9))
    b.grid(False)
    table = series(data["blocktest"])
    direction = [row for row in table if row[0] == "direction"]
    angle,s,t = np.array([[float(Fraction(x)) for x in row[5:8]] for row in direction]).T
    a.plot(angle,s,color=BLUE,lw=2.25)
    a.plot(angle,t,color=RED,ls="--",lw=2.15)
    a.plot(angle[::100],s[::100],"o",ms=6.8,mfc=BLUE,mec="white",mew=.85)
    a.plot(angle[::100],t[::100],"s",ms=6.5,mfc=RED,mec="white",mew=.85)
    colors = ("#d9eeea","#f5d2a7")
    for row in table:
        if row[0] == "coordinates":
            n,r,loss = map(int,(row[1],row[2],row[-1]))
            b.add_patch(Rectangle((r-.475,n-.475),.95,.95,fc=colors[loss],ec="none"))
            b.text(r,n,str(loss),ha="center",va="center",fontsize=14.5)
    b.add_patch(Rectangle((.52,2.52),2.96,.96,fill=False,ec=INK,lw=1.4))
    label(b,3.48,3,"Three vectors required",92,0)
    key(fig,[Line2D([],[],color=BLUE,lw=2.25,marker="o",ms=6.8,label="First diagonal entry"),
             Line2D([],[],color=RED,lw=2.15,ls="--",marker="s",ms=6.5,label="Off-diagonal entry"),
             Patch(fc=colors[0],ec="none",label="Exact fit"),
             Patch(fc=colors[1],ec="none",label="Unit loss")])
    return fig


def probe_panels(data):
    fig, panels = axes(["Three probes in two dimensions", "Five probes in four dimensions"])
    fig.set_size_inches(12,5.52)
    values = {}
    for n, panel in zip((2,4), panels):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.set_xlabel("First probe parameter")
        values[n] = np.array([[float(Fraction(x)) if x else np.nan for x in row[1:13]]
                              for row in series(data["retention"]) if int(row[0]) == n]).T
    return fig, panels, values


def retention(data):
    fig, (a,b), values = probe_panels(data)
    a.set(xlim=(1.97,3.03),ylim=(.688,.775),ylabel="Worst fitted loss",
          xticks=[2,2.2,2.4,2.6,2.8,3],yticks=[.70,.72,.74,.76])
    b.set(xlim=(1.82,2.265),ylim=(.741,.785),ylabel="Worst fitted loss",
          xticks=[1.85,1.95,2.05,2.15,2.25],yticks=[.745,.755,.765,.775,.785])
    for n, panel in ((2,a),(4,b)):
        table = values[n]
        x = table[0]
        selected = x >= 2 if n == 2 else x <= 9/4
        x, score, tight, bound = table[[0,9,10,11]][:,selected]
        distinct = x >= 16/7 if n == 2 else np.ones(len(x),dtype=bool)
        jumps = np.isin(x,[16/7,19/7] if n == 2 else [23/12])
        for cut, y in zip(x[jumps],score[jumps]):
            panel.plot([cut,cut],[panel.get_ylim()[0],y],":",lw=1.2,color=INK)
        panel.plot(x[distinct],bound[distinct],color=TEAL,ls="-.",lw=2)
        panel.plot(x[distinct],tight[distinct],color=RED,ls="--",lw=2.1)
        panel.plot(x,score,color=BLUE,lw=2.45)
        panel.plot(x[jumps],score[jumps],"o",ms=8,mfc=BLUE,mec="white",mew=1.1)
    a.text(16/7-.018,.693,"16/7",ha="right")
    a.text(19/7-.018,.693,"19/7",ha="right")
    b.text(23/12+.008,.748,"23/12",ha="left")
    a.text(2.87,.737,"36/49",ha="center")
    a.text(2.87,.712,"18/25",ha="center")
    b.text(2.18,.7575,"400/529",ha="center")
    b.text(2.18,.7472,"44/59",ha="center")
    key(fig,[Line2D([],[],color=BLUE,lw=2.45,label="All frames"),
             Line2D([],[],color=RED,lw=2.1,ls="--",label="Tight frames"),
             Line2D([],[],color=TEAL,lw=2,ls="-.",label="Trace bound")])
    return fig


def allocation(data):
    fig, (a,b), values = probe_panels(data)
    a.set(xlim=(1.235,3.05),ylim=(.19,.539),ylabel="Probe energy",
          xticks=[1.4,1.8,2.2,2.6,3],yticks=[.20,.30,.40,.50])
    b.set(xlim=(1.827,2.006),ylim=(.142,.259),ylabel="Probe energy",
          xticks=[1.84,1.88,1.92,1.96,2],yticks=[.15,.17,.19,.21,.23,.25])
    styles = [(BLUE,"-","o","Probe 1"),(RED,"--","s","Probe 2"),
              (TEAL,"-.","^","Probe 3"),(PURPLE,":","D","Probes 4 and 5")]
    for n, panel in ((2,a),(4,b)):
        table = values[n]
        table = table[:,table[0]<= (3 if n == 2 else 2)]
        x = table[0]
        for cut in ([16/7,19/7] if n == 2 else [23/12]):
            panel.plot([cut,cut],panel.get_ylim(),":",lw=1.2,color=INK)
        for j,(y,(color,ls,marker,_)) in enumerate(zip(table[3:6 if n==2 else 7],styles)):
            panel.plot(x,y,color=color,ls=ls,lw=2.25)
            # Stagger the first two markers near the common endpoint.
            offset = (9 if j==1 else 0) if n==2 else (2 if j==1 else 1)
            pos = np.arange(offset,len(x),18 if n==2 else 4)
            panel.plot(x[pos],y[pos],marker,ms=6,mfc="white",mec=color,mew=1.5)
    a.text(16/7-.035,.362,"16/7",ha="right")
    a.text(19/7-.035,.362,"19/7",ha="right")
    b.text(23/12+.004,.183,"23/12",ha="left")
    key(fig,[Line2D([],[],lw=2.25,color=c,ls=ls,marker=m,ms=6,
                    mfc="white",mec=c,mew=1.5,label=name) for c,ls,m,name in styles])
    return fig


def direction(data):
    fig, (a,b) = axes(["Energy in the first probe", "Response in the weakest direction"])
    fig.set_size_inches(12,5.52)
    x,pa,pe,da,de = np.array([
        [float(Fraction(v)) for v in row[1:6]] for row in series(data["direction"])
        if row[0] == "2" and Fraction(row[1]) >= Fraction(16,7)
    ]).T
    a.set(ylim=(.384,.513),yticks=[.4,.42,.44,.46,.48,.50],ylabel="Energy share")
    b.set(ylim=(.259,.349),yticks=[.27,.29,.31,.33],ylabel="Minimum squared gain")
    same = np.isin(x,[16/7,4])
    for panel,alpha,beta in ((a,pa,pe),(b,da,de)):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.set_xlim(2.11,7.15)
        panel.set_xlabel("First probe parameter")
        panel.set_xticks([16/7,3,4,5,6,7],["16/7","3","4","5","6","7"])
        for cut in (3,4):
            panel.plot([cut,cut],[panel.get_ylim()[0],max(alpha[x==cut][0],beta[x==cut][0])],
                       lw=1.1,ls=":",color=INK)
        panel.plot(x,alpha,color=BLUE,lw=2.35)
        panel.plot(x,beta,color=RED,lw=2.25,ls="--")
        panel.plot(x[x==3],alpha[x==3],"o",mfc=BLUE,mec="white",mew=1.05,ms=8)
        panel.plot(x[x==3],beta[x==3],"s",mfc=RED,mec="white",mew=1.05,ms=7.5)
        panel.plot(x[same],alpha[same],"o",mfc="white",mec="black",mew=1.45,ms=7.7)
    a.text(3.14,.460,"27/59",ha="left")
    a.text(3.14,.418,"3/7",ha="left")
    b.text(2.86,.307,"18/59",ha="right")
    b.text(3.14,.280,"2/7",ha="left")
    b.text(6.20,.314,"9/28",ha="center")
    key(fig,[Line2D([],[],color=BLUE,lw=2.35,marker="o",ms=7.5,label="A-optimal frame"),
             Line2D([],[],color=RED,lw=2.25,ls="--",marker="s",ms=6.8,label="E-optimal frame"),
             Line2D([],[],ls="",marker="o",mfc="white",mec="black",mew=1.45,
                    ms=7.7,label="Common value")])
    return fig


def frontier(data):
    fig, (a,b) = axes(["Increasing the first energy share","Decreasing the first energy share"])
    fig.set_size_inches(12,5.52)
    a.set(xlim=(.283,.308),xticks=[.285,.290,.295,.300,.305])
    b.set(xlim=(.320,.332),xticks=[.320,.322,.324,.326,.328,.330,.332])
    for x,panel in ((3,a),(5,b)):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.set(ylim=(-.03,.465),yticks=[0,.10,.20,.30,.40],
                  xlabel="Minimum squared gain",ylabel="Relative loss in the A score")
        d,loss,gain = np.array([[float(Fraction(r[k])) for k in (6,8,9)]
                                for r in series(data["frontier"]) if int(r[0]) == x]).T
        y = 100*loss
        level = .415
        for j in (0,-1):
            panel.plot([d[j],d[j]],[y[j],level],color=INK,ls=":",lw=1.1)
        panel.plot([d[0],d[-1]],[level,level],color=INK,lw=1)
        panel.plot(d[:1],[level],"<",color=INK,ms=6)
        panel.plot(d[-1:],[level],">",color=INK,ms=6)
        panel.text((d[0]+d[-1])/2,level,f"{100*gain[-1]:.2f}% gain",ha="center",va="center",
                   bbox=dict(fc="white",ec="none",pad=3))
        panel.plot(d,y,color=TEAL,lw=2.45)
        panel.plot(d[:1],y[:1],"o",mfc=BLUE,mec="white",mew=1.1,ms=9)
        panel.plot(d[-1:],y[-1:],"s",mfc=RED,mec="white",mew=1.1,ms=8)
        panel.text(d[-1]-.037*(d[-1]-d[0]),y[-1]+.009,f"{y[-1]:.3f}%",ha="right")
    key(fig,[Line2D([],[],color=TEAL,lw=2.45,label="Pareto frontier"),
             Line2D([],[],ls="",color=BLUE,marker="o",ms=7.5,label="A-optimal frame"),
             Line2D([],[],ls="",color=RED,marker="s",ms=6.8,label="E-optimal frame")])
    return fig


def switches(data):
    """The same gain interval shows where the score and its support change."""
    fig, (a,b) = axes(["Optimal trace score", "Active loss scenarios"])
    fig.set_size_inches(12,5.52)
    d,score,w2,w3 = np.array([[float(Fraction(row[j])) for j in (0,11,13,14)]
                              for row in series(data["switches"])]).T
    changes = [48,96,144]
    a.set(ylim=(.254,.283),yticks=[.255,.260,.265,.270,.275,.280],ylabel="Squared score")
    b.set(ylim=(-.07,1.07),yticks=[0,.2,.4,.6,.8,1],ylabel="Multiplier")
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.set(xlim=(.0398,.0463),xticks=[.040,.041,.042,.043,.044,.045,.046],
                  xlabel="Required squared gain")
        for k in changes:
            panel.plot([d[k],d[k]],panel.get_ylim(),ls=":",color="#728799",lw=1.2)
    a.plot(d,score,color=TEAL,lw=2.55)
    ends = changes+[-1]
    a.plot(d[ends],score[ends],"o",ms=8.2,mfc=TEAL,mec="white",mew=1.1)
    a.text(.04009,.2787,"81/289",ha="left",va="top")
    a.text(.04569,.25595,"0.25664",ha="right",va="center")
    for y,c,style,m in ((w2,RED,"--","s"),(w3,BLUE,"-","D")):
        b.plot(d,y,color=c,ls=style,lw=2.35)
        b.plot(d[changes[:2]],y[changes[:2]],m,ms=7.4,mfc=c,mec="white",mew=1.05)
    b.text(.04010,.342,"36/91",ha="left",va="top")
    b.text(.04010,.657,"55/91",ha="left",va="bottom")
    key(fig,[Line2D([],[],color=TEAL,lw=2.55,marker="o",ms=7.3,label="Trace score"),
             Line2D([],[],color=RED,lw=2.35,ls="--",marker="s",ms=6.5,label="Scenario 2"),
             Line2D([],[],color=BLUE,lw=2.35,marker="D",ms=6.3,label="Scenario 3")])
    return fig


def corners(data):
    """Interior changes of the one-sided supporting slope."""
    fig, (a,b) = axes(["Five interior corners", "One-sided slopes"])
    fig.set_size_inches(12,5.52)
    rows = np.array([[float(Fraction(r[i])) for i in (0,1,7,8)]
                     for r in series(data["corners"])])
    tracks = [rows[rows[:,0]==m,1:] for m in range(6)]
    before = np.array([line[-1] for line in tracks[:-1]])
    after = np.array([line[0] for line in tracks[1:]])
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.set(xlim=(-.095,1.035),xticks=[0,.2,.4,.6,.8,1],xlabel="Normalized gain")
    a.set(ylim=(-.015,.271),yticks=[0,.05,.10,.15,.20,.25],ylabel="Relative score loss")
    b.set_yscale("function",functions=(lambda x: np.sign(x)*np.sqrt(np.abs(x)),
                                         lambda x: np.sign(x)*x**2))
    b.set(ylim=(-.005,1.54),yticks=[0,.04,.16,.36,.64,1,1.44],ylabel="Slope of relative loss")
    for t,_,_ in before:
        a.plot([t,t],a.get_ylim(),color="#728799",ls=":",lw=1.2)
    a.plot(rows[:,1],rows[:,2],color=TEAL,lw=2.5)
    a.plot(before[:,0],before[:,1],"o",ms=8.1,mfc=TEAL,mec="white",mew=1.1)
    for (t,_,lo),(_,_,hi) in zip(before,after):
        b.plot([t,t],[lo,hi],color="#728799",ls=":",lw=1.45)
    for segment in tracks:
        b.plot(segment[:,0],segment[:,2],color=BLUE,lw=2.45)
    b.plot(before[:,0],before[:,2],"o",ms=7.5,mfc="white",mec=BLUE,mew=1.8)
    b.plot(after[:,0],after[:,2],"s",ms=7.75,mfc=RED,mec="white",mew=1)
    key(fig,[Line2D([],[],color=TEAL,lw=2.5,marker="o",ms=7.25,label="Score loss"),
             Line2D([],[],ls="",marker="o",mec=BLUE,mew=1.7,mfc="white",ms=7.5,label="Left slope"),
             Line2D([],[],ls="",marker="s",color=RED,ms=6.8,label="Right slope")])
    return fig


def step(data):
    """A worst direction for a relaxed linear interface iteration."""
    fig, (a,b) = axes(["Sharp gain bound", "Repeated interface updates"])
    fig.set_size_inches(12,5.52)
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
    values = np.array([[float(Fraction(x)) for x in row] for row in series(data["step"])])
    def number(j):
        return values[:,j]+np.sqrt(165.)*values[:,j+1]
    err = number(0)[::13]
    gain = number(5)[::13]
    norms = number(8).reshape(-1,13)
    crit, = np.flatnonzero(values[::13,1])
    a.set(xlim=(-.005,.186),xticks=np.arange(7)*.03,xlabel="Probe error",
          ylim=(.465,1.125),yticks=[.5,.6,.7,.8,.9,1,1.1],ylabel="One-step gain")
    b.set_yscale("log")
    b.set(xlim=(-.35,14.55),xticks=np.arange(0,13,2),xlabel="Number of updates",
          ylim=(1e-4,4),yticks=[1e-4,1e-3,1e-2,.1,1],ylabel="Relative error norm",
          yticklabels=["10⁻⁴","10⁻³","10⁻²","10⁻¹","1"])
    b.yaxis.set_minor_locator(NullLocator())
    guide = dict(color="#657C8C",lw=1.3,ls=(0,(3.2,2.5)))
    a.plot([-.005,err[crit],err[crit]],[1,1,.465],**guide)
    a.plot(err,gain,color=INK,lw=2.25)
    a.plot(err[crit],1,"D",ms=7.2,mec=INK,mfc="white",mew=1.6)
    face = dict(facecolor="white",edgecolor="none",pad=1.5)
    def callout(j,text,offset):
        a.annotate(text,(err[j],gain[j]),xytext=offset,textcoords="offset points",
                   ha="center",va="center",fontsize=14.5,bbox=face,
                   arrowprops=dict(arrowstyle="-",lw=.95,shrinkA=4,shrinkB=6,color=INK))
    callout(crit,f"Threshold  {err[crit]:.4f}",(-82,20))
    b.plot([0,12],[1,1],**guide)
    keys = []
    cases = [(0,BLUE,"o","-", "Exact reaction"), (10,TEAL,"s","--","Probe error 0.10"),
             (18,RED,"^","-.","Probe error 0.17")]
    for row,c,m,style,name in cases:
        marker = dict(marker=m,ms=7.9 if m=="^" else 7.1,color=c,mec="white",mew=.9)
        a.plot(err[row],gain[row],ls="",**marker)
        b.plot(range(13),norms[row],ls=style,lw=2.25,markevery=(2,2),**marker)
        keys.append(Line2D([],[],ls=style,lw=2.25,label=name,**marker))
        end = "1/4096" if row==0 else f"{norms[row,-1]:.4f}"
        b.text(12.42,norms[row,-1],end,ha="left",va="center",fontsize=14.5,bbox=face)
    callout(10,f"({err[10]:.2f}, {gain[10]:.4f})",(16,-61))
    b.plot(0,1,"o",ms=6.8,mec="white",mew=.8,mfc=INK)
    key(fig,keys)
    return fig


def passive(data):
    """Sharp gains and signed errors for two admissible reaction endpoints."""
    fig, (a,b) = axes(["Sharp gain bounds", "Error at odd updates"])
    fig.set_size_inches(12,5.52)
    for panel in (a,b):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
    values = np.array([[float(Fraction(x)) for x in row] for row in series(data["passive"])])
    history = values.reshape(-1,13,values.shape[1])
    level,free,gain = history[:,0,[0,2,9]].T
    a.set(xlim=(-.10,7.12),xticks=range(8),xlabel="Scaled probe error",
          ylim=(.38,2.34),yticks=np.arange(2,10)/4,ylabel="One-step gain")
    b.set(xlim=(.72,9.30),xticks=range(1,10,2),xlabel="Number of updates",
          ylim=(-1.89,1.07),yticks=np.arange(-3,3)/2,ylabel="Signed modal error")
    guide = dict(color="#657C8C",lw=1.25,ls=(0,(3.2,2.5)))
    a.plot([-.1,6,6],[1,1,.38],**guide)
    a.plot([2,2],[.38,1],**guide)
    a.plot(level,free,color="#6B7682",lw=2.25,ls=(0,(5,2.54)))
    a.plot(level,gain,color=INK,lw=2.4)
    a.plot(2,1,"D",ms=7,mec="#616D7A",mfc="white",mew=1.5)
    face = dict(facecolor="white",edgecolor="none",pad=1.3)
    def note(text,at,where):
        a.annotate(text,at,xytext=where,ha="center",va="center",fontsize=14.5,
                   bbox=face,arrowprops=dict(arrowstyle="-",lw=.95,shrinkA=4,shrinkB=4,color=INK))
    note("Unrestricted",(3.85,1.4625),(1.95,1.89))
    note("Positive semidefinite",(4.2,.75),(5.0,1.28))
    a.text(3.5,.598,"Plateau  0.75",ha="center",va="center",fontsize=14.5)
    b.plot([.72,9.30],[0,0],**guide)
    keys = []
    cases = [(1,11,TEAL,"o","-"), (5,12,PURPLE,"s","--"),
             (6,12,BLUE,"D","-."), (6.25,12,RED,"^","-")]
    for c,field,color,m,style in cases:
        i, = np.flatnonzero(level==c)
        series_k = history[i,1:10:2,:]
        marker = dict(marker=m,ms=8.3 if m=="^" else 7.3,color=color,mec="white",mew=.95)
        a.plot(c,gain[i],ls="",**marker)
        # Keep the two closely spaced first samples clear of overlapping markers.
        b.plot(series_k[:,10],series_k[:,field],ls=style,lw=2.15,
               markevery=(1 if c>=6 else 0,1),**marker)
        keys.append(Line2D([],[],ls=style,lw=2.15,label=f"Level {c:g}",**marker))
    key(fig,keys)
    return fig


def allowance(data):
    """A single jump in the minimum floor, followed by five trace corners."""
    fig, (a,b) = axes(["Required directional floor", "Trace loss at minimum gain"])
    fig.set_size_inches(12,5.52)
    values = np.array([[float(Fraction(x)) for x in row[:7]] for row in series(data["allowance"])])
    z,limit,corner,d,_,_,loss = values.T
    j, = np.flatnonzero(limit)
    a.set(ylim=(-.04,1.105),yticks=np.arange(6)/5,ylabel="Normalized floor")
    b.set(ylim=(-.023,.282),yticks=np.arange(6)/20,ylabel="Relative score loss")
    open_mark = dict(marker="o",mec=INK,mfc="white",mew=1.8,ms=8.5,ls="")
    value_mark = dict(marker="s",mec="white",mfc=RED,mew=1.1,ms=8.4,ls="")
    knot_mark = dict(marker="D",mec="white",mfc=PURPLE,mew=.9,ms=6.6,ls="")
    for panel,curve,color in ((a,165*d,BLUE),(b,loss,TEAL)):
        pos = panel.get_position()
        panel.set_position([pos.x0,.265,pos.width,.590])
        panel.set(xlim=(0,1.125),xticks=[.04,.2,.4,.6,.8,1],xlabel="Normalized allowance")
        # Keep the two one-sided values in different paths. The recovery
        # at one and all five changes in slope lie on one connected path.
        panel.plot(z[:j+1],curve[:j+1],color=color,lw=2.4)
        panel.plot(z[j+1:],curve[j+1:],color=color,lw=2.4)
        panel.plot(z[j],curve[j],**open_mark)
        panel.plot(z[j+1],curve[j+1],**value_mark)
    face = dict(facecolor="white",edgecolor="none",pad=1.3)
    for k,text,xy in [(j,"(0.04, 1)",(.32,.855)),(j+1,"(0.04, 0.04)",(.415,.115))]:
        a.annotate(text,(z[k],165*d[k]),xytext=xy,ha="center",va="center",fontsize=14.5,
                   bbox=face,arrowprops=dict(arrowstyle="-",lw=.95,shrinkA=4,shrinkB=6,color=INK))
    # The first trace corner is at 264/265, less than 0.004 below one.
    # Show the original coordinates in the inset, without reparametrization.
    for line in b.yaxis.get_gridlines()[1:-1]:
        line.set_visible(False)
    sub = fig.add_axes([.658,.415,.230,.303])
    sub.set(xlim=(.99584,1.00028),xticks=[.996,.998,1],ylim=(-.021,.277),
            yticks=[0,.125,.25],yticklabels=["0","0.125","0.25"])
    sub.tick_params(labelsize=14.5,pad=4)
    sub.set_title("Five interior corners",fontweight="bold",fontsize=14.5,pad=6)
    for side in ("right","top"):
        sub.spines[side].set_visible(True)
        sub.spines[side].set_linewidth(.8)
    sub.set_axisbelow(True)
    sub.grid(axis="y",color=FAINT,lw=.8)
    keep = (z>=.9959)&(z<=1)
    at = corner.astype(bool)
    for v in z[at]:
        sub.plot([v,v],sub.get_ylim(),ls=":",color="#8A98A4",lw=1)
    sub.plot(z[keep],loss[keep],color=TEAL,lw=2.15)
    sub.plot(z[at],loss[at],**knot_mark)
    for point,level in [((1,loss[-1]),.85),((z[at][0],0),0)]:
        b.annotate("",point,xytext=(1,level),textcoords=sub.transAxes,
                   arrowprops=dict(arrowstyle="-",lw=.95,color="#637985",ls=(0,(3,2)),
                                   shrinkA=2.5,shrinkB=3))
    key(fig,[Line2D([],[],label="Left limit",**open_mark),
             Line2D([],[],label="Value at the jump",**value_mark),
             Line2D([],[],label="Interior corner",**knot_mark)])
    return fig


def nested(data):
    """Three trajectories and the signed limit as the outer error varies."""
    fig, (a,b) = axes(["Nested iterates", "Limit and error bound"])
    fig.set_size_inches(12,5.52)
    for ax in (a,b):
        pos = ax.get_position()
        ax.set_position([pos.x0,.265,pos.width,.590])
    values = np.array([[float(Fraction(x)) for x in row] for row in series(data["nested"])])
    samples = values.reshape(41,8,-1)
    outer,limit,bound = samples[:,0,[0,9,10]].T

    a.set(xlim=(-.20,8.90),xticks=range(8),xlabel="Iteration",
          ylim=(-.91,1.12),yticks=np.arange(-3,5)/4,ylabel="Signed error")
    b.set(xlim=(-.04,1.04),xticks=np.arange(5)/4,xlabel="Outer error",
          ylim=(-.62,2.18),yticks=np.arange(-1,5)/2,ylabel="Error")
    guide = dict(color="#8393A2",ls=(0,(3.4,2.7)),lw=1.12)
    a.plot([-.2,7.45],[0,0],**guide)
    b.plot([-.04,1.04],[0,0],**guide)
    b.plot([.5,.5],[0,bound[20]],**guide)
    b.plot(outer,bound,color="#5F6E7C",ls=(0,(5,2.5)),lw=2.1)
    b.plot(outer,limit,color=INK,lw=2.35)
    cases = [(0,RED,"v","--","−0.4"), (20,TEAL,"o","-","0"),
             (40,BLUE,"s","-.","0.4")]
    keys = []
    face = dict(facecolor="white",edgecolor="none",pad=1.7)
    a.text(8.05,.72,"Limit",fontsize=14.5,ha="center",va="center",bbox=face)
    for j,color,mark,style,text in cases:
        size = 8.6 if mark=="v" else 7.8
        marker = dict(color=color,marker=mark,ms=size,mec="white",mew=.95)
        a.plot(samples[j,:,3],samples[j,:,4],lw=2.1,ls=style,markevery=(1,1),**marker)
        a.text(8.05,limit[j],text,fontsize=14.5,ha="center",va="center",bbox=face)
        b.plot(outer[j],limit[j],ls="",**marker)
        keys.append(Line2D([],[],lw=2.1,ls=style,label=f"Outer error {outer[j]:g}",**marker))
    a.plot(0,1,ls="",marker="o",color=INK,ms=8.4,mec="white",mew=.95)
    b.plot(.5,bound[20],ls="",marker="o",ms=7.3,mfc="white",mec="#5F6E7C",mew=1.6)
    b.annotate("4/3",(.5,bound[20]),xytext=(15,-12),textcoords="offset points",
               ha="left",va="center",fontsize=14.5,bbox=face)
    label(b,.325,bound[13],"Absolute error bound",-19,65)
    label(b,.825,limit[33],"Signed limit",1,41)
    label(b,.5,0,"Cancellation",0,-31)
    key(fig,keys)
    return fig


def oblique(data):
    """Threshold for the weighted measurement and its scalar minimization."""
    fig, (a,b) = axes(["Loss of strict contraction", "Squared cost at weight 25"])
    fig.set_size_inches(12,5.52)
    for ax in (a,b):
        pos = ax.get_position()
        ax.set_position([pos.x0,.265,pos.width,.590])
    rows = series(data["oblique"])
    weights,costs = np.array([(float(Fraction(r[1])),float(Fraction(r[8])))
                             for r in rows if r[0]=="threshold"]).T
    norms,profile = np.array([(float(Fraction(r[4])),float(Fraction(r[8])))
                             for r in rows if r[0]=="profile"]).T
    selected, = [r for r in rows if r[0]=="threshold" and Fraction(r[1])==25]
    u,v = float(Fraction(selected[4])),float(Fraction(selected[8]))

    ticks = [1,3,10,25,100,300,1000]
    a.set_xscale("log")
    a.set_xticks(ticks,[str(k) for k in ticks])
    a.xaxis.set_minor_locator(NullLocator())
    a.set(xlim=(.8,1250),xlabel="Second column weight",
          ylim=(3.4,4.065),yticks=np.arange(34,41)/10,ylabel="Critical cost")
    b.set_xticks(np.arange(5)*.08,["0","0.08","0.16","0.24","0.32"])
    b.set(xlim=(-.012,.332),xlabel="Second column norm",
          ylim=(15.34,16.5),yticks=np.arange(154,165,2)/10,ylabel="Squared cost")

    base = dict(color="#596875",ls=(0,(5,2.8)),lw=1.8)
    mark = dict(ls="",marker="o",ms=9,color=RED,mec="white",mew=1.25,zorder=5)
    start = dict(ls="",marker="s",ms=7.8,mfc="white",mew=1.7,zorder=4)
    a.plot([1,1000],[4,4],**base)
    b.plot([0,.32],[16,16],**base)
    a.plot(weights,np.sqrt(costs),color=BLUE,lw=2.35)
    b.plot(norms,profile,color=TEAL,lw=2.35)
    a.plot(1,np.sqrt(costs[0]),color=BLUE,**start)
    b.plot(0,profile[0],color=TEAL,**start)
    a.plot(25,np.sqrt(v),**mark)
    b.plot(u,v,**mark)
    label(a,1,np.sqrt(costs[0]),f"{np.sqrt(costs[0]):.5f}",64,-4)
    label(a,25,np.sqrt(v),f"{np.sqrt(v):.5f}",46,-63)
    label(b,0,profile[0],"16",29,58)
    label(b,u,v,f"({u:.5f}, {v:.5f})",0,88)
    key(fig,[Line2D([],[],label="First column only",**base),
             Line2D([],[],label="Optimum at weight 25",**mark)])
    return fig


def spectral(data):
    """Critical measurement costs and the Euclidean gains of two fixed matrices."""
    fig, (a,b) = axes(["Critical costs", "Matrix powers at weight 1"])
    fig.set_size_inches(12,5.52)
    for ax in (a,b):
        pos = ax.get_position()
        ax.set_position([pos.x0,.265,pos.width,.590])
    table = series(data["spectral"])
    def values(panel,columns):
        return np.array([[float(Fraction(r[i])) for i in columns]
                         for r in table if r[0]==panel]).T
    weights,first_sq,second_sq = values("threshold",[1,2,5])
    k,offset,radicand,rotation_sq = values("power",[6,9,10,13])
    critical = np.sqrt(second_sq)
    norm = np.sqrt(first_sq)
    gain = offset+np.sqrt(radicand)
    rotation = np.sqrt(rotation_sq)

    a.set_xscale("log")
    ticks = [1,2,3.5,10,25,50,100]
    a.set_xticks(ticks,[f"{x:g}" for x in ticks])
    a.xaxis.set_minor_locator(NullLocator())
    a.set(xlim=(.8,128),xlabel="Second column weight",
          ylim=(3,6.35),yticks=np.arange(6,13)/2,ylabel="Measurement cost")
    b.set_yscale("log",base=2)
    b.set_yticks([2**(-j) for j in range(7)],["1"]+[f"1/{2**j}" for j in range(1,7)])
    b.yaxis.set_minor_locator(NullLocator())
    b.set(xlim=(-.48,12.48),xticks=range(13),xlabel="Number of steps",
          ylim=(1/85,1.38),ylabel="Worst gain")
    one = dict(color=BLUE,lw=2.25)
    many = dict(color=RED,lw=2.1,ls=(0,(5.2,2.6)))
    circle = dict(marker="o",ms=6.4,mew=.9,mec="white",mfc=BLUE)
    square = dict(marker="s",ms=9.0,mew=1.65,mec=RED,mfc="white")

    a.plot([3.5,3.5],[3,6],color="#8393A2",lw=1.15,ls=(0,(3.4,2.5)))
    a.plot(weights,norm,**one)
    a.plot(weights,critical,**many)
    a.plot(1,norm[0],ls="",**circle)
    a.plot(1,critical[0],ls="",**square)
    a.plot(3.5,6,color=RED,ls="",marker="D",ms=8,mec="white",mew=1)
    label(a,3.5,6,"Switch at 3.5",69,-53)
    b.plot(k,rotation,**many,**square)
    b.plot(k,gain,**one,**circle)
    for step,dx,dy in ((4,30,18),(8,30,18),(12,-46,18)):
        label(b,step,gain[step],f"1/{round(1/gain[step])}",dx,dy)
    key(fig,[Line2D([],[],label="Norm boundary",**one,**circle),
             Line2D([],[],label="Spectral boundary",**many,**square)])
    return fig


def spectral_cap(data):
    """Draw the common real branch once and each departing conjugate branch."""
    fig, (a,b) = axes(["Admissible relaxation", "Changes of critical mode"])
    fig.set_size_inches(12,5.52)
    for ax in (a,b):
        pos = ax.get_position()
        ax.set_position([pos.x0,.265,pos.width,.590])
    weights = [1,3.5,25]
    grid = {g:[] for g in weights}
    for r in series(data["spectral_cap"]):
        g,c,z = (float(Fraction(r[i])) for i in (0,1,4))
        grid[g].append((c,z))
    def change(g):
        h = (g+1)/2
        return h+np.sqrt(h*h+4*h)
    knots = [change(g) for g in weights]

    a.set(xlim=(-.24,8.24),xticks=range(9),xlabel="Measurement cost",
          ylim=(.018,.59),yticks=np.arange(1,6)/10,ylabel="Relaxation limit")
    b.set_xscale("log",base=2)
    b.set_yscale("log")
    ticks = [2,4,8,16,32,64]
    b.set_xticks(ticks,[str(x) for x in ticks])
    ticks = [.001,.005,.01,.05,.1,.5]
    b.set_yticks(ticks,[f"{x:g}" for x in ticks])
    b.xaxis.set_minor_locator(NullLocator())
    b.yaxis.set_minor_locator(NullLocator())
    b.set(xlim=(1.77,72),xlabel="Measurement cost",
          ylim=(.000715,.95),ylabel="Relaxation limit")

    real = dict(color=BLUE,lw=2.3)
    curves = [dict(color=RED,lw=2.2,ls=(0,(4.95,2.45))),
              dict(color=TEAL,lw=2.25,ls=(0,(6,2,1.5,2))),
              dict(color=PURPLE,lw=2.6,ls=(0,(1.3,1.35)))]
    open_mark = dict(ls="",marker="o",ms=8,mfc="white",mew=1.7,zorder=5)
    for ax,right in ((a,8),(b,64)):
        end = min(right,knots[-1])
        segment = [(x,y) for x,y in grid[25] if 2<=x<end]
        segment.append((end,2/(end+2)))
        ax.plot(*zip(*segment),**real)
        for g,d,style in zip(weights,knots,curves):
            if d<right:
                branch = [(d,2/(d+2))]+[(x,y) for x,y in grid[g] if d<x<=right]
                ax.plot(*zip(*branch),**style)

    a.plot([0,2],[.5,.5],color="black",lw=3.3)
    a.plot([4,4],[.018,1/3],color="#8393A2",lw=1.15,ls=(0,(3.4,2.5)))
    a.plot(0,.5,ls="",ms=7.8,marker="o",color="black",mec="white",mew=.8)
    a.plot(2,.5,color="black",**open_mark)
    a.plot(4,1/3,color=BLUE,**open_mark)
    a.plot(4,1/4,color=RED,**open_mark)
    a.text(1,.547,"Included",ha="center",va="center",fontsize=14.5)
    label(a,4,1/3,"1/3",42,46)
    label(a,4,1/4,"1/4",-43,-41)
    b.plot(2,.5,color="black",**open_mark)
    for d,style,dx,dy in zip(knots,curves,(36,31,13),(18,14,25)):
        y = 2/(d+2)
        b.plot(d,y,color=style["color"],**open_mark)
        label(b,d,y,"6" if d==6 else f"{d:.3f}",dx,dy)

    keys = [Line2D([],[],label="Real mode",**real)]
    keys += [Line2D([],[],label=f"Weight {g:g}",**s) for g,s in zip(weights,curves)]
    fig.legend(handles=keys,ncol=4,frameon=False,loc="center",bbox_to_anchor=(.5,.052),
               handlelength=1.7,columnspacing=.95,handletextpad=.38)
    return fig


def completion(data):
    """Feasibility in the second column and the least cost at fixed upper entry."""
    from matplotlib.patches import Polygon
    fig, (a,b) = axes(["Feasible second columns", "Least cost at fixed upper entry"])
    fig.set_size_inches(12,6.8)
    for ax in (a,b):
        pos = ax.get_position()
        ax.set_position([pos.x0,.206,pos.width,pos.width*12/6.8])
        ax.set(xlim=(-4,1),xticks=range(-4,2),xlabel="Upper right entry")
    a.set(ylim=(-.5,4.5),yticks=range(5),ylabel="Lower right entry")
    a.set_aspect("equal",adjustable="box")
    b.set(ylim=(10,28),yticks=range(10,29,2),ylabel="Squared Frobenius norm")
    rows = series(data["completion"])
    def values(curve):
        return np.array([[float(Fraction(x)) for x in r[2:5]]
                         for r in rows if r[0]==curve]).T
    x,y,cost = values("boundary")
    u,v,_ = values("level")
    region = list(zip(x,y))+[(1,4.5),(-4,4.5)]
    a.add_patch(Polygon(region,closed=True,fc="#D9F1ED",ec="none",zorder=.2))
    a.text(-2.4,3.56,"Feasible set",fontsize=14.5,ha="center",va="center")
    level = dict(color=PURPLE,ls=(0,(5.1,2.3)),lw=2.0)
    support = dict(color="#596875",ls=(0,(1.5,1.65)),lw=1.8)
    square = dict(ls="",marker="s",ms=8.6,mew=1.8,color=BLUE,mfc="white",zorder=5)
    point = dict(ls="",marker="o",ms=9.4,mew=1.15,mec="white",color=RED,zorder=5)
    a.plot(x,y,color=TEAL,lw=2.25)
    a.plot(np.r_[u,-np.sqrt(7)/2],np.r_[v,-.5],**level)
    a.plot([-2.5,1],[-.5,3],**support)
    b.plot(x,cost,color=TEAL,lw=2.25)
    for ax,y0,y1 in ((a,0,1),(b,19,12)):
        ax.plot(-3,y0,**square)
        ax.plot(-1,y1,**point)
    label(a,-3,0,"(−3, 0)",-7,44)
    label(a,-1,1,"(−1, 1)",-43,59)
    label(b,-3,19,"19",46,37)
    label(b,-1,12,"12",0,55)
    keys = [Line2D([],[],label="Cost 12",**level),Line2D([],[],label="Tangent",**support),
            Line2D([],[],label="Lower entry zero",**square),Line2D([],[],label="Minimum",**point)]
    fig.legend(handles=keys,ncol=4,frameon=False,loc="center",bbox_to_anchor=(.5,.052),
               handlelength=1.7,columnspacing=.95,handletextpad=.38)
    return fig


def gainwindow(data):
    """Plot the square roots of the two budgets using a common logarithmic scale."""
    from matplotlib.patches import Polygon
    fig, panels = axes(["Equal weights", "Second column weight 25"])
    fig.set_size_inches(12,5.52)
    rows = series(data["gainwindow"])
    one = dict(color=BLUE,lw=2.2)
    many = dict(color=RED,lw=2.1,ls=(0,(5.2,2.6)))
    circle = dict(marker="o",ms=8.5,mew=1.1,mec="white",mfc=BLUE)
    square = dict(marker="s",ms=8.4,mew=1.6,mec=RED,mfc="white")
    for ax,g in zip(panels,(1,25)):
        pos = ax.get_position()
        ax.set_position([pos.x0,.265,pos.width,.590])
        ax.set_yscale("log")
        ticks = [2,3,4,6,8,12,18]
        ax.set_yticks(ticks,[str(y) for y in ticks])
        ax.yaxis.set_minor_locator(NullLocator())
        ax.set_xticks([.1,.2,.25,.3,.4,.5],["0.1","0.2","0.25","0.3","0.4","0.5"])
        ax.set(xlim=(.09,.515),ylim=(1.7,20),
               xlabel="Relaxation",ylabel="Measurement cost")
        w,low,high = np.array([[float(Fraction(r[i])) for i in (1,6,7)]
                                for r in rows if r[0]==str(g)]).T
        first,second = np.sqrt(low),np.sqrt(high)
        band = list(zip(w,first))+list(zip(w[-2::-1],second[-2::-1]))
        ax.add_patch(Polygon(band,closed=True,fc="#BDE4DE",ec="none",zorder=.2))
        ax.plot(w,first,**one)
        ax.plot(w,second,**many)
        k = 75
        ax.plot(w[k],first[k],ls="",**circle)
        ax.plot(w[k],second[k],ls="",**square)
        ax.plot(.5,2,ls="",marker="D",ms=7.5,mew=1,mec="white",color=TEAL)
        label(ax,w[k],first[k],f"{first[k]:.5f}",-50,-42)
        label(ax,w[k],second[k],f"{second[k]:g}",38,42)
        label(ax,.5,2,"2",0,42)
    key(fig,[Line2D([],[],label="One-step threshold",**one,**circle),
             Line2D([],[],label="Spectral threshold",**many,**square)])
    return fig


def switching(data):
    """Fixed and transposed updates at equal measurement weights."""
    from matplotlib.patches import Polygon
    fig, (a,b) = axes(["Error over twelve exchanges", "Critical measurement budgets"])
    fig.set_size_inches(12,5.52)
    for ax in (a,b):
        pos = ax.get_position()
        ax.set_position([pos.x0,.265,pos.width,.590])
    history = np.array(series(data["cycle"]),float)
    step,fixed,alternating = history[:,[0,5,6]].T
    w,spectral,budget = np.array(series(data["cycle_thresholds"]),float).T
    a.set_yscale("log",base=2)
    a.set_yticks([2**(-j) for j in range(7)],["1"]+[f"1/{2**j}" for j in range(1,7)])
    a.yaxis.set_minor_locator(NullLocator())
    a.set(xlim=(-.48,12.48),xticks=range(0,13,2),xlabel="Exchange count",
          ylim=(1/85,1.42),ylabel="Relative error norm")
    b.set(xlim=(.088,.512),xticks=[.1,.2,.25,.3,.4,.5],xlabel="Relaxation parameter",
          ylim=(0,43),yticks=range(0,41,8),ylabel="Squared cost")
    b.set_xticklabels(["0.1","0.2","0.25","0.3","0.4","0.5"])
    blue = dict(color=BLUE,lw=2.2)
    red = dict(color=RED,lw=2.05,ls=(0,(5.2,2.4)))
    circle = dict(marker="o",ms=6.5,mec="white",mew=.95,mfc=BLUE)
    square = dict(marker="s",ms=9.0,mfc="white",mew=1.55,mec=RED)
    # At steps zero and one the circle must remain visible within the square.
    a.plot(step,alternating,**red,**square)
    a.plot(step,fixed,**blue,**circle)
    band = list(zip(w,spectral))+list(zip(w[-2::-1],budget[-2::-1]))
    b.add_patch(Polygon(band,closed=True,fc="#dcecf5",ec="none",zorder=.2))
    b.plot(w,spectral,**blue)
    b.plot(w,budget,**red)
    j, = np.flatnonzero(w==.25)
    b.plot(w[j],spectral[j],ls="",color=BLUE,**circle)
    b.plot(w[j],budget[j],ls="",color=RED,**square)
    label(b,w[j],spectral[j],"16",51,56)
    label(b,w[j],budget[j],"12",-60,-36)
    key(fig,[Line2D([],[],label="Fixed operator",**blue,**circle),
             Line2D([],[],label="Alternating pair",**red,**square)])
    return fig


def optimal_probes(data):
    """Compare the squared margins for a square design after one partial loss."""
    from matplotlib.patches import Polygon
    fig, (a,b) = axes(["Allocation with six probes", "Dependence on dimension"])
    fig.set_size_inches(12,5.52)
    for ax in (a,b):
        pos = ax.get_position()
        ax.set_position([pos.x0+.016,.265,pos.width-.032,.590])
    samples = series(data["balance_examples"])
    grid = [int(r[0]) for r in samples]
    gains = [float(r[12]) for r in samples]
    losses = [float(100*(1-n*(9*n+1)//2*Fraction(r[4]))) for n,r in zip(grid,samples)]
    j = grid.index(6)
    ref = Fraction(samples[j][10])
    # Subtract in rational arithmetic before converting the small gain to float.
    view = [(float(r[0]),float(100*(Fraction(r[5])/ref-1)))
            for r in series(data["near_peak"]) if Fraction(r[0])>=Fraction(9985,10000)]
    xs,ys = zip(*view)
    x,y = max(view,key=lambda pair:pair[1])
    blue = dict(color=BLUE,lw=2.25)
    red = dict(color=RED,lw=2.05,ls=(0,(5.2,2.4)))
    point = dict(marker="o",color=BLUE,mec="white",mew=1,zorder=6,ls="")
    square = dict(marker="s",color=RED,mfc="white",zorder=5,ls="")
    a.set(xlim=(.99842,1.00008),ylim=(-.010,.020),
          xlabel="Allocation ratio",ylabel="Relative margin change")
    a.set_xticks([.9985,.999,.9995,1],["0.9985","0.9990","0.9995","1.0000"])
    a.set_yticks([-.010,-.005,0,.005,.010,.015,.020],
                 ["−0.010","−0.005","0","0.005","0.010","0.015","0.020"])
    a.axhline(0,color="#758593",lw=1.05,zorder=1)
    zero = xs[0]-ys[0]*(xs[1]-xs[0])/(ys[1]-ys[0])
    region = [(zero,0)]+view[1:]
    a.add_patch(Polygon(region,closed=True,fc="#e0eef7",ec="none",zorder=.3))
    a.plot(xs,ys,**blue)
    a.plot(1,0,ms=8.3,ls="",marker="o",color=BLUE,mfc="white",mew=1.75)
    a.plot(x,y,ms=9.2,**point)
    label(a,x,y,f"Peak at {x:.6f}",83,18)
    label(a,1,0,"Equal retained strengths",-83,-55)
    b.set_xscale("log",base=2)
    b.set_yscale("log")
    b.set(xlim=(1.73,73),ylim=(5e-6,1),xlabel="Dimension",ylabel="Relative change")
    ticks = [2,3,4,6,8,12,16,32,64]
    b.set_xticks(ticks,[str(i) for i in ticks])
    b.set_yticks([10**(-i) for i in range(6)],["1","10⁻¹","10⁻²","10⁻³","10⁻⁴","10⁻⁵"])
    b.xaxis.set_minor_locator(NullLocator())
    b.yaxis.set_minor_locator(NullLocator())
    b.plot(grid,gains,**blue)
    b.plot(grid,losses,**red)
    for n,gain,loss in zip(grid,gains,losses):
        size = 3.5 if n==2 else 8.4 if n==6 else 6.5
        b.plot(n,gain,ms=size+1,**point)
        b.plot(n,loss,ms=size,mew=1.05 if n==2 else 1.6,**square)
    label(b,6,gains[j],f"{gains[j]:.6f}%",-53,-38)
    label(b,6,losses[j],f"{losses[j]:.6f}%",65,24)
    key(fig,[Line2D([],[],**blue,marker="o",ms=8,mec="white",mew=1,
                    label="One-step margin change"),
             Line2D([],[],**red,marker="s",ms=6.6,mfc="white",mew=1.6,
                    label="Spectral margin loss")])
    return fig


def exchange_envelope(data):
    """Sharp amplification under independent choices at successive exchanges."""
    fig, (a,b) = axes(["Maximum gain in one exchange", "Maximum gain after repeated exchanges"])
    fig.set_size_inches(12,5.52)
    for ax in (a,b):
        pos = ax.get_position()
        ax.set_position([pos.x0,.265,pos.width,.590])
    rows = series(data["exchange-envelope"])
    budget,gain = np.array([(r[1],r[-1]) for r in rows if r[0]=="single"],float).T
    a.set(xlim=(-.55,16.55),ylim=(.43,1.16),xticks=[0,1,4,8,12,16],
          yticks=[.5,.6,.7,.8,.9,1,1.1],xlabel="Measurement budget",ylabel="One-step gain")
    b.set_yscale("log",base=2)
    b.set_yticks([.25,.5,1,2,4],["1/4","1/2","1","2","4"])
    b.yaxis.set_minor_locator(NullLocator())
    b.set(xlim=(-.48,12.48),ylim=(.25,4),xticks=range(0,13,2),
          xlabel="Exchange count",ylabel="Cumulative gain")
    guide = dict(color="#758593",lw=1.0,ls=(0,(3.4,2.5)))
    a.plot([1,1],[.43,.75],**guide)
    a.plot([-.55,12],[1,1],**guide)
    a.plot(budget,gain,color=INK,lw=2.35)
    a.plot(1,.75,ls="",marker="o",ms=8.2,mec=INK,mfc="white",mew=1.7)
    label(a,1,.75,"0.75",43,-62)
    label(a,12,1,"1",32,-45)
    keys = []
    for level,color,marker,style in ((8,BLUE,"o","-"),(12,TEAL,"s",(0,(5.1,2.6))),
                                     (16,RED,"D",(0,(6.5,2,1.5,2)))):
        step,total = np.array([(r[2],r[-1]) for r in rows if r[0]=="powers"
                               and int(r[1])==level],float).T
        marks = dict(color=color,marker=marker,ms=7.7,mec="white",mew=.9)
        i, = np.flatnonzero(budget==level)
        a.plot(level,gain[i],ls="",**marks)
        b.plot(step,total,lw=2.13,ls=style,markevery=(1,1),**marks)
        keys.append(Line2D([],[],label=f"Budget {level}",lw=2.13,ls=style,**marks))
    b.plot(0,1,ls="",marker="o",color=INK,ms=7.6,mec="white",mew=.9)
    key(fig,keys)
    return fig


def optimal_exchange(data):
    """Optimal and quarter relaxation for the same observation budget."""
    fig, (a,b) = axes(["Relaxation by budget", "Minimum and quarter-step gains"])
    fig.set_size_inches(12,5.52)
    budgets,w,best,quarter = np.array(series(data["optimal-exchange"]),float).T
    blue = dict(color=BLUE,lw=2.3)
    red = dict(color=RED,lw=2.05,ls=(0,(5.2,2.4)))
    circle = dict(marker="o",ms=8.3,mew=1,mec="white",mfc=BLUE)
    square = dict(marker="s",ms=7.8,mew=1.65,mec=RED,mfc="white")
    knot = np.flatnonzero(w==.5)[-1]
    j, = np.flatnonzero(budgets==12)
    for ax,variable,fixed in ((a,w,np.full_like(w,.25)),(b,best,quarter)):
        pos = ax.get_position()
        ax.set_position([pos.x0,.265,pos.width,.590])
        ax.set(xlim=(-.65,24.65),xticks=range(0,25,4),xlabel="Measurement budget")
        ax.plot(budgets,variable,**blue)
        ax.plot(budgets,fixed,**red)
        ax.plot(12,variable[j],ls="",color=BLUE,**circle)
        ax.plot(12,fixed[j],ls="",color=RED,**square)
    a.set(ylim=(0,.56),yticks=np.arange(6)/10,ylabel="Relaxation parameter")
    b.set(ylim=(-.055,1.35),ylabel="One-step gain")
    b.set_yticks([0,.25,.5,.75,1,1.25],["0","0.25","0.50","0.75","1","1.25"])
    a.plot(budgets[knot],.5,ls="",marker="D",ms=8.5,mec="white",color=TEAL)
    label(a,budgets[knot],.5,f"{budgets[knot]:.5f}",62,-20)
    label(a,12,w[j],f"{w[j]:.5f}",29,-36)
    label(b,12,best[j],f"{best[j]:.5f}",47,-43)
    label(b,12,quarter[j],"1",-47,21)
    key(fig,[Line2D([],[],label="Optimal relaxation",**blue,**circle),
             Line2D([],[],label="Quarter step",**red,**square)])
    return fig


def probe_chord(data):
    """Resolve the small deviation from the chord in its own panel."""
    from matplotlib.patches import Polygon
    fig, (a,b) = axes(["Frontier for six probes", "Deviation from linear interpolation"])
    fig.set_size_inches(12,5.52)
    rows = [tuple(map(Fraction,r)) for r in series(data["probe-chord"])]
    spectral,margin,gap = np.array([(float(s),float((l+h)/2),float(10**9*(d+e)/2))
                                   for _,_,s,l,h,d,e in rows]).T
    ticks = [.21795,.21801,.21807,.21813,.21819]
    for ax in (a,b):
        pos = ax.get_position()
        ax.set_position([pos.x0+.030,.265,pos.width-.060,.590])
        ax.set(xlim=(.21794,.21820),xlabel="Spectral margin")
        ax.set_xticks(ticks,[f"{x:.5f}" for x in ticks])
    a.set(ylim=(.093695,.093712),ylabel="Contraction margin")
    ticks = [.093696,.093700,.093704,.093708,.093712]
    a.set_yticks(ticks,[f"{x:.6f}" for x in ticks])
    b.set(ylim=(-.055,1.055),ylabel="Excess over chord")
    b.set_yticks(np.arange(6)/5,["0","0.2","0.4","0.6","0.8","1"])
    # The chord would be indistinguishable from the frontier at print size.
    # In the right panel its ordinate is exactly zero throughout.
    a.plot(spectral,margin,color=BLUE,lw=2.25)
    b.add_patch(Polygon(list(zip(spectral,gap)),closed=True,fc="#e2eff5",ec="none",zorder=.3))
    b.plot(spectral,gap,color=BLUE,lw=2.25)
    b.plot(spectral[[0,-1]],[0,0],color=INK,lw=1.25,ls=(0,(4,3)))
    keys = []
    for i,marker,color,name in ((0,"o",TEAL,"Near crossing"),(50,"D",RED,"Midpoint"),
                               (100,"s",PURPLE,"Equal retention")):
        style = dict(ls="",marker=marker,mfc=color,ms=9.5,mec="white",mew=1.05)
        a.plot(spectral[i],margin[i],**style)
        b.plot(spectral[i],gap[i],**style)
        keys.append(Line2D([],[],label=name,**style))
    label(b,spectral[50],gap[50],f"{gap[50]:.5f}",0,-64)
    key(fig,keys)
    return fig


def weighted_switch(data):
    """Compare the stability boundary with one trajectory inside the stable range."""
    fig, (a,b) = axes(["Uniform decay under switching", "Growth in the first exchange"])
    fig.set_size_inches(12,5.52)
    for ax in (a,b):
        pos = ax.get_position()
        ax.set_position([pos.x0,.265,pos.width,.590])
    rows = series(data["weighted-switch"])
    t,budget,weight,needed = np.array([[float(Fraction(v)) for v in r[1:5]]
                                for r in rows if r[0]=="range"]).T
    a.set_yscale("log",base=10)
    a.set_yticks([1,4,10,40,100,400,1000,4000],["1","4","10","40","100","400","1000","4000"])
    a.yaxis.set_minor_locator(NullLocator())
    a.set(xlim=(-.1,4.1),ylim=(.8,4200),xticks=range(5),
          xlabel="Relaxation shift",ylabel="Parameter value")
    keys = []
    j, = np.flatnonzero(t==2)
    for curve,col,style,marker,name,dx,dy in [
            (budget,BLUE,"-","o","Critical budget",-24,12),
            (weight,RED,(0,(5.2,2.5)),"s","Sufficient weight",-19,35),
            (needed,"#926417",(0,(2.0,1.6)),"^","Necessary weight",22,-36)]:
        line = dict(color=col,ls=style,lw=2.3)
        a.plot(t,curve,**line)
        a.plot(t[j],curve[j],ls="",color=col,marker=marker,ms=8.6,mec="white",mew=1)
        label(a,t[j],curve[j],f"{curve[j]:.0f}",dx,dy)
        keys.append(Line2D([],[],label=name,**line))

    n,normal,energy,bound = np.array([[float(Fraction(r[i])) for i in (5,8,9,10)]
                                       for r in rows if r[0]=="orbit"]).T
    b.set(xlim=(-.18,5.18),ylim=(-.075,1.30),xticks=range(6),
          xlabel="Exchange count",ylabel="Normalized squared norm")
    b.set_yticks([0,.2,.4,.6,.8,1,1.2],["0","0.2","0.4","0.6","0.8","1","1.2"])
    for vals,col,style,marker,name,size in [
            (normal,TEAL,"-","o","Euclidean",8.2),
            (energy,PURPLE,(0,(5,2,1.4,2)),"s","Weighted",6.5),
            (bound,INK,(0,(3.8,2.3)),"D","Energy bound",6.7)]:
        line = dict(color=col,marker=marker,ls=style,lw=2.05,ms=size,mec="white",mew=.85)
        b.plot(n,vals,markevery=(1,1),**line)
        keys.append(Line2D([],[],label=name,**line))
    b.plot(0,1,ls="",marker="o",color=INK,ms=7.6,mec="white",mew=.9)
    label(b,1,normal[1],"17/16",43,19)
    label(b,1,energy[1],"9/80",27,25)
    key(fig,keys)
    return fig


def varied_exchanges(data):
    """Attained product histories and the response to a single disclosed matrix."""
    fig, (a,b) = axes(["Alternating budgets", "One matrix for all weights"])
    fig.set_size_inches(12,5.52)
    for ax in (a,b):
        pos = ax.get_position()
        ax.set_position([pos.x0,.265,pos.width,.590])
    table = series(data["varied-exchanges"])
    a.set_yscale("log",base=10)
    a.set_yticks([.01,.03,.1,.3,1],["0.01","0.03","0.1","0.3","1"])
    a.yaxis.set_minor_locator(NullLocator())
    a.set(xlim=(-.4,12.5),ylim=(.007,1.6),xticks=range(0,13,2),
          xlabel="Exchange count",ylabel="Cumulative gain")
    keys = []
    for code,name,col,marker,style,size in [
            ("half","Half step",RED,"s",(0,(5,2)),8.3),
            ("quarter","Quarter step",BLUE,"D",(0,(5.5,2,1.5,2)),7.6),
            ("optimal","Optimal weights",TEAL,"o","-",7.1)]:
        k,gain = np.array([(r[2],r[13]) for r in table if r[1]==code],float).T
        marks = dict(color=col,marker=marker,ls=style,lw=2.05,ms=size,mec="white",mew=.9)
        a.plot(k,gain,markevery=(1,1),**marks)
        keys.append(Line2D([],[],label=name,**marks))
    a.plot(0,1,ls="",marker="o",color=INK,ms=7.6,mec="white",mew=.9)
    label(a,12,gain[-1],f"{gain[-1]:.5f}",-9,50)
    w,excess,lower = np.array([(r[4],r[14],r[15]) for r in table if r[0]=="response"],float).T
    b.set(xlim=(-.012,.516),ylim=(-.08,1.66),xticks=np.arange(6)/10,
          yticks=np.arange(5)*.4,xlabel="Relaxation weight",ylabel="Excess squared gain")
    for vals,col,style,name in [(excess,PURPLE,"-","Sharp penalty"),
                                (lower,INK,(0,(4,2.5)),"Unit penalty")]:
        line = dict(color=col,ls=style,lw=2.4)
        b.plot(w,vals,**line)
        keys.append(Line2D([],[],label=name,**line))
    j = int(np.argmin(excess))
    b.plot(w[j],0,ls="",color=TEAL,marker="o",ms=8.6,mec="white",mew=.95)
    label(b,w[j],0,f"{w[j]:.5f}",11,76)
    key(fig,keys)
    return fig


def redundant_frame(data):
    """Compare single losses in equal and unequal planar tight frames."""
    fig, (a,b) = axes(["Equal probe energies", "Fixed partial loss"])
    fig.set_size_inches(12,5.52)
    rows = series(data["redundant-frame"])
    blue = dict(color=BLUE,lw=2.25)
    red = dict(color=RED,lw=2.2,ls=(0,(5.1,2.5)))
    diamond = dict(ls="",marker="D",ms=8.1,mec="white",mew=.9,mfc=TEAL)
    for ax,panel,title,col in ((a,"loss","Fraction of energy lost",1),
                               (b,"allocation","Energy in the first pair",2)):
        pos = ax.get_position()
        ax.set_position([pos.x0,.265,pos.width,.59])
        x,m,s = np.array([(float(Fraction(r[col])),float(Fraction(r[7])),float(Fraction(r[10])))
                          for r in rows if r[0]==panel]).T
        ax.set(xlim=(-.04,1.04),ylim=(0,8.55),yticks=[0,2,4,6,8],xlabel=title,
               ylabel="Squared failure cost")
        ax.set_xticks([0,.25,.5,.75,1],["0","0.25","0.50","0.75","1"])
        ax.plot(x,m,**blue)
        ax.plot(x,s,**red)
        j = 100 if panel=="loss" else 70
        ax.plot(x[j],m[j],ls="",marker="o",mfc=BLUE,mec="white",mew=1,ms=8.5)
        ax.plot(x[j],s[j],ls="",marker="s",mfc="white",mec=RED,mew=1.7,ms=7.8)
        if panel=="loss":
            label(ax,x[j],m[j],f"{m[j]:.4f}",-28,-45)
            label(ax,x[j],s[j],f"{s[j]:.4f}",19,33)
        else:
            ax.plot(x[[20,120]],s[[20,120]],**diamond)
            label(ax,x[20],s[20],"1/7",-9,40)
            label(ax,x[120],s[120],"6/7",9,40)
    key(fig,[Line2D([],[],label="Contraction margin",**blue),
             Line2D([],[],label="Spectral margin",**red),
             Line2D([],[],label="Spectral branch change",**diamond)])
    return fig


PLATES = (("envelope",envelope), ("patches",patches), ("saddle",saddle),
          ("conductance",conductance), ("blocks",blocks), ("price",price), ("deluxe",deluxe), ("links",links), ("gap",gap),
          ("bounded",bounded), ("excess",excess), ("layer",layer), ("finite",finite),
          ("phase",phase), ("primal",primal), ("fan",fan), ("mixed",mixed), ("sharp",sharp), ("contact",contact), ("tilt",tilt), ("blocktest",blocktest),
          ("retention",retention), ("allocation",allocation), ("direction",direction), ("frontier",frontier),
          ("switches",switches), ("corners",corners), ("step",step), ("passive",passive),
          ("allowance",allowance), ("nested",nested), ("oblique",oblique), ("spectral",spectral),
          ("spectral_cap",spectral_cap), ("completion",completion), ("gainwindow",gainwindow),
          ("switching",switching), ("optimal-probes",optimal_probes),
          ("exchange-envelope",exchange_envelope), ("optimal-exchange",optimal_exchange),
          ("probe-chord",probe_chord), ("weighted-switch",weighted_switch),
          ("varied-exchanges",varied_exchanges), ("redundant-frame",redundant_frame))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preview", type=Path)
    opt = parser.parse_args()
    data = tables()
    for stem, rows in data.items():
        if (HERE/data_name(stem)).read_text("utf8") != rows:
            raise ValueError("Recompute "+data_name(stem))
    configure()
    plt.rcParams.update({"axes.labelweight":"bold", "mathtext.fontset":"stix"})
    files = ["scaling.py", "attenuation.py", "balance.py", "draw_scaling.py",
             "scaling.pdf", *(data_name(k) for k in data)]
    with PdfPages(HERE/"scaling.pdf",metadata={"CreationDate":None,"ModDate":None,
                  "Title":"BDDC weights, displacement probes and inexact interface solves"}) as book:
        for stem, make in PLATES:
            fig = make(data)
            for t in fig.texts:
                if abs(t.get_position()[1]-.938) < .00001:
                    t.set_fontweight("bold")
            arrange(fig, 72 + [k for k, _ in PLATES].index(stem))
            book.savefig(fig)
            dest = HERE/(stem+".svg")
            fig.savefig(dest,metadata=metadata(fig))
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
