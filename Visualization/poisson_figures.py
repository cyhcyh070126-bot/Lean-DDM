"""Recompute the eight common-mesh figures from the proof companion.

Run python Visualization/poisson_figures.py from the repository root for
the numerical and layout checks. Use --out DIR for high-resolution PNGs,
--pdf to add an eight-page print edition, or --check-pixels to compare the PNG exports.
"""
import argparse
from collections import defaultdict
from pathlib import Path
import io

import trace_figures as tf
import matplotlib.pyplot as plt
from matplotlib.colors import LogNorm, Normalize
from matplotlib.ticker import NullLocator
from matplotlib.tri import Triangulation
import numpy as np
from numpy.linalg import norm, solve
from scipy.sparse.linalg import splu

fe = tf.fe
M = fe.M
A, B = M+2, M-2
METHOD = ("Schwarz", "DN", "Robin")
LAB = ("Overlapping Schwarz", "Dirichlet–Neumann", "Robin–Robin")
COL = ("#772e91", tf.BLUE, tf.GREEN)
MARK = ("o", "s", "^")
FIELD = Normalize(0, 1.2)
TOL = 1e-8
assert M == 32


def factors(m, w, modes):
    gamma = 2*np.arcsinh(np.sin(np.pi*modes/(2*m)))
    s = np.sinh(gamma)/np.tanh(m*gamma)
    ratio = np.sinh((m-w)*gamma)/np.sinh((m+w)*gamma)
    return gamma, ratio, np.array([ratio**2, .5+0*modes, ((2.5/m-s)/(2.5/m+s))**2])


def check_modes():
    """Recompute each recorded extremum independently of the sparse solves."""
    groups = defaultdict(list)
    for row in tf.records("assets/readme/poisson.csv"):
        m = int(row["cells_per_unit"])
        key = (m, row["solution"], row["method"], row["overlap_rule"])
        groups[key].append(row)
    assert len(groups) == 19 and sum(map(len, groups.values())) == 714
    for (m, problem, method, rule), rows in groups.items():
        w = 1 if rule == "two_cells" else m//16
        x = np.arange(2*m+1)[:, None]
        y = np.arange(m+1)/m
        rough = problem == "mode15"
        terms = [(1,1,1.), (1,2,.22), (2,1,.16)]
        if rough:
            terms.append((1,15,.001))
        exact = np.zeros((2*m+1, m+1))
        ref = np.zeros_like(exact)
        for i,j,c in terms:
            a,b = i*np.pi/2, j*np.pi
            field = c*np.sin(a*x/m)*np.sin(b*y)
            exact += field
            ref += field*(a*a+b*b)/(4*m*m*(np.sin(a/(2*m))**2+np.sin(b/(2*m))**2))
        modes = np.array([1,2,15] if rough else [1,2])
        V = np.sin(np.pi*modes[:, None]*y)
        gamma,q,rates = factors(m,w,modes)
        overlap = method == "Schwarz"
        if overlap:
            weight = np.clip((m+w-x)/(2*w),0,1)
            lift = (weight*np.sinh(x*gamma)+(1-weight)*q*np.sinh((2*m-x)*gamma))
            lift /= np.sinh((m+w)*gamma)
        else:
            lift = np.sinh(np.minimum(x,2*m-x)*gamma)/np.sinh(m*gamma)
        coeff = (2/m)*V @ ref[m+w if overlap else m]
        errors = []
        for k,row in enumerate(rows,1):
            assert int(row["sweep"]) == k
            assert float(row["physical_overlap"]) == (2*w/m if overlap else 0)
            amp = coeff*rates[METHOD.index(method)]**(k-int(overlap))
            # Only the nonzero horizontal and vertical amplitudes enter here.
            errors.append(np.max(np.abs((lift*amp) @ V)))
        np.testing.assert_allclose([float(r["max_discretization_error"]) for r in rows],
                                   np.max(abs(exact-ref)), atol=3e-12, rtol=1e-10)
        np.testing.assert_allclose([float(r["max_iteration_error"]) for r in rows],
                                   errors, atol=3e-12, rtol=1e-10)
        assert min(errors[:-1]) > TOL >= errors[-1]
    return groups


def solve_mesh(records):
    """Compare assembled full fields, trace iterations and modal trace ratios."""
    mesh, cut, ref, learned = tf.recover()
    K, ids = fe.assemble(2*M)
    D, _, _, cases = fe.reference()
    g, z = cases["original"]
    x,y = mesh.x,mesh.y
    load = sum(c*(a*a+b*b)*np.sin(a*x)*np.sin(b*y)/M**2
               for a,b,c in [(np.pi/2,np.pi,1.), (np.pi/2,2*np.pi,.22), (np.pi,np.pi,.16)])
    assert len(cut) == 31 and len(mesh.triangles) == 4096
    np.testing.assert_allclose(ref[cut], z, rtol=0, atol=1e-13)

    def local(lo, hi, side):
        inside = ids[lo+1:hi,1:-1].ravel()
        strip = ids[lo:hi+1].ravel()
        edge = ids[side,1:-1]
        lu = splu(K[inside][:,inside])
        coupling = K[inside][:,edge]

        def apply(t):
            u = np.zeros_like(x)
            u[edge] = t
            u[inside] = lu.solve(load[inside]-coupling@t)
            assert np.max(abs((K@u-load)[inside])) < 2e-13
            return u[strip].reshape(hi+1-lo,M+1)
        return apply

    left, right = local(0,A,A), local(B,2*M,B)
    half1, half2 = local(0,M,M), local(M,2*M,M)
    mix = np.clip((A-np.arange(2*M+1)[:,None])/(A-B),0,1)
    weight = 2.5/M*np.eye(M-1)
    fields, local_pairs, traces, predicted, measured = {}, {}, {}, {}, {}
    modes = np.array([1,2])
    _,_,rate = factors(M,2,modes)
    V = np.sin(np.pi*modes[:,None]*np.arange(1,M)/M)
    for i,name in enumerate(METHOD):
        records_i = records[M,"smooth",name,"fixed" if i==0 else ""]
        target = ref[ids[A if i==0 else M,1:-1]]
        coeff = 2/M*V@target
        np.testing.assert_allclose(coeff@V, target, atol=2e-13, rtol=0)
        trace = np.zeros(M-1)
        traces[i] = [trace.copy()]
        predicted[i], measured[i] = [], []
        for k,row in enumerate(records_i,1):
            if i==0:
                a = left(trace)
                b = right(a[B,1:-1])
                trace = b[A-B,1:-1]
                local_pairs[k] = a,b
                u = np.zeros((2*M+1,M+1))
                u[:A+1] += mix[:A+1]*a
                u[B:] += (1-mix[B:])*b
            else:
                if i==1:
                    trace = trace+.25*solve(D, g-2*D@trace)
                else:
                    mid = solve(D+weight, g+(weight-D)@trace)
                    trace = solve(D+weight, g+(weight-D)@mid)
                u = np.vstack([half1(trace),half2(trace)[1:]])
                np.testing.assert_allclose((K@u.ravel()-load)[cut], 2*D@trace-g, atol=3e-13)
            fields[i,k] = u.ravel()
            traces[i].append(trace.copy())
            predicted[i].append(norm(coeff*rate[i]**k)/norm(coeff))
            measured[i].append(norm(trace-target)/norm(target))
            np.testing.assert_allclose(np.max(abs(u.ravel()-ref)), float(row["max_iteration_error"]),
                                       atol=3e-13, rtol=1e-10)
        np.testing.assert_allclose(predicted[i], measured[i], rtol=0, atol=2e-13)
    assert [len(t) for t in measured.values()] == [24,27,11]
    return mesh, ref, learned, D, g, fields, local_pairs, traces, predicted, measured


def decisions():
    """Refit all five predictors, check 504 rows and recover seed 617 decisions."""
    saved = {(r["method"], r["seed"], int(r["update"])):r
             for r in tf.records("assets/readme/matched.csv")}
    assert len(saved)==504
    sample = {m:[r for (name, seed, _),r in saved.items() if m==name and seed in ("","617")]
              for m in ("FE-FE","direct","guarded")}
    D,modal,F,cases = fe.reference()
    g,z = cases["original"]
    ratio = []
    for seed in fe.SEEDS:
        pred,_,_,_ = fe.fit(seed, modal, F)
        for method in sample:
            if method=="FE-FE" and seed!=617:
                continue
            hist = fe.trial(D,g,z,pred,method)
            fe.check_original(method, "" if method=="FE-FE" else seed, hist, saved)
            if seed!=617 or method!="guarded":
                continue
            def dual(r):
                return np.sqrt(r@solve(D,r))
            t = np.zeros(M-1)
            for k,entry in enumerate(hist[:-1]):
                r = 2*D@t-g
                d = pred(t)-D@t
                ratio.append(dual(d)/dual(r+d))
                use = ratio[-1] <= .25
                assert use == (entry[5]=="network") == (k<5)
                t -= .25*solve(D,r+d if use else r)
    assert not saved and len(ratio)==29
    return sample,np.asarray(ratio)

def label(ax,i,name=""):
    tf.title(ax,chr(97+i),name,height=20)


def surface(ax,mesh,data,scale=FIELD,cmap="viridis",detail=False):
    assert np.isfinite(data).all() and min(data)>=-1e-12 and max(data)<=scale.vmax
    values = np.maximum(data,scale.vmin)
    levels = (np.geomspace if isinstance(scale,LogNorm) else np.linspace)(scale.vmin, scale.vmax, 257)
    ax.set_rasterization_zorder(0)
    ax.tricontourf(mesh,values,levels=levels,cmap=cmap,norm=scale,antialiased=False,zorder=-1)
    ax.set(aspect="equal",xlim=(min(mesh.x),max(mesh.x)),ylim=(0,1),yticks=[0,.5,1])
    if not detail:
        ax.set_xticks([0,.5,1,1.5,2])


def bar(fig,rect,scale,name,ticks,cmap="viridis"):
    cax = fig.add_axes(rect)
    cb = fig.colorbar(tf.mpl.cm.ScalarMappable(norm=scale,cmap=cmap),cax=cax,
                      orientation="horizontal",ticks=ticks)
    cb.ax.xaxis.set_minor_locator(NullLocator())
    cb.set_label(name,labelpad=3)


def common_bar(fig):
    bar(fig,[.24,.112,.52,.019],FIELD,"Field value",[0,.3,.6,.9,1.2])


def reference(mesh,ref):
    fig,grid = plt.subplots(2,2,figsize=(11.5,7.6))
    fig.subplots_adjust(.064,.19,.98,.935,wspace=.22,hspace=.5)
    a,b,c,d = grid.flat
    for i,(ax,t) in enumerate(zip(grid.flat,["Cuts and overlap","Full triangular mesh",
                                         "Global FE solution","Element flux magnitude"])):
        label(ax,i,t)
        ax.set(aspect="equal",xlim=(0,2),ylim=(0,1),xticks=[0,.5,1,1.5,2],yticks=[0,.5,1])
        if i%2==0:
            ax.set_ylabel("$y$")
    for lo,hi,color in [(0,B/M,"#d6eeeb"),(B/M,A/M,"#ffda91"),(A/M,2,"#ece3f5")]:
        a.axvspan(lo,hi,facecolor=color)
    for pos in [B/M,A/M]:
        a.axvline(pos,color="#9e5b0a",lw=1)
    a.axvline(1,color=tf.INK,ls="--",lw=1)
    a.text(.43,.48,r"$\Omega_L$",fontsize=21,ha="center",color=tf.GREEN)
    a.text(1.56,.48,r"$\Omega_R$",fontsize=21,ha="center",color=COL[0])
    a.text(.2,.8,r"$u=0$ on $\partial\Omega$")
    a.text(1.3,.15,r"$-\Delta u=f$")
    b.triplot(mesh,lw=.34,color="#687f98",rasterized=True)
    b.axvline(1,color=tf.RUST,lw=1.6)
    surface(c,mesh,ref)
    gradients = mesh.calculate_plane_coefficients(ref)[:,:2]
    flux = norm(gradients,axis=1)
    assert min(flux)>=0 and max(flux)<5
    scale = Normalize(0,5)
    d.tripcolor(mesh,facecolors=flux,cmap="magma",norm=scale,shading="flat",rasterized=True)
    bar(fig,[.094,.114,.35,.017],FIELD,r"Field value",[0,.3,.6,.9,1.2])
    bar(fig,[.60,.114,.35,.017],scale,r"Flux magnitude",range(6),"magma")
    return fig


METHODS = ("Schwarz", "Dirichlet–Neumann", "Robin–Robin")
SWEEPS = (24, 27, 11)


def grid9():
    fig,grid = plt.subplots(3,3,figsize=(12.3,9.08))
    fig.subplots_adjust(.094,.193,.985,.927,wspace=.28,hspace=.63)
    return fig,grid


def comparison(mesh,ref,arrays,neural=False):
    fig,grid = grid9()
    err = LogNorm(1e-10,.1) if neural else Normalize(0,10)
    for i,values in enumerate(arrays):
        row_label = tf.METHODS[i] if neural else ("Schwarz", "D–N", "Robin–Robin")[i]
        grid[i,0].set_ylabel(row_label,labelpad=8)
        k = 27 if neural else SWEEPS[i]
        delta = abs(values-ref)
        titles = ["Global FE",f"After {k} updates" if neural else f"After {k} sweeps","Absolute error"]
        for j,ax in enumerate(grid[i]):
            label(ax,3*i+j,titles[j] if i==0 or j==1 else "")
            if j<2:
                surface(ax,mesh,(ref,values)[j])
            else:
                surface(ax,mesh,delta if neural else delta*1e9,err,"magma")
    bar(fig,[.168,.10,.422,.017],FIELD,"Field value",[0,.3,.6,.9,1.2])
    ticks = [1e-10,1e-7,1e-4,.1] if neural else range(0,11,2)
    desc = "Absolute error"
    bar(fig,[.746,.10,.211,.017],err,desc,ticks,"magma")
    return fig


def narrow_comparison(mesh, ref, arrays):
    """Pair the two fields on phones and place the error below them, next to both scales."""
    width, step = 7.2, 5.55
    height = step*len(METHODS)
    fig = plt.figure(figsize=(width, height))
    err = Normalize(0, 10)
    for i, (method, k, values) in enumerate(zip(METHODS, SWEEPS, arrays, strict=True)):
        top = step*i
        fig.text(.5, 1-(top+.26)/height, method, ha="center", va="center",
                 fontsize=18, weight="bold")
        for j, (x, offset, title, data) in enumerate([
                (.093, 1.11, "Global FE", ref),
                (.595, 1.11, f"After {k} sweeps", values),
                (.093, 3.55, "Absolute error", abs(values-ref)*1e9)]):
            h = .365*width/2
            ax = fig.add_axes([x, 1-(top+offset+h)/height, .365, h/height])
            label(ax, 3*i+j, title)
            if j == 2:
                surface(ax, mesh, data, err, "magma")
            else:
                surface(ax, mesh, data)
        bar(fig, [.595, 1-(top+3.33)/height, .365, .10/height],
            FIELD, "Field value", [0, .3, .6, .9, 1.2])
        bar(fig, [.595, 1-(top+4.58)/height, .365, .10/height],
            err, "Absolute error", range(0, 11, 2), "magma")
    return fig


def strip(lo,hi):
    ids = np.arange((hi-lo+1)*(M+1)).reshape(-1,M+1)
    x,y = np.meshgrid(np.arange(lo,hi+1)/M,np.arange(M+1)/M,indexing="ij")
    a,b,c,d = [v.ravel() for v in (ids[:-1,:-1],ids[1:,:-1],ids[1:,1:],ids[:-1,1:])]
    return Triangulation(x.ravel(),y.ravel(),np.vstack([np.c_[a,b,c],np.c_[a,c,d]]))


def schwarz(mesh,local_pairs,fields):
    fig,grid = plt.subplots(3,3,figsize=(11.4,10.8),gridspec_kw={"height_ratios":[1,1,.73]})
    fig.subplots_adjust(.101,.178,.984,.948,wspace=.31,hspace=.48)
    for col,k in enumerate([1,4,24]):
        for row,ax in enumerate(grid[:,col]):
            label(ax,3*row+col,f"Sweep {k}" if row==0 else "")
            if row<2:
                side = strip(0,A) if row==0 else strip(B,2*M)
                surface(ax,side,local_pairs[k][row].ravel(),detail=True)
                ax.set_xticks([0,.5,1] if row==0 else [1,1.5,2])
                ax.axvline((B if row==0 else A)/M,color="white",ls="--",lw=1.3)
            else:
                surface(ax,mesh,fields[0,k])
                for cut in [A/M,B/M]:
                    ax.axvline(cut,color="white",ls="--",lw=1)
            if col==0:
                ax.set_ylabel(["Left","Right","Reconstructed"][row],labelpad=8)
    common_bar(fig)
    return fig


def style(ax,x,y,log=False):
    ax.set(xlabel=x,ylabel=y)
    ax.spines[["top","right"]].set_visible(False)
    ax.grid(axis="y",color=tf.GRID,lw=.68)
    ax.set_axisbelow(True)
    if log:
        ax.set_yscale("log")
        ax.yaxis.set_minor_locator(NullLocator())


def series(ax,x,y,i,name=None,every=1):
    ax.plot(x,y,color=COL[i],marker=MARK[i],ms=5.6,markevery=every,mfc="white",mew=1.25,
            lw=1.85,label=name or LAB[i])


def legend(fig,ax,n=3,bottom=.012):
    fig.legend(*ax.get_legend_handles_labels(),ncol=n,frameon=False,loc="lower center",
               bbox_to_anchor=(.52,bottom),columnspacing=2.4,handlelength=2.25)


def transmission(mesh,D,g,fields,traces):
    fig,grid = plt.subplots(2,2,figsize=(11.5,7.95))
    fig.subplots_adjust(.089,.172,.969,.926,wspace=.28,hspace=.68)
    a,b,c,d = grid.flat
    for i,(ax,k) in enumerate([(a,1),(b,27)]):
        surface(ax,mesh,fields[1,k])
        label(ax,i,"After 1 update" if k==1 else "After 27 updates")
        ax.axvline(1,color="white",ls="--",lw=1.15)
    bar(fig,[.34,.578,.375,.013],FIELD,"Field value",[0,.3,.6,.9,1.2])
    for i,(ax,t,y) in enumerate([(c,"Interface trace","Trace value"),
                                  (d,"Reaction imbalance","Scaled imbalance")]):
        label(ax,i+2,t)
        style(ax,"Interface coordinate",y)
        for j,k in enumerate([0,1,4,27]):
            tr = traces[1][k]
            yy = np.r_[0,tr,0] if ax is c else (g-2*D@tr)*M
            xx = np.arange(M+1)/M if ax is c else np.arange(1,M)/M
            ax.plot(xx,yy,label=f"$k={k}$",lw=1.85,mfc="white",mew=1.25,ms=5.5,
                    markevery=(j,6),marker="os^D"[j],color=[COL[0],tf.RUST,tf.BLUE,tf.GREEN][j])
        ax.set(xlim=(-.012,1.012),xticks=np.linspace(0,1,5))
    legend(fig,c,4,0)
    return fig

def errors(groups,i,problem="smooth",m=M,rule="fixed"):
    rows = groups[m,problem,METHOD[i],rule if i==0 else ""]
    return [float(r["max_iteration_error"]) for r in rows]


def rates(groups,predicted,measured):
    fig,(a,b) = plt.subplots(1,2,figsize=(11.5,5.6))
    fig.subplots_adjust(.09,.25,.979,.88,wspace=.31)
    for k,(ax,t,v) in enumerate([(a,"Modal prediction and data","Relative trace error"),
                                  (b,"Reconstructed field","Maximum nodal error")]):
        label(ax,k,t)
        style(ax,"Completed sweeps",v,True)
        ax.set(xticks=range(0,28,5),xlim=(0,28),ylim=(1e-9,1.2),
               yticks=10.**np.arange(-8,1,2))
    for i in range(3):
        x = np.arange(1,len(predicted[i])+1)
        a.plot(x,predicted[i],color=COL[i],lw=1.85)
        a.plot(x,measured[i],ls="none",marker=MARK[i],color=COL[i],
               markevery=(i%2,2),ms=5.6,mfc="white",mew=1.25)
        series(b,x,errors(groups,i),i,every=(i%2,2))
    b.axhline(TOL,ls="--",color=tf.INK,lw=1.05)
    legend(fig,b)
    return fig


def stress(groups):
    fig,grid = plt.subplots(2,2,figsize=(11.45,8.65))
    fig.subplots_adjust(.093,.155,.977,.927,wspace=.30,hspace=.57)
    a,b,c,d = grid.flat
    for j,(ax,t,x,y) in enumerate([
        (a,"Two sources of error","Cells per unit length","Maximum nodal error"),
        (b,"Cost of shrinking overlap","Cells per unit length","Schwarz sweeps"),
        (c,"Which modes survive?","Vertical mode","Error factor per sweep"),
        (d,"Adding the fifteenth mode","Completed sweeps","Maximum nodal error")]):
        label(ax,j,t)
        style(ax,x,y,j in [0,3])
    sizes = [16,32,64,128]
    for ax in [a,b]:
        ax.set_xticks(range(4),sizes)
        ax.set_xlim(-.12,3.23)
    series(a,range(4),[float(groups[m,"smooth","Schwarz","fixed"][0]["max_discretization_error"])
                       for m in sizes],1,"FE vs. exact")
    series(a,range(4),[errors(groups,0,m=m)[-1] for m in sizes],2,"Schwarz vs. FE")
    a.set(ylim=(3e-9,.015),yticks=10.**np.arange(-8,-1,2))
    a.legend(loc="center left",frameon=False,fontsize=12.5)
    for j,rule in enumerate(["fixed","two_cells"]):
        counts = [len(errors(groups,0,m=m,rule=rule)) for m in sizes]
        color = [tf.BLUE,tf.RUST][j]
        b.plot(range(4),counts,label=["Width $1/8$","Width $2h$"][j],color=color,lw=1.85,
               mfc="white",marker="sD"[j],ms=6,mew=1.25)
        b.annotate(str(counts[-1]),(3,counts[-1]),(-12,3),textcoords="offset points",
                   ha="right",color=color)
    b.set(ylim=(0,210),yticks=range(0,201,50))
    b.legend(loc="upper left",frameon=False,fontsize=12.5)
    modes = np.arange(1,M)
    _,_,q = factors(M,2,modes)
    for i in range(3):
        series(c,modes,q[i],i,every=(i,5))
        err = errors(groups,i,problem="mode15")
        series(d,np.arange(1,len(err)+1),err,i,every=(i,6))
    c.axvline(15,ls=":",color=tf.INK,lw=1)
    c.plot(15,q[2,14],"o",color=tf.GREEN)
    c.text(13,.91,"$m=15$",ha="right",color=tf.GREEN)
    c.set(ylim=(-.035,1),xlim=(.3,31.7),xticks=[1,5,10,15,20,25,31])
    d.axhline(TOL,ls="--",color=tf.INK,lw=1.05)
    d.set(xlim=(0,63),ylim=(3e-9,2),yticks=10.**np.arange(-8,1,2))
    legend(fig,c,bottom=0)
    return fig


def guards(sample,ratio):
    fig,grid = plt.subplots(2,2,figsize=(11.45,8.7))
    fig.subplots_adjust(.092,.16,.977,.93,wspace=.31,hspace=.55)
    a,b,c,d = grid.flat
    for i,(ax,t,y) in enumerate([(a,"Direct coupling","Relative magnitude"),
                                 (b,"Guard decisions","Defect / proposed residual"),
                                 (c,"Measured field error","Maximum nodal error"),
                                 (d,"Residual upper bound","Error bound")]):
        label(ax,i,t)
        style(ax,"Proposed update" if i==1 else "Completed updates",y,True)
    for i,(key,color,txt) in enumerate([("relative_increment",tf.BLUE,"Update"),
                                         ("relative_FE_residual",tf.RUST,"FE residual")]):
        values = [float(r[key]) for r in sample["direct"] if r[key]]
        assert min(values)>0
        a.plot(range(65-len(values),65),values,lw=1.85,color=color,marker="sD"[i],
               mfc="white",ms=5.5,markevery=8,mew=1.25,label=txt)
    a.set(xlim=(-1,65),xticks=range(0,65,16),yticks=10.**np.arange(-16,1,4),ylim=(3e-18,5))
    a.legend(frameon=False,loc="lower left",fontsize=12.5)
    proposals = np.arange(1,len(ratio)+1)
    b.plot(proposals,ratio,color="#91a1b0",lw=1.1)
    for j,ix in enumerate([ratio<=.25,ratio>.25]):
        b.plot(proposals[ix],ratio[ix],lw=0,marker="os"[j],mew=1.25,ms=5.2,
               color=[tf.GREEN,tf.RUST][j],mfc="white",label=["Accepted","Fallback"][j])
    b.axhline(.25,ls="--",color=tf.INK,lw=1)
    b.text(20,.115,r"$\eta=1/4$")
    b.set(xlim=(0,30),xticks=[1,5,10,15,20,25,29],ylim=(.001,50))
    b.legend(frameon=False,loc="lower right",fontsize=12.5)
    for ax,key in [(c,"max_field_error"),(d,"residual_bound")]:
        for j,data in enumerate(sample.values()):
            cut = data[:30]
            ax.plot([int(r["update"]) for r in cut],[float(r[key]) for r in cut],
                    color=tf.COLORS[j],ls="--" if j==2 else "-",lw=1.8,marker="sD^"[j],
                    mfc="white",ms=5.5,mew=1.25,markevery=(j,4),label=tf.METHODS[j])
        ax.set(xlim=(-.4,30),ylim=(2e-9,3),yticks=10.**np.arange(-8,1,2))
        ax.axhline(TOL,ls=":",color=tf.INK,lw=1.05)
    legend(fig,c,bottom=0)
    return fig


def figures(*, with_mobile=False):
    groups = check_modes()
    mesh,ref,learned,D,g,fields,pairs,traces,pred,meas = solve_mesh(groups)
    sample,ratio = decisions()
    print("714 Poisson sweeps, 62 assembled reconstructions, 504 reaction records and 29 decisions checked.")
    yield "reference", reference(mesh,ref)
    snapshots = [fields[i,k] for i,k in enumerate(SWEEPS)]
    yield "comparison", comparison(mesh,ref,snapshots)
    if with_mobile:
        yield "comparison-mobile", narrow_comparison(mesh, ref, snapshots)
    yield "schwarz", schwarz(mesh,pairs,fields)
    yield "transmission", transmission(mesh,D,g,fields,traces)
    yield "rates", rates(groups,pred,meas)
    yield "stress", stress(groups)
    yield "matched", comparison(mesh,ref,learned,True)
    yield "decisions", guards(sample,ratio)

def check_layout(fig,name):
    fig.canvas.draw()
    renderer = fig.canvas.get_renderer()
    boxes = []
    for ax in fig.axes:
        box = ax.get_tightbbox(renderer)
        if hasattr(ax,"header"):
            h,t = [v.get_window_extent(renderer) for v in ax.header]
            assert not h.overlaps(t),(name,ax.header[1].get_text())
            # Measure the gap to visible y ticks at the same scale as check_panels.cjs.
            lo, hi = sorted(ax.get_ylim())
            labels = [tick.label1 for tick in ax.yaxis.get_major_ticks() if lo <= tick.get_loc() <= hi]
            for label_artist in [ax.yaxis.label, *labels]:
                if not label_artist.get_visible() or not label_artist.get_text():
                    continue
                b = label_artist.get_window_extent(renderer)
                gap = max(h.x0-b.x1, b.x0-h.x1, h.y0-b.y1, b.y0-h.y1)
                assert gap*1080/fig.bbox.width >= 12, (name, ax.header[0].get_text(), gap)
        boxes.append(box)
    if name == "comparison-mobile":
        boxes.extend(t.get_window_extent(renderer) for t in fig.texts)
    boxes.extend(lg.get_window_extent(renderer) for lg in fig.legends)
    for i,box in enumerate(boxes):
        assert box.x0>0 and box.y0>0 and box.x1<fig.bbox.width and box.y1<fig.bbox.height, (name,i,box)
        for j,other in enumerate(boxes[:i]):
            assert not box.overlaps(other), (name,i,j,box,other)


PAGES = {
    "reference": ("One Poisson problem on a common mesh",
        "The center line marks the nonoverlapping cut. The shaded strip has width 1/8. The mesh contains "
        "4,096 linear triangles and 1,953 free nodes. The lower panels show the discrete solution and the "
        "magnitude of its gradient on each element.", "Proofs.md  ·  Figure 1"),
    "comparison": ("Three reconstructions of the same finite element solution",
        "Each row stops at the first maximum nodal error below the tolerance of 10⁻⁸. The last column shows "
        "absolute nodal differences interpolated on the mesh. The largest errors are 9.27, 8.05 and 2.11 "
        "in units of 10⁻⁹, from top to bottom.", "Proofs.md  ·  Figure 2     /     assets/readme/poisson.csv"),
    "schwarz": ("Schwarz iteration with overlapping subdomains",
        "Each column shows the two local solutions and their weighted reconstruction. The dashed lines mark "
        "the outgoing traces. A linear weight blends the two fields across the overlap. After 24 sweeps the "
        "maximum local error before blending is still 1.30 × 10⁻⁸.", "Proofs.md  ·  Figure 3"),
    "transmission": ("Dirichlet–Neumann exchange at a shared cut",
        "The two subdomains recover their interiors from the same displacement trace at x = 1. A new-trace "
        "weight of one quarter halves the trace error on each sweep. Panel (d) divides the signed reaction "
        "imbalance at each free interface node by the mesh spacing.", "Proofs.md  ·  Figure 4"),
    "rates": ("Predicted and observed error decay",
        "In (a) the lines give two-mode predictions and the symbols sample the trace errors from local solves. "
        "In (b) the dashed line marks the tolerance for the reconstructed field. With the original load, "
        "Schwarz, Dirichlet–Neumann and Robin–Robin take 24, 27 and 11 sweeps.",
        "Proofs.md  ·  Figure 5     /     assets/readme/poisson.csv"),
    "stress": ("Sensitivity to mesh spacing, overlap and loading",
        "At fixed physical overlap the count stays at 24. A two-cell overlap requires 188 sweeps on the finest "
        "mesh. At 32 cells per unit length, adding vertical mode 15 raises the Robin count to 61 at fixed "
        "impedance. The two other counts remain 24 and 27.", "Proofs.md  ·  Figure 6     /     assets/readme/poisson.csv"),
    "matched": ("Reconstruction at update 27 with a learned reaction",
        "All three runs use the same load and mesh. The network supplies the interface reaction only. "
        "The error scale has a display floor of 10⁻¹⁰. The unmodified maximum errors are 8.05 × 10⁻⁹, "
        "1.33 × 10⁻² and 1.04 × 10⁻⁸ from top to bottom.", "Proofs.md  ·  Figure 8     /     assets/readme/matched.csv  ·  fit 617"),
    "decisions": ("A small update and a persistent force imbalance",
        "After 64 direct updates the relative FE residual is 5.45%. The guard accepts five proposals and "
        "uses exact reactions for the next 24 updates. The bottom panels stop at update 29 and use the same "
        "vertical limits for the measured field error and its upper bound.",
        "Proofs.md  ·  Figure 9     /     assets/readme/matched.csv  ·  fit 617"),
}


def print_page(pdf,fig,name):
    """Preserve the physical axes sizes when adding the title and caption."""
    heading,caption,source = PAGES[name]
    index = list(PAGES).index(name)+1
    w,h = fig.get_size_inches()
    width,height = 13.1,h+2.13
    bottom = 1.40
    left = (width-w)/2
    legends = [leg.get_bbox_to_anchor().transformed(fig.transFigure.inverted())
               for leg in fig.legends]
    axes = [(ax,ax.get_position(original=True)) for ax in fig.axes]
    fig.set_size_inches(width,height)
    for ax,pos in axes:
        ax.set_position([(left+w*pos.x0)/width,(bottom+h*pos.y0)/height,
                         w*pos.width/width,h*pos.height/height])
    for leg,pos in zip(fig.legends,legends):
        leg.set_bbox_to_anchor(((left+w*pos.x0)/width,(bottom+h*pos.y0)/height))
    fig.text(.052,1-.48/height,heading,color=tf.paper.INK,fontsize=21,weight="bold")
    fig.text(.95,1-.45/height,f"Lean-DDM    /    {index:02d}",ha="right",
             color=tf.paper.INK,weight="bold",fontsize=13)
    # Balance the caption by measured line width and keep quantities together.
    from matplotlib.font_manager import FontProperties
    font = FontProperties(family=tf.paper.FACE, size=13.5)
    rd = fig.canvas.get_renderer()
    words = caption.split()
    def length(line):
        return rd.get_text_width_height_descent(line, font, False)[0]
    options = []
    for n in range(1,len(words)):
        if words[n-1] in {"×","a","the","of","at","and","to","in","by","for"} or words[n]=="×":
            continue
        a,b = " ".join(words[:n])," ".join(words[n:])
        options.append((max(length(a),length(b)),a,b))
    extent,first,last = min(options)
    assert extent < .89*width*fig.dpi, name
    fig.text(.052,1.21/height,first+"\n"+last,
             va="top",color=tf.paper.INK,family=tf.paper.FACE,fontsize=13.5,linespacing=1.25)
    fig.text(.052,.225/height,source,fontsize=11.8,color=tf.paper.INK)
    for p in [height-.62,1.35]:
        fig.add_artist(tf.Line2D([.052,.95],[p/height]*2,transform=fig.transFigure,
                                 color="#9eb6c9",lw=.85))
    check_layout(fig,name)
    r = fig.canvas.get_renderer()
    for i,t in enumerate(fig.texts):
        box = t.get_window_extent(r)
        assert box.x1<fig.bbox.width and box.y0>0
        assert all(not box.overlaps(prev.get_window_extent(r)) for prev in fig.texts[:i])
        assert all(not box.overlaps(ax.get_tightbbox(r)) for ax in fig.axes)
        assert all(not box.overlaps(leg.get_window_extent(r)) for leg in fig.legends)
    pdf.savefig(fig,dpi=450)


def main():
    import warnings
    warnings.filterwarnings("error", message="Glyph .* missing from font.*")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path)
    parser.add_argument("--pdf",action="store_true")
    parser.add_argument("--check-pixels",action="store_true")
    args = parser.parse_args()
    tf.paper.configure(export=bool(args.out or args.check_pixels))
    if args.pdf and not args.out:
        parser.error("--pdf requires --out")
    if args.out:
        args.out.mkdir(exist_ok=True,parents=True)
    from matplotlib.backends.backend_pdf import PdfPages
    from contextlib import nullcontext
    if args.pdf:
        tf.mpl.rcParams["pdf.fonttype"] = 42
        pdf = PdfPages(args.out/"poisson-figures.pdf",
                       metadata={"CreationDate":None,"ModDate":None,"Title":"Lean-DDM | Poisson comparisons"})
    with pdf if args.pdf else nullcontext() as book:
        output(args,book)


def output(args,book):
    for name,fig in figures(with_mobile=True):
        mobile = name.endswith("-mobile")
        tf.paper.finish(fig, data_colors=(tf.BLUE, tf.RUST, tf.GREEN, COL[0]),
                        nominal_width=fig.get_figwidth() if mobile else 12)
        check_layout(fig,name)
        if args.out or args.check_pixels:
            from PIL import Image
            target = name+".png"
            data = io.BytesIO()
            fig.savefig(data,format="png",dpi=300 if mobile else 600)
            if args.check_pixels:
                data.seek(0)
                with Image.open(data) as a, Image.open(tf.ROOT/"assets/readme"/target) as b:
                    assert a.size==b.size and a.mode==b.mode, name
                    for y in range(0,b.height,256):
                        rect = (0,y,b.width,min(y+256,b.height))
                        assert a.crop(rect).tobytes()==b.crop(rect).tobytes(), (name,rect)
            if args.out:
                (args.out/target).write_bytes(data.getvalue())
            if args.pdf and not mobile:
                print_page(book,fig,name)
        plt.close(fig)
        print(name,"OK",flush=True)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    main()
