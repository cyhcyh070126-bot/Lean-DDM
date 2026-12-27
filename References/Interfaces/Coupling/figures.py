"""Vector figures for the public force, transfer and iteration experiments."""
import argparse
from csv import DictReader
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import sys

import numpy as np
from numpy.linalg import eigvals, norm
from matplotlib import colors, cm
from matplotlib.ticker import NullLocator
from matplotlib.tri import Triangulation

from study import CASES, DATA, LOADS, frozen, model_at, proxy, run
from shear import solve_path

HERE = Path(__file__).resolve().parent
OUT = HERE/'figures'
sys.path.insert(0, str(HERE.parent))
from draw import configure, plt, PdfPages, BLUE, TEAL, RED, Line2D, Patch, Rectangle


INK = '#283849'
MUTED = '#748491'
PURPLE = '#764488'
GRID = '#DEE6EC'
PALE = '#DBF0EC'
FIRE = '#FBE6D9'
SOLVERS = [('fixed', 'Fixed relaxation', BLUE, 'o', '-'),
           ('Aitken', 'Aitken', RED, 's', '--'),
           ('IQN', 'IQN-ILS', TEAL, '^', '-.')]


@lru_cache(None)
def matrix(name):
    with (DATA/(name+'.csv')).open(encoding='ascii') as f:
        records = list(DictReader(f))
    cols = {}
    for key in records[0]:
        seq = [r[key] for r in records]
        try:
            cols[key] = np.array([v or 'nan' for v in seq], float)
        except ValueError:
            cols[key] = np.array(seq)
    return np.rec.fromarrays(list(cols.values()), names=list(cols))


def choose(rows, **wanted):
    for k, v in wanted.items():
        rows = rows[rows[k] == v]
    return rows


def series(method, i=1, j=3):
    return choose(matrix('shear_histories'), method=method, model=i, load=j)


def methods(m):
    return choose(matrix('shear_solvers'), method=m)


def header(fig, ax, index, y, title, dx=.017):
    box = ax.get_position()
    setting = dict(fontsize=17, fontweight='bold', va='center', color='black')
    fig.text(box.x0-dx, y, '('+chr(97+index)+')', ha='right',
             gid=f'panel-{index}', **setting)
    fig.text((box.x0+box.x1)/2, y, title, ha='center',
             gid=f'heading-{index}', **setting)


def panels(titles):
    """Keep the axes the same size in the two- and four-panel plates."""
    two = len(titles) == 2
    fig = plt.figure(figsize=(12, 5.22 if two else 9.82))
    out = []
    for i, title in enumerate(titles):
        row = i//2
        y = .236 if two else .609-.481*row
        height = .613 if two else .326
        ax = fig.add_axes([.095+.498*(i%2),y,.379,height])
        header(fig, ax, i, .933 if two else .971-.481*row, title)
        ax.tick_params(pad=4)
        ax.set_axisbelow(True)
        ax.grid(axis='y', color=GRID, lw=.8)
        out.append(ax)
    return fig, out


def legend(fig, items, ncol=None):
    fig.legend(handles=items, frameon=False, loc='center', ncol=ncol or len(items),
               bbox_to_anchor=(.5, .236/fig.get_figheight()), handlelength=2.,
               columnspacing=1.28, handletextpad=.48)


def swatch(text, color, marker='', ls='-', **kw):
    opts = dict(marker=marker, markersize=7, mew=1.55, color=color,
                linestyle=ls, mfc='white', lw=2.1)
    opts.update(kw)
    return Line2D([], [], label=text, **opts)


def line(ax, x, y, color, marker, ls, **kw):
    opts = dict(marker=marker, markersize=6.4, mew=1.5, color=color,
                linestyle=ls, mfc='white', lw=2, zorder=3)
    opts.update(kw)
    return ax.plot(x, y, **opts)[0]


def mark(ax, x, y, c, m, size=42, **kw):
    return ax.scatter(x, y, s=size, edgecolor=c, facecolor='white',
                      linewidth=1.4, marker=m, zorder=4, **kw)


def logaxis(ax, side, exponents, limits):
    tr = str.maketrans('-0123456789', '⁻⁰¹²³⁴⁵⁶⁷⁸⁹')
    labels = [('10'+str(j).translate(tr)) if j else '1' for j in exponents]
    getattr(ax, 'set_'+side+'scale')('log')
    getattr(ax, side+'axis').set_minor_locator(NullLocator())
    getattr(ax, 'set_'+side+'ticks')([10.**j for j in exponents],labels)
    getattr(ax, 'set_'+side+'lim')(*limits)


def grid_fields():
    """The two discretizations keep their own vertices on the interface."""
    i, j = 9, 4
    N = model_at(i, frozen())
    P, f = N.patch, N.patch.load(*LOADS[j])
    ref = P.minimize(f=f)[0]
    sol = list(run(N, f, 'IQN'))[-1]
    assert sol['status'] == 'stop'
    U, V = P.fields(ref), P.fields(sol['field'])
    return [P.left[:2],P.right[:2]], [U, V, tuple(abs(a-b) for a,b in zip(U,V))]


def fields():
    fig = plt.figure(figsize=(12,4.34))
    mesh, data = grid_fields()
    bars = [('Displacement', .5, ['#f1f7fc','#abcfee','#5c9db1','#246287','#102855']),
            ('Absolute error', .012, ['#fff7e7','#fcd791','#ef9658','#c64c36','#661738'])]
    mappers=[]
    for k, (title, cap, palette) in enumerate(bars):
        cmap = colors.LinearSegmentedColormap.from_list('field',palette)
        mappers.append(cm.ScalarMappable(colors.Normalize(vmin=0,vmax=cap),cmap))
    for col, title in enumerate(['Finite elements','Coupled solution','Absolute nodal error']):
        x = .065+.327*col
        ax = fig.add_axes([x,.447,.268,.268*6/4.34])
        header(fig, ax, col, .921, title, .011)
        k = int(col==2)
        color = mappers[k]
        for (points, cells), values in zip(mesh, data[col]):
            assert min(values) >= 0 and max(values) <= bars[k][1]
            tri = Triangulation(*points.T, triangles=cells)
            # Use vector contour polygons. The mesh overlay retains both traces.
            q = ax.tricontourf(tri, values, levels=np.linspace(0,bars[k][1],41),
                               cmap=color.cmap, norm=color.norm)
            q.set_edgecolor('face')
            q.set_linewidth(.23)
            ax.triplot(tri, color='white', lw=.59, alpha=.62)
        ax.axvline(0, color='black', lw=.88)
        for spine in ax.spines.values():
            spine.set_visible(True)
        ax.tick_params(axis='x',pad=7.5)
        ax.set(xticks=[-1,0,1], yticks=[0,.5,1], yticklabels=['0','0.5','1'],
               xlim=(-1,1),ylim=(0,1),xlabel='x',ylabel='y')
    for k, (title, cap, _) in enumerate(bars):
        bx = fig.add_axes([.163 if k==0 else .73,.169,.387 if k==0 else .247,.039])
        ticks = np.linspace(0, cap, 5)
        bar = fig.colorbar(mappers[k], cax=bx, orientation='horizontal', ticks=ticks)
        bar.set_ticklabels(['0' if not y else f'{y:.3f}'.rstrip('0') for y in ticks])
        bar.set_label(title)
        bar.solids.set_rasterized(False)
        bar.solids.set_edgecolor('face')
    return fig


def histories():
    fig, ax = panels(['Step length', 'Learned equilibrium', 'FE equilibrium', 'Error in the trace'])
    cols = ['increment','proxy_residual','true_residual','trace_error']
    names = ['Displacement increment','Proxy residual','Physical residual','Displacement error']
    for k, (a, field, label) in enumerate(zip(ax, cols, names)):
        for method, _, c, mark0, style in SOLVERS:
            v = series(method)[int(k==0):]
            assert min(v[field]) > 0
            line(a, v.k, v[field], c, mark0, style, markevery=2 if method=='fixed' else 1)
        if k == 1:
            a.axhline(1.e-8, color=INK, lw=1.3, ls=(0,(3,3)))
        if k == 3:
            a.axhline(.01, color=INK, lw=1.3, ls=(0,(3,3)))
        if k < 2:
            logaxis(a,'y',range(-10,1,2),(5.e-12,3))
        else:
            logaxis(a,'y',[-2,-1,0],(.005,1.65))
        a.set(xlabel='Schwarz iteration', ylabel=label,
              xlim=(-.7,25.8),xticks=range(0,26,5))
    legend(fig,[swatch(*s[1:]) for s in SOLVERS]+[swatch('Tolerance',INK,ls=(0,(3,3)),lw=1.3)])
    return fig


def agreement():
    fig, (a,b) = panels(['One prediction at the FE solution','Error at the coupled root'])
    x = matrix('shear_cases')
    cases = [(3, BLUE,'o','Third harmonic'),(5, RED,'^','Fifth harmonic')]
    for m,c,mk,_ in cases:
        v=x[x.mode==m]
        mark(a, v.same_field/v.whole_norm, v.bare_error, c,mk)
        mark(b, v.bare_error,v.nominal_shift,c,mk)
    for ax in (a,b):
        ax.plot([1.e-6,.04],[1.e-6,.04],color=INK,lw=1.25,ls='--')
        logaxis(ax,'x',range(-5,-1),(3.e-6,.045))
        logaxis(ax,'y',range(-5,-1),(3.e-6,.045))
    a.set(xlabel='Relative field error', ylabel='Interface force error')
    b.set(xlabel='Interface force error', ylabel='Displacement error')
    b.axhline(.01,color=TEAL,lw=1.65,ls='-.')
    legend(fig,[swatch(t,c,m,'none') for _,c,m,t in cases]+
           [swatch('Equal errors',INK,ls='--',lw=1.25),swatch('Target',TEAL,ls='-.')])
    return fig


def paths():
    fig, (a,b) = panels(['From FE to the learned reaction','Force error at the crossing'])
    bounds = matrix('path_bounds')
    path = matrix('shear_path')
    y, z = [], []
    for w in bounds:
        seq = choose(path, model=w.model, load=w.load)
        assert len(seq) == 41
        (y if w.result=='within' else z).append(seq.trace_error)
    assert len(z)==6 and len(y)==54
    a.fill_between(seq.amplitude, 0, 100*np.max(y,axis=0),
                   facecolor=PALE, zorder=1)
    entries = [w for w in bounds if w.result!='within']
    order = np.argsort([w.lo for w in entries])
    for i, j in enumerate(order):
        w = entries[j]
        seq = choose(path, model=w.model, load=w.load)
        critical = (w.lo+w.hi)/2.e10
        r = (w.critical_lo+w.critical_hi)/2.e8
        assert w.hi-w.lo == 3 and w.safe < w.lo <= w.hi < w.excluded
        assert max(abs(critical*100*w.bias_lo/1.e12-r),
                   abs(critical*100*w.bias_hi/1.e12-r)) < 2.e-8
        line(a,seq.amplitude,100*seq.trace_error,BLUE,'','-',lw=1.6)
        mark(a,[critical],[1.],RED,'o',34)
        mark(b,[critical],[r],RED,'o',52)
        dx = .018 if critical<.87 else -.018
        b.text(critical+dx,r,f'{r:.4f}',fontsize=14.5,va='center',
               ha='left' if dx>0 else 'right')
    a.axhline(1.,color=INK,lw=1.55,ls='--')
    a.set(xlabel='Learned fraction', ylabel='Displacement error',
          xlim=(-.018,1.026), ylim=(0,2), xticks=np.arange(6)*.2,
          yticks=np.arange(5)*.5)
    b.set(ylabel='Interface force error',xlabel='Critical learned fraction',
          ylim=(1.,1.22), xlim=(.49,1.01),
          yticks=1+np.arange(5)*.05, xticks=.5+np.arange(6)*.1)
    legend(fig,[Patch(facecolor=PALE,edgecolor=TEAL,label='54 paths below target'),
                swatch('6 crossing paths',BLUE),swatch('First crossing',RED,'o','none'),
                swatch('Target',INK,ls='--',lw=1.55)])
    return fig


def itercount():
    fig, (a,b) = panels(['Updates to the proxy tolerance','Local stability of the raw step'])
    x = matrix('shear_cases')
    d = matrix('stability')
    for m, _, c, mk, ls in SOLVERS:
        rows = methods(m)
        assert np.all(rows.status=='stop')
        assert np.array_equal(x.model,rows.model) and np.array_equal(x.load,rows.load)
        mark(a,x.bare_error,rows.iterations,c,mk,32)
    logaxis(a,'x',range(-5,-1),(3.e-6,.035))
    a.set(xlabel='Interface force error', ylabel='Schwarz iterations',
          ylim=(0,44), yticks=range(0,41,10))
    u = x.at_proxy_tangent_error
    v = x.at_proxy_raw_radius
    assert np.all((d.raw_lo/1.e9-1.e-12<=v)&(v<=d.raw_hi/1.e9+1.e-12))
    for contrast,c,mk in [(1,INK,'D'),(4,PURPLE,'v')]:
        sel = x.contrast==contrast
        mark(b,u[sel],v[sel],c,mk,42)
    b.axhline(1,color=INK,lw=1.35,ls='--')
    logaxis(b,'x',[-3,-2,-1],(.0005,.26))
    b.set(xlabel='Relative tangent error',ylabel='Spectral radius',
          ylim=(.62,4.6),yticks=[1,2,3,4])
    legend(fig,[swatch(s,c,m,'none') for _,s,c,m,_ in SOLVERS]+
           [swatch('Uniform',INK,'D','none'),swatch('Contrast of four',PURPLE,'v','none')])
    return fig


def relax():
    fig, (a,b) = panels(['Dependence on relaxation','Local stability limit'])
    data = matrix('stability')
    table = frozen()
    u = np.linspace(0,1.05,211)
    for i, color, mk, pattern in [(0,BLUE,'o','-'),(4,TEAL,'^','--'),(2,RED,'s','-.')]:
        N = model_at(i, table)
        P = N.patch
        for j in range(5):
            x = np.array(table[i]['checkpoints'][j]['trace'])
            f = P.load(*LOADS[j])
            ev = eigvals(P.compliance@proxy(N,f,x)[1])
            crit = min(2*ev.real/(abs(ev)**2))
            w = choose(data,model=i,load=j)[0]
            assert w.step_lo/1.e9-1.e-12 <= crit <= w.step_hi/1.e9+1.e-12
            if j == 2:
                r = np.max(abs(1-u[:,None]*ev),axis=1)
                line(a,u,r,color,mk,pattern,markevery=(7,30))
                mark(a,[crit],[1],color,mk,76)
        v = choose(data,model=i)
        t = (v.step_lo+v.step_hi)/2.e9
        line(b,np.arange(1,6),t,color,mk,pattern)
    for ax in (a,b):
        ax.axhline(1,color=INK,lw=1.35,ls='--')
    a.set(xlabel='Relaxation factor',ylabel='Spectral radius',
          xticks=np.arange(6)*.2, xlim=(0,1.055),ylim=(-.17,4.62),yticks=range(5))
    b.set(xlabel='Load case',ylabel='Critical relaxation factor',
          xlim=(.75,5.25),xticks=range(1,6),ylim=(.25,1.09),yticks=[.4,.6,.8,1])
    legend(fig,[swatch('Matching mesh',BLUE,'o'),
                swatch('Nonmatching mesh',TEAL,'^','--'),
                swatch('Higher contrast',RED,'s','-.'),
                swatch('Unit level',INK,ls='--',lw=1.35)])
    return fig


def basin():
    fig, (a,b) = panels(['Entry from zero','Exit from the guard region'])
    table = frozen()
    N = model_at(4, table)
    P = N.patch
    s = matrix('stability')
    for ax,j,c in [(a,1,BLUE),(b,2,RED)]:
        e = choose(s, model=4,load=j)[0]
        w = table[4]['checkpoints'][j]
        p = np.array(w['trace'])
        f = P.load(*LOADS[j])
        x = np.zeros(P.p)
        d = []
        for k in range(2501):
            d.append(norm(x-p)/norm(f))
            if norm(x)>50*norm(f):
                assert e.event=='guard'
                break
            h = P.bare(P.residual(N.predict(x),f))
            if norm(h)<=1.e-8*norm(f):
                assert e.event=='stop'
                break
            x = x-P.compliance@h
        assert k==e.index
        line(ax,np.arange(k+1),d,c,'','-',lw=2.3)
        mark(ax,[k],d[-1:],c,'o',64)
        ax.set(xlabel='Schwarz iteration',ylabel='Distance to the proxy root')
        ax.text(.475 if ax is a else .043,.91,'Spectral radius  '+f'{e.raw_hi/1.e9:.4f}',
                transform=ax.transAxes,fontsize=14.5,va='center')
    a.axhline(1.e-5,color=TEAL,ls='--',lw=1.8)
    mark(a,[choose(s,model=4,load=1).entry[0]],[1.e-5],TEAL,'D',52)
    a.axvline(120,lw=1.6,color=INK,ls='-.')
    a.set(xlim=(-7,640),xticks=range(0,601,120))
    logaxis(a,'y',[-8,-6,-4,-2,0],(3.e-9,30))
    logaxis(b,'y',[0,1,2],(.6,130))
    b.set(xlim=(-1,54),xticks=range(0,51,10))
    legend(fig,[swatch('Residual stop',BLUE,'o'),swatch('Guard event',RED,'o'),
                swatch('Local radius',TEAL,'D','--'),swatch('Initial budget',INK,ls='-.')])
    return fig


def transfer():
    fig, (a,b) = panels(['Interface displacement','Reconstructed field'])
    x, y = methods('IQN'), methods('lift-IQN')
    for ax,name in [(a,'trace_error'),(b,'full_error')]:
        ax.axhline(.01,color=RED,ls='--',lw=1.6)
        ax.axvline(.01,color=RED,ls='--',lw=1.6)
        ax.plot([1.e-9,.05],[1.e-9,.05],color=INK,lw=1.3,ls='-.')
        for m,mk,c in [(3,'o',BLUE),(5,'^',TEAL)]:
            t = matrix('shear_cases').mode == m
            mark(ax,x[name][t],y[name][t],c,mk,36)
        ax.set(xlabel='Error with nodal reactions',ylabel='Error with harmonic tests')
        for side in ('x','y'):
            if name=='full_error':
                logaxis(ax,side,[-5,-4,-3,-2],(5.e-6,.05))
            else:
                logaxis(ax,side,[-8,-6,-4,-2],(2.e-9,.05))
    legend(fig,[swatch('Third harmonic',BLUE,'o','none'),
                swatch('Fifth harmonic',TEAL,'^','none'),
                swatch('Equal errors',INK,ls='-.'),swatch('Target',RED,ls='--')])
    return fig


def tangent():
    fig, axes = panels(['Matching interface','Nonmatching interface'])
    keys = [('nodal','Nodal',RED,'s','-'),('lifted','Harmonic',BLUE,'o','--'),
            ('linearized','Tangent',PURPLE,'D','-.'),('updated','Reassembled',TEAL,'^',':')]
    for ax, (i,j) in zip(axes,[(1,3),(9,4)]):
        z = choose(matrix('tangent'),model=i,load=j)
        v = z[np.argsort(z.numerator)]
        assert list(v.numerator)==[1,2,4,8,16,32,64]
        assert np.max(v.reference/v.updated)<1.e-5
        for name, _, c, mk, ls in keys:
            line(ax,v.free/1.e18,v[name]/1.e18,c,mk,ls)
        logaxis(ax,'x',[-3,-2],(.00058,.075))
        logaxis(ax,'y',[-8,-6,-4,-2],(1.7e-9,.072))
        ax.set(xlabel='Interior residual',ylabel='Interface force error')
    legend(fig,[swatch(*k[1:]) for k in keys])
    return fig


@lru_cache(None)
def common_sweep():
    """Evaluate H(U-sH(U)) directly on a common grid, including the crossings."""
    z = np.unique(np.r_[np.linspace(.54,1.18,321),.657368055,.8285180756,1.060984095])
    curves = []
    table = frozen()
    for i in range(len(CASES)):
        n = model_at(i,table)
        p = n.patch
        for j, (scale, mode) in enumerate(LOADS):
            x = np.array(table[i]['checkpoints'][j]['trace'])
            f = p.load(scale,mode)
            u = n.predict(x)
            residual = p.residual(u,f)
            v = u[None,:]-z[:,None]*residual
            strain = (v@p.F.T).reshape(len(z),-1,2)
            stress = (p.b*(strain**2).sum(axis=2))[:,:,None]*strain
            h = v+stress.reshape(len(z),-1)@p.F
            h[:,:p.p] -= f
            w = norm(h,axis=1)
            assert min(norm(v[:,:p.p],axis=1)-w)>0
            for k in [0,len(z)//2,-1]:
                assert norm(p.residual(v[k],f)-h[k]) < 1.e-13
            curves.append(w/(norm(v[:,:p.p],axis=1)-w))
    w = np.stack(curves)
    b = matrix('line_bounds')
    assert len(w)==len(b)==60
    k = np.argmin(w.max(axis=0))
    assert .828518075<z[k]<.828518076
    assert np.max(abs(w[:,k]-b.bound_center/1.e9))<1.01e-9
    return z, w


def common():
    fig, (a,b) = panels(['Range of admissible steps','Two active loads'])
    s, w = common_sweep()
    top = 100*np.max(w,axis=0)
    a.axvspan(.657368055,1.060984095,color=PALE)
    a.axhline(1,color=INK,ls='--',lw=1.45)
    line(a,s,top,INK,'','-',lw=2.45)
    for z in (.657368055,1.060984095):
        mark(a,[z],[1],INK,'o',58)
    a.set(xlim=(.54,1.18),ylim=(.15,1.75),xticks=np.arange(6)*.1+.6,
          yticks=np.arange(2,9)*.2)
    k = np.argmin(top)
    cuts = (s>=.786)&(s<=.88)
    for ii,jj,c,style in [(1,3,BLUE,'-'),(9,4,RED,'--')]:
        t = w[5*ii+jj]
        line(b,s[cuts],100*t[cuts],c,'',style,lw=2.35)
        assert abs(100*t[k]-top[k])<1.e-8
    b.set(xlim=(.79,.871),xticks=np.arange(5)*.02+.79,ylim=(.238,.553),
          yticks=np.arange(7)*.05+.25)
    for ax in (a,b):
        mark(ax,[s[k]],[top[k]],TEAL,'D',78)
        ax.set(xlabel='Correction step', ylabel='Relative error bound')
    legend(fig,[swatch('Maximum over 60 cases',INK),swatch('Matching',BLUE),
                swatch('Nonmatching',RED,ls='--'),swatch('Minimum',TEAL,'D','none')])
    return fig


def one_step():
    fig, (a,b) = panels(['Trace after correction','Field after correction'])
    x = methods('IQN')
    keys = [('unit','Unit step',BLUE,'s'), ('common','Common step',TEAL,'o')]
    for ax, name in [(a,'trace_error'),(b,'full_error')]:
        ax.axhline(.01,color=RED,lw=1.55,ls='--')
        ax.plot([1.e-9,.045],[1.e-9,.045], color=INK, lw=1.5,ls='-.')
        for k,_,c,m in keys:
            mark(ax, x[name], methods(k)[name],c,m,42)
        logaxis(ax,'x',[-5,-4,-3,-2],(3.e-6,.055))
        logaxis(ax,'y',[-8,-6,-4,-2],(1.5e-9,.055))
        ax.set(xlabel='Error before correction', ylabel='Error after correction')
    legend(fig,[swatch(label,c,m,'none') for _,label,c,m in keys]+
               [swatch('Equal errors',INK,ls='-.'),swatch('Target',RED,ls='--')])
    return fig


def refresh():
    fig, (a,b) = panels(['Accuracy after each refresh','Work to reach equilibrium'])
    keys = [('read-1','One step',TEAL,'o','-'),('read-4','Four steps',RED,'s','--'),
            ('solve-1','Interior solve',BLUE,'^','-.')]
    for name, _, col, mk, ls in keys:
        hits = choose(series(name,9,4),action='read')
        assert np.all(hits.anchors==np.arange(len(hits))+1)
        k = hits.anchors-1
        assert max(hits.trace_error[1:]/hits.trace_error[:-1])<3/7
        line(a,k,hits.trace_error,col,mk,ls)
        line(b,hits.assemblies,hits.joint,col,mk,ls)
    a.set(xlabel='Completed restarts', ylabel='Displacement error',
          xlim=(-.19,6.25),xticks=range(7))
    b.set(xlabel='Residual assemblies',ylabel='Full residual',
          xlim=(17,81),xticks=range(20,81,10))
    b.axhline(1.e-8,color=INK,ls=':',lw=1.9)
    for ax in (a,b):
        logaxis(ax,'y',[-10,-8,-6,-4,-2],(7.e-11,.08))
    legend(fig,[swatch(*k[1:]) for k in keys]+[swatch('Stopping tolerance',INK,ls=':')])
    return fig


def work():
    fig, (a,b) = panels(['Initial interior field','Reuse of the last interior field'])
    for ax, keys in [(a,['FE-IQN','FE-warm','read-1','solve-1']),
                     (b,['reset','copy','carry','copy-fit','carry-fit'])]:
        y = np.arange(len(keys))[::-1]
        for n,k in enumerate(keys):
            m = methods(k)
            assert (m.status=='stop').all()
            x = sum(m.assemblies)
            z = sum(m.interior_updates)
            ax.barh(y[n],x,height=.45,color=BLUE)
            ax.barh(y[n],z,height=.45,color=TEAL,hatch='//',edgecolor='#bde6db',lw=0)
            ax.text(x+112,y[n],f'{int(x):,}',ha='left',va='center',fontsize=14.5)
        ax.set(yticks=y, ylim=(-.64,len(keys)-.28),
               xlim=(0,5520),xticks=np.arange(6)*1000,xlabel='Residual assemblies')
        ax.set_yticklabels([])
        ax.tick_params(axis='y', length=0)
        ax.grid(False)
        ax.grid(axis='x',color=GRID,lw=.8)
    for ax, names in [(a,['FE from zero','FE warm start','One step per refresh','Solve at every refresh']),
                      (b,['Reset','Copy','Learned increment','Copy with IQN-ILS',
                          'Learned increment with IQN-ILS'])]:
        for n, name in enumerate(names):
            ax.text(85,len(names)-1-n+.286,name,fontsize=14.5,ha='left',va='bottom')
    legend(fig,[Patch(facecolor=TEAL,label='Interior updates'),
                Patch(facecolor=BLUE,label='Other assemblies')])
    return fig


def bar_fit():
    fig, (a,b) = panels(['Force at the FE solution','Shift of the proxy root'])
    data = matrix('bar-fit')
    keys = [(.25,'First training pair',BLUE,'o','-'),(.6,'Second training pair',RED,'s','--')]
    for val,_,c,m,l in keys:
        v = choose(data,train_low=val)
        line(a,v.interior,100*v.relative_force_bias,c,m,l,markevery=(8,23))
        line(b,v.interior,100*v.signed_trace_error,c,m,l,markevery=(8,23))
        for ax in (a,b):
            mark(ax,[val,v.train_high[0]],[0,0],c,m,83)
    for ax in (a,b):
        ax.set(xlim=(0,2.05),xticks=np.arange(5)*.5,xlabel='Interior displacement')
    a.set(ylabel='Interface force error',ylim=(-1.15,22.5),yticks=np.arange(5)*5)
    b.axhline(1,ls='-.',color=INK,lw=1.35)
    b.axhline(-1,ls='-.',color=INK,lw=1.35)
    b.set(ylabel='Signed displacement error',ylim=(-14.25,2.75),yticks=range(-12,3,3))
    legend(fig,[swatch(*k[1:]) for k in keys]+[swatch('Tolerance limits',INK,ls='-.')])
    return fig


def bar_solver():
    fig, (a,b) = panels(['Stopping on the learned equation','Physical reaction evaluations'])
    x = matrix('bar-history')
    keys = [('raw','Raw step',RED,'D'), ('fixed','Fixed relaxation',BLUE,'o'),
            ('IQN','IQN-ILS',TEAL,'^')]
    for method,_,c,mk in keys:
        v = choose(x,method=method,status='stop')
        mark(a, v.interior, v.iteration, c,mk,34)
    w = choose(x,method='raw',status='limit')
    assert len(w)==24
    mark(a,w.interior,w.iteration,PURPLE,'X',46)
    d = [('FE-Newton','FE Newton',PURPLE,'D','-.'),('refresh','Refresh',RED,'^','--'),
         ('secant','Two anchors',BLUE,'s','-')]
    for method,_,c,mk,ls in d:
        v = choose(x,method=method,status='stop')
        assert len(v)==40
        line(b,v.interior,v.physical_evaluations,c,mk,ls,markevery=3)
    for ax in (a,b):
        ax.set(xlim=(-.018,2.052),xticks=np.arange(5)*.5,xlabel='Interior displacement')
    a.set(ylabel='Iterations',ylim=(0,87),yticks=range(0,81,20))
    b.set(ylabel='Physical evaluations',ylim=(0,24),yticks=range(0,25,4))
    opts = dict(loc='center',frameon=False,ncol=2,handlelength=1.72,
                columnspacing=1.16,handletextpad=.43,labelspacing=.23)
    fig.set_figheight(5.88)
    for p, ax in enumerate([a,b]):
        box=ax.get_position()
        ax.set_position([box.x0,.284,box.width,.563])
    handles = [swatch(t,c,m,'none') for _,t,c,m in keys]+[
        swatch('Budget',PURPLE,'X','none')]+[swatch(*k[1:]) for k in d]
    opts['ncol'] = 4
    fig.legend(handles=handles,bbox_to_anchor=(.5,.071),**opts)
    return fig


def bar_flip():
    fig, (a,b) = panels(['Emergence of a two-cycle','Decay at the stability limit'])
    t = matrix('bar-stability')
    for suffix in ['low','high']:
        line(a,t.scaled_tangent,t['branch_'+suffix],BLUE,'','-',lw=2.2)
        idx = np.r_[np.arange(0,len(t)-1,4),len(t)-1]
        mark(a,t.scaled_tangent[idx],t['observed_'+suffix][idx],RED,'o',29)
    a.axvline(2,color=INK,lw=1.35,ls='--')
    a.set(xlabel='Scaled tangent',ylabel='Interface displacement',
          xlim=(1.16,2.495),xticks=[1.2,1.5,1.8,2.1,2.4],
          ylim=(-10,16),yticks=range(-8,15,4))
    t = matrix('bar-rates')
    line(b,t.iteration,abs(t.signed_error),TEAL,'s','-',markevery=5)
    tail = np.arange(3,20)
    n = 2.**tail
    line(b,n,(2*n)**(-.5),PURPLE,'','--')
    logaxis(b,'x',[0,2,4,6],(.72,1.3e6))
    logaxis(b,'y',[-3,-2,-1],(.00062,.4))
    b.set(xlabel='Interface iteration',ylabel='Scaled displacement error')
    legend(fig,[swatch('Branch',BLUE),swatch('Last two iterates',RED,'o','none'),
                swatch('Absolute error',TEAL,'s'),swatch('Asymptote',PURPLE,ls='--')])
    return fig


def bar_age():
    fig, (a,b) = panels(['Retaining a stale anchor','Error at a fixed horizon'])
    t = matrix('bar-memory')
    lines = [('fixed','Stale anchor',RED,'s','-'), ('window','Recent pair',TEAL,'^','--'),
             ('endpoint','Endpoint ratio',BLUE,'o','-.')]
    for name,_,c,m,l in lines:
        x = choose(t,memory=name)
        line(a,x.accelerated_steps,x['trace'],c,m,l)
    a.set(xlabel='Accelerated steps',ylabel='Interface displacement',
          xticks=[0,4,8,12,16],xlim=(-.63,17.65),ylim=(.827,1.232),
          yticks=[.85,.95,1.05,1.15])
    a.axhline(1,color=INK,lw=1.1,ls=':')
    w = matrix('bar-horizons')
    line(b,w.accelerated_steps,w.scaled_error,PURPLE,'D','-',markevery=[0,1,3,5,7,11,18,29,39,41,43,45,47,50])
    logaxis(b,'x',[0,1,2,3,4,5],(.61,1.2e5))
    b.set(xlabel='Accelerated steps',ylabel='Scaled final error')
    legend(fig,[swatch(*k[1:]) for k in lines]+[swatch('Endpoint family',PURPLE,'D')])
    return fig


def bar_force():
    fig, (a,b) = panels(['Force from the learned field','One interior update'])
    t = matrix('bar-force')
    n = t.samples
    line(a,n,t.pulled_force_error,RED,'s','-',markevery=[0,2,5,9,15,28,40,49,51,53,54])
    line(a,n,t.direct_force_error,BLUE,'o','--',markevery=[0,2,5,9,15,28,40,49,51,53,54])
    line(b,n,t.direct_force_error,BLUE,'o','--',markevery=[0,2,5,9,15,28,40,49,51,53,54])
    line(b,n,t.corrected_error,TEAL,'^','-',markevery=[0,2,5,9,15,28,40,49,51,53,54])
    line(b,n,t.upper_bound,INK,'','-.')
    for ax in (a,b):
        ax.set(xlabel='Training samples',ylabel='Interface force error')
        logaxis(ax,'x',[1,2,3,4],(8,15000))
    logaxis(a,'y',[-4,-2,0,2,4],(6.e-5,2.e4))
    logaxis(b,'y',[-8,-6,-4,-2,0],(5.e-9,1.65))
    legend(fig,[swatch('Pullback',RED,'s'),swatch('Nodal',BLUE,'o','--'),
                swatch('After Newton',TEAL,'^'),swatch('Upper bound',INK,ls='-.')])
    return fig


def observations():
    fig, (a,b) = panels(['Two prescribed reactions','Choosing the second reaction'])
    z = matrix('observations')
    keys = [(.1,'Small radius',BLUE,'o','-'),(.25,'Intermediate radius',RED,'s','--'),
            (1,'Unit radius',TEAL,'^','-.')]
    for r,_,c,m,ls in keys:
        t=choose(z,shared_radius=r)
        d=100*(1-t.adaptive_pair/t.fixed_pair)
        assert min(d)>-1.e-9
        line(a,t.load_margin,t.fixed_pair,c,m,ls,markevery=27)
        line(b,t.load_margin,np.maximum(0,d),c,m,ls,markevery=27)
    for ax in (a,b):
        logaxis(ax,'x',[-1,0,1],(.024,41))
        ax.set(xlabel='Load margin')
    a.set(ylabel='Relative error bound',ylim=(-.060,1.048),yticks=np.arange(6)*.2)
    b.set(ylabel='Reduction in the bound',ylim=(-.163,3.19),yticks=np.arange(7)*.5)
    legend(fig,[swatch(*k[1:]) for k in keys])
    return fig


def order():
    fig,(a,b)=panels(['Uniform order of the roots','A return to the target ball'])
    k = np.linspace(0,1,801)
    t = np.sqrt(1-k*k)
    a.fill_between(k,0,t,where=k>1/np.sqrt(2),facecolor='#d3e1f3')
    a.fill_between(k,0,t,where=k<=1/np.sqrt(2),facecolor=PALE)
    a.plot(k,t,color=BLUE,lw=1.8)
    a.vlines(1/np.sqrt(2),0,1/np.sqrt(2),color=TEAL,lw=1.9,linestyles='--')
    mark(a,[np.sqrt(.8)/.9],[0],RED,'D',62)
    mark(a,[.5],[.65],TEAL,'o',62)
    a.text(.27,.286,'Both classes',ha='center',fontsize=14.5)
    a.text(.811,.286,'Affine',ha='center',fontsize=14.5)
    a.set(xlabel='Physical contraction factor', ylabel='Learned contraction factor',
          xlim=(0,1.03),ylim=(-.055,1.07),xticks=np.arange(6)*.2,yticks=np.arange(6)*.2)
    h = matrix('hinged_path')
    s = h.fraction<=.17
    x, y = h.fraction[s], h.distance[s]
    b.axhline(.125,color=INK,ls='--',lw=1.6)
    line(b,x,y,RED,'','-',lw=2.2)
    b.fill_between(x,0,y,where=y<=.125,facecolor=PALE,zorder=0)
    mark(b,x[[125,200]],y[[125,200]],RED,'D',63)
    b.set(xlabel='Learned fraction',ylabel='Distance to the FE root',xlim=(-.006,.17),
          xticks=np.arange(5)*.04,ylim=(0,.20),yticks=np.arange(5)*.05)
    legend(fig,[swatch('FE patch bounds',TEAL,'o','none'),
                swatch('Piecewise affine example',RED,'D','none'),
                swatch('Target',INK,ls='--')])
    return fig


def limits():
    fig,(a,b)=panels(['Direction of the force error','Feedback in the learned reaction'])
    r = matrix('margins')
    line(a,r.direction,r.direction_limit,INK,'D','-',markevery=30)
    a.set(xlabel='Angle to the soft direction', ylabel='Critical force error',
          xlim=(-2.9,93),xticks=range(0,91,15),ylim=(.75,4.29),yticks=range(1,5))
    names=[('all_outputs','All outputs',TEAL,'o','-'),
           ('robust_root','Each model',BLUE,'^','--'),
           ('possible_root','Some model',RED,'s','-.')]
    for name,_,c,m,l in names:
        line(b,r.slope_error,r[name],c,m,l,markevery=30)
    b.set(xlabel='Feedback bound',ylabel='Critical force error',
          xlim=(-.025,.83),xticks=np.arange(5)*.2,ylim=(0,2),yticks=np.arange(5)*.5)
    legend(fig,[swatch('Exact root',INK,'D')]+[swatch(*x[1:]) for x in names])
    return fig


def restart_bounds():
    fig,(a,b)=panels(['Repeated updates from one read','Two growth bounds at a trial'])
    t = matrix('restarts')
    for g,c,m,ls in [(.125,TEAL,'o','-'),(.25,BLUE,'^','--'),(.4,RED,'s','-.')]:
        w=choose(t,slope=15/64,feedback=g)
        line(a,w.updates[:8],w.factor[:8],c,m,ls)
    a.axhline(1,color=INK,ls=':',lw=1.65)
    a.set(xlabel='Updates per refresh',ylabel='Worst error ratio',xlim=(.68,8.32),
          xticks=range(1,9),ylim=(.18,1.18),yticks=np.arange(5)*.2+.2)
    d=matrix('margins')
    b.axvspan(0,.7,color=PALE)
    b.axvspan(2.1,2.4,color=FIRE)
    b.text(.349,2.78,'Safe',va='center',ha='center',fontsize=14.5)
    b.text(1.41,2.78,'Undecided',va='center',ha='center',fontsize=14.5)
    b.text(2.25,2.03,'Excluded',ha='center',va='center',rotation=90,fontsize=14.5)
    b.axhline(1,color=INK,ls=':',lw=1.65)
    for name,style in [('lower','-.'),('upper','-')]:
        line(b,d.measured_error,d[name],INK,'',style,lw=1.65)
    b.set(xlim=(-.069,2.4),ylim=(0,3.28),yticks=range(4),xticks=np.arange(5)*.6,
          xlabel='Force error at equilibrium',ylabel='Displacement error')
    legend(fig,[swatch('Feedback 0.125',TEAL,'o'),swatch('Feedback 0.25',BLUE,'^','--'),
                swatch('Feedback 0.4',RED,'s','-.'),swatch('Unit level',INK,ls=':')])
    return fig


def optimal_grid():
    fig,(a,b) = panels(['Four scalar tests','Loss with a finite grid'])
    t = matrix('sampling')
    specs = [(0,1,'Full interval',BLUE,'o','-'),(.2,.8,'Central interval',RED,'s','--'),
             (.5,.8,'Short interval',TEAL,'^','-.')]
    for L,U,_,col,mk,ls in specs:
        v = choose(t,lower=L,upper=U,tests=4)
        x = np.sort(np.r_[np.linspace(L,U,801),v.coordinate,v.test,U])
        z = np.array([x**2/y+(1-x)**2/(1-y) for y in v.test])
        loss = 100*(np.sqrt(np.min(z,axis=0))-1)
        assert abs(max(loss)-100*(1/v.multiplier[0]-1))<1.e-9
        line(a,x,loss,col,'',ls,lw=1.8)
        mark(a,v.test,np.zeros(4),col,mk,37)
        s = choose(t,lower=L,upper=U,index=0)
        line(b,s.tests,100*(1/s.multiplier-1),col,mk,ls,markevery=4)
    a.set(xlabel='Share of the first term',ylabel='Excess allowance',
          xlim=(-.018,1.018),xticks=np.arange(6)*.2,ylim=(-.36,5.74),yticks=range(6))
    logaxis(b,'y',[-3,-2,-1,0,1,2],(.0008,64))
    b.set(xlabel='Number of tests',ylabel='Worst excess allowance',
          xlim=(-.15,33.2),xticks=[1,8,16,24,32])
    legend(fig,[swatch(*x[2:]) for x in specs])
    return fig


def weights():
    fig,(a,b)=panels(['Price of the cheapest test','Approach to cubic growth'])
    m = matrix('weights')
    line(a,m.price,m.hi,BLUE,'o','-',markevery=18)
    line(a,m.price,m.quadratic_hi,RED,'s','--',markevery=(9,18))
    a.set(xlabel='Minimum baseline price',ylabel='Critical multiplier',
          xlim=(.51,21.6),xticks=range(1,22,5),ylim=(.8,15))
    logaxis(a,'y',[0,1],(.78,16))
    a.set_yticks([1,2,4,8,12],['1','2','4','8','12'])
    s = m.step_shift
    b.fill_between(s,m.cubic_lower,m.cubic_upper,color=PALE)
    b.plot(s,m.cubic_lower,color=TEAL,lw=1.25)
    b.plot(s,m.cubic_upper,color=TEAL,lw=1.25)
    b.axhline(.25,lw=1.7,color=INK,ls='-.')
    logaxis(b,'x',[2,3],(15,5500))
    b.set_xticks([20,80,320,1280,5120],['20','80','320','1280','5120'])
    b.set(xlabel='Step shift',ylabel='Scaled multiplier',ylim=(.19,1.02),
          yticks=[.25,.5,.75,1.])
    legend(fig,[swatch('Switching',BLUE,'o'),swatch('Common quadratic',RED,'s','--'),
                Patch(facecolor=PALE,edgecolor=TEAL,label='Analytic bounds'),
                swatch('Limit',INK,ls='-.')])
    return fig


def timings():
    fig,axes = panels(['FE and corrected solves','Interior initialization'])
    t = matrix('timing')
    for a,pairs in zip(axes,[
            [('FE-IQN','Cold FE'),('FE-warm','Warm FE'),
             ('solve-1','Full refresh'),('read-1','Inexact refresh')],
            [('copy','Copy'),('carry','Increment'),
             ('copy-fit','Copy and IQN'),('carry-fit','Increment and IQN')]]):
        labels=[]
        for i,(key,text) in enumerate(pairs):
            row=choose(t,method=key)[0]
            w=methods(key)
            assert row.rounds==11 and min(w.iterations)>0 and max(w.final_residual)<1.e-8
            y = 3-i
            a.hlines(y,row.minimum,row.maximum,color=BLUE,lw=1.9)
            a.vlines([row.minimum,row.maximum],y-.09,y+.09,color=BLUE,lw=1.75)
            mark(a,[row.median],[y],RED,'o',51)
            a.text(row.median,y+.2,text,ha='center',va='bottom',fontsize=14.5)
            labels.append(text)
        a.grid(False)
        a.grid(axis='x',color=GRID,lw=.8)
        a.set(yticks=[],ylim=(-.5,3.87),xlabel='Time per batch')
    axes[0].set(xlim=(0,1.),xticks=np.arange(6)*.2)
    axes[1].set(xlim=(.112,.361),xticks=np.arange(5)*.05+.15)
    legend(fig,[swatch('Observed range',BLUE),swatch('Median of eleven runs',RED,'o','none')])
    return fig


def amplification():
    fig,(a,b)=panels(['Displacement during iteration','Separation of two trajectories'])
    t=matrix('sensitivity')
    keys=[(1.,'Raw step',RED,'s','-'),(.25,'Quarter step',BLUE,'o','--')]
    for w,_,c,m,l in keys:
        s=choose(t,relaxation=w)
        line(a,s.iteration,s.first_trace,c,m,l,markevery=(1,6),lw=1.45)
        line(b,s.iteration[1:],s.separation[1:],c,m,l,markevery=(0,6),lw=1.55)
    a.set(ylabel='Interface displacement',ylim=(-22,25),yticks=[-20,-10,0,10,20])
    b.axhline(t.stable_bound[0],color=TEAL,ls='-.',lw=1.9)
    logaxis(b,'y',[-16,-12,-8,-4,0],(4.e-17,1.7))
    b.set(ylabel='Absolute displacement difference')
    for ax in (a,b):
        ax.set(xlabel='Schwarz iteration',xlim=(-1,83),xticks=[0,20,40,60,80])
    legend(fig,[swatch(*k[1:]) for k in keys]+
           [swatch('Quarter-step bound',TEAL,ls='-.')])
    return fig


def comparison():
    data = matrix('comparison')
    fig, (a, b) = panels(['Interface responses', 'Iteration from equilibrium'])
    for ax in (a, b):
        ax.set_ylim(-.002, .043)
        ax.set_yticks([0, .01, .02, .03, .04], ['0', '0.01', '0.02', '0.03', '0.04'])
    a.set_xlim(-.002, .042)
    a.set_xticks([0, .01, .02, .03, .04], ['0', '0.01', '0.02', '0.03', '0.04'])
    a.set(xlabel='Input displacement', ylabel='Returned displacement')
    b.set(xlim=(-.46, 10.45), xlabel='Interface update', ylabel='Displacement error')
    b.set_xticks(range(0, 11, 2))
    a.plot(data.trial, data.trial, '--', color=INK, lw=1.6)
    for tag, color, marker, style, root in [('a', BLUE, 'o', '-', .02),
                                            ('b', RED, 's', '-.', .03)]:
        line(a, data.trial, data['response_'+tag], color, '', style)
        mark(a, root, root, color, marker, size=76)
        line(b, data['update'], data['iterate_'+tag], color, marker, style)
    legend(fig, [swatch('Model A', BLUE, 'o'), swatch('Model B', RED, 's', '-.'),
                 swatch('Identity', INK, '', '--')])
    return fig


def mobile(fig, name):
    """Retain the point sizes of the original axes and reorder in reading order."""
    old_w, old_h = fig.get_size_inches()
    axes = list(fig.axes)
    rectangles = [a.get_position().bounds for a in axes]
    p = [t.get_position() for t in fig.texts]
    if name=='fields':
        assert len(axes)==5 and len(p)==6
        w, h = 4.48, 11.86
        fig.set_size_inches(w,h)
        offsets = [.03,3.18,7.58]
        for j, a in enumerate(axes[:3]):
            x, y, u, v = rectangles[j]
            ox = (w-u*old_w)/2+.13
            a.set_position([ox/w,(h-offsets[j]-(1-y)*old_h)/h,u*old_w/w,v*old_h/h])
            for k in (2*j,2*j+1):
                cx,cy = p[k]
                fig.texts[k].set_position(((ox+(cx-x)*old_w)/w,1-(offsets[j]+(1-cy)*old_h)/h))
        for j, c in enumerate(axes[3:]):
            c.set_position([.115,1-(6.57+4.4*j)/h,.77,.145/h])
        return
    assert len(fig.legends)==1
    old = fig.legends[0]
    handles = old.legend_handles
    labels = [q.get_text() for q in old.get_texts()]
    old.remove()
    n = len(axes)
    assert len(p)==2*n
    # Allow extra room for long captions such as the safe-step interval.
    ncol = 1 if name in ('path','ordering','rates','weights','common','grid',
                         'observations','work','cycle','relaxation') else 2
    lines = (len(labels)+ncol-1)//ncol
    stride = 4.84
    bottom = .28+lines*.338
    w, h = 6.08, n*stride+bottom
    fig.set_size_inches(w,h)
    for i, a in enumerate(axes):
        x,y,u,v=rectangles[i]
        top = h-i*stride-.795
        left = .094*12
        a.set_position([left/w,(top-v*old_h)/h,old_w*u/w,old_h*v/h])
        for k in (2*i,2*i+1):
            tx = left+(p[k][0]-x)*old_w
            fig.texts[k].set_position((tx/w,(top+.448)/h))
    fig.legend(handles=handles, labels=labels, loc='center', frameon=False,
               ncol=ncol, fontsize=14.5, bbox_to_anchor=(.5,.502*bottom/h),
               handlelength=1.8, labelspacing=.391,columnspacing=1.,handletextpad=.46)


def assess(fig,name):
    """Check center alignment, text clearances and measured data limits."""
    fig.canvas.draw()
    render = fig.canvas.get_renderer()
    size = fig.bbox
    texts = list(fig.texts)
    for leg in fig.legends:
        texts.extend(leg.get_texts())
    count = 3 if name=='fields' else len(fig.axes)
    for i,a in enumerate(fig.axes):
        if i<count:
            center = (a.get_position().x0+a.get_position().x1)*.5
            panel,heading = texts[2*i:2*i+2]
            assert abs(heading.get_position()[0]-center)<1.e-7
            assert panel.get_text()=='('+chr(97+i)+')'
            assert panel.get_window_extent(render).x1+4 < heading.get_window_extent(render).x0
            assert a.bbox.y1+4 < panel.get_window_extent(render).y0
        texts.extend([a.xaxis.label,a.yaxis.label,*a.texts])
        for axis,limits in [(a.xaxis,a.get_xlim()),(a.yaxis,a.get_ylim())]:
            low,high = sorted(limits)
            for tick in axis.get_major_ticks():
                if low<=tick.get_loc()<=high:
                    texts.extend([tick.label1,tick.label2])
        # Reference diagonals can run past the box. Require all data markers
        # to lie inside the axes, including zero, the last update and the cap.
        for obj in a.lines:
            if obj.get_marker() not in ['','None',None,' ']:
                points = obj.get_transform().transform(obj.get_xydata())
                check_points(a,name,points)
        for obj in a.collections:
            if type(obj).__name__=='PathCollection':
                points = obj.get_offset_transform().transform(obj.get_offsets())
                check_points(a,name,points)
    if name=='fields':
        for j in range(3):
            bar = fig.axes[3+(j==2)].bbox
            assert fig.axes[j].xaxis.label.get_window_extent(render).y0 > bar.y1+8
    boxes=[]
    for obj in texts:
        if not obj.get_visible() or not obj.get_text().strip():
            continue
        b = obj.get_window_extent(render)
        if b.x1<=0 or b.y1<=0 or b.x0>=size.width or b.y0>=size.height:
            raise ValueError((name,obj.get_text(),b,'outside'))
        space = min(b.x0,b.y0,size.x1-b.x1,size.y1-b.y1)
        if space<1.0:
            raise ValueError((name,obj.get_text(),space,'edge'))
        for text,other in boxes:
            if min(b.x1,other.x1)>max(b.x0,other.x0)+.4 and (
                    min(b.y1,other.y1)>max(b.y0,other.y0)+.4):
                raise ValueError((name,obj.get_text(),text,'overlap',b,other))
        boxes.append((obj.get_text(),b))


def check_points(ax,name,xy):
    x,y=np.array(xy).T
    r=ax.bbox
    assert min(min(x)-r.x0,min(y)-r.y0,r.x1-max(x),r.y1-max(y))>=-.1, (name,r,x,y)


def write_svg(fig,target,stem,preview):
    dest = target/(stem+'.svg')
    fig.savefig(dest, metadata={'Date':None})
    dest.write_bytes(b'\n'.join(row.rstrip() for row in dest.read_bytes().splitlines())+b'\n')
    if preview:
        fig.savefig(target/(stem+'.png'),dpi=90)


PLATES = {
    'fields': fields,
    'history': histories,
    'prediction': agreement,
    'path': paths,
    'rates': itercount,
    'relaxation': relax,
    'basin': basin,
    'transfer': transfer,
    'tangent': tangent,
    'common': common,
    'correction': one_step,
    'refresh': refresh,
    'work': work,
    'timing': timings,
    'calibration': bar_fit,
    'barcost': bar_solver,
    'cycle': bar_flip,
    'sensitivity': amplification,
    'memory': bar_age,
    'training': bar_force,
    'observations': observations,
    'ordering': order,
    'limits': limits,
    'policy': restart_bounds,
    'grid': optimal_grid,
    'weights': weights,
    'comparison': comparison,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--preview',type=Path)
    parser.add_argument('--select', nargs='+')
    args = parser.parse_args()
    configure()
    plt.rcParams.update({'axes.labelweight':'bold','mathtext.fontset':'stix',
                         'svg.hashsalt':'DDM-coupling'})
    target = args.preview or OUT
    target.mkdir(exist_ok=True, parents=True)
    if args.select:
        assert args.preview and set(args.select).issubset(PLATES)
    with PdfPages(target/'coupling.pdf', metadata={
            'CreationDate':None, 'ModDate':None,
            'Title':'Physical accuracy in nonlinear interface iterations'}) as book:
        for name in args.select or PLATES:
            print(name, flush=True)
            fig = PLATES[name]()
            assess(fig,name)
            book.savefig(fig)
            write_svg(fig,target,name,args.preview)
            mobile(fig,name)
            assess(fig,name)
            write_svg(fig,target,name+'-mobile',args.preview)
            plt.close(fig)
    if not args.preview:
        files = [HERE/'figures.py', OUT/'coupling.pdf', *sorted(DATA.glob('*.csv')),
                 *sorted(DATA.glob('*.json')), *(OUT/(k+ext) for k in PLATES
                 for ext in ('.svg','-mobile.svg'))]
        (HERE/'figures.sha256').write_bytes(''.join(
            f'{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(HERE).as_posix()}\n'
            for p in files).encode())


if __name__ == '__main__':
    main()
