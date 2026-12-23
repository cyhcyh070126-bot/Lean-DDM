"""Reconstruct two recorded P1 Schwarz trajectories on the same grid."""
from pathlib import Path
import csv
import sys

import matplotlib
matplotlib.use('Agg')
from matplotlib import pyplot as plt, colors
import numpy as np
from PIL import Image

HERE=Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'Experiments'/'Figures'))
from overlap import dirichlet, TABLE

def history(den):
    m=64
    assert m%den==0
    w=m//den
    a,b=m+w,m-w
    y=np.arange(m+1)/m
    ref=np.outer(y,np.arange(2*m+1)/m)
    extend=dirichlet(a,m)
    waves=np.sin(np.outer(y,[np.pi,3*np.pi]))
    waves[[0,-1]]=0
    g=ref[:,a]+waves@np.array([1.,.2])
    frames=[]
    with TABLE.open(encoding="utf8") as fh:
        table=[d for d in csv.DictReader(fh) if int(d['mesh'])==m and int(d['denominator'])==den]
    for i,row in enumerate(table):
        left=ref[:,:a+1].copy()
        left[:,-1]=g
        left=extend(left)
        right=ref[:,b:].copy()
        right[:,0]=left[:,b]
        right=extend(right)
        ret=right[:,a-b]
        el=np.abs(left-ref[:,:a+1])
        er=np.abs(right-ref[:,b:])
        e=max(el.max(),er.max())
        change=np.abs(ret-g).max()
        assert int(row['n'])==i
        np.testing.assert_allclose([e,change,change/(1-(b/a)**2)],
            [float(row[k]) for k in ('error','change','bound')],rtol=1e-9,atol=3e-12)
        frames.append((el,er,e))
        g=ret
    assert frames[-1][2]<=1e-8<frames[-2][2]
    return frames

ink='#000000'
teal,red='#00766e','#b43d35'
plt.rcParams.update({'font.family':'Times New Roman','mathtext.fontset':'stix',
    'text.color':ink,'axes.labelcolor':ink,'xtick.color':ink,'ytick.color':ink,
    'axes.edgecolor':ink,'axes.spines.top':False,'axes.spines.right':False,
    'axes.linewidth':1.28,'xtick.major.width':1.17,'ytick.major.width':1.17,
    'font.size':15.5,'axes.labelsize':17,'xtick.labelsize':15.5,'ytick.labelsize':15.5})

def film():
    series=[history(16),history(8)]
    assert [len(t) for t in series]==[25,13]
    fig=plt.figure(figsize=(12.8,9),dpi=160)
    norm=colors.LogNorm(1e-9,1,clip=True)
    cmap=plt.get_cmap('magma')
    maps=[];titles=[]
    for i,(x,width,h) in enumerate(zip([.037,.535],[16,8],series)):
        center = x + (.22 + .204)/2
        fig.text(x,.944,'('+'ab'[i]+')',fontsize=20,fontweight='bold')
        fig.text(center,.944,r'Overlap width $'+('1/8' if i==0 else '1/4')+'$',ha='center',fontsize=20,fontweight='bold')
        titles.append(fig.text(center,.9,'',fontsize=16,ha='center',color=[teal,red][i]))
        imgs=[]
        a,b=1+1/width,1-1/width
        for k in [0,1]:
            ax=fig.add_axes([x+k*.22,.618,.204,.245])
            lo,hi=(0,a) if not k else (b,2)
            im=ax.imshow(np.maximum(h[0][k],1e-9),origin='lower',cmap=cmap,norm=norm,extent=[lo,hi,0,1],
                         aspect='equal',interpolation='nearest')
            ax.set_xticks([]);ax.set_yticks([])
            for spine in ax.spines.values():spine.set_visible(False)
            ax.axvline(a if k else b,c='#fff',lw=1.4,linestyle=(0,(3,2)))
            ax.set_xlabel(['Left solve','Right solve'][k],labelpad=5,fontsize=17)
            imgs.append(im)
        maps.append(imgs)
    bar=fig.add_axes([.207,.526,.586,.016])
    cb=fig.colorbar(im,cax=bar,orientation='horizontal',ticks=[10.**j for j in range(-9,1)])
    cb.ax.minorticks_off()
    cb.set_label(r'Absolute nodal error',labelpad=2)
    ax=fig.add_axes([.107,.157,.832,.247])
    ax.set_yscale('log')
    ax.set_xlim(-.35,24.35);ax.set_ylim(1.1e-9,1.7)
    ax.set_xticks(np.arange(0,25,2))
    ax.set_yticks([10.**(-i) for i in range(0,9,2)])
    ax.grid(axis='y',lw=.65,color='#c5d1d8');ax.set_axisbelow(True)
    ax.set_xlabel(r'Sweep index',labelpad=4)
    ax.set_ylabel(r'Maximum error',labelpad=7)
    ax.axhline(1e-8,c='#607382',lw=1.1,ls=(0,(3,3)))
    bars=[ax.plot([],[],ls=ls,lw=2,marker=mk,mew=1.5,ms=5.7,mfc='white',color=color,
                  label='Overlap '+name)[0] for name,mk,ls,color in [('1/8','o','-',teal),('1/4','s','--',red)]]
    ax.legend(loc='upper center',bbox_to_anchor=(.5,-.317),ncol=2,frameon=False,columnspacing=3)
    cursor=ax.axvline(0,lw=1,color='#95a7b4',alpha=.8,zorder=0)
    full=[]
    for n in range(25):
        for i,h in enumerate(series):
            j=min(n,len(h)-1)
            for k in [0,1]:maps[i][k].set_data(np.maximum(h[j][k],1e-9))
            v=h[j][2]
            e=int(np.floor(np.log10(v)))
            s=r'$n='+str(j)+r'\qquad E_n='+f'{v/10**e:.2f}'+r'\times 10^{'+str(e)+'}$'
            if j==len(h)-1:s+='   ·   stopped'
            titles[i].set_text(s)
            bars[i].set_data(np.arange(j+1),[a[2] for a in h[:j+1]])
        cursor.set_xdata([n,n])
        fig.canvas.draw()
        frame=Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[:,:,:3].copy())
        if n in (0,12,24) and '--frames' in sys.argv:frame.save(HERE/f'sweep{n}.png')
        small=frame.resize((1536,1080),Image.Resampling.LANCZOS)
        if n==0:palette=small.quantize(colors=256)
        full.append(small.quantize(palette=palette,dither=Image.Dither.NONE))
    plt.close(fig)
    full[0].save(HERE/'media'/'sweeps.gif',save_all=True,append_images=full[1:],
          duration=[1250]+[430]*11+[1300]+[430]*11+[2300],loop=0,optimize=False,disposal=1)
    print('38 FE snapshots match the recorded maximum, increment and bound. Stops at indices 24 and 12.')

if __name__=='__main__':
    film()
