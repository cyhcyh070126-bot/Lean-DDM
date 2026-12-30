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
plt.rcParams.update({
    'font.family':'Times New Roman', 'mathtext.fontset':'stix',
    'text.color':ink, 'axes.labelcolor':ink, 'xtick.color':ink, 'ytick.color':ink,
    'axes.edgecolor':ink, 'axes.spines.top':False, 'axes.spines.right':False,
    'axes.linewidth':1.28, 'xtick.major.width':1.17, 'ytick.major.width':1.17,
    'font.size':18.2, 'axes.labelsize':24.8, 'axes.labelweight':'bold',
    'xtick.labelsize':18.2, 'ytick.labelsize':18.2})


def film(series, narrow):
    # All lengths on the design canvas are points. Use a second row for
    # the fields when there is only one column. The two histories stay together.
    w = 432 if narrow else 864
    field_height = 306 if narrow else 300
    scale_y = field_height * (2 if narrow else 1)
    height = scale_y + 466
    fig=plt.figure(figsize=(w/72,height/72),dpi=216)
    norm=colors.LogNorm(1e-9,1,clip=True)
    cmap=plt.get_cmap('magma')
    maps=[]; titles=[]

    def title(i,x,y,center,s):
        fig.text(x/w,1-(y+28)/height,f"({chr(97+i)})",fontsize=24.8,weight="bold")
        fig.text(center/w,1-(y+28)/height,s,ha="center",fontsize=24.8,weight="bold")

    def region(x,y,width,depth):
        return fig.add_axes([x/w,1-(y+depth)/height,width/w,depth/height])

    for i,(den,h) in enumerate(zip([16,8],series,strict=True)):
        y=i*field_height if narrow else 0
        x=0 if narrow else 432*i
        center=x+216
        title(i,x+8,y,center,"Overlap width "+("1/8" if i==0 else "1/4"))
        titles.append(fig.text(center/w,1-(y+59)/height,'',fontsize=19,ha='center',color=[teal,red][i]))
        imgs=[]
        a,b=1+1/den,1-1/den
        for k in (0,1):
            ax=region(x+19+k*205,y+73,189,174)
            lo,hi=(0,a) if not k else (b,2)
            im=ax.imshow(np.maximum(h[0][k],1e-9),origin='lower',cmap=cmap,norm=norm,
                         extent=[lo,hi,0,1],aspect='equal',interpolation='nearest')
            ax.set_xticks([]); ax.set_yticks([])
            for spine in ax.spines.values():
                spine.set_visible(False)
            ax.axvline(a if k else b,c='white',lw=1.4,linestyle=(0,(3,2)))
            fig.text((x+113.5+205*k)/w,1-(y+275)/height,('Left solve','Right solve')[k],
                     ha='center',fontsize=20)
            imgs.append(im)
        maps.append(imgs)
    bw=368 if narrow else 540
    bar=region((w-bw)/2,scale_y, bw, 15)
    cb=fig.colorbar(im,cax=bar,orientation='horizontal',ticks=[10.**j for j in range(-9,1)])
    cb.ax.minorticks_off()
    cb.ax.tick_params(pad=7)
    cb.set_label('Absolute nodal error',labelpad=5)

    left=93
    span=w-left-24
    title(2,8,scale_y+103,left+span/2,"Convergence")
    ax=region(left,scale_y+155,span,183)
    ax.set_yscale('log')
    ax.set_xlim(-.35,24.35);ax.set_ylim(1.1e-9,1.7)
    ax.set_xticks(np.arange(0,25,2))
    ax.set_yticks([10.**(-i) for i in range(0,9,2)])
    ax.grid(axis='y',lw=.65,color='#c5d1d8');ax.set_axisbelow(True)
    ax.tick_params(pad=6)
    ax.set_xlabel(r'$\mathbfit{n}$',labelpad=4)
    ax.set_ylabel(r'$\mathbfit{E}_{\mathbfit{n}}$',labelpad=6)
    ax.axhline(1e-8,c='#607382',lw=1.1,ls=(0,(3,3)))
    bars=[ax.plot([],[],ls=ls,lw=2,marker=mk,mew=1.5,ms=6,mfc='white',color=color,
                  label='Overlap '+name)[0] for name,mk,ls,color in [('1/8','o','-',teal),('1/4','s','--',red)]]
    fig.legend(loc='lower center',bbox_to_anchor=(.5,4/height),ncol=2,frameon=False,columnspacing=2.5)
    cursor=ax.axvline(0,lw=1,color='#95a7b4',alpha=.8,zorder=0)
    full=[]
    stem="sweeps-mobile" if narrow else "sweeps"
    for n in range(25):
        for i,h in enumerate(series):
            j=min(n,len(h)-1)
            for k in (0,1):
                maps[i][k].set_data(np.maximum(h[j][k],1e-9))
            v=h[j][2]
            e=int(np.floor(np.log10(v)))
            s=r'$n='+str(j)+r'\qquad E_n='+f'{v/10**e:.2f}'+r'\times 10^{'+str(e)+'}$'
            if j==len(h)-1:
                s+='   ·   stopped'
            titles[i].set_text(s)
            bars[i].set_data(np.arange(j+1),[a[2] for a in h[:j+1]])
        cursor.set_xdata([n,n])
        fig.canvas.draw()
        renderer=fig.canvas.get_renderer()
        for item in [*fig.texts,*fig.legends,bar,ax]:
            box=item.get_tightbbox(renderer)
            assert fig.bbox.contains(box.x0,box.y0) and fig.bbox.contains(box.x1,box.y1), (n,box)
        frame=Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[:,:,:3].copy())
        if n in (0,12,24) and '--frames' in sys.argv:
            frame.save(HERE/f'{stem}{n}.png')
        scaled=frame.resize((2*w,2*height),Image.Resampling.LANCZOS)
        if n==0:
            # Cover the entire logarithmic scale, including the dark end reached
            # only on the last sweeps. Reserve shades for type and curve markers.
            palette=Image.new("P",(1,1))
            hues=cmap(np.linspace(0,1,176),bytes=True)[:,:3]
            ramps=[np.linspace(colors.to_rgb(c),[1,1,1],nsteps)
                   for c,nsteps in (("black",30),(teal,20),(red,20),("#607382",10))]
            shades=np.rint(np.vstack(ramps)*255).astype("uint8")
            palette.putpalette(np.vstack([hues,shades]).ravel().tolist())
        if n==24:
            scaled.save(HERE/'media'/(stem+'-still.webp'),lossless=True)
        full.append(scaled.quantize(palette=palette,dither=Image.Dither.NONE))
    plt.close(fig)
    full[0].save(HERE/'media'/(stem+'.gif'),save_all=True,append_images=full[1:],
          duration=[1250]+[430]*11+[1300]+[430]*11+[2300],loop=0,optimize=False,disposal=1)


if __name__=='__main__':
    result=[history(16),history(8)]
    assert [len(t) for t in result]==[25,13]
    for narrow in (False,True):
        film(result,narrow)
    print('38 FE snapshots match the recorded maximum, increment and bound. Stops at indices 24 and 12.')
