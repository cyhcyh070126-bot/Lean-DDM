"""Independent dense tests. Run in run-local after symbolic.py, as documented."""
import json, os
from pathlib import Path
from itertools import product
for key in ("MKL_NUM_THREADS","OPENBLAS_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[key]="1"
import numpy as np
from scipy.linalg import cholesky, solve_triangular, svd, solve

def assemble(mask,tables):
    n=len(mask)
    free={(i,j):i*(2*n-1)+j-1 for i in range(2*n+1) for j in range(1,2*n)}
    H,J,C=np.zeros((3,len(free),len(free)))
    order=[(0,0),(2,0),(2,2),(0,2),(1,0),(2,1),(1,2),(0,1),(1,1)]
    for (i,j),flip in np.ndenumerate(mask):
        positions=[(2*i+a,2*j+b) for a,b in order]
        local,glob=zip(*[(a,free[p]) for a,p in enumerate(positions) if p in free])
        for M,key in zip((H,J,C),("left","right","cross")):
            M[np.ix_(glob,glob)]+=tables[key if flip else "left"][np.ix_(local,local)]
    return H,J,C

def measure(A,B,C,delta=0.005):
    L,U=[cholesky(T,lower=True) for T in (A,B)]
    W=solve_triangular(U,solve_triangular(L,C,lower=True).T,lower=True).T
    _,s,Vh=svd(W,full_matrices=False)
    beta=s[-1]
    x=solve_triangular(U.T,Vh[-1])
    bn=lambda v:np.linalg.norm(U.T@v)
    an=lambda v:np.linalg.norm(L.T@v)
    assert abs(bn(x)-1)<2e-12
    T=lambda q:solve(A,C@q,assume_a="pos")
    R=lambda p:solve(B,C.T@p,assume_a="pos")
    y=T(x)
    assert abs(an(y)-beta)<3e-12
    z=R(y)
    e1=bn(z-beta**2*x)
    e2=bn(R(T(z))-beta**4*x)
    assert max(e1,e2)<5e-12
    # A non-extremal pair checks the weighted adjoint in unscaled coordinates.
    i=np.arange(len(x))
    q=np.cos(i*.37)
    v=np.sin(i*.71)
    a=T(q)@(A@v)
    b=q@(B@R(v))
    assert abs(a-b)<5e-12*(1+abs(a)+abs(b))
    bound=1. if beta<=delta else delta/beta
    # Two indistinguishable data. A nonzero guess at zero cannot help.
    for sign in (-1,1):
        xx=sign*bound*x
        noise=-T(xx)
        assert an(noise)<=delta+4e-12 and bn(xx)<=1+3e-12
        assert an(T(xx)+noise)<1e-13
    guess=.2*q/bn(q)
    assert max(bn(guess-bound*x),bn(guess+bound*x))>=bound-2e-12
    if beta>delta:
        worst=solve(C,A@(bound*y))
        assert abs(bn(worst)-bound)<2e-10
    return dict(beta=float(beta),round_trip=float(bn(z)),minimax_norm=float(bound),
                mode_residual=float(max(e1,e2)))

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    assert measure(np.eye(2),np.eye(2),np.diag([1.,0.]),0.)["minimax_norm"]==1.
    assert measure(np.eye(2),np.eye(2),np.diag([1.,.125]),0.)["minimax_norm"]==0.
    assert measure(np.eye(2),np.eye(2),np.diag([1.,.125]),.125)["minimax_norm"]==1.
    assert measure(np.eye(2),np.eye(2),np.diag([1.,.125]),.0625)["minimax_norm"]==.5
    data=json.loads(Path("rational.json").read_bytes())
    tables={k:np.asarray(data[k],float)/720 for k in ("left","right","cross")}
    small=[]
    for n in (2,3):
        for bits in product((False,True),repeat=n*n):
            small.append(measure(*assemble(np.reshape(bits,(n,n)),tables)))
    assert len(small)==528
    rows=[]
    for n in (8,12,16,20):
        i,j=np.indices((n,n))
        for tag,mask in [("rows",j%2==0),("checker",(i+j)%2==0),("left",i<n//2),("all",i>=0)]:
            assert mask.sum()==(n*n if tag=="all" else n*n//2)
            r=measure(*assemble(mask,tables))
            rows.append(dict(n=n,layout=tag,**r))
            print(n,tag,*(format(x,".10g") for x in r.values()),flush=True)
    err=max(t["mode_residual"] for t in small+rows)
    print(len(small),len(rows),"maximum absolute mode residual",err,flush=True)
    tab=dict(noise_norm=.005,small_count=len(small),controls=4,max_residual=err,examples=rows)
    ref=Path(__file__).with_name("results.json")
    if ref.is_file():
        saved=json.loads(ref.read_bytes())["examples"]
        assert len(saved)==len(rows)
        for a,b in zip(saved,rows):
            assert (a["n"],a["layout"])==(b["n"],b["layout"])
            assert max(abs(a[k]-b[k]) for k in r)<2e-10
    Path("recomputed.json").write_text(json.dumps(tab,indent=2)+"\n",encoding="utf8")
