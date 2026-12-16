"""Exact rational two-patch assembly independent of the polynomial formulas."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import chain
import csv
import io
import sys

if not __debug__:
    raise RuntimeError("Enable Python assertions")

def sub(x,y):
    return [a-b for a,b in zip(x,y,strict=True)]

def scale(t,x):
    return [t*a for a in x]

def dot(x,y):
    return sum((a*b for a,b in zip(x,y,strict=True)),Q())

def K(x):
    z=[0,*x,0]
    return [2*z[i]-z[i-1]-z[i+1] for i in range(1,len(z)-1)]

def thomas(f):
    p,y=[],[]
    for v in f:
        p.append(2-(1/p[-1] if p else Q()))
        y.append(v+(y[-1]/p[-2] if y else Q()))
    x=[Q()]*len(f)
    for i in reversed(range(len(f))):
        x[i]=(y[i]+(x[i+1] if i+1<len(f) else 0))/p[i]
    assert K(x)==f
    return x

def patch(m,k):
    left=2*m-k
    assert 1<=k<=m
    def M(f):
        return thomas(f[:left])[:m]+thomas(f[k:])[m-k:]
    def A(x):
        return M(K(x))
    def R(x):
        return [x[k-1],x[2*m-k]]
    def P(b):
        x=[Q()]*(2*m)
        x[k-1],x[2*m-k]=b
        return x
    def B(b):
        return R(A(P(b)))
    return M,A,R,P,B

def step(r,w):
    return dot(r,w)/dot(w,w)

def check(m,k,b):
    M,A,R,P,B=patch(m,k)
    r=P(b)
    w=A(r)
    y=B(b)
    assert R(w)==y
    full,face=step(r,w),step(b,y)
    assert full>0 and face>0
    # Recover an actual original right-hand side in the full trial space.
    L=2*m+1-k
    theta=Q(k,L)**2
    z=sub(r,w)
    x=sub(r,scale(1/(1-theta),sub(A(z),scale(2,z))))
    assert M(K(x))==r
    v=scale(1/(1-theta),sub(scale(2,b),y))
    assert B(v)==list(b) and R(x)==v
    missing=sum(i*i for i in range(1,m+1) if i!=k)
    D=dot(y,y)*L**2
    q=full/face
    assert q==D/(D+missing*dot(b,b))
    low=Q((L-k)**2,(L-k)**2+missing)
    high=Q((L+k)**2,(L+k)**2+missing)
    assert low<=q<=high<=Q(72,m)
    if b[0]==b[1]:
        assert q==low
    if b[0]==-b[1]:
        assert q==high
    e=sub(r,scale(full,w))
    u=sub(b,scale(face,y))
    assert dot(e,w)==dot(u,y)==0
    gain=1-dot(e,e)/dot(r,r)
    assert 0<=gain<=q
    assert dot(R(e),R(e))-dot(u,u)==dot(R(e),y)**2/dot(y,y)
    assert dot(R(e),y)==-sum(e[i]*w[i] for i in range(2*m) if i not in (k-1,2*m-k))
    return full,face,q,gain

def verify():
    M,A,R,P,B=patch(2,1)
    q=M([Q(2,5),Q(4,5),Q(-2,5),Q()])
    assert dot(q,q)==1 and dot(R(q),R(q))==Q(9,25)
    assert A(q)[3]!=0 and B(R(q))[1]!=0
    grid=list(chain(((m,k) for m in range(2,17) for k in range(1,m+1)),
          ((m,k) for m in [32,64,128,256,512] for k in [1,m//2,m-1,m])))
    loads=[(1,1),(1,-1),(1,0),(2,-3),(-4,-1)]
    out=io.StringIO()
    tab=csv.writer(out,lineterminator="\n")
    tab.writerow(["half_size","transfer_index","shared_nodes","left","right",
                  "full_step","trace_step","step_ratio","relative_squared_decrease"])
    for m,k in grid:
        for a,b in loads:
            tab.writerow([m,k,2*(m-k),a,b,*check(m,k,(Q(a),Q(b)))])
    p=Path(__file__).with_name("overlap.csv")
    if "--write" in sys.argv:
        p.write_bytes(out.getvalue().encode())
    assert p.read_text(encoding="utf8")==out.getvalue()
    print(len(grid),"geometries,",len(grid)*len(loads),"exact assembly tests passed.")

if __name__=="__main__":
    verify()
