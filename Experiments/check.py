"""Deterministic rational tests. Synthetic errors only. Run from repository root."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import sys

def solve(A, b):
    """Small reference solves by exact Gauss-Jordan elimination."""
    M = [list(map(Q, row)) + [Q(d)] for row, d in zip(A, b, strict=True)]
    for i in range(len(M)):
        j = next(j for j in range(i,len(M)) if M[j][i])
        M[i], M[j] = M[j], M[i]
        p = M[i][i]
        M[i] = [v/p for v in M[i]]
        for j in range(len(M)):
            if i != j:
                M[j] = [a-M[j][i]*c for a,c in zip(M[j],M[i])]
    return tuple(row[-1] for row in M)

def rod(E, n):
    """Unit segment, n linear elements, clamp node zero. Condense all free interior nodes."""
    K = [[Q(0)]*(n+1) for _ in range(n+1)]
    for j in range(n):
        for i,k in product(range(2),repeat=2):
            K[j+i][j+k] += E*n*(1 if i==k else -1)
    u = solve([row[1:-1] for row in K[1:-1]], [-row[-1] for row in K[1:-1]])
    value = K[-1][-1]+sum(a*b for a,b in zip(K[-1][1:-1],u))
    assert value == E and u == tuple(Q(i,n) for i in range(1,n))
    return value

def plus(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))

def scale(q,a):
    return tuple(q*x for x in a)

def diff(a,b):
    return plus(a,scale(-1,b))

def apply(A,x):
    return tuple(sum(a*y for a,y in zip(row,x,strict=True)) for row in A)

def sq(x):
    return sum(v*v for v in x)

def study():
    D,N = rod(3,7),rod(1,5)
    f,z = Q(1), Q(1,4)
    def residual(x):
        return (D+N)*x-f
    def update(x,w,slope,offset):
        return (1-w)*x+w*(f-D*x-slope*(x-z)-offset)/N
    cases={}
    for name,w,s,b in [("exact",Q(1,4),0,0),("boundary",Q(1,2),0,0),
                         ("constant_error",Q(1,4),0,Q(1,5)),("slope_error",Q(1,4),8,0)]:
        x=Q(0)
        seq=[x]
        for _ in range(6):
            y=update(x,w,s,b)
            assert y-z == (1-w*(D+N+s)/N)*(x-z)-w*b/N
            seq.append(y)
            x=y
        cases[name]=dict(omega=w,slope=s,bias=b,iterates=seq,residual=residual(x))
    assert cases["constant_error"]["residual"] == -Q(1,5)
    assert cases["slope_error"]["iterates"][-1] - z == (-2)**6*(-z)
    assert cases["boundary"]["iterates"][2] == 0
    # Sharpness for both signs, unequal impedances and boundary equality.
    dn=overlap=modes=0
    for d,n,i,j in product(range(1,6),range(1,6),range(1,33),range(21)):
        w,L=Q(i,16),Q(j,2)
        worst=max(abs(1-w*(d+n+s)/n) for s in (-L,L))
        assert (worst<1) == (L<d+n and w*(d+n+L)<2*n)
        dn+=1
    for i,j in product(range(1,20),range(81)):
        delta,L=Q(i,20),Q(j,8)
        t=(1-delta)/(1+delta)
        assert (max(abs(t*(t+s)) for s in (-L,L))<1) == (L<4*delta/(1-delta**2))
        overlap+=1
    for a,b,j,i in product(range(1,5),range(1,7),range(8),range(1,33)):
        if a>b:
            continue
        g,L=Q(i,16),Q(j,2)
        def worst(gain):
            return max(abs(1-gain*(t+s)) for t,s in product((a,b),(-L,L)))
        assert (worst(g)<1) == (L<a and g*(b+L)<2)
        if L<a:
            assert worst(Q(2,a+b)) == (b-a+2*L)/(a+b) <= worst(g)
        modes+=1
    S=((4,-1),(-1,4))
    rhs=(Q(1,5),Q(7,10))
    delta=(Q(3,100),-Q(3,100))
    root=solve(S,rhs)
    x=solve(S,diff(rhs,delta))
    def F(y):
        return diff(apply(S,y),rhs)
    assert plus(F(x),delta)==(0,0) and sq(F(x))==Q(9,5000)
    trace=[]
    for k in range(8):
        trace.append(dict(k=k,point=x,error_sq=sq(diff(x,root)),residual_sq=sq(F(x))))
        assert 9*sq(diff(x,root)) <= Q(1,16)**k*Q(9,5000)
        proposal=diff(x,scale(Q(1,4),plus(F(x),delta)))
        backup=diff(x,scale(Q(1,4),F(x)))
        assert 16*sq(F(backup)) == sq(F(x))
        x=proposal if 16*sq(F(proposal))<=sq(F(x)) else backup
    # Two independent input differences plus one redundant column.
    # r(y) = A y - b. Repeated columns need no unique LS coefficient.
    A=((-2,1),(1,-3))
    U=((1,0,1),(0,1,1))
    R=((-2,1,-1),(1,-3,-2))
    y=(Q(1,3),Q(2,5))
    current=plus(diff(apply(A,y),rhs),delta)
    c=solve([row[:2] for row in R],scale(-1,current))
    for t in [Q(-3),Q(0),Q(1,7)]:
        coeff=(c[0]-t,c[1]-t,t)
        assert plus(current,apply(R,coeff)) == (0,0)
        after=plus(plus(y,current),plus(apply(U,coeff),apply(R,coeff)))
        assert diff(apply(A,after),rhs)==scale(-1,delta)
    return dict(scope="exact rational synthetic examples, no trained model",
                stiffness=[D,N],bar=cases,threshold_tests=dict(dn=dn,overlap=overlap,modes=modes),
                guard=trace,iqn=dict(rank=2,columns=3,coefficient_tests=3,
                                     zero_gap=True,true_residual=scale(-1,delta)))

if __name__=="__main__":
    record=study()
    text=json.dumps(record,default=str,indent=2)+"\n"
    path=Path("Experiments/results.json")
    if "--check" in sys.argv:
        assert path.read_text(encoding="utf-8")==text
    else:
        path.write_text(text,encoding="utf-8",newline="\n")
    print("Exact rational checks passed:", record["threshold_tests"])
