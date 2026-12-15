"""Small learned trace map on a fixed P1 mesh. NumPy only, CPU, deterministic seed.

Run python Experiments/trace_operator.py from the repository root.
A deliberately small DeepONet-style model is trained from scratch.
All reference matrices and data are generated here. No external data required.
"""
import os
for key in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"
from pathlib import Path
import json
import sys
import numpy as np

OUT = Path("Experiments")
SEED = 617
M = 8
ETA = 0.25
STEPS = 32
TOL = 1e-10
norm = np.linalg.norm
solve = np.linalg.solve

def subdomain(left, m=M):
    """Assemble ∫ a grad(phi_i).grad(phi_j) by constant element conductivity."""
    points = np.array([(i/m + (0 if left else 1), j/m)
                       for i in range(m+1) for j in range(m+1)])
    K = np.zeros((len(points),len(points)))
    for i in range(m):
        for j in range(m):
            a = i*(m+1) + j
            b,c,d = a+1,a+m+1,a+m+2
            for ids in ([a,c,d],[a,d,b]):
                xy=points[ids]
                X=np.column_stack([np.ones(3),xy])
                grad=np.linalg.inv(X)[1:]
                area=abs(np.linalg.det(X))/2
                x,y=xy.mean(axis=0)
                conductivity=1.1+0.6*x*y if left else 1.0
                K[np.ix_(ids,ids)]+=area*conductivity*(grad.T @ grad)
    # Dirichlet zero on the three exterior sides, endpoints included.
    inner=[i*(m+1)+j for i in range(1,m) for j in range(1,m)]
    trace=[(m*(m+1) if left else 0)+j for j in range(1,m)]
    order=inner+trace
    K=K[np.ix_(order,order)]
    r=len(inner)
    recover=-solve(K[:r,:r],K[:r,r:])
    extension=np.vstack([recover,np.eye(m-1)])
    S=K[r:,r:]+K[r:,:r]@recover
    np.testing.assert_allclose(K[:r]@extension,0,atol=1e-12)
    np.testing.assert_allclose(extension.T@K@extension,S,atol=1e-12)
    S=(S+S.T)/2  # exact symmetry of the stored entries
    np.linalg.cholesky(S)
    return K,S,extension

def features():
    y=np.arange(1,M)[:,None]/M
    return np.sin(np.pi*y*np.arange(1,M)[None,:])*np.sqrt(2/M)

def forward(P,X,F):
    W,b,B,U,d=P
    H=np.tanh(X@W+b)
    T=np.tanh(F@U+d)
    return (H@B)@T.T

def objective(P,X,Y,F):
    W,b,B,U,d=P
    H=np.tanh(X@W+b)
    T=np.tanh(F@U+d)
    Z=H@B
    diff=Z@T.T-Y
    grad=diff/diff.size
    gh=((grad@T)@B.T)*(1-H**2)
    gt=(grad.T@Z)*(1-T**2)
    return (diff**2).mean()/2, [X.T@gh,gh.sum(0),H.T@grad@T,F.T@gt,gt.sum(0)]

def train(D,F,rng):
    n=M-1
    train=rng.normal(size=(1536,n))@F.T
    test=rng.normal(size=(512,n))@F.T
    P=[rng.normal(size=(n,32))*.08,np.zeros(32),
       rng.normal(size=(32,12))*.15,rng.normal(size=(n,12))*.45,np.zeros(12)]
    labels=train@D.T
    # Centered directional check of all five trainable tensors.
    directions=[rng.normal(size=p.shape) for p in P]
    def perturbed(h):
        return [p+h*d for p,d in zip(P,directions)]
    def evaluate(params):
        return objective(params,train[:19],labels[:19],F)
    analytic=sum((a*d).sum() for a,d in zip(evaluate(P)[1],directions))
    fd=(evaluate(perturbed(1e-6))[0]-evaluate(perturbed(-1e-6))[0])/2e-6
    np.testing.assert_allclose(fd,analytic,rtol=1e-6,atol=1e-7)
    mom=[np.zeros_like(p) for p in P]
    var=[np.zeros_like(p) for p in P]
    for k in range(1,3001):
        idx=rng.integers(0,len(train),128)
        _,grad=objective(P,train[idx],labels[idx],F)
        lr=.007 if k<=1500 else .002 if k<=2600 else .0005
        for p,m,v,g in zip(P,mom,var,grad):
            m *= .9
            m += .1*g
            v *= .999
            v += .001*g*g
            p -= lr*(m/(1-.9**k))/(np.sqrt(v/(1-.999**k))+1e-8)
    exact=test@D.T
    return P, norm(forward(P,test,F)-exact)/norm(exact)

def rational_bounds(N,D,P,beta,Lambda):
    """Treat represented binary64 inputs as rationals, then eliminate without rounding."""
    from fractions import Fraction
    q=lambda x: Fraction.from_float(float(x))
    def lift(A):
        return [[q(v) for v in row] for row in A]
    def check(A):
        n=len(A)
        assert all(A[i][j]==A[j][i] for i in range(n) for j in range(n))
        for k in range(n):
            pivot=A[k][k]
            assert pivot>0, "Failed exact positive pivot"
            for i in range(k+1,n):
                ratio=A[i][k]/pivot
                for j in range(k+1,n):
                    A[i][j]-=ratio*A[k][j]
        return n
    n=len(N)
    base,truth,approx=map(lift,(N,D,P))
    E=[[approx[i][j]-truth[i][j] for j in range(n)] for i in range(n)]
    block=[base[i]+E[i] for i in range(n)]+[
        [E[j][i] for j in range(n)]+[q(beta)**2*v for v in base[i]] for i in range(n)]
    upper=[[(q(Lambda)-1)*base[i][j]-truth[i][j] for j in range(n)] for i in range(n)]
    return dict(block=check(block),upper=check(upper),N=check(base),D=check(truth))

def simulate(D,N,F,P):
    n=M-1
    A=N+D
    z=F@np.array([1.2,-.4,.8,.2,-.2,.3,-.15])
    f=A@z
    # Check the assembled full FE system without interface condensation.
    KL,_,EL=subdomain(True)
    KR,_,ER=subdomain(False)
    r=len(KL)-n
    J=np.zeros((2*r+n,2*r+n))
    for K,start in [(KL,0),(KR,r)]:
        ids=list(range(start,start+r))+list(range(2*r,2*r+n))
        J[np.ix_(ids,ids)]+=K
    full=solve(J,np.r_[np.zeros(2*r),f])
    np.testing.assert_allclose(full,np.r_[(EL@z)[:r],(ER@z)[:r],z],atol=1e-11)
    # N = C C^T, so the symmetric matrix C^-1 A C^-T controls the energy ratio.
    C=np.linalg.cholesky(N)
    L=float(np.linalg.eigvalsh(solve(C,solve(C,A).T)).max())+1e-8
    omega=(1-ETA**2)/L
    assert np.linalg.eigvalsh(L*N-A).min()>0
    def surrogate(x):
        return forward(P,x,F)
    W,b,B,U,d=P
    T=np.tanh(F@U+d)
    def jacobian(x):
        return T@B.T@((1-np.tanh(x@W+b)**2)[:,None]*W.T)
    h=1e-5
    finite=np.column_stack([(surrogate(z+h*u)-surrogate(z-h*u))/(2*h) for u in np.eye(n)])
    np.testing.assert_allclose(jacobian(z),finite,atol=1e-8)
    def energy(x):
        return float(x@A@x)
    def en(x):
        return float(x@N@x)

    # Cache the exact reaction at an anchor and certify differences.
    # Offline constant for P-D in the N -> dual N norm. A dense P is
    # useful here as a reference study, not an acceleration claim.
    P0=jacobian(np.zeros(n))
    beta=float(norm(solve(C,solve(C,P0-D).T),2))+1e-8
    pivots=rational_bounds(N,D,P0,beta,L)
    def decision(x,a,Da):
        # Online rule: neither D@x nor the exact root is an input.
        jump=surrogate(x)-surrogate(a)
        cand=solve(N,N@x-f+Da+jump)
        defect=solve(N,jump-P0@(x-a))
        majorant=2*(en(defect)+beta**2*en(x-a))
        return majorant<=ETA**2*en(cand),cand,majorant
    traces={}
    for mode in ("FE-FE","FE-NO","guarded","cached"):
        x=np.zeros(n)
        anchor=x.copy()
        Da=np.zeros(n)  # D times the zero initial anchor
        history=[]
        for k in range(STEPS+1):
            res=A@x-f
            row=dict(k=k,displacement=norm(x-z)/norm(z),
                     energy=energy(x-z)/energy(z),residual=norm(res)/norm(f),
                     increment=norm(x-history_x)/norm(z) if k else None)
            history.append(row)
            if k==STEPS or row["residual"]<=TOL:
                row["action"]="finish"
                break
            history_x=x
            if mode=="FE-FE":
                row["action"]="reference"
                v=solve(N,res)
            elif mode in ("guarded","FE-NO"):
                raw=surrogate(x)
                v=solve(N,N@x-f+raw)
                row["action"]="learned"
                if mode=="guarded" and en(solve(N,raw-D@x))>ETA**2*en(v):
                    v=solve(N,res)
                    row["action"]="fallback"
            elif mode=="cached":
                passed,cand,majorant=decision(x,anchor,Da)
                # Oracle is used separately here for validation and reporting.
                actual=solve(N,Da+surrogate(x)-surrogate(anchor)-D@x)
                assert en(actual)<=majorant+1e-18
                if passed:
                    row["action"]="accepted_difference"
                    v=cand
                else:
                    anchor=x.copy()
                    Da=D@anchor
                    v=solve(N,res)
                    row["action"]="refresh"
            x=x-omega*v
            if mode!="FE-NO":
                assert energy(x-z)<=(1-omega)*energy(history_x-z)+1e-13*energy(z)
        traces[mode]=history
    rho=max(abs(np.linalg.eigvals(np.eye(n)-omega*solve(N,N+jacobian(z)))))
    assert traces["cached"][-1]["residual"]<=TOL
    assert traces["guarded"][-1]["residual"]<=TOL
    assert traces["FE-FE"][-1]["residual"]<=TOL
    return dict(Lambda=L,omega=omega,eta=ETA,beta=beta,positive_rational_pivots=pivots,true_reaction_norm=norm(f),
                operator_error_at_root=norm(surrogate(z)-D@z)/norm(D@z),
                jacobian_error_at_root=norm(jacobian(z)-D,2)/norm(D,2),
                iteration_spectral_radius_at_root=rho,traces=traces)

def round_tree(v):
    if isinstance(v,dict):
        return {k:round_tree(x) for k,x in v.items()}
    if isinstance(v,list):
        return [round_tree(x) for x in v]
    if isinstance(v,(float,np.floating)):
        return float(format(v,'.10g'))
    return v

def compare(got,ref):
    if isinstance(got,dict):
        assert got.keys()==ref.keys()
        for k in got:
            compare(got[k],ref[k])
    elif isinstance(got,list):
        assert len(got)==len(ref)
        for x,y in zip(got,ref):
            compare(x,y)
    elif isinstance(got,float):
        np.testing.assert_allclose(got,ref,rtol=2e-4,atol=1e-11)
    else:
        assert got==ref

def main():
    _,D,_=subdomain(True)
    _,N,_=subdomain(False)
    assert norm(D@N-N@D)>1e-8
    F=features()
    P,error=train(D,F,np.random.default_rng(SEED))
    results=round_tree(dict(seed=SEED,mesh=M,train_samples=1536,held_out_samples=512,
                            test_relative_frobenius_error=error,**simulate(D,N,F,P)))
    dest=OUT/"trace_results.json"
    if "--check" in sys.argv:
        compare(results,json.loads(dest.read_text(encoding="utf-8")))
    else:
        dest.write_text(json.dumps(results,indent=2)+"\n",encoding="utf-8",newline="\n")
    print("Test force error",error)
    for mode,rows in results["traces"].items():
        print(mode,"steps",len(rows)-1,"fallback",sum(r["action"] in ("fallback","refresh") for r in rows),rows[-1])

if __name__=="__main__":
    main()
