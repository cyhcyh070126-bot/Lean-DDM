"""Cross-check the stored-reaction runs with fresh global P1 assembly.

This is a numerical test, independent of the condensed algebra used for error
measurement. The policy and trained predictor are deliberately unchanged.
"""
from pathlib import Path
import csv
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "Supplements/Atlas"))
import history
import numpy as np

model = history.model
solve = np.linalg.solve
M = 8
NTRACE = M-1
ND = (2*M-1)*NTRACE
TRACE = np.arange(NTRACE**2, NTRACE**2+NTRACE)
FREE = np.setdiff1d(np.arange(ND),TRACE)
LEFT = np.arange(TRACE[0])
RIGHT = np.arange(TRACE[0], ND)


def assemble(first, stop, scale):
    """On a right isosceles triangle, each leg contributes a/2 times a squared jump."""
    def index(i, j):
        if 0 < i < 2*M and 0 < j < M:
            return (i-1)*NTRACE+j-1
        return None
    K = np.zeros((ND,ND))
    for i in range(first,stop):
        for j in range(M):
            lo, hi = index(i,j), index(i+1,j+1)
            for di,dj in ((1,0),(0,1)):
                mid = index(i+di,j+dj)
                x = (3*i+1+di)/(3*M)
                y = (3*j+1+dj)/(3*M)
                weight = scale*(1.1+.6*x*y)/2 if i < M else .5
                for end in (lo,hi):
                    if mid is not None:
                        K[mid,mid] += weight
                    if end is not None:
                        K[end,end] += weight
                    if mid is not None and end is not None:
                        K[mid,end] -= weight
                        K[end,mid] -= weight
    return K


def replay():
    # Refit on the same condensed labels. Keep the original N, tangent and
    # offline bounds to isolate the cost and effect of changing the callback.
    _, D0, _ = model.subdomain(True)
    _, N, _ = model.subdomain(False)
    C = np.linalg.cholesky(N)
    F = model.features()
    loads = {"smooth": F[:,0], "oscillatory": F[:,-1],
             "point": np.eye(NTRACE)[NTRACE//2],
             "mixed": F @ np.array([1.2,-.4,.8,.2,-.2,.3,-.15])}
    with (ROOT/"Supplements/Atlas/history.csv").open(encoding="utf8", newline="") as f:
        saved = list(csv.DictReader(f))
    rows = {(int(r["seed"]),float(r["left_scale"]),r["load"],r["policy"]):r for r in saved}
    assert len(rows)==len(saved)==1920
    KR = assemble(M,2*M,1.)[np.ix_(RIGHT,RIGHT)]
    cases = {}
    for factor in (.5,1.,2.):
        full = assemble(0,2*M,factor)
        KL = assemble(0,M,factor)
        for name,f in loads.items():
            rhs = np.zeros(ND)
            rhs[TRACE] = f
            ref = solve(full,rhs)
            scale = rhs[RIGHT] @ solve(KR,rhs[RIGHT])
            assert scale>0
            np.testing.assert_allclose(full@ref,rhs,atol=3e-14,rtol=0.)
            cases[factor,name] = full, KL, ref, scale
    calls = 0
    worst = gap = imbalance = 0.
    for seed in range(617,627):
        weights,_ = model.train(D0,F,np.random.default_rng(seed))
        W,b,B,U,d = weights
        tangent = np.tanh(F@U+d) @ B.T @ ((1-np.tanh(b)**2)[:,None]*W.T)
        for factor in (.5,1.,2.):
            D,P = factor*D0, factor*tangent
            def whiten(A):
                return solve(C,solve(C,A).T).T
            beta = float(np.linalg.norm(whiten(P-D),2))+1e-8
            upper = float(np.linalg.eigvalsh(whiten(N+D)).max())+1e-8
            def net(x):
                return factor*model.forward(weights,x,F)
            for name,f in loads.items():
                K,KL,z,scale = cases[factor,name]
                def query(x):
                    nonlocal calls
                    calls += 1
                    u = np.zeros(ND)
                    u[TRACE] = x
                    u[LEFT] = solve(KL[np.ix_(LEFT,LEFT)],-(KL@u)[LEFT])
                    return (KL@u)[TRACE]
                for rule in history.POLICIES:
                    expected = rows.pop((seed,factor,name,rule))
                    before = calls
                    log = history.run(N,C,f,net,P,beta,upper,rule,query)
                    x,_,_,score,accepted,_ = log[-1]
                    assert (len(log)-1,calls-before,int(accepted))==tuple(
                        int(expected[k]) for k in ("updates","reference_calls","stop_without_query"))
                    # Recover both interiors at the accepted trace, with a new
                    # finite element solve, then evaluate the full quadratic form.
                    v = np.zeros(ND)
                    v[TRACE] = x
                    v[FREE] = solve(K[np.ix_(FREE,FREE)],-(K@v)[FREE])
                    err = v-z
                    norm = np.sqrt((err @ K @ err)/scale)
                    force = K @ v
                    residual = np.linalg.norm(force[TRACE]-f)/np.linalg.norm(f)
                    interior = np.linalg.norm(force[FREE])/np.linalg.norm(f)
                    bound = np.sqrt(score/scale)
                    assert norm<=bound+2e-13 and bound<=1e-6+2e-13 and interior<2e-13
                    observed = np.array([bound,norm,residual])
                    target = np.array([float(expected[k]) for k in ("bound","energy_error","force_residual")])
                    np.testing.assert_allclose(observed,target,rtol=2e-4,atol=1e-11)
                    worst = max(worst,norm)
                    gap = max(gap,abs(norm-target[1]))
                    imbalance = max(imbalance,interior)
    assert not rows
    print(len(cases),"global systems,",ND,"unknowns,",len(saved),"trajectories,",calls,"left interior solves")
    print("Maximum normalized field error",worst)
    print("Maximum absolute difference from the saved interface norm",gap)
    print("Maximum relative interior imbalance",imbalance)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    replay()
