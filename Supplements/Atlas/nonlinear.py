"""A supervised nonlinear Dirichlet lift and controls on a fixed P1 mesh.

The reference solution is used only by audit(). Every candidate, including a
refreshed field, is checked with the nonlinear weak residual. CPU, NumPy only.
"""
from pathlib import Path
import csv
import io
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from Experiments import trace_operator as fe  # also selects single-thread BLAS
import numpy as np

solve, norm = np.linalg.solve, np.linalg.norm
M = 8
N = M - 1
I = N*N
J = I+N
STRENGTH = (0., .25, .5)
ETAS = (.025, .075, .15)
SCALES = (.04, .4, 4.)
SEEDS = range(617,621)
RULES = ("solve","harmonic","tangent","network","picard1","picard2","hybrid","cubic","cubic_hybrid")
OUT = HERE / "nonlinear.csv"
TOL = 1e-6


def excess(s, d2):
    return s*(s*s/(d2+s*s))


def derivative(s, d2):
    return (s*s)*(3*d2+s*s)/(d2+s*s)**2


def left_strains():
    """Scaled horizontal and vertical differences on each right triangle."""
    rows, d2 = [], []
    def index(i,j):
        return (i-1)*N+j-1 if i and 0<j<M else None
    for i in range(M):
        for j in range(M):
            for di,dj in ((1,0),(0,1)):
                x,y = (3*i+1+di)/(3*M), (3*j+1+dj)/(3*M)
                w = (1.1+.6*x*y)/(2*M*M)
                mid = index(i+di,j+dj)
                for a,b in ((index(i,j),mid),(mid,index(i+1,j+1))):
                    row = np.zeros(J)
                    if a is not None:
                        row[a] -= M*np.sqrt(w)
                    if b is not None:
                        row[b] += M*np.sqrt(w)
                    rows.append(row)
                    d2.append(w)
    return np.array(rows), np.array(d2)


def coordinates():
    """Whiten the interior and trace in the unperturbed FE energy."""
    kl,sl,el = fe.subdomain(True,M)
    kr,sr,er = fe.subdomain(False,M)
    raw,d2 = left_strains()
    np.testing.assert_allclose(raw.T@raw,kl,atol=2e-14,rtol=0.)
    ci = np.linalg.cholesky(kl[:I,:I])
    ct = np.linalg.cholesky(sl+sr)
    basis = np.zeros((2*I+N,J))
    basis[:I,:I] = solve(ci.T,np.eye(I))
    lift = solve(ct.T,np.eye(N))
    basis[:I,I:] = el[:I]@lift
    basis[I:2*I,I:] = er[:I]@lift
    basis[2*I:,I:] = lift
    left = np.r_[0:I,2*I:2*I+N]
    right = np.r_[I:2*I+N]
    full = np.zeros((2*I+N,2*I+N))
    full[np.ix_(left,left)] += kl
    full[np.ix_(right,right)] += kr
    np.testing.assert_allclose(basis.T@full@basis,np.eye(J),atol=2e-14,rtol=0.)
    G = raw@basis[left]
    assert norm(G,2) <= 1+2e-14
    return G,d2,ct,basis,full,left


def local(G,d2,c,x,start):
    """Prescribed whitened trace. Return the interior correction and Newton count."""
    A = G[:,:I]
    v = G[:,I:]@x
    y = start.copy()
    for k in range(12):
        s = v+A@y
        r = y+c*(A.T@excess(s,d2))
        if norm(r) <= 3e-14*(1+norm(x)):
            return y,k
        H = np.eye(I)+c*(A.T@(derivative(s,d2)[:,None]*A))
        y -= solve(H,r)
    raise ArithmeticError("Interior iteration did not reach its own tolerance")


def features(X,H,d2):
    # Linear skip and fixed nonlinear units. X is a batch or one trace.
    return np.concatenate((X,excess(X@H.T,d2)),axis=-1)


def fit(G,d2,c,seed):
    rng = np.random.default_rng(seed)
    X = rng.normal(size=(1024,N))
    X /= norm(X,axis=1)[:,None]
    X *= np.exp(rng.uniform(np.log(.02),np.log(5.),size=(len(X),1)))
    Y = np.stack([local(G,d2,c,x,np.zeros(I))[0] for x in X])
    F = features(X,G[:,I:],d2)
    W = solve(F.T@F+1e-6*np.eye(F.shape[1]),F.T@Y)
    # The excess law has derivative zero at the origin.
    probe = X[0]*1e-7
    np.testing.assert_allclose(features(probe,G[:,I:],d2)@W,probe@W[:N],atol=2e-15)
    nonlinear = F[:,N:]
    constrained = solve(nonlinear.T@nonlinear+1e-6*np.eye(nonlinear.shape[1]),nonlinear.T@Y)
    return W,constrained


def predict(G,d2,c,weights,rule,x):
    W,constrained = weights
    A,H = G[:,:I],G[:,I:]
    if rule in ("network","hybrid","cubic","cubic_hybrid"):
        y = (excess(H@x,d2)@constrained if rule.startswith("cubic")
             else features(x,H,d2)@W)
        if rule in ("network","cubic"):
            return y
        return -c*(A.T@excess(H@x+A@y,d2))
    if rule=="tangent":
        return x@W[:N]
    if rule=="harmonic":
        return np.zeros(I)
    assert rule in ("picard1","picard2")
    y = np.zeros(I)
    for _ in range(int(rule[-1])):
        y = -c*(A.T@excess(H@x+A@y,d2))
    return y


def trajectory(G,d2,c,W,rule,eta,f):
    """No monolithic solution argument. The same test governs all proposals."""
    q = c*(9/8)+eta*(1+c*(9/8))
    assert 0 <= q < 1
    x = np.zeros(N)
    anchor = np.zeros(I)
    anchor_prediction = np.zeros(I)
    calls = steps = 0
    log = []
    for n in range(150):
        if rule=="solve":
            y = anchor
        else:
            prediction = predict(G,d2,c,W,rule,x)
            y = anchor + (prediction-anchor_prediction)
        def residual(y):
            u = np.r_[y,x]
            r = u+c*(G.T@excess(G@u,d2))
            r[I:] -= f
            return r
        r = residual(y)
        # The zero initial solution is known to all methods without a query.
        refresh = n>0 and (rule=="solve" or norm(r[:I]) > eta*norm(r))
        if refresh:
            y,k = local(G,d2,c,x,y)
            calls += 1
            steps += k
            anchor = y
            if rule!="solve":
                anchor_prediction = prediction
            r = residual(y)
        assert norm(r[:I]) <= eta*norm(r)
        log.append((np.r_[y,x],r,refresh))
        if norm(r) <= TOL*norm(f):
            return log,calls,steps
        x = x-r[I:]
    raise ArithmeticError("Trace iteration did not stop")


def physical_assembly():
    """Independent global numbering and element gradients for the reference."""
    K = np.zeros((2*I+N,2*I+N))
    rows, weights = [], []
    def node(i,j):
        if i in (0,2*M) or j in (0,M):
            return None
        if i == M:
            return 2*I+j-1
        return (i-1-(i>M))*N+j-1
    for i in range(2*M):
        for j in range(M):
            a,b,r,s = (i,j),(i+1,j),(i+1,j+1),(i,j+1)
            for verts in ((a,b,r),(a,r,s)):
                xy = np.array(verts,dtype=float)/M
                X = np.column_stack((np.ones(3),xy))
                grads = np.linalg.inv(X)[1:]
                x,y = xy.mean(axis=0)
                weight = abs(np.linalg.det(X))/2 * (1.1+.6*x*y if i<M else 1.)
                B = np.zeros((2,2*I+N))
                for k,ij in enumerate(verts):
                    p = node(*ij)
                    if p is not None:
                        B[:,p] = grads[:,k]
                K += weight*(B.T@B)
                if i<M:
                    rows.extend(B)
                    weights.extend([weight,weight])
    return K,np.array(rows),np.array(weights)


def reference(K,B,w,c,rhs):
    """Full Newton with no condensation. In physical coordinates, d = 1."""
    z = np.zeros_like(rhs)
    for _ in range(15):
        g = B@z
        r = K@z+c*(B.T@(w*excess(g,1.)))-rhs
        if norm(r) <= 5e-14*(1+norm(rhs)):
            return z
        J0 = K+c*(B.T@((w*derivative(g,1.))[:,None]*B))
        z -= solve(J0,r)
    raise ArithmeticError("Global reference did not converge")


def audit(case,c,eta,log):
    """Post-run checks at each accepted field, in both coordinate systems."""
    K,B,w,basis,rhs,z,f = case
    q = c*(9/8)+eta*(1+c*(9/8))
    U = np.stack([p[0] for p in log])
    R = np.stack([p[1] for p in log])
    V = U@basis.T
    force = V@K+c*((w*excess(V@B.T,1.))@B)-rhs
    np.testing.assert_allclose(force@basis,R,atol=8e-14,rtol=1e-11)
    err = V-z
    field = np.sqrt(np.maximum(0.,np.sum((err@K)*err,axis=1)))/norm(f)
    trace = norm((err@K@basis)[:,I:],axis=1)/norm(f)
    bound = norm(R,axis=1)/norm(f)
    assert np.all(field <= bound+2e-11)
    assert np.all(bound <= (1+c*(9/8))*field+2e-11)
    assert np.all(trace[1:]**2+(1-q*q)*field[:-1]**2 <= trace[:-1]**2+3e-12)
    assert np.all(bound[:-1]>TOL) and bound[-1]<=TOL
    assert field[-1]<=TOL
    return bound[-1],field[-1],norm(force[-1])/norm(rhs)


def study():
    G,d2,ct,basis,full,_ = coordinates()
    K,B,w = physical_assembly()
    np.testing.assert_allclose(full,K,atol=3e-14,rtol=0.)
    modes = fe.features()
    loads = {"smooth":modes[:,0], "oscillatory":modes[:,-1],
             "point":np.eye(N)[N//2], "mixed":modes@np.array([1.2,-.4,.8,.2,-.2,.3,-.15])}
    extra = {f"random{k}":v for k,v in enumerate(np.random.default_rng(750).normal(size=(8,N)))}
    third = {f"random{k}":v for k,v in enumerate(np.random.default_rng(751).normal(size=(8,N)))}
    for c in (*STRENGTH,.375,.45):
        if c==.375:
            shapes,sizes,seeds = extra,(.08,.8,3.),range(621,625)
        elif c==.45:
            shapes,sizes,seeds = third,(.03,.65,3.5),range(625,629)
        else:
            shapes,sizes,seeds = loads,SCALES,SEEDS
        cases = {}
        for name,load in shapes.items():
            for size in sizes:
                b = size*load/norm(solve(ct,load))
                f = solve(ct,b)
                rhs = np.r_[np.zeros(2*I),b]
                z = reference(K,B,w,c,rhs)
                cases[name,size] = K,B,w,basis,rhs,z,f
        for seed in seeds:
            W = fit(G,d2,c,seed)
            for (name,size),case in cases.items():
                for eta in ETAS:
                    for rule in RULES:
                        log,calls,steps = trajectory(G,d2,c,W,rule,eta,case[-1])
                        stats = audit(case,c,eta,log)
                        yield [seed,c,name,size,eta,rule,len(log)-1,calls,steps,
                               int(log[-1][2]),*map(float,stats)]


def check_comparisons(records):
    """Rebuild study tables and compare paired outcomes from the freshly computed rows."""
    runs = {tuple(row[:6]): row for row in records}
    assert len(runs)==9072 and sum(1+r[6] for r in records)==67132
    assert max(r[11] for r in records)<9.29e-7
    page = (HERE/"NonlinearLift.md").read_text(encoding="utf8")
    groups = [[key[:5] for key in runs if key[5]=="solve" and key[1] in values]
              for values in ((.25,.5),(.375,),(.45,))]
    assert all(len(g)==288 for g in groups)
    def total(group,rule,field):
        return sum(runs[(*key,rule)][field] for key in group)
    for rule in RULES:
        columns = [f"{total(g,rule,7):,} / {total(g,rule,8):,}" for g in groups]
        assert "| "+rule+" | "+" | ".join(columns)+" |" in page
    third = groups[-1]
    for amp in (.03,.65,3.5):
        group = [key for key in third if key[3]==amp]
        assert len(group)==96
        columns = [str(total(group,rule,7)) for rule in ("picard2","hybrid","cubic_hybrid")]
        assert "| "+str(amp)+" | "+" | ".join(columns)+" |" in page
    def compare(group,a,b):
        differences = [runs[(*key,a)][7]-runs[(*key,b)][7] for key in group]
        return (sum(d<0 for d in differences),differences.count(0),sum(d>0 for d in differences))
    assert compare(groups[0],"network","tangent")== (195,92,1)
    assert compare(groups[1],"hybrid","picard2")== (180,58,50)
    assert compare(third,"cubic_hybrid","picard2")== (192,36,60)
    assert compare(third,"cubic_hybrid","hybrid")== (11,271,6)
    print("Matched tables, paired counts and 67132 accepted states.")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    records = list(study())
    assert len(records)==9072
    buf = io.StringIO()
    out = csv.writer(buf,lineterminator="\n")
    out.writerow(["seed","strength","load","amplitude","eta","policy","updates","local_solves",
                  "newton_systems","final_refresh","bound","field_error","force_residual"])
    for row in records:
        out.writerow(row[:10]+[format(v,'.10g') for v in row[10:]])
    if "--write" in sys.argv:
        OUT.write_bytes(buf.getvalue().encode())
    else:
        check_comparisons(records)
        got = csv.reader(io.StringIO(buf.getvalue()))
        with OUT.open(encoding="utf8", newline="") as f:
            stored = csv.reader(f)
            assert next(stored)==next(got)
            for a,b in zip(got,stored,strict=True):
                assert a[:10]==b[:10],(a,b)
                np.testing.assert_allclose(np.array(a[10:],float),np.array(b[10:],float),
                                           rtol=2e-4,atol=1e-11)
    for c in (*STRENGTH,.375,.45):
        for rule in RULES:
            rows = [r for r in records if r[1]==c and r[5]==rule]
            print(c, rule, *[sum(r[i] for r in rows) for i in range(6,10)],
                  "max field error", max(r[11] for r in rows))


if __name__=="__main__":
    main()
