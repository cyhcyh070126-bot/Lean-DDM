"""Recompute the discrete overlap orbit, the line obstruction and a two-block diffusion test."""
import os
for key in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[key] = "1"
from fractions import Fraction as F
from pathlib import Path
import csv
import sys
import numpy as np
from scipy.linalg import solve_triangular
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import gmres, splu

if not __debug__:
    raise RuntimeError("Checks require Python assertions")


def triangle_check():
    # P1 Galerkin stiffness on [0,4] x [0,2], Dirichlet data on every exterior edge.
    # A local artificial vertical cut has one free boundary datum, at y=1.
    def assemble(start, end):
        K = [[F(0) for _ in range(5)] for _ in range(5)]
        for i in range(start, end):
            for j in range(2):
                a,b,c,d = (i,j),(i+1,j),(i+1,j+1),(i,j+1)
                for tri in ((a,b,c),(a,c,d)):
                    (x,y),(u,v),(w,z) = tri
                    det = (u-x)*(z-y)-(w-x)*(v-y)
                    assert det == 1
                    grad = ((v-z,w-u),(z-y,x-w),(y-v,u-x))
                    for m,(s,t) in enumerate(tri):
                        for n,(l,k) in enumerate(tri):
                            if t == k == 1:
                                K[s][l] += F(sum(r*q for r,q in zip(grad[m],grad[n])),2)
        return K
    A = assemble(0,4)
    assert [row[1:4] for row in A[1:4]] == [[4,-1,0],[-1,4,-1],[0,-1,4]]
    for lo,hi,order in ((0,3,(1,2,3)),(1,4,(3,2,1))):
        L = assemble(lo,hi)
        assert [[L[i][j] for j in order] for i in order[:2]] == [[4,-1,0],[-1,4,-1]]
    print("P1 stiffness and both patch rows agree exactly.")


def exact_checks():
    for h in (F(1), F(1, 100), F(1, 10**15)):
        def patch(t):
            # Equivalent to two scalar ReLU units and an affine output.
            u = max(F(0), t) - max(F(0), t-h)
            return t/15 + 2*h - 46*u/15, 4*(t-u)/15

        def update(v, w):
            x, y, z = v
            l, m = patch(z)
            r, n = patch(x)
            return x+w*(l-x), y+w*(m-y+n-y), z+w*(r-z)

        x = y = (F(0),)*3
        for k in range(1, 65):
            x = update(x, F(1, 2))
            y = update(y, F(1, 4))
            assert x == (h*(k % 2), 0, h*(k % 2))
            assert y == (h/2, 0, h/2)
    # a=1, b=9. The relative defect equals 3/5.
    r = (F(3), F(1))
    p = (F(12, 5), F(-4, 5))
    v = (p[0], 9*p[1])
    assert sum((x-y)**2 for x,y in zip(r,p)) == F(9,25)*sum(x*x for x in r)
    assert sum(x*y for x,y in zip(r,v)) == 0


def problem(m):
    # Grid with 2m+1 interior columns and m interior rows. Unit spacing.
    # The right half has a conductivity jump between its lower and upper layers.
    size = (2*m+1)*m
    center = np.arange(m*m, m*(m+1))
    ids = np.arange(size).reshape(2*m+1,m)
    systems = []
    for side in (0,1):
        K = lil_matrix((size,size))
        k = np.ones(m)
        if side:
            k[m//2:] = 16
        def edge(i, j, g):
            K[i,i] += g
            if j is not None:
                K[j,j] += g
                K[i,j] -= g
                K[j,i] -= g
        step = 2*side-1
        for c in range(m+1):
            col = m+c*step
            for j in range(m):
                i = ids[col,j]
                edge(i, ids[col+step,j] if c < m else None, k[j])
                scale = .5 if c == 0 else 1.
                if j == 0:
                    edge(i, None, scale*k[j])
                if j+1 < m:
                    edge(i, ids[col,j+1], scale*2*k[j]*k[j+1]/(k[j]+k[j+1]))
                else:
                    edge(i, None, scale*k[j])
        systems.append(K.tocsc())
    full = systems[0]+systems[1]
    i = np.arange(size)
    load = 1.+.5*np.sin(.39*i)+.4*np.cos(.2*i)
    ref = splu(full).solve(load)
    mats, lifts = [], []
    rhs = load[center].copy()
    for K, interior in zip(systems, (np.arange(m*m), np.arange(m*(m+1),size))):
        A = K[interior][:,interior].tocsc()
        B = K[interior][:,center].toarray()
        H = K[center][:,center].toarray()
        lu = splu(A)
        V, v = lu.solve(B), lu.solve(load[interior])
        lifts.append((interior,V,v))
        mats.append(H-B.T@V)
        rhs -= B.T@v
    N, D = mats
    L = np.linalg.cholesky(N)
    inv = solve_triangular(L, np.eye(m), lower=True)
    T = inv@(N+D)@inv.T
    g = inv@rhs
    assert np.allclose(T,T.T,atol=1e-12)
    z = L.T@ref[center]
    assert np.linalg.norm(T@z-g) < 1e-11*np.linalg.norm(g)

    def check(y):
        x = inv.T@y
        u = np.zeros(size)
        u[center] = x
        for J,V,v in lifts:
            u[J] = v-V@x
        error = u-ref
        energy = error @ (full @ error)
        schur = (y-z)@T@(y-z)
        assert abs(energy-schur) < 1e-10*max(1.,energy)
        res = np.linalg.norm(T@y-g)
        assert np.sqrt(energy) <= res + 1e-10*np.linalg.norm(g)
        return res/np.linalg.norm(g), np.sqrt(energy/(ref@(full@ref)))
    return T, g, check


def run(m):
    T,g,check = problem(m)
    a,b = np.linalg.eigvalsh(T)[[0,-1]]
    assert 1 < a <= b
    rho = (b-a)/(b+a)
    threshold = 1-rho*rho
    d = threshold/4
    q = 1-(threshold-d)**2/64
    tol = 1.e-9
    for method in ("fixed-DN","checked-line","checked-window","GMRES-5"):
        rejected = 0
        if method == "GMRES-5":
            hist = []
            y,flag = gmres(T,g,restart=5,rtol=tol,atol=0.,callback=hist.append,callback_type="pr_norm")
            assert flag == 0
            n = len(hist)
        else:
            y = np.zeros_like(g)
            past = []
            for n in range(2000):
                r = T@y-g
                nr = np.linalg.norm(r)
                if nr <= tol*np.linalg.norm(g):
                    break
                if method == "fixed-DN":
                    y -= 2*r/(a+b)
                else:
                    # Deterministic stress test. No training or model data.
                    p = -r if n%4 == 2 else r + .9*np.sqrt(d)*np.roll(r,1)
                    if np.linalg.norm(p-r)**2 > d*nr**2:
                        rejected += 1
                        p = r
                    if method == "checked-window":
                        Z = np.column_stack([p,*past[-4:],p,np.zeros_like(p)])
                    else:
                        Z = p[:,None]
                    weights = np.linalg.lstsq(T@Z,r,rcond=None)[0]
                    y -= Z@weights
                    past.append(p)
                    assert np.linalg.norm(T@y-g)**2 <= q*nr**2+1e-24*(g@g)
            else:
                raise AssertionError("Iteration budget exhausted")
        rel,err = check(y)
        assert rel <= 1.001*tol and err < 1e-8
        yield m,method,n,rejected,a,b,rel,err


if __name__ == "__main__":
    triangle_check()
    exact_checks()
    rows = [r for m in (8,16,32) for r in run(m)]
    dest = Path(__file__).with_name("comparison.csv")
    if sys.argv[1:] == ["--record"]:
        with dest.open("w", newline="", encoding="utf8") as f:
            w = csv.writer(f,lineterminator="\n")
            w.writerow("m method updates fallbacks a b relative_residual relative_energy_error".split())
            w.writerows(rows)
    else:
        with dest.open(encoding="utf8") as f:
            ref = list(csv.reader(f))[1:]
        assert len(ref) == len(rows)
        for saved,row in zip(ref,rows):
            assert saved[:4] == list(map(str,row[:4]))
            assert np.allclose(np.array(saved[4:],float),row[4:],rtol=1e-5,atol=2.e-12)
    print("192 exact paired steps, an exact stall and",len(rows),"full-field tests passed.")
