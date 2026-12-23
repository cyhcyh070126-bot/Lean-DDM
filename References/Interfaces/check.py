"""Reproduce the patch distances and the two interface characteristic polynomials."""
from collections import Counter
import argparse
import csv
import io
from pathlib import Path
import sys

import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "Columns"))
from verify import a, b, sites, stencil

R = sp.Matrix([[1,0,0],[0,1,0],[1,0,0],[0,1,0],[0,0,1]])
B = sp.Matrix([[1,0,-1,0,0],[0,1,0,-1,0]])
E = sp.Rational(1,2) * R.T
E[2,4] = 1
I2, I3, I5 = (sp.eye(n) for n in (2,3,5))
X = sp.Symbol("x")


def lifting(t):
    return sp.Matrix.vstack((1-t)*I2, -t*I2, sp.zeros(1,2))


def condensed(k):
    # The first two coordinates are private copies, the third is primal.
    left = sp.Matrix([[4,-1,-1],[-1,5,-2],[-1,-2,5]])
    right = sp.Matrix([[6,-2,-1],[-2,4,-1],[-1,-1,4]])
    out = sp.zeros(5)
    for local, indices in ((left, (0,1,4)), (k*right, (2,3,4))):
        assert all(local[:j,:j].det() > 0 for j in (1,2,3))
        for i, ii in enumerate(indices):
            for j, jj in enumerate(indices):
                out[ii,jj] += local[i,j]
    assert all(out[:j,:j].det() > 0 for j in range(1,6))
    return out


def spectrum(k, t):
    A, S = condensed(k), lifting(t)
    assert E*R == I3 and B*S == I2 and B*R == sp.zeros(2,3)
    H = A.inv()
    primal = E*H*E.T*R.T*A*R
    dual = S.T*A*S*B*H*B.T
    pol = primal.charpoly(X).as_expr()
    q = dual.charpoly(X).as_expr()
    match = (R*E + S*B == I5)
    assert match == (t == sp.Rational(1,2))
    if match:
        assert sp.expand(pol-(X-1)*q) == 0
        assert (primal-I3).rank() == 2
        assert sp.expand(q).subs(X,1) > 0
    # Compute the two roots only at plotting time. Check the bounds exactly.
    tr, det = dual.trace(), dual.det()
    assert tr > 2 and det-tr+1 > 0 and tr**2-4*det > 0
    return tr, det, sp.expand(pol-(X-1)*q)


def distances(left, island=False):
    active = set(sites(left))
    wall = a if left else b
    region = {(i,j) for i in range(5,9) for j in range(4,7)} if island else set()
    edges, pin = {}, {}
    for u in active:
        row = dict(stencil(*u))
        assert len(row) == 4 and all(w > 0 for w in row.values())
        # Delete both directions of each edge that crosses the island boundary.
        row = {v:w for v,w in row.items() if (v in region) == (u in region)}
        pin[u] = sum(w for v,w in row.items() if v not in active)
        assert 0 <= sum(w for (i,j),w in row.items() if i == wall) <= pin[u]
        edges[u] = {v:w for v,w in row.items() if v in active}
    depth = {u:0 for u in active if pin[u] > 0}
    while True:
        layer = {u:1+min(depth[v] for v in edges[u] if v in depth)
                 for u in active - depth.keys() if edges[u].keys() & depth.keys()}
        if not layer:
            break
        depth.update(layer)
    assert active - depth.keys() == region
    assert len(active) == 108
    if not island:
        assert Counter(depth.values()) == {0:38,1:30,2:22,3:14,4:4}
    for u in active:
        val = int(u in region)
        assert pin[u]*val + sum(w*(val-int(v in region)) for v,w in edges[u].items()) == 0
        if u in depth and depth[u]:
            assert depth[u] == 1+min(depth[v] for v in edges[u] if v in depth)
    return depth


def three_copies():
    """One shared scalar, three copies, two independent difference constraints."""
    T = sp.ones(3,1)
    L = T.T/3
    M = sp.Matrix([[1,-1,0],[0,1,-1]])
    S = M.T * (M*M.T).inv()
    assert L*T == sp.eye(1) and M*S == I2 and M*T == sp.zeros(2,1)
    assert T*L + S*M == I3 and M.rank() == 2
    primal = L*L.T*T.T*T
    dual = S.T*S*M*M.T
    assert primal == sp.eye(1) and dual == I2
    assert sp.expand(dual.charpoly(X).as_expr()-(X-1)*primal.charpoly(X).as_expr()) == 0


def samples():
    three_copies()
    for left in [True, False]:
        distances(left)
    distances(True, True)
    buf = io.StringIO()
    out = csv.writer(buf, lineterminator="\n")
    out.writerow(["contrast","dual_weight","trace","determinant","polynomial_defect"])
    series = [(i,sp.Rational(1,2)) for i in range(1,33)]
    series += [(8,sp.Rational(i,32)) for i in range(33) if i != 16]
    for k,t in series:
        tr,det,diff = spectrum(k,t)
        assert (diff == 0) == (t == sp.Rational(1,2))
        out.writerow([k,t,tr,det,diff])
    return buf.getvalue()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    values = samples()
    target = HERE/"samples.csv"
    if parser.parse_args().write:
        target.write_bytes(values.encode())
    assert values == target.read_text(encoding="utf8")
    print("Three-copy unit multiplicities, two 108-site patches, one 12-site null vector and 64 exact polynomial tests passed.")
