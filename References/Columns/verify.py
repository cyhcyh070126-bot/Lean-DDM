"""Exact residual enclosures for the column-cut experiments."""
from pathlib import Path
from fractions import Fraction as F
import csv
import json
import io
import argparse

HERE = Path(__file__).resolve().parent
N, H, a, b = 16, 9, 13, 3
# Edge resistances in the horizontal direction, in order from the left.
RES = (1, 1, 3, 1, 1, 2, 1, 1, 1, 2, 1, 1, 3, 1, 1, 1)
SY = (1, 1, 2, 3, 4, 5, 4, 2, 1)
CUTS = range(b, a)


def gamma(i, j, strength):
    return strength if i <= 6 else 0


def horiz(i,j):
    gain = 8 if (i < 8) == (j < 5) and j != 5 else 1
    return F(SY[j-1]*gain,RES[i])


def stencil(i,j):
    yield (i-1,j),horiz(i-1,j)
    yield (i+1,j),horiz(i,j)
    yield (i,j-1),F(1)
    yield (i,j+1),F(1)

# Certificates store fixed-point integers. All decisions below use exact rationals.
SCALE = 10**13
CASES = [(0, F(1))] + [(1, F(2)**k) for k in range(-4, 7)]
MESH = (1, 1, 1, 5, 2, 2, 2, 1, 1, 1, 1, 1)


def sites(left):
    lo, hi = (0, a) if left else (b, N)
    return [(i, j) for i in range(lo+1, hi) for j in range(1, H+1)]


def certify(values, left, incoming, strength, stage):
    wall = a if left else b
    nodes = sites(left)
    assert len(values) == len(nodes) and all(type(v) is int for v in values)
    candidates = {}
    for sign in (-1, 1):
        field = {p: F(v, SCALE) + sign * F(p[1]*(H+1-p[1]) + 25*(stage-1), 10**10)
                 for p,v in zip(nodes, values, strict=True)}
        for (i,j), val in field.items():
            res = gamma(i,j,strength)*val**3
            for nb, w in stencil(i,j):
                boundary = incoming[sign][j] if nb[0] == wall else F(0)
                res += w*(val-field.get(nb, boundary))
            assert sign * res > 0, (i,j,sign,res)
        candidates[sign] = field
    # Odd reaction and zero physical boundary give the negative corner by reflection.
    assert all(0 < candidates[-1][p] < candidates[1][p] for p in nodes)
    return candidates


def solve_case(case, strength, amp):
    assert (case["reaction"], F(case["input"])) == (strength, amp)
    t = {s: {j: amp for j in range(1,H+1)} for s in (-1,1)}
    firstL = certify(case["p"],True,t,strength,1)
    firstR = certify(case["q"],False,t,strength,1)
    def trace(field, i):
        return {s:{j: field[s][i,j] for j in t[s]} for s in (-1,1)}
    return (certify(case["pq"],True,trace(firstR,a),strength,2),
            certify(case["qp"],False,trace(firstL,b),strength,2))


def profiles(L, R, row=None):
    def use(p):
        return row is None or p[1] == row
    return [(max(v for p,v in L.items() if p[0] <= m and use(p)),
             max(v for p,v in R.items() if p[0] > m and use(p))) for m in CUTS]


def summary(L, R, row=None):
    bounds = {s: profiles(L[s], R[s], row) for s in (-1,1)}
    k = min(CUTS, key=lambda m:max(bounds[1][m-b]))
    # Compare to every competing cut using disjoint rigorous intervals.
    ceiling = max(bounds[1][k-b])
    assert all(ceiling < max(bounds[-1][m-b]) for m in CUTS if m != k)
    # Recover the same choice from the individual marks, with no cut enumeration.
    for s in (-1,1):
        flags = [i for (i,j),v in R[s].items() if i < a and (row is None or j == row)
                 and all(t < v for (h,l),t in L[s].items() if h <= i and (row is None or l == row))]
        assert max([b,*flags]) == k
    return k, bounds


def chain():
    from itertools import accumulate
    X = list(accumulate(MESH,initial=0))
    d, p, r = X[-1], X[3], X[-1]-X[9]
    y = F(p*d, p+r)
    vals = {m: F(max(r*X[m], p*(d-X[m+1])), X[9]*(d-p)) for m in range(3,9)}
    assert {m for m,v in vals.items() if v == min(vals.values())} == {
        m for m in vals if X[m] <= y <= X[m+1]}
    return X, y, vals


def profiles_by_cut(L,R,rowcuts):
    return [profiles(L,R,j)[m-b] for j,m in enumerate(rowcuts,1)]


def check_mesh():
    for side in (True,False):
        grid = set(sites(side))
        for i,j in grid:
            edges = dict(stencil(i,j))
            assert all(w > 0 for w in edges.values())
            assert (i-1,j) in edges  # smaller column rank or a Dirichlet input
            for p,w in edges.items():
                if p in grid:
                    assert dict(stencil(*p))[i,j] == w
                else:
                    assert p[0] in ((0,a) if side else (b,N)) or p[1] in (0,H+1)


def audit(raw):
    check_mesh()
    data = json.loads(raw)
    table = io.StringIO()
    writer = csv.writer(table,lineterminator="\n")
    writer.writerow(["gamma","radius","cut","lower_gain","upper_gain","unique_minimum"])
    studies = []
    for case,(s,t) in zip(data, CASES, strict=True):
        L, R = solve_case(case,s,t)
        cut, bounds = summary(L,R)
        rowcuts = [summary(L,R,j)[0] for j in range(1,H+1)]
        for m in CUTS:
            writer.writerow([s,str(t),m,str(max(bounds[-1][m-b])/t),str(max(bounds[1][m-b])/t),int(m==cut)])
        studies.append((s,t,L,R,cut,rowcuts,bounds))
    assert {k for s,t,L,R,k,rows,B in studies if s} == {9,10,11}
    _,_,L,R,k,rowcuts,bounds = studies[0]
    top = max(max(pair) for pair in profiles_by_cut(L[1], R[1], rowcuts))
    bottom = max(max(pair) for pair in profiles_by_cut(L[-1], R[-1], rowcuts))
    low, high = [max(bounds[s][k-b]) for s in (-1,1)]
    assert F(15,100) < 1-top/low <= 1-bottom/high < F(16,100)
    return table.getvalue(), studies


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    table, studies = audit((HERE/"witnesses.json").read_bytes())
    if args.write:
        (HERE/"gains.csv").write_bytes(table.encode())
    assert table == (HERE/"gains.csv").read_text(encoding="utf8")
    print("Chain",chain())
    for s,t,L,R,k,rows,B in studies:
        print(s,str(t),k,rows,*(float(max(B[d][k-b])/t) for d in (-1,1)))
    print("All local residual inequalities and all competing straight and row cuts passed.")


if __name__=="__main__":
    main()
