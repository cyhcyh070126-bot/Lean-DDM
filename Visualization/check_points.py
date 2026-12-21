"""Independent cross-check of the 112 cases and all 224 annotated cells.

Assemble physical triangles directly on the tied mesh. Use floating-point
monolithic solves as an independent comparison to the rational calculation
in catalogue.py. The rational tests determine acceptance near the threshold.
"""
import csv
import json
import math
import re
from pathlib import Path
from xml.etree import ElementTree as ET

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT / "assets" / "readme"
X = "{http://www.w3.org/1999/xlink}href"
TOL = .001
PALETTE = {"certified": "#d3ede8", "inconclusive": "#ffe8b7", "failed": "#754565"}


def assemble(bits):
    # The first 7 degrees of freedom form the master trace. Eliminate the
    # other trace by interpolation when inserting the local element matrices.
    K = np.zeros((156, 156))
    count = 7
    for left, n in [(True, 8), (False, 11)]:
        link = {}
        for i in range(n+1):
            for j in range(n+1):
                if j in (0, n) or i == (0 if left else n):
                    link[i, j] = {}
                elif i == (n if left else 0):
                    weights = np.interp(j/n, np.arange(9)/8, np.arange(9))
                    link[i, j] = {k-1: 1-abs(k-weights) for k in range(1, 8)
                                  if abs(k-weights) < 1}
                else:
                    link[i, j] = {count: 1.}
                    count += 1
        for i in range(n):
            for j in range(n):
                a, b = (i,j), (i+1,j)
                c, d = (i,j+1), (i+1,j+1)
                coef = 1.
                if left and bits is not None:
                    coef = 2. if bits[(j//4)*2 + i//4] == "1" else .5
                for tri in [(a,b,d), (a,d,c)]:
                    xy = np.array(tri, float)/n
                    affine = np.column_stack((np.ones(3), xy))
                    grad = np.linalg.inv(affine)[1:]
                    ke = .5*abs(np.linalg.det(affine))*coef*(grad.T @ grad)
                    for r, u in enumerate(tri):
                        for s, v in enumerate(tri):
                            for ii, w in link[u].items():
                                for jj, z in link[v].items():
                                    K[ii, jj] += ke[r, s]*w*z
    assert count == K.shape[0]
    np.linalg.cholesky(K)
    return K


def condensed(K):
    return K[:7,:7] - K[:7,7:] @ np.linalg.solve(K[7:,7:], K[7:,:7])


def fixed_trace(K, x):
    return np.r_[x, np.linalg.solve(K[7:,7:], -K[7:,:7] @ x)]


def audit_catalogue():
    records = json.loads((ROOT / "Experiments/ReactionBounds/results.json").read_bytes())
    xs = {str(v["seed"]): np.array(v["trace"], float) for v in records["fits"]}
    assert list(xs) == [str(i) for i in range(617, 622)]
    L = condensed(assemble("0000"))
    q = 5/3
    U = q*q*L
    np.linalg.cholesky(U-condensed(assemble("1111")))
    f = np.array([10,12,18,16,18,12,10])/128
    rhs = np.r_[f, np.zeros(149)]
    xs["Nominal FE"] = np.linalg.solve(assemble(None),rhs)[:7]
    xs["Reference"] = np.linalg.solve(L,f)/q
    with Path(__file__).with_name("catalogue.csv").open(encoding="utf8", newline="") as stream:
        rows = list(csv.DictReader(stream))
    data = {(r["material"],r["start"]): r for r in rows}
    assert len(data) == len(rows) == 112
    svg = ET.parse(ART / "material-catalogue.svg")
    groups = {el.get("id"):el for el in svg.iter() if el.get("id")}
    assert len([k for k in groups if re.fullmatch(r"m[01]{4}-s[0-6]-p[01]", k)]) == 224
    assert len(groups) == sum(bool(el.get("id")) for el in svg.iter())
    worst = 0.
    for i in range(16):
        m = f"{i:04b}"
        K = assemble(m)
        sol = np.linalg.solve(K,rhs)
        def loss(y):
            diff = sol-fixed_trace(K,y)
            return diff @ K @ diff
        for j,(start,x) in enumerate(xs.items()):
            row = data[m,start]
            response = (K @ fixed_trace(K,x))[:7]
            p = response-L@x
            w = U@x-response
            G = L if m=="0000" else L+np.outer(p,p)/(p@x)
            H = U-np.outer(w,w)/(w@x)
            r = f-response
            d, e = np.linalg.solve(G,r), np.linalg.solve(H,r)
            lo, hi = r@e, r@d
            base = x+np.linalg.solve(L,r)/q
            center = (np.linalg.solve(G,f)+q*np.linalg.solve(H,f))/(1+q)
            ref_bound = (1-1/q)**2 * (r @ np.linalg.solve(L,r))
            center_bound = (q-1)/(q+1) * (hi-lo)
            vals = [loss(x),lo,hi,loss(base),ref_bound,loss(center),center_bound]
            expected = [float(row[k]) for k in ("trial_loss","trial_lower","trial_upper",
                        "reference_loss","reference_bound","center_loss","center_bound")]
            worst = max(worst,max(abs(x-y) for x,y in zip(expected,vals)))
            np.testing.assert_allclose(vals, expected, atol=2e-13, rtol=0)
            for h,key in enumerate(["reference","center"]):
                err,upper = vals[3+2*h:5+2*h]
                assert min(abs(err-TOL),abs(upper-TOL)) > 2e-13
                status = "failed" if err>TOL else "certified" if upper<=TOL else "inconclusive"
                assert row[key+"_label"] == status
                tag = f"m{m}-s{j}-p{h}"
                rect = groups[tag][0]
                assert PALETTE[status] in rect.get("style")
                x0,y0 = 160+545*h+73*j+6*(j>=5),111+34*i
                a,b = map(float,rect.get("d").split()[1:3])
                np.testing.assert_allclose([a,b], [.72*(x0-35),.72*(y0-15.5)], atol=1e-6)
                mark = groups[tag+"-value"]
                value = "".join(chr(int(g.get(X).split("-")[-1],16)) for g in mark.iter() if g.get(X))
                assert value == row[key+"_ceiling_1e6"]
                assert int(value)-1-2e-7 < 1e6*upper <= int(value)+2e-7
    print("112 trials and 224 SVG cells. Maximum absolute discrepancy", worst)


def audit_history():
    src = ROOT / "Experiments"
    payload = json.loads((src/"trace_results.json").read_bytes())["traces"]
    chart = ET.parse(src/"traces.svg")
    dots = list(chart.iter("{http://www.w3.org/2000/svg}circle"))
    index = 0
    for key,name in [("FE-FE","FE–FE"),("FE-NO","Direct surrogate"),
                     ("guarded","Guarded"),("cached","Cached increments")]:
        line = chart.find(f".//*[@id='{key}']")
        pts = [list(map(float, step.split())) for step in line.get("d")[1:].split(" L")]
        assert len(pts) == len(payload[key])
        for row in payload[key]:
            p = dots[index]
            index += 1
            step = row["k"]
            residual = row["residual"]
            assert [float(p.get("cx")),float(p.get("cy"))] == pts[step]
            assert p.get("stroke") == line.get("stroke")
            assert (p.get("fill")=="white") == (row["action"] in {"refresh","fallback"})
            title = p[0].text.split(" · ")
            assert title[:2] == [name,"k="+str(step)]
            assert math.isclose(float(title[2]),residual,rel_tol=5.01e-5)
            assert abs(float(p.get("cx")) - (86+790*step/32)) < 1e-9
            assert abs(float(p.get("cy")) - (48-397*math.log10(residual)/12)) < 1e-9
    assert index == len(dots) == 82
    print("82 reaction history coordinates and tooltips checked.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    audit_catalogue()
    audit_history()
