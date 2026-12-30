"""Cross-check the material catalogue, reaction panels and seven-node histories.

Assemble physical triangles directly on the tied mesh. Use floating-point
monolithic solves as an independent comparison to the rational calculation
in catalogue.py. The rational tests determine acceptance near the threshold.
"""
import csv
import json
import math
import subprocess
import sys
import re
from pathlib import Path
from xml.etree import ElementTree as ET

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT / "docs" / "figures"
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


def audit_catalogue(narrow=False):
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
    svg = ET.parse(ART / ("material-catalogue-mobile.svg" if narrow else "material-catalogue.svg"))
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
                x0 = 108+48*j+5*(j>=5)+(0 if narrow else 432*h)
                y0 = 115+30*i+(612*h if narrow else 0)
                a,b = map(float,rect.get("d").split()[1:3])
                np.testing.assert_allclose([a,b], [x0-23, y0-14], atol=1e-6)
                mark = groups[tag+"-value"]
                value = "".join(chr(int(g.get(X).split("-")[-1],16)) for g in mark.iter() if g.get(X))
                assert value == row[key+"_ceiling_1e6"]
                assert int(value)-1-2e-7 < 1e6*upper <= int(value)+2e-7
    print("112 trials and 224 SVG cells. Maximum absolute discrepancy", worst)


def audit_reactions(narrow=False):
    """Decode panel coordinates from the shipped SVG in print points."""
    data = json.loads((ROOT / "Experiments/ReactionBounds/results.json").read_bytes())
    parser = ET.XMLParser(target=ET.TreeBuilder(insert_comments=True))
    chart = ET.parse(ART / ("reaction-bounds-mobile.svg" if narrow else "reaction-bounds.svg"), parser=parser)
    meshes, traces, errors, widths = [chart.find(f".//*[@id='axes_{j}']") for j in range(1, 5)]

    def groups(ax, prefix):
        return [g for g in ax if g.get("id", "").startswith(prefix + "_")]

    def path(node):
        parts = re.findall(r"[ML]\s*([.\d-]+)\s+([.\d-]+)", node.get("d"))
        return np.array(parts, dtype=float)

    def project(ax, xlim, ylim, x, y, logx=False, logy=False):
        box = path(groups(ax, "patch")[0][0])
        left, top = box.min(axis=0)
        right, bottom = box.max(axis=0)

        def fraction(value, limits, log):
            a, b = limits
            if log:
                value, a, b = np.log(value), np.log(a), np.log(b)
            return (np.asarray(value)-a)/(b-a)

        return np.column_stack([left+(right-left)*fraction(x, xlim, logx),
                                bottom-(bottom-top)*fraction(y, ylim, logy)])

    def match(actual, expected):
        np.testing.assert_allclose(actual, expected, rtol=0, atol=2e-6)

    def markers(group, expected, color):
        marks = group.findall(".//{*}use")
        assert all(color in m.get("style", "") for m in marks)
        match([[float(m.get("x")), float(m.get("y"))] for m in marks], expected)

    def key_for(ax):
        j = (meshes, traces, errors, widths).index(ax) + 1
        return chart.find(f".//*[@id='legend_{j}']")

    def legend(ax, names, colors):
        key = key_for(ax)
        assert [t.text.strip() for t in key.iter(ET.Comment)] == names
        marks = [m for m in key.findall(".//{*}use") if m.get("style")]
        for mark, color in zip(marks, colors, strict=True):
            assert color in mark.get("style")

    ink, rust, blue = "#162e43", "#b44c19", "#006f8a"
    palette = {0.5: "#f6e4c5", 1: "#e7eef2", 1.5: "#8ececb", 2: "#288692"}
    for side, cells, dots, m in zip((0, 1), groups(meshes, "PolyCollection"),
                                    groups(meshes, "PathCollection"), (8, 11), strict=True):
        assert len(cells) == m*m
        for k, cell in enumerate(cells):
            i, j = divmod(k, m)
            if side:
                value = 1
            elif (i >= 5 and j <= 3) or (1 <= i <= 3 and j >= 4):
                value = 2
            else:
                value = 0.5 if i >= 4 or j <= 1 else 1.5
            assert "fill: "+palette[value] in cell.get("style")
            x = side + np.array([i, i+1, i+1, i])/m
            y = np.array([j, j, j+1, j+1])/m
            match(path(cell), project(meshes, (0, 2), (0, 1), x, y))
        x = np.full(m-1, 1 + (2*side-1)*.017)
        markers(dots, project(meshes, (0, 2), (0, 1), x, np.arange(1, m)/m), (ink, rust)[side])
    key = key_for(meshes)
    assert [float(t.text) for t in key.iter(ET.Comment)] == list(palette)
    for patch, color in zip(groups(key, "patch"), palette.values(), strict=True):
        assert color in patch[0].get("style")

    fits = data["fits"]
    assert [r["seed"] for r in fits] == list(range(617, 622))
    series = [data["true_trace"], fits[0]["trace"], fits[0]["corrected"]]
    legend(traces, ["Target FE", "FE–NO trial", "Corrected"], [ink, rust, blue])
    for line, values, color in zip(groups(traces, "line2d"), series, [ink, rust, blue], strict=True):
        points = project(traces, (-.024, 1.024), (-.008, .2), np.arange(9)/8, [0, *values, 0])
        match(path(line[0]), points)
        markers(line, points, color)

    legend(errors, ["Trial interval", "Trial error", "Corrected upper bound"], [rust, ink, blue])
    limit, *intervals = groups(errors, "line2d")
    dots = groups(errors, "PathCollection")
    assert len(dots) == 10
    def error_points(x, y):
        return project(errors, (.00051, .0075), (-.48, 4.86), x, y, logx=True)
    match(path(limit[0]), error_points([TOL, TOL], [-.48, 4.86]))
    for i, (fit, line) in enumerate(zip(fits, intervals, strict=True)):
        y = 4-i
        ends = error_points([fit["optimistic"], fit["guaranteed"]], [y, y])
        match(path(line[0]), ends)
        markers(line, ends, rust)
        markers(dots[2*i], error_points([fit["actual"]], [y]), ink)
        markers(dots[2*i+1], error_points([fit["corrected_cap"]], [y]), blue)

    bound, curve, filled, hollow = groups(widths, "line2d")
    w = np.array([r["width"] for r in data["high_precision"]])
    k = np.arange(7)
    def decay(y):
        return project(widths, (-.12, 6.15), (1e-15, 1), k, y, logy=True)
    match(path(bound[0]), decay(w[0]/9.**k))
    match(path(curve[0]), decay(w))
    markers(filled, decay(w)[:4], "fill: "+blue)
    markers(hollow, decay(w)[4:], "fill: #ffffff")
    legend(widths, [r"Bound  $\Delta_0/9^k$", "Rational", "90 digits"], ["fill: "+blue, "fill: #ffffff"])
    print("Reaction SVG checked for 185 cells, 17 nodes, 27 trace values, five intervals and seven widths.")


def audit_signals(narrow=False):
    """Match each line vertex to a recorded iteration, including the initial residual."""
    with (ART / "matched.csv").open(encoding="utf8", newline="") as f:
        data = [r for r in csv.DictReader(f) if r["seed"] == "617"]
    chart = ET.parse(ART / ("reaction-check-mobile.svg" if narrow else "reaction-check.svg"))
    count = 0
    for j, method in enumerate(("direct", "guarded")):
        rows = [r for r in data if r["method"] == method and int(r["update"]) <= 27]
        assert [int(r["update"]) for r in rows] == list(range(28))
        for field, first, color in (("relative_increment", 1, "#17668b"),
                                    ("relative_FE_residual", 0, "#ab4216")):
            group = chart.find(f".//*[@id='{method}-{field}']")
            line = group.find("{*}path")
            assert color in line.get("style")
            points = np.array(re.findall(r"[ML]\s*([.\d-]+)\s+([.\d-]+)", line.get("d")), dtype=float)
            k = np.arange(first, 28)
            values = np.array([float(row[field]) for row in rows[first:]])
            # Coordinates are in print points measured from the upper left.
            # Both layouts use the same 312 by 247 pt plot box.
            left = 98 + (0 if narrow else 432*j)
            top = 55 + (391*j if narrow else 0)
            x = left + 312*(k+.45)/28.1
            y = top + 247*(1-(np.log10(values)+9)/(math.log10(2.5)+9))
            np.testing.assert_allclose(points, np.column_stack((x, y)), rtol=0, atol=2e-6)
            count += len(points)
    assert count == 110
    print(f"{count} displacement and force coordinates checked against matched.csv.")


def audit_history(narrow=False):
    src = ROOT / "Experiments"
    payload = json.loads((src/"trace_results.json").read_bytes())["traces"]
    chart = ET.parse(src/("traces-mobile.svg" if narrow else "traces.svg"))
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
            assert abs(float(p.get("cx")) - (86+(328 if narrow else 790)*step/32)) < 1e-9
            assert abs(float(p.get("cy")) - (48-397*math.log10(residual)/12)) < 1e-9
    assert index == len(dots) == 82
    print("82 reaction history coordinates and tooltips checked.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    audit_catalogue()
    audit_catalogue(True)
    audit_reactions()
    audit_reactions(True)
    audit_signals()
    audit_signals(True)
    audit_history()
    audit_history(True)
    subprocess.run([sys.executable, str(ROOT / "References/Columns/matrix.py")], check=True)
