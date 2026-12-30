"""Audit the interface plates, experiment rows, source editions and page markers."""
import argparse
import sys
import csv
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import re
import unicodedata
from xml.etree import ElementTree as ET

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "Visualization"))
from plate_keys import display, heading


def caption(plate, label):
    return "<!-- "+heading(display(plate, label))+" -->"


PANELS = ["envelope", "patches", "saddle", "conductance", "blocks", "price", "deluxe", "links", "gap", "bounded", "excess", "layer", "finite", "phase", "primal", "fan", "mixed", "sharp", "contact", "tilt", "blocktest", "retention", "allocation", "direction", "frontier", "switches", "corners", "step", "passive", "allowance", "nested", "oblique", "spectral", "spectral_cap", "completion", "gainwindow", "switching", "optimal-probes", "exchange-envelope", "optimal-exchange", "probe-chord", "weighted-switch", "varied-exchanges", "redundant-frame"]


def rows(path):
    with path.open(encoding="utf8", newline="") as stream:
        return list(csv.DictReader(stream))


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def normalize(s):
    return " ".join(unicodedata.normalize("NFKC", s).casefold().split())


def sources(folder=None):
    entries = rows(HERE/"scaling_sources.csv")
    article = (HERE/"ScalingSources.md").read_text("utf8")
    editions = {}
    abstracts = {r["arxiv_id"]:r for r in rows(HERE.parent/"preprints.csv")}
    assert len(entries) == 203
    assert len({(r["url"],r["pdf_page"],r["marker"]) for r in entries}) == len(entries)
    for row in entries:
        url, page, marker = row["url"], int(row["pdf_page"]), row["marker"]
        assert page > 0 and re.fullmatch("[0-9a-f]{64}", row["sha256"])
        assert editions.setdefault(url, row["sha256"]) == row["sha256"]
        label = f'{row["authors"]} ({row["year"]}), {marker}'
        assert article.count(f'[{label}]({url}#page={page})') == 1, row
        if url.startswith("https://arxiv.org/"):
            code, v = url.removeprefix("https://arxiv.org/pdf/").rsplit("v", 1)
            assert code == row["document"]
            assert "v"+v in abstracts[code]["cited_versions"].split()
    assert len(editions) == len(set(editions.values())) == 137
    assert f"The tables identify {len(entries)} passages in {len(editions)} PDF editions." in article
    if folder:
        import pymupdf
        available = {digest(p):p for p in folder.glob("*.pdf")}
        for row in entries:
            p = available[row["sha256"]]
            with pymupdf.open(p) as doc:
                text = doc[int(row["pdf_page"])-1].get_text()
                assert normalize(row["marker"]) in normalize(text), p
        print(f"Matched {len(editions)} PDF digests and all {len(entries)} page markers.")
    else:
        print(f"Checked {len(editions)} edition records and {len(entries)} links without fetching PDFs.")


def check_data():
    expected = {"scaling.pdf", "scaling.py", "draw_scaling.py",
                "corrections.csv", "penalty.csv", "contrast.csv", "parity.csv", "patches.csv", "links.csv", "gap.csv", "bounded.csv", "excess.csv", "layer.csv", "finite.csv",
                "phase.csv", "primal.csv", "fan.csv", "mixed.csv", "sharp.csv", "contact.csv", "tilt.csv", "blocktest.csv",
                "attenuation.py", "retention.csv", "direction.csv", "frontier.csv", "switches.csv", "corners.csv", "step.csv", "passive.csv", "allowance.csv", "nested.csv", "oblique.csv", "spectral.csv", "spectral_cap.csv", "completion.csv", "gainwindow.csv",
                "balance.py", "balance_exact.json", "cycle.csv", "cycle_thresholds.csv",
                "balance_examples.csv", "near_peak.csv", "exchange-envelope.csv",
                "optimal-exchange.csv", "probe-chord.csv", "weighted-switch.csv",
                "varied-exchanges.csv", "redundant-frame.csv", *(name+".svg" for name in PANELS)}
    manifest = (HERE/"scaling.sha256").read_text("utf8").splitlines()
    assert len(manifest) == len(expected)
    for line in manifest:
        key, name = line.split("  ")
        expected.remove(name)
        assert digest(HERE/name) == key, name
    assert not expected
    for name in PANELS:
        svg = ET.parse(HERE/(name+".svg"))
        assert not svg.findall(".//{*}image")
    grids = rows(HERE/"contrast.csv")
    assert len(grids) == 21
    assert {(r["field"], int(r["n"])) for r in grids} == {
        (k, n) for k in ("lower", "upper", "mixed") for n in [2, 3, 4, 8, 16, 32, 64]}
    for row in grids:
        assert 1 <= Q(row["optimum"]) <= Q(row["robust"]) <= Q(85,36)+Q(1,10**8)
    prices = rows(HERE/"penalty.csv")
    assert [int(r["contrast"]) for r in prices] == [2**i for i in range(9)]
    for row in prices:
        p = int(row["contrast"])
        assert Q(row["informed"]) == p+1
        assert Q(row["ratio"]) == Q((p+1)**2,4*p)
        assert abs(Q(row["equal"]) - (p+1)*Q(row["ratio"])) <= Q(1,10**6)
    print(f"{len(PANELS)} vector plates, 43 tables, one rational certificate and four source files checked.")


def check_coordinates():
    """Read the exported paths back in page units, independently of Matplotlib."""
    from math import log, sqrt

    def panels(stem):
        root = ET.parse(HERE/(stem+".svg"))
        return [n for n in root.iter() if n.get("id", "").startswith("axes_")]

    def children(ax, kind):
        return [g for g in ax if g.get("id", "").startswith(kind+"_")]

    def points(group):
        path = group.find("{*}path")
        if path is None:
            return [(float(u.get("x")),float(u.get("y"))) for u in group.findall(".//{*}use")]
        return [(float(x),float(y)) for x,y in re.findall(
            r"[ML]\s+([+-]?[\d.]+)\s+([+-]?[\d.]+)", path.get("d"))]

    checked = 0

    def curves(ax, limits, xy, logs="", family="line2d"):
        nonlocal checked
        corners = points(children(ax, "patch")[0])
        x, y = zip(*corners)
        x0, x1, y0, y1 = limits

        def scale(t, a, b, code):
            return log(t/a)/log(b/a) if code in logs else (t-a)/(b-a)

        for index, values in xy.items():
            group = children(ax, family)[index]
            actual = points(group)
            assert len(actual) == len(values), (index, len(actual), len(values))
            for (u,v),(xx,yy) in zip(actual, values):
                px = min(x)+(max(x)-min(x))*scale(xx,x0,x1,"x")
                py = max(y)-(max(y)-min(y))*scale(yy,y0,y1,"y")
                assert max(abs(px-u), abs(py-v)) < .00003, (index,xx,yy,u,v,px,py)
                checked += 1

    def gain(r,t):
        return 1+((r+1)*t-r)**2/r

    a,b = panels("envelope")
    grid = [.36+.61*i/419 for i in range(420)]
    curves(a, (.36,.97,.8,7.32),
           {j:[(x,gain(r,x)) for x in grid] for j,r in enumerate([.25,16])})
    mixed = [r for r in rows(HERE/"contrast.csv") if r["field"] == "mixed"]
    curves(b,(1.7,420,.7,5),{i:[(int(r["n"]),float(r[key])) for r in mixed]
           for i,key in enumerate(["equal","robust","optimum"])},"x")

    patches = rows(HERE/"patches.csv")
    modes = rows(HERE/"parity.csv")
    for i,ax in enumerate(panels("saddle")):
        lo,hi,lower,upper = [(.787,.987,.985,1.35),(.545,.795,1,3.25)][i]
        def energy(r):
            return [float(Q(r[key])) for key in ["left_energy","right_energy","parallel_energy"]]
        a,b,j = energy(modes[2*i])
        c,d,k = energy(modes[2*i+1])
        z = float(patches[i]["odd_amplitude"])
        series = {0:[],1:[],2:[]}
        for n in range(451):
            x = lo+(hi-lo)*n/450
            e,o = a*(1-x)**2+b*x*x,c*(1-x)**2+d*x*x
            for r,v in enumerate([e/j,o/k,(e+z*z*o)/(j+z*z*k)]):
                series[r].append((x,v))
        curves(ax,(lo,hi,lower,upper),series)

    a,b = panels("conductance")
    common = 1/(1+sqrt(.35))
    optimum,loss = [],[]
    for n in range(81):
        w = n/20
        h = (48-w*w)/(2*(24-w*w))
        s = sqrt((5-2*h)/(2*h-1.25)) if h < 25/16 else 1
        t = s/(1+s)
        def peak(x):
            return max(h*gain(1,x),gain(4,x))
        optimum.append((w,t))
        loss.append((w,peak(common)/peak(t)))
    curves(a,(-.07,4.07,.48,.69),{1:optimum})
    curves(b,(-.07,4.07,.99,1.085),{0:loss})

    a,b = panels("price")
    grid = [i/400 for i in range(401)]
    def branch(x):
        return max(gain(4,x),gain(4,1-x)/5)
    curves(a,(0,1,.75,5.2),{0:[(x,branch(x)) for x in grid],1:[(x,branch(1-x)) for x in grid]})
    grid = [256**(i/179) for i in range(180)]
    curves(b,(.78,330,.77,90),{0:[(x,(x+1)**2/(4*x)) for x in grid],
           1:[(int(r["contrast"]),float(r["ratio"])) for r in rows(HERE/"penalty.csv")]},"xy")

    a,b,c,d = panels("deluxe")
    assert [len(children(ax,"line2d")) for ax in (a,b)] == [5,4]
    table = rows(HERE/"corrections.csv")
    assert len(table) == 81
    for n,r in enumerate(table):
        assert Q(r["share"]) == Q(n,80)
        assert abs(Q(r["scalar"])/Q(r["deluxe"])-Q(r["relative"])) < Q(2,10**8)
        assert abs(Q(r["equal"])/Q(r["deluxe"])-Q(25,16)) < Q(2,10**8)
        assert Q(1) <= Q(r["relative"]) <= Q(25,16)
        assert abs(Q(r["left_weight"])+Q(table[80-n]["left_weight"])-1) < Q(2,10**8)
    def column(key):
        return [(float(r["share"]),float(r[key])) for r in table]
    curves(c,(-.035,1.035,.125,.875),{0:column("left_weight"),1:column("left_weight")[::40]})
    curves(d,(-.035,1.035,.92,1.68),{0:[(x,25/16) for x,_ in column("relative")],
           1:[(x,1) for x,_ in column("relative")],2:column("relative"),3:column("relative")[::40]})

    def fills(ax):
        return [n.find("{*}path").get("style","").split(";")[0].removeprefix("fill: ")
                for n in children(ax,"patch")]
    for i,ax in enumerate(panels("blocks")):
        cells = [v for v in fills(ax) if v in ("#dae9f5","#f8c894","#e4efeb","#f9f9f9")]
        assert len(cells) == 32
        for n,color in enumerate(cells):
            block,idx = divmod(n,16)
            r,c = divmod(idx,4)
            coupled = i == block and {r,c} == {i,i+2}
            assert color == (("#dae9f5" if r<2 else "#e4efeb") if r == c else
                             "#f8c894" if coupled else "#f9f9f9")
    for i,ax in enumerate(panels("patches")):
        base,patch = ("#f6c383","#438899")[::1 if i else -1]
        assert fills(ax)[1:19] == [base,patch]+[base]*7+["#e8eff2"]*9
    # Reconstruct the minimax solution from the two channel energies.
    # The file is rounded to eight decimal places. Each horizontal strip
    # of the SVG must correspond to one fixed right-hand coupling.
    links = rows(HERE/"links.csv")
    assert len(links) == 41**2
    def channel(q):
        k = 4 - q*q/4.2
        return .8 * (1 + 1/k)
    for n,row in enumerate(links):
        j,i = divmod(n,41)
        q,r = i/10,j/10
        assert float(row["left"]) == q and float(row["right"]) == r
        a,b = channel(q),channel(r)
        u,v = 4*a-b,4*b-a
        t = .8 if u >= 16*v else .2 if v >= 16*u else sqrt(u)/(sqrt(u)+sqrt(v))
        best = max(a,b)
        peak = max(a*5*((1-t)**2+t*t/4),b*5*(t*t+(1-t)**2/4))
        values = [t,best,peak,peak/best]
        for key,value in zip(["left_weight","deluxe","scalar","relative"],values,strict=True):
            assert abs(float(row[key])-value) < 6e-9, (n,key)
        reverse = links[i*41+j]
        assert abs(t + float(reverse["left_weight"]) - 1) < 6e-9
        assert row["relative"] == reverse["relative"]
        if i == j:
            assert t == .5 and abs(peak/best-25/16) < 1e-12

    def rgb(color):
        return bytes.fromhex(color[1:])
    axes = panels("links")
    assert len(axes) == 4
    for idx,key in enumerate(["left_weight","relative"]):
        ax = axes[idx]
        palette = list(map(rgb,fills(axes[2+idx])[1:257]))
        groups = children(ax,"patch")
        cells = fills(ax)[1:1682]
        assert len(groups) == 1686 and len(palette) == 256
        (x,y),(xr,_),(_,yt),_ = points(groups[0])
        dx,dy = (xr-x)/41,(yt-y)/41
        assert dx > 0 and dy < 0
        for n,row in enumerate(links):
            j,i = divmod(n,41)
            xy = points(groups[1+n])
            for (px,py),(ix,iy) in zip(xy,[(i,j),(i+1,j),(i+1,j+1),(i,j+1)],strict=True):
                assert abs(px-x-dx*ix) < 2e-6 and abs(py-y-dy*iy) < 2e-6
            fraction = (float(row[key]) - [.2,1][idx])/.6
            assert 0 <= fraction <= 1+1e-10
            ink = palette[min(255,int(256*fraction))]
            assert max(abs(a-b) for a,b in zip(ink,rgb(cells[n]),strict=True)) <= 3
    # The three filled points must not be joined to the open limits.
    from math import radians, sin
    a,b = panels("gap")
    table = rows(HERE/"gap.csv")
    assert len(table) == 181
    for i,row in enumerate(table):
        u = .49+.27*i/180
        f = (3/16+(u-.75)**2)*112/13
        g = (3/16+(u-.25)**2)*112/21
        lim = 21/(17-4*sin(2*radians(i)))
        val = 28/17 if i % 90 == 0 else lim
        for key,want in zip(["weight","same","opposite","peak","angle","directional","limit"],
                            [u,f,g,max(f,g),i,val,lim],strict=True):
            assert abs(float(row[key])-want) < 6e-9
    curves(a,(.48,.77,1.27,2.46),
           {0:[(float(r["weight"]),float(r["same"])) for r in table],
            1:[(float(r["weight"]),float(r["opposite"])) for r in table],
            2:[(.625,7/4)]})
    curves(b,(-6,186,.9,1.84),
           {0:[(0,7/4),(180,7/4)],1:[(i,float(r["limit"])) for i,r in enumerate(table)],
            2:[(i,21/17) for i in (0,90,180)],3:[(i,28/17) for i in (0,90,180)]})
    hollow,solid = children(b,"line2d")[2:]
    assert all("fill: #ffffff" in p.get("style","") for p in hollow.findall(".//{*}use"))
    assert all("fill: #253f53" in p.get("style","") for p in solid.findall(".//{*}use"))
    # Reconstruct the constrained envelope without using the generator's
    # discriminant formula. Bisect the slope of the smooth first branch.
    table = rows(HERE/"bounded.csv")
    assert len(table) == 1089
    fixed, adaptive, high, low = [], [], [], []
    for i, row in enumerate(table):
        h = i/2176
        a = 4*h
        w = min(.5+h, .625)
        c = max((3/16+(w-.75)**2)*112/13, (3/16+(w-.25)**2)*112/21)
        if i < 272:
            lo = hi = 1.
        elif i == 272:
            lo, hi = .5, 1.
        elif i >= 512:
            lo = hi = 0.
        else:
            left, right = 0., a
            for _ in range(50):
                r = (left+right)/2
                f = 3*(1+r*r)+(1-a*r)**2
                derivative = 6*r-2*a*(1-a*r)
                if derivative*(17*(1+r*r)-8*r) > f*(34*r-8):
                    left = r
                else:
                    right = r
            lo = hi = (left+right)/2
        # Optimize the original two scalar squares by projection onto the box.
        def projected(r):
            s = min(.5+h, .5+r/4)
            t = min(.5+h, .5+1/(4*r)) if r else .5
            q = 3*(1+r*r)/16 + (s-.5-r/4)**2 + ((t-.5)*r-.25)**2
            return 112*q/(17*(1+r*r)-8*r)
        z = projected(lo)
        assert abs(z-projected(hi)) < 1e-12
        assert (abs(c-z) < 1e-12) == (i <= 272)
        assert (abs(z-28/17) < 1e-12) == (i >= 512)
        for key, expected in zip(["half_width","fixed_weight","fixed","adaptive","ratio_min","ratio_max"],
                                 [h, w, c, z, lo, hi], strict=True):
            assert abs(float(row[key])-expected) < 6e-9, (i, key)
        fixed.append((h,c))
        adaptive.append((h,z))
        high.append((h,hi))
        low.append((h,lo))
    a,b = panels("bounded")
    assert len(children(a,"line2d")) == 7 and len(children(b,"line2d")) == 6
    curves(a,(-.012,.512,1.60,2.195),
           {0:[(1/8,1.60),(1/8,2.195)],1:[(4/17,1.60),(4/17,2.195)],
            2:fixed[:273],3:fixed[272:],4:adaptive[272:],5:[(1/8,7/4)],6:[(4/17,28/17)]})
    curves(b,(-.012,.512,-.05,1.06),
           {0:[(1/8,-.05),(1/8,1.06)],1:[(4/17,-.05),(4/17,1.06)],
            2:high[:273],3:low[272:],4:[(1/8,.5),(1/8,1)],
            5:[(1/8,1),(1/8,.5),(4/17,0)]})
    # Recompute the excess by projecting the free correction onto its box.
    # On each smooth interval the numerator is quadratic, so all stationary
    # points can be found without using the supremum formula in scaling.py.
    def excess(h, r):
        if r == 0:
            return 0.
        s, t = min(.5+r/4,.5+h), min(.5+1/(4*r),.5+h)
        return 112*((s-.5-r/4)**2+((t-.5)*r-.25)**2)/(17*(1+r*r)-8*r)

    def extrema(h):
        breaks = {0.,1.,min(1.,4*h)}
        if h > 0:
            breaks.add(min(1.,1/(4*h)))
        cuts = sorted(breaks)
        tests = set(cuts)
        for l,u in zip(cuts,cuts[1:]):
            mid = (l+u)/2
            # Choose the active affine terms and square them.
            lines = [(m,c) for m,c in [(.25,-h),(-h,.25)] if m*mid+c > 0]
            x = sum(m*m for m,c in lines)
            y = sum(2*m*c for m,c in lines)
            z = sum(c*c for m,c in lines)
            # Numerator of the derivative of (x r² + y r + z)/D.
            p, q, v = -8*x-17*y, 34*(x-z), 17*y+8*z
            if abs(p) < 1e-13:
                candidates = [-v/q] if abs(q) > 1e-13 else []
            elif q*q >= 4*p*v:
                radical = sqrt(q*q-4*p*v)
                candidates = [(-q+s*radical)/(2*p) for s in (-1,1)]
            else:
                candidates = []
            tests.update(r for r in candidates if l+1e-12 < r < u-1e-12)
        # A zero parameter in this candidate list represents a right limit.
        values = {r:excess(h,r) if r else 7/17 for r in tests}
        peak = max(values.values())
        active = [r for r,w in values.items() if r > 0 and abs(w-peak)<1e-11]
        return peak, active

    table = rows(HERE/"excess.csv")
    switch = (17-sqrt(273))/16
    domain = sorted([i/544 for i in range(545)]+[switch])
    assert len(table) == len(domain)
    left = {i:[] for i in range(4)}
    right = {i:[] for i in (0,1,2,4)}
    for t,row in zip(domain,table,strict=True):
        # Reuse the serialized abscissa for the square-root display scale.
        x = float(row["parameter"])
        assert abs(x-t)<6e-9
        for j,(key,h) in enumerate(zip(["h0","h1_17","h1_2","h2"],[0,1/17,.5,2],strict=True)):
            z = excess(h,t)
            assert abs(float(row[key])-z)<6e-9
            if 4*h*t <= 1:
                left[j].append((x,z if t else 7/17))
        for j,(key,r) in enumerate(zip(["r1","r1_2","r1_4"],[1.,.5,.25],strict=True)):
            z = excess(t,r)
            assert abs(float(row[key])-z)<6e-9
            if 4*t*r <= 1:
                right[j].append((sqrt(x),z))
        peak, active = extrema(t)
        assert abs(float(row["supremum"])-peak)<6e-9
        assert (t < 1/17) == bool(active) == bool(int(row["attained"]))
        if active:
            assert abs(float(row["maximizing_min"])-min(active))<6e-9
            assert abs(float(row["maximizing_max"])-max(active))<6e-9
        else:
            assert row["maximizing_min"] == row["maximizing_max"] == ""
        right[4].append((sqrt(x),peak))
    a,b = panels("excess")
    assert len(children(a,"line2d")) == 9 and len(children(b,"line2d")) == 10
    left.update({4:[(.125,0),(1,0)],5:[(.125,0)],6:[(.5,0)],7:[(0,7/17)],8:[(0,0)]})
    right.update({3:[(.5,0),(1,0)],5:[(.5,0)],6:[(sqrt(.5),0)],7:[(1,0)],
                  8:[(sqrt(switch),excess(switch,1))],9:[(sqrt(1/17),7/17)]})
    curves(a,(-.03,1.026,-.04,.584),left)
    curves(b,(-.03,1.026,-.04,.584),right)
    for marker,fill in zip(children(a,"line2d")[7:],["#ffffff","#253f53"],strict=True):
        point, = marker.findall(".//{*}use")
        assert "fill: "+fill in point.get("style","")
    # Independent rational evaluation of the moving direction. Compute
    # both optimized energies before subtracting, with the isolated axis
    # handled separately. The generator instead uses a stable expression.
    table = rows(HERE/"layer.csv")
    assert len(table) == 601
    left = {j:[] for j in range(1,5)}
    right = {j:[] for j in range(4)}
    for i,row in enumerate(table):
        t = Q(i,600)
        def difference(h):
            if not t:
                return Q(0)
            r = t/(4*h)
            s, w = min(Q(1,2)+r/4,Q(1,2)+h), min(Q(1,2)+1/(4*r),Q(1,2)+h)
            floor = Q(3,16)*(1+r*r)
            fit = floor+(s-Q(1,2)-r/4)**2+((w-Q(1,2))*r-Q(1,4))**2
            return (fit-floor)*112/(17*(1+r*r)-8*r)
        g = Q(7,17)*(1-t)**2 if t else Q(0)
        layer = [difference(h) for h in (Q(1,4),Q(1,2),Q(1))]
        terms = [h*(difference(Q(h))-g) for h in (1,2,4)]
        limit = Q(14,289)*t*(1-t)**2
        assert 0 <= terms[0] <= terms[1] <= terms[2] <= limit <= Q(56,7803)
        assert (limit == Q(56,7803)) == (i == 200)
        columns = ("rescaled_ratio excess_quarter excess_half excess_one excess_limit "
                   "scaled_one scaled_two scaled_four scaled_limit").split()
        for key,z in zip(columns,[t,*layer,g,*terms,limit],strict=True):
            assert abs(Q(row[key])-z)<Q(6,10**13), (key,i)
        for j,z in enumerate([*layer,g],1):
            left[j].append((float(t),float(z) if i else 7/17))
        for j,z in enumerate([*terms,limit]):
            right[j].append((float(t),float(z)))

    a,b,inset = panels("layer")
    assert [len(children(ax,"line2d")) for ax in (a,b,inset)] == [7,5,4]
    curves(inset,(.18,.20,.26,.296),{j-1:vals[108:121] for j,vals in left.items()})
    left.update({0:[(.20,.296),(.516,.344)],5:[(0,7/17)],6:[(0,0)]})
    right[4] = [(1/3,56/7803)]
    curves(a,(-.03,1.026,-.024,.465),left)
    curves(b,(-.03,1.026,-.00045,.0086),right)
    for marker,fill in zip(children(a,"line2d")[5:],["#ffffff","#253f53"],strict=True):
        point, = marker.findall(".//{*}use")
        assert "fill: "+fill in point.get("style","")
    # The source box must refer to the precise limits used in the inset.
    frame = points(children(a,"patch")[0])
    x,y = zip(*frame)
    box = points(children(a,"patch")[-1])
    for (u,v),(xx,yy) in zip(box,[(.18,.26),(.20,.26),(.20,.296),(.18,.296),(.18,.26)],strict=True):
        assert abs(u-min(x)-(xx+.03)*(max(x)-min(x))/1.056)<2e-6
        assert abs(v-max(y)+(yy+.024)*(max(y)-min(y))/.489)<2e-6

    # Certify the rounded finite maxima directly from the derivative
    # of the profile difference, without using the quartic in scaling.py.
    # The exact shift identity determines the next asymptotic coefficient.
    lead = Q(25,816)
    def remainder(t, r, shift):
        return (4*shift*(642*t-75) + t**3*(272-289*r))/3264
    assert remainder(Q(1,3), Q(0), lead) == Q(49771,5992704)
    previous = Q(0)
    table = rows(HERE/"finite.csv")
    assert len(table) == 513
    left, right = [], []
    half = Q(1,2*10**12)
    for i,row in enumerate(table):
        j,k = divmod(i,64)
        h,t,shift,peak = (Q(row[key]) for key in
                          ("half_width","peak_ratio","scaled_shift","peak_discrepancy"))
        assert h == Q(2**j*(64+k),64)
        assert 0 < t < Q(1,3) and shift > Q(25,816) and 0 < peak < Q(56,7803)

        def slope(x):
            r = x/(4*h)
            D = 17*(1+r*r)-8*r
            dD = (34*r-8)/(4*h)
            return -7*h*(1-x)*(2*(1/D-Q(1,17))+(1-x)*dD/D**2)

        assert previous < t-half
        previous = t+half
        assert slope(t-half) > 0 > slope(t+half), i
        assert slope(Q(1,3)-(shift+half)/h) > 0 > slope(Q(1,3)-(shift-half)/h), i
        r = t/(4*h)
        # Enclose both sides separately using the half-unit rounding intervals.
        lo = remainder(t-half, (t+half)/(4*h), shift-half)
        hi = remainder(t+half, (t-half)/(4*h), shift+half)
        assert max(lo,h*(shift-half-lead)) <= min(hi,h*(shift+half-lead)), i
        original = 7*h*(1-t)**2*(1/(17*(1+r*r)-8*r)-Q(1,17))
        assert abs(peak-original) < half, i
        if h <= 32:
            left.append((float(h),float(t)))
            right.append((float(h),float(shift)))

    a,b = panels("finite")
    for ax,values,level,low,high in [(a,left,1/3,.291,.340),(b,right,25/816,.0293,.03875)]:
        assert len(values) == 321 and len(children(ax,"line2d")) == 3
        curves(ax,(.90,35.6,low,high),
               {0:[(1,level),(32,level)],1:values,2:values[::64]},"x")

    # Recover the fixed optimum by comparing the two eigenmodes. Infer
    # the switch from the independent root and check both shaded regions.
    table = rows(HERE/"phase.csv")
    marked = [17,Q(56,3),20,22,24,Q(80,3),28,31,35,40,48]
    grid = {Q(i,1000) for i in range(50,481)} | {Q(16,3*t-16) for t in marked}
    assert len(table) == len(grid) == 438
    first,second,gaps,ratios = [],[],[],[]
    fixed,fitted,observed = [],[],[]
    for b,row in zip(sorted(grid),table,strict=True):
        tau = 16*(1+b)/(3*b)
        assert tau > 16
        a = min(1,(1-sqrt(1-4*b*b))/float(b))
        low,high = a/4,min(b,Q(1,4))
        cost = max((1+b)*(3+(1-a)**2)/(3*(1-b)),(3+(1+a)**2)/3)
        axis,equal = 4*(1+b)/3,(1+b)/(1-b)
        fit = max(axis,equal)
        if b >= Q(2,5):
            assert abs(cost-fit) < 1e-12
        else:
            assert cost > fit
        for key,value in zip(("coupling","primal_stiffness","fixed_threshold","fitted_threshold",
                              "fixed_value","fitted_value","gap"),
                             [b,tau,low,high,cost,fit,cost-fit],strict=True):
            assert abs(Q(row[key])-value) < 6e-13, (b,key)
        for key,value in zip(("assembled_peak","axis_fit","equal_fit"),[cost,axis,equal],strict=True):
            assert abs(Q(row[key])-value) < 6e-10, (b,key)
        first.append((float(b),float(low)))
        second.append((float(b),float(high)))
        gaps.append((float(b),float(cost-fit)))
        ratios.append((float(b),float(cost/fit)))
        if 17 <= tau <= 48:
            fixed.append((float(tau),float(cost)))
            fitted.append((float(tau),float(fit)))
            if tau in marked:
                observed.append((float(tau),float(row["assembled_peak"])))
    assert len(fixed) == 340 and len(observed) == 11
    for values,peak in [(gaps,5*(4-2*sqrt(3))**2/12),(ratios,8-4*sqrt(3))]:
        x,y = max(values,key=lambda p:p[1])
        assert x == .25 and abs(y-peak) < 1e-12
    a,b = panels("phase")
    assert [len(children(ax,"line2d")) for ax in (a,b)] == [4,3]
    bounds = (.05,.48,0,.31)
    curves(a,bounds,{0:[(.4,.25),(.4,.31)],1:first,2:second,3:[(4/17,1/8),(4/17,4/17)]})
    n = next(i+1 for i,p in enumerate(first) if p[0] == .4)
    def polygon(bottom,top):
        return [top[0],*bottom[:n],top[n-1],*reversed(top[:n])]
    curves(a,bounds,{0:polygon(first,second),1:polygon(second,[(x,.31) for x,y in second])},
           family="FillBetweenPolyCollection")
    curves(b,(.05,.48,-.006,.143),{0:gaps,1:[(4/17,7/68)],2:[(.25,5*(4-2*sqrt(3))**2/12)]})

    # Evaluate both clipped coordinates at a prescribed ratio using exact
    # fractions. At the tie, distinguish the endpoints from all other rays.
    table = rows(HERE/"primal.csv")
    assert len(table) == 401
    tests = {i:[] for i in range(4)}
    cases = [(Q(1,5),Q(1,4)),(Q(1,4),Q(1,4)),(Q(3,10),Q(1,4)),(Q(1,4),Q(1,2))]
    for j,row in enumerate(table):
        r = Q(j,400)
        assert Q(row["ratio"]) == r
        for i,((b,h),key) in enumerate(zip(cases,("below","tie","above","wide_tie"),strict=True)):
            tau = 16*(1+b)/(3*b)
            energy = Q(3,16)*(1+r*r)-(1+r)**2/tau
            cost = Q(3,16)*(1+r*r)+min(Q(0),r*h-Q(1,4))**2
            value = (cost/energy)/(Q(4,3)*(1+b))
            assert abs(Q(row[key])-value) < Q(6,10**13)
            assert (value == 1) == (j == 0 or i == 1 or (i == 3 and j == 400))
            tests[i].append((float(r),float(value)))
    a,b = panels("primal")
    assert [len(children(ax,"line2d")) for ax in (a,b)] == [3,5]
    curves(a,(16.55,49.4,1.345,2.77),{0:fixed[::-1],1:fitted[::-1],2:observed[::-1]},"x")
    tests[4] = [(0,1),(1,1)]
    curves(b,(-.027,1.027,.86,1.098),tests)

    # Use the stationarity equations instead of the explicit path formulas.
    # At the last sample the fixed-coupling equation is divided by 1-a
    # before taking its limit. The actual maximizers fill the vertical line.
    table = rows(HERE/"fan.csv")
    assert len(table) == 141
    rays = [Q(1,10),Q(3,10),Q(3,5),Q(7,10)]
    left = {i:[] for i in range(4)}
    right = {0:[(.25,0),(.25,1)],5:[],6:[(.25,0),(.25,1)]}
    half = Q(1,2*10**12)
    for j,row in enumerate(table):
        h = Q(360+j,2000)
        a = 4*h
        assert Q(row["half_width"]) == h
        for i,r in enumerate(rays):
            b = Q(row[("coupling_010","coupling_030","coupling_060","coupling_070")[i]])
            def contact(x):
                return 4*x-a+(a*a-1)*r+(a-(3+a*a)*x)*r*r
            assert contact(b-half) < 0 < contact(b+half)
            if j < 140:
                assert r < a < 4*b and b*(4+a*a) < 2*a
            else:
                assert b == Q(1,4)
            left[i].append((float(h),float(b)))
        r = Q(row["ratio_at_quarter"])
        def quarter(x):
            return 1-(1+a)*x-(3-a)*x*x/4
        assert quarter(r-half) > 0 > quarter(r+half)
        right[5].append((float(h),float(r)))
    for i,r in enumerate(rays):
        right[1+i] = [(.18,float(r)),(.25,float(r))]
        right[7+i] = [(.25,float(r))]
    left[4],left[5] = [(.18,.25),(.25,.25)],[(.25,.25)]
    right[11] = [(.25,sqrt(6)-2)]
    a,b = panels("fan")
    assert [len(children(ax,"line2d")) for ax in (a,b)] == [6,12]
    curves(a,(.178,.2545,.179,.322),left)
    curves(b,(.178,.2545,-.045,1.045),right)

    # Recompute both individually normalized costs in physical weights.
    # The two minimizers of the separable mean solve (8p+13)u=34p-13.
    table = rows(HERE/"mixed.csv")
    assert len(table) == 401
    left = {0:[(.5,.9),(.5,1.75)],1:[],2:[],3:[],4:[(.5,1.75)]}
    right = {0:[(.65,.96),(.65,1.75)],1:[],2:[],3:[(.65,1.75)]}

    def aligned(offset):
        w = (2+offset)/4
        return (w*w+3*(1-w)**2)/2/Q(13,56)

    def opposed(offset):
        w = (2+offset)/4
        return (3*w*w+(1-w)**2)/2/Q(3,8)

    for j,row in enumerate(table):
        p,u = Q(j,400),Q(j-200,200)
        plus,minus = aligned(u),opposed(u)
        mix = (13*plus+7*minus)/20
        optimum = (34*p-13)/(8*p+13)
        assert -1 <= optimum <= 1
        cost = p*aligned(optimum)+(1-p)*opposed(optimum)
        assert mix-Q(7,4) == Q(7,15)*(u-Q(1,2))**2
        assert Q(7,4)-cost == (8*p+13)*(optimum-Q(1,2))**2/39
        assert (cost == Q(7,4)) == (p == Q(13,20))
        for key,value in zip(("offset","aligned","opposed","mixture","probability",
                              "optimal_offset","optimized","single"),
                             (u,plus,minus,mix,p,optimum,cost,Q(28,17)),strict=True):
            assert abs(Q(row[key])-value) <= Q(1,2*10**12)
        for i,value in enumerate((plus,minus,mix),1):
            left[i].append((float(u),float(value)))
        right[1].append((float(p),float(cost)))
        right[2].append((float(p),28/17))
    a,b = panels("mixed")
    assert [len(children(ax,"line2d")) for ax in (a,b)] == [5,4]
    curves(a,(-1.04,1.04,.9,3.94),left)
    curves(b,(-.02,1.02,.96,1.92),right)

    # Parameterize the slope by the center. Bracket the largest root of
    # the secant pencil independently of floating-point eigensolvers.
    table = rows(HERE/"sharp.csv")
    assert len(table) == 401
    left = {0:[(4/17,0),(4/17,7/23)],1:[],2:[(0,0),(.4,0)],3:[(4/17,7/23)]}
    right = {0:[],1:[],2:[],3:[(0,7/23)]}
    half = Q(1,2*10**12)
    for i,row in enumerate(table):
        z,d = Q(i,400),Q(i,800)
        b = 2*z/(4+z*z)
        den = z**4+z*z+4
        e = 1-12*z*z/den
        slope = 2*z*(1-z*z)*(z*z+2*z+4)/(3*den)
        assert (slope > 0) == (-1 < e < 1) == (0 < i < 400)
        lower,upper = Q(7,23),Q(7,23)+Q(7,13)*d
        for key,value in zip(("center","coupling","tangent","slope","distance","lower","upper"),
                             (z,b,e,slope,d,lower,upper),strict=True):
            assert abs(Q(row[key])-value) <= half
        ray = Q(row["ray"])

        def secular(value):
            x = Q(17,7)*value
            return (d-1-x)*(lower+d*lower**2-x)-(1-lower+Q(4,17)*x)**2

        assert secular(ray-half) < 0 < secular(ray+half)
        if i:
            assert lower < ray-half < ray+half < upper
        else:
            assert abs(ray-lower) <= half
        left[1].append((float(b),float(slope)))
        for j,value in enumerate((lower,ray,upper)):
            right[j].append((float(d),float(value)))
    # Isolate the maximum between rational points, then propagate this
    # interval through both coordinates of the independent peak marker.
    lo,hi = Q("0.59117777819966964"),Q("0.59117777819966965")

    def critical(x):
        return x**8+8*x**5+35*x**4+32*x**3+40*x*x-16*x-16

    assert critical(lo) < 0 < critical(hi)
    peak_b,peak_s = Q("0.271837672828224"),Q("0.317163943422588")
    err = Q(1,2*10**15)
    assert peak_b-err < 2*lo/(4+hi*hi) < 2*hi/(4+lo*lo) < peak_b+err
    low = 2*lo*(1-hi*hi)*(lo*lo+2*lo+4)/(3*(hi**4+hi*hi+4))
    high = 2*hi*(1-lo*lo)*(hi*hi+2*hi+4)/(3*(lo**4+lo*lo+4))
    assert peak_s-err < low < high < peak_s+err
    assert max(Q(row["slope"]) for row in table) < low
    assert Q("0.3171635") < low < high < Q("0.3171645")
    assert "Peak 0.317164" in (HERE/"sharp.svg").read_text("utf8")
    left[4] = left[3]
    left[3] = [(float(peak_b),float(peak_s))]
    a,b = panels("sharp")
    assert [len(children(ax,"line2d")) for ax in (a,b)] == [5,4]
    curves(a,(-.01,.41,-.012,.389),left)
    curves(b,(-.012,.512,.277,.598),right)

    # Test both rounded ordinates against the secant characteristic
    # equation. This checks the small slack without subtracting two
    # independently rounded CSV columns.
    table = rows(HERE/"contact.csv")
    assert len(table) == 481
    left = {0:[],1:[],2:[(0,0),(7/24,91/864)]}
    right = {0:[],1:[(0,0),(7/24,0)]}
    half = Q(1,2*10**18)
    z,b = Q(2,3),Q(3,10)
    for i,row in enumerate(table):
        d = Q(i,480)
        excess,slack = Q(row["excess"]),Q(row["slack"])
        q = (2*z*(1-z*z)+d*z*z)/(1+z*z-2*b*z)
        bound = (1+b)*d*q/3
        assert abs(Q(row["distance"])-d) <= half
        assert abs(Q(row["bound"])-bound) <= half
        assert slack >= 0 and (slack == 0) == (d in (0,Q(7,24)))
        assert (1-b*b)*q*q-(d-2*z+2*b)*q-1 == -((24*d-7)/47)**2
        if d:
            def determinant(value):
                x = 3*value/((1+b)*d)
                return x*(x+2*z-d)-(1+b*x)**2
            for ordinate in (excess,bound+slack):
                assert determinant(ordinate-half) < 0 < determinant(ordinate+half)
        else:
            assert excess == bound == 0
        if d == Q(7,24):
            assert z-d == Q(3,8) and bound == Q(91,864)
            # The remaining rank-one form is (x-zy)^2/[z(1-bz)].
            h = 1/(z*(1-b*z))
            assert (q+2*z-d,-b*q-1,q) == (h,-z*h,z*z*h)
        left[0].append((float(d),float(excess)))
        left[1].append((float(d),float(bound)))
        if d <= Q(2,5):
            right[0].append((float(d),float(slack)))
    a,b = panels("contact")
    assert [len(children(ax,"line2d")) for ax in (a,b)] == [3,2]
    curves(a,(-.026,1.026,-.018,.565),left)
    curves(b,(-.01,.41,-.000011,.000315),right)

    # Check the ray with the original two-dimensional jump pencil. Exact
    # brackets test both 28-place columns, including the residual at 2^-40.
    table = rows(HERE/"tilt.csv")
    distances = {Q(i,800) for i in range(401)} | {Q(1,2**i) for i in range(1,41)}
    assert len(table) == len(distances) == 436
    left = {0:[],1:[],2:[],3:[]}
    right = {0:[],1:[],2:[]}
    z,b,e = Q(1,2),Q(4,17),Q(7,23)
    den = 1+z*z-2*b*z
    witness = (1+b)*z*z/(3*den)
    sharp = (1+b)*(z*z+e*e)/(3*den)
    assert (witness,sharp) == (Q(7,69),Q(5075,36501))
    half = Q(1,2*10**28)
    for row,d in zip(table,sorted(distances),strict=True):
        assert Q(row["distance"]) == d
        ratio = Q(row["curvature"])
        remainder = Q(row["remainder"])
        upper = Q(7,13)*d
        for key,val in (("witness",witness),("sharp",sharp),("upper",upper)):
            assert abs(Q(row[key])-val) <= half
        if d:
            def determinant(value):
                x = 3*(Q(7,23)+d*value)/(1+b)
                return (d-2*z-x)*(2*z*e+d*e*e-x)-(1-e+b*x)**2
            for value in (ratio,sharp+remainder):
                assert determinant(value-half) < 0 < determinant(value+half)
            assert 0 < remainder-half < remainder+half < upper
            right[0].append((float(d),float(remainder)))
            right[1].append((float(d),float(upper)))
            if d in {Q(1,2**k) for k in (40,32,24,16,8,1)}:
                right[2].append((float(d),float(remainder)))
        else:
            assert abs(ratio-sharp) <= half and remainder == 0
            left[3].append((0,float(sharp)))
        for i,val in enumerate((witness,sharp,ratio)):
            left[i].append((float(d),float(val)))
    a,b = panels("tilt")
    assert [len(children(ax,"line2d")) for ax in (a,b)] == [4,3]
    curves(a,(-.013,.513,.094,.17),left)
    curves(b,(4e-13,1.,1e-14,1.),right,logs="xy")

    # Recover the plane fit independently from the exact raw directions.
    from math import atan2, cos, pi
    table = rows(HERE/"blocktest.csv")
    assert len(table) == 437
    left = {0:[],1:[]}
    for i,row in enumerate(table[:401]):
        assert (row["test"],row["dimension"],row["blocks"]) == ("direction","2","1")
        x,y = int(row["x"]),int(row["y"])
        assert x == 200-i and y == 200-abs(x)
        s,t = Q(row["diagonal"]),Q(row["off_diagonal"])
        angle = atan2(y,x)
        assert abs(float(row["angle_fraction"])-angle/pi) < 1e-15
        assert max(abs(cos(2*angle)-s),abs(sin(2*angle)-t)) < 1e-14
        fixed,fitted = Q(row["fixed_loss"]),Q(row["fitted_loss"])
        assert fixed == 1 and fitted == 0
        assert (x-s*x-t*y)**2+(y-t*x+s*y)**2 == fitted*(x*x+y*y)
        left[0].append((angle/pi,float(s)))
        left[1].append((angle/pi,float(t)))
    a,b = panels("blocktest")
    assert len(children(a,"line2d")) == 4
    left[2],left[3] = left[0][::100],left[1][::100]
    curves(a,(-.025,1.025,-1.12,1.12),left)
    # Check every discrete cell, including its color, position and digit.
    boxes = {}
    patches = children(b,"patch")
    colors = fills(b)
    digits = children(b,"text")
    grid = [(n,r) for n in range(1,9) for r in range(1,n+1)]
    for i,((n,r),row) in enumerate(zip(grid,table[401:],strict=True),1):
        assert row["test"] == "coordinates"
        assert (int(row["dimension"]),int(row["blocks"])) == (n,r)
        assert all(not row[k] for k in ("x","y","angle_fraction","diagonal","off_diagonal"))
        loss = int(r == n)
        assert int(row["fixed_loss"]) == 1 and int(row["fitted_loss"]) == loss
        assert colors[i] == ("#d9eeea","#f5d2a7")[loss]
        symbol, = digits[i-1].findall(".//{*}use")
        assert symbol.get("{http://www.w3.org/1999/xlink}href").endswith(f"-3{loss}")
        shift = digits[i-1].find("{*}g").get("transform")
        tx,ty = map(float,re.search(r"translate\(([\d.]+) ([\d.]+)\)",shift).groups())
        (x0,y0),_,(x1,y1),_ = points(patches[i])
        assert abs((x0+x1)/2-tx-17.7/4) < .02 and abs(ty-(y0+y1)/2-17.7*.24) < .02
        boxes[i] = [(r+dx,n+dy) for dx,dy in
                    ((-.475,-.475),(.475,-.475),(.475,.475),(-.475,.475))]
    boxes[37] = [(.52,2.52),(3.48,2.52),(3.48,3.48),(.52,3.48),(.52,2.52)]
    curves(b,(.45,8.55,.45,8.55),boxes,family="patch")

    # The closed forms check every probe separately, independently of the
    # active set search and the two-by-two inversions in attenuation.py.
    def probe_sweeps():
        sweep = rows(HERE/"retention.csv")
        grid = [(n,Q(j,84)) for n,start in ((2,108),(4,154)) for j in range(start,253)]
        assert len(sweep) == len(grid) == 244
        cases = {2:{},4:{}}
        for (n,x),r in zip(grid,sweep):
            assert (int(r["dimension"]),Q(r["first_parameter"])) == (n,x)
            if n == 2:
                k, p = int(x > Q(16,7)), int(x >= Q(19,7))
                bound = (x+Q(2,7))/(x+Q(9,7))
                tight = min(bound,Q(18,25))
                if not k:
                    mass = [a/(x+Q(16,7)) for a in (x,Q(9,7),1)]
                    intact, post = Q(1), [bound]*3
                else:
                    z = max(Q(3,7),9/(7*x+2))
                    mass = [z,9*(1-z)/16,7*(1-z)/16]
                    t = 1/z+1/(1-z)
                    intact = 4/t
                    post = [4/(t+1/(z*(x-1)))] + [4/(t+Q(7,9)/(1-z))]*2
            else:
                k, p = 2, int(x >= Q(23,12))
                bound, tight = (10*x+13)/(10*x+23), Q(44,59)
                v = 1/min(x-1,Q(11,12))
                scale = v+Q(6,5)+Q(30,11)
                a,b,c = v/scale,Q(6,5)/scale,Q(15,11)/scale
                mass = [a,b,11*c/13,15*c/26,15*c/26]
                t = 1/a+1/b+2/c
                intact = 16/t
                post = [16/(t+1/(a*(x-1))),16/(t+Q(6,5)/b)] + [16/(t+Q(15,11)/c)]*3
            assert (int(r["oversized"]),int(r["clipped"])) == (k,p)
            for field,values in (("mass",mass),("post",post)):
                assert [Q(r[f"{field}{i}"]) for i in range(1,n+2)] == values
                assert all(r[f"{field}{i}"] == "" for i in range(n+2,6))
            assert sum(mass) == 1 and 0 < tight <= min(post) <= min(intact,bound)
            assert [Q(r[f]) for f in ("intact","score","tight","ceiling")] == [
                intact,min(post),tight,bound]
            cases[n][x] = (min(post),tight,bound,*mass)

        for n,score_panel,mass_panel in zip((2,4),panels("retention"),panels("allocation"),strict=True):
            if n == 2:
                cuts = [Q(16,7),Q(19,7)]
                limits = (1.97,3.03,.688,.775)
                scale = (1.235,3.05,.19,.539)
                scores = [x for x in cases[n] if x >= 2]
                masses = list(cases[n])
                offsets, stride = (0,9,0), 18
            else:
                cuts = [Q(23,12)]
                limits = (1.82,2.265,.741,.785)
                scale = (1.827,2.006,.142,.259)
                scores = [x for x in cases[n] if x <= Q(9,4)]
                masses = [x for x in cases[n] if x <= 2]
                offsets, stride = (1,2,1,1), 4

            def samples(keys,column):
                return [(float(x),float(cases[n][x][column])) for x in keys]

            distinct = [x for x in scores if n == 4 or x >= cuts[0]]
            paths = [[(float(x),limits[2]),(float(x),float(cases[n][x][0]))] for x in cuts]
            paths += [samples(distinct,2),samples(distinct,1),samples(scores,0),samples(cuts,0)]
            assert len(paths) == len(children(score_panel,"line2d"))
            curves(score_panel,limits,dict(enumerate(paths)))
            paths = [[(float(x),y) for y in scale[2:]] for x in cuts]
            for j,offset in enumerate(offsets,3):
                points = samples(masses,j)
                paths.extend([points,points[offset::stride]])
            assert len(paths) == len(children(mass_panel,"line2d"))
            curves(mass_panel,scale,dict(enumerate(paths)))

    probe_sweeps()


    def direction_sweeps():
        grid = [(n,Q(j,84)) for n,start in ((2,108),(4,154)) for j in range(start,589)]
        pairs = rows(HERE/"direction.csv")
        assert len(pairs) == len(grid) == 916
        planar = {}
        for (n,x),r in zip(grid,pairs):
            assert (int(r["dimension"]),Q(r["first_parameter"])) == (n,x)
            if n == 2 and x <= Q(16,7):
                pa = pe = 7*x/(7*x+16)
                d = (7*x+2)/(2*(7*x+16))
                ga = [d]*3
                sa = se = (7*x+2)/(7*x+9)
            elif n == 2:
                pa,pe = max(Q(3,7),9/(7*x+2)),9*x/(25*x-16)
                d = 9*(x-1)/(25*x-16)
                ga = [pa*(x-1)/x] + [Q(9,16)*(1-pa)]*2
                sa,se = (36*z*(1-z)/(9+7*z) for z in (pa,pe))
            else:
                t = min(x-1,Q(11,12))
                pa = 55/(55+216*t)
                b,c = 66*t/(55+216*t),75*t/(55+216*t)
                ga = [pa*(x-1)/x,5*b/11] + [11*c/26]*3
                sa = 16/(1/pa+1/b+2/c+15/(11*c))
                d = 55*(x-1)/(436*x-381)
                pe = x*d/(x-1)
                se = 16/(1/pe+(Q(5,11)+Q(22,26)+Q(15,26))/d)
            for field,values in (("gain_a",ga),("gain_e",[d]*(n+1))):
                assert [Q(r[f"{field}{i}"]) for i in range(1,n+2)] == values
                assert all(r[f"{field}{i}"] == "" for i in range(n+2,6))
            assert [Q(r[f]) for f in ("first_energy_a","first_energy_e","floor_a",
                                      "floor_e","score_a","score_e")] == [pa,pe,min(ga),d,sa,se]
            assert 0 < se <= sa and 0 < min(ga) <= d
            assert (sa == se) == (min(ga) == d) == (n == 2 and (x <= Q(16,7) or x == 4))
            if n == 2 and x >= Q(16,7):
                planar[x] = (pa,pe,min(ga),d)
            if n == 2 and x == 3:
                assert d/min(ga)-1 == Q(4,59) and 1-se/sa == Q(1,295)
        for j,(ax,lo,hi) in enumerate(zip(panels("direction"),(.384,.259),(.513,.349),strict=True)):
            first = [(float(x),float(v[2*j])) for x,v in planar.items()]
            second = [(float(x),float(v[2*j+1])) for x,v in planar.items()]
            paths = [[(u,lo),(u,float(max(planar[u][2*j:2*j+2])))] for u in (3,4)]
            paths += [first,second,[p for p in first if p[0]==3],[p for p in second if p[0]==3],
                      [p for p in first if p[0] in (16/7,4)]]
            assert len(paths) == len(children(ax,"line2d"))
            curves(ax,(2.11,7.15,lo,hi),dict(enumerate(paths)))

    direction_sweeps()


    def planar_frontier():
        data = rows(HERE/"frontier.csv")
        assert len(data) == 338
        expected = [(3,Q(27,59),Q(2,7),Q(18,59),Q(1,295),Q(4,59),.283,.308),
                    (5,Q(45,109),Q(9,28),Q(36,109),Q(1,981),Q(3,109),.320,.332)]
        for index,(ax,case) in enumerate(zip(panels("frontier"),expected,strict=True)):
            x,last,start,end,cost,gain,lo,hi = case
            track = []
            for j in range(169):
                t = Q(j,168)
                p = (1-t)*Q(3,7)+t*last
                d = (1-t)*start+t*end
                loss = (7*p-3)**2/(9+7*p)
                g1,g2 = p*(x-1)/x,9*(1-p)/16
                assert d == min(g1,g2)
                row = data[169*index+j]
                assert [Q(row[f]) for f in ("first_parameter","progress","first_energy",
                    "gain1","gain2","gain3","floor","score","relative_score_loss",
                    "relative_floor_gain")] == [x,t,p,g1,g2,g2,d,Q(36,49)*(1-loss),loss,t*gain]
                track.append((float(d),float(100*loss)))
            assert loss == cost and end/start-1 == gain
            left,right = (track[0][0],.415),(track[-1][0],.415)
            paths = [[track[0],left],[track[-1],right],[left,right],[left],[right],
                     track,track[:1],track[-1:]]
            assert len(paths) == len(children(ax,"line2d"))
            curves(ax,(lo,hi,-.03,.465),dict(enumerate(paths)))

    planar_frontier()

    def switches_frontier():
        data = rows(HERE/"switches.csv")
        assert len(data) == 193
        cuts = [Q(103,300),Q(6,17),Q(15,41),Q(309,829),Q(309,781)]
        h = [Q(1),Q(91,12),Q(91,9)]
        track = []
        for k,row in enumerate(data):
            j = min(k//48,3)
            p = cuts[j]+(cuts[j+1]-cuts[j])*Q(k-48*j,48)
            d = 12*p/103
            assert Q(row["required_gain"]) == d and Q(row["parameter"]) == p
            x, gain, score, weight = ([Q(row[f"{key}{i}"]) for i in (1,2,3)]
                                      for key in ("scale","gain","score","weight"))
            assert sum(x) == 1 and min(x) > 0
            assert sum(weight) == 1 and min(weight) >= 0 and weight[0] == 0
            floors = [d*(1+v) for v in h]
            T = sum(1/u for u in x)
            z = [v/u for v,u in zip(h,x)]
            assert z[0] < z[2] and z[2] == max(z)
            assert (z[1] == z[2]) == (p <= cuts[2])
            assert score == [9/(T+v) for v in z]
            G = (Q(81,289),27*p*(3-7*p)/(84-187*p),81*p*(1-p)/(9+160*p),
                 108*p*(309-709*p)/(35535-77827*p))[j]
            assert min(score) == Q(row["trace_score"]) == G
            for i in range(3):
                assert x[i] >= floors[i]
                assert gain[i] == x[i]/(1+h[i])
                assert weight[i] == 0 or z[i] == max(z)
                slope = (1+weight[i]*h[i])/x[i]**2
                assert slope <= 1/x[0]**2
                assert x[i] == floors[i] or slope == 1/x[0]**2
            assert [x[i]==floors[i] for i in range(3)] == [k==192,k>=48,k>=144]
            assert min(gain)==max(d,Q(72,1751))
            if k <= 48:
                assert weight[2] == Q(55,91)
            elif k <= 96:
                assert weight[2] > Q(data[k-1]["weight3"])
            if k >= 96:
                assert weight[2] == 1
            track.append(tuple(map(float,(d,G,weight[1],weight[2]))))
        assert min(score) == Q(7416,28897)
        limits = [(.254,.283),(-.07,1.07)]
        for i,(ax,(lo,hi)) in enumerate(zip(panels("switches"),limits,strict=True)):
            paths = [[(track[j][0],lo),(track[j][0],hi)] for j in (48,96,144)]
            for column in ((1,) if i == 0 else (2,3)):
                line = [(t[0],t[column]) for t in track]
                paths.extend([line,[line[j] for j in ((48,96,144,192) if i == 0 else (48,96))]])
            assert len(paths) == len(children(ax,"line2d"))
            curves(ax,(.0398,.0463,lo,hi),dict(enumerate(paths)))

    switches_frontier()


    def interior_corners():
        data = rows(HERE/"corners.csv")
        assert len(data)==246
        h = list(range(24,30))
        knots = [Q(8,1325),Q(5,827),Q(13,2148),Q(9,1486),Q(28,4621),Q(1,165)]
        width = knots[-1]-knots[0]
        assert width == Q(1,43725)
        bounds = [knots[0]-Q(2,25)*width]+knots
        initial = Q(36,sum(h))/(1+sum(Q(1,u) for u in h))
        tracks, supports = [], []
        for m in range(6):
            line = []
            for k in range(41):
                row = data[41*m+k]
                d = (bounds[m]*(40-k)+bounds[m+1]*k)/40
                z = (d-knots[0])/width
                assert [Q(row[f]) for f in ("segment","position","required_gain")] == [m,z,d]
                x,gamma = ([Q(row[key+str(j+1)]) for j in range(6)] for key in ("scale","weight"))
                y,mu = Q(row["level"]),Q(row["multiplier"])
                assert min(x)>0 and sum(x)==1 and min(gamma)>=0 and sum(gamma)==1
                assert y>0 and mu>0
                t = max(u/a for u,a in zip(h,x))
                assert y*t==1
                # Check each normal-cone condition and the associated global support.
                beta = Q(0)
                for i,(a,u,g) in enumerate(zip(x,h,gamma)):
                    floor = d*(1+u)
                    assert a==max(floor,y*u)
                    assert a==(floor if i<m else y*u)
                    assert (g==0 if i<m else g>0)
                    assert g==0 or u/a==t
                    lam = mu-(1+g*u)/a**2
                    assert lam>=0 and (lam==0 or a==floor)
                    beta += (1+u)*lam
                price = sum(1/a for a in x)+t
                F = 36/price
                assert d*beta==mu-price
                slope = -36*beta/price**2
                # Independent quotient rule on each closed branch, including
                # its one-sided derivatives where neighboring formulas meet.
                a = sum(Q(1,u+1) for u in h[:m])
                b = sum(u+1 for u in h[:m])
                c = (1+sum(Q(1,u) for u in h[m:]))*sum(h[m:])-a*b
                assert F == 36*d*(1-b*d)/(a+c*d)
                assert slope == 36*(a*(1-2*b*d)-b*c*d**2)/(a+c*d)**2
                loss, rate = 100*(1-F/initial),-100*width*slope/initial
                keys = ("price","score","derivative","relative_loss","loss_slope")
                assert [Q(row[name]) for name in keys] == [price,F,slope,loss,rate]
                line.append((z,loss,rate))
                supports.append((d,F,slope))
            tracks.append(line)
        assert len({t[0] for t in supports})==241
        for d,f,v in supports:
            assert all(g <= f+v*(e-d) for e,g,_ in supports)
        left = [line[-1] for line in tracks[:-1]]
        right = [line[0] for line in tracks[1:]]
        last_jump = Q(0)
        for j,(x,y) in enumerate(zip(left,right)):
            assert x[:2]==y[:2] and x[2]<y[2]
            i = 41*j+40
            assert all(data[i]["scale"+str(k)]==data[i+1]["scale"+str(k)] for k in range(1,7))
            jump = Q(data[i+1]["multiplier"])-Q(data[i]["multiplier"])
            assert jump>0 and last_jump<y[2]-x[2]
            last_jump = y[2]-x[2]
            assert (supports[i][2]-supports[i+1][2] ==
                    36*jump/(knots[j]*Q(data[i]["price"])**2))
        assert tracks[-1][-1][1]==Q(2112430,8448437)
        a,b = panels("corners")
        paths = [[(float(z),-.015),(float(z),.271)] for z,_,_ in left]
        paths.append([(float(z),float(loss)) for line in tracks for z,loss,_ in line])
        paths.append([(float(z),float(loss)) for z,loss,_ in left])
        assert len(paths)==len(children(a,"line2d"))
        curves(a,(-.095,1.035,-.015,.271),dict(enumerate(paths)))
        def point(t):
            return float(t[0]),sqrt(float(t[2]))
        paths = [[point(l),point(r)] for l,r in zip(left,right)]
        paths += [list(map(point,line)) for line in tracks+[left,right]]
        assert len(paths)==len(children(b,"line2d"))
        curves(b,(-.095,1.035,-sqrt(.005),sqrt(1.54)),dict(enumerate(paths)))

    interior_corners()


    def interface_step():
        # Interpret each (base, root) pair in Q[sqrt(165)]. Reconstruct the
        # gain from the reaction and expand the nth power independently.
        from math import comb
        data = rows(HERE/"step.csv")
        assert len(data)==260
        h = range(24,30)
        mass = [Q(u+1,165) for u in h]
        s = [1+Q(1,u) for u in h]
        assert sum(mass)==1
        remaining = [[p*(1-1/s[j]) if i==j else p for i,p in enumerate(mass)]
                     for j in range(6)]
        assert all(min(row)==Q(1,165) for row in remaining)
        assert sum(1/(1-1/v) for v in s)==165
        levels = [(Q(j,100),Q(0)) for j in range(16)]
        levels += [(Q(0),Q(2,165))]+[(Q(j,100),Q(0)) for j in range(16,19)]
        profile,history = [],[]
        for i,(u,v) in enumerate(levels):
            energy = u**2+165*v**2
            assert u*v==0
            # First reaction eigenvalue after subtracting sqrt(165) times
            # the measured error. The other five eigenvalues remain one.
            n,r = 1-165*v,-u
            amplitude2 = (1-n)**2+165*r*r
            assert (1-n)*r==0
            assert amplitude2*remaining[0][0]==energy
            assert all(amplitude2*row[0]==25*energy for row in remaining[1:])
            p,q = 1-(1+n)/4,-r/4
            assert p>=0 and q>=0
            if i==16:
                assert energy==Q(4,165) and (p,q)==(1,0)
            elif i<16:
                assert 165*q*q < (1-p)**2
            else:
                assert 165*q*q > (1-p)**2
            profile.append((float(u)+sqrt(165)*float(v),float(p)+sqrt(165)*float(q)))
            line = []
            for k in range(13):
                terms = [comb(k,j)*p**(k-j)*q**j*165**(j//2) for j in range(k+1)]
                a,b = sum(terms[::2]),sum(terms[1::2])
                row = data[13*i+k]
                fields = ("error_base","error_root","test_energy","reaction_base","reaction_root",
                          "gain_base","gain_root","update","norm_base","norm_root")
                assert tuple(row)==fields
                assert [Q(row[key]) for key in fields]==[u,v,energy,n,r,p,q,k,a,b]
                line.append((k,float(a)+sqrt(165)*float(b)))
            history.append(line)
        assert history[0][-1][1]==1/4096
        assert all(value==1 for _,value in history[16])
        assert all(0<y<1 for _,y in history[10][1:])
        assert all(1<y for _,y in history[18][1:])
        a,b = panels("step")
        x = 2/sqrt(165)
        paths = [[(-.005,1),(x,1),(x,.465)],profile,[(x,1)]]
        paths += [[profile[j]] for j in (0,10,18)]
        assert len(paths)==len(children(a,"line2d"))
        curves(a,(-.005,.186,.465,1.125),dict(enumerate(paths)))
        tracks = [(0,1),(12,1)]
        paths = [tracks,history[0],history[10],history[18],[(0,1)]]
        assert len(paths)==len(children(b,"line2d"))
        curves(b,(-.35,14.55,1e-4,4),dict(enumerate(paths)),"y")
        # Markers on the three error curves represent every second iterate.
        for group in children(b,"line2d")[1:4]:
            raw = points(group)
            markers = group.findall(".//{*}use")
            assert len(markers)==6
            for mark,(xx,yy) in zip(markers,raw[2::2]):
                assert abs(float(mark.get("x"))-xx)<.00003
                assert abs(float(mark.get("y"))-yy)<.00003
        svg = (HERE/"step.svg").read_text(encoding="utf8")
        for text in ("Sharp gain bound","Repeated interface updates","Probe error",
                     "One-step gain","Relative error norm","Number of updates",
                     "Exact reaction","Probe error 0.10","Probe error 0.17",
                     f"Threshold  {x:.4f}", f"(0.10, {profile[10][1]:.4f})","1/4096",
                     f"{history[10][-1][1]:.4f}",f"{history[18][-1][1]:.4f}"):
            assert caption(99, text) in svg, text

    interface_step()


    def positive_reactions():
        # Evaluate the endpoint interval of the first eigenvalue of N.
        # Powers and inequalities use rational arithmetic throughout.
        data = rows(HERE/"passive.csv")
        fields = ("level","squared_budget","free_gain","soft_reaction","stiff_reaction",
                  "soft_loss","stiff_loss","soft_factor","stiff_factor","gain",
                  "update","soft_error","stiff_error")
        assert len(data)==113*13 and tuple(data[0])==fields
        intact = [Q(j,165) for j in range(25,31)]
        assert sum(intact)==1
        # Each choice of lost energy leaves one squared length at 1/165.
        s = [1+Q(1,h) for h in range(24,30)]
        weakened = [p*(1-1/v) for p,v in zip(intact,s)]
        mass = weakened[0]
        assert all(p==Q(1,165) for p in weakened) and min(intact)>mass
        free,limited,odd = [],[],{}
        for j in range(113):
            c = Q(j,16)
            budget = c*c*mass
            a0,a1 = min(c,Q(1)),-c
            n0,n1 = 1-a0,1-a1
            assert 0<=n0<=n1 and (n0==0 or a0*a0*mass==budget)
            assert a0*a0*mass<=budget and a1*a1*mass==budget
            u,v = (2+a0)/4,(2+a1)/4
            g = max(abs(u),abs(v),Q(1,2))
            f = (2+c)/4
            assert g==(f if c<1 else Q(3,4) if c<=5 else -v)
            assert (g==Q(3,4))==(1<=c<=5)
            assert (g<1)==(c<6) and (g==1)==(c==6)
            assert (f<1)==(c<2) and (f==1)==(c==2)
            free.append((float(c),float(f)))
            limited.append((float(c),float(g)))
            for k in range(13):
                row = data[13*j+k]
                vals = [Q(row[key]) for key in fields]
                assert vals==[c,budget,f,n0,n1,a0*a0*mass,budget,u,v,g,k,u**k,v**k]
                if c in (1,5,6,Q(25,4)) and k in range(1,10,2):
                    value = u**k if c==1 else v**k
                    assert abs(value)==g**k
                    odd.setdefault(c,[]).append((k,float(value)))
        assert all(x==-y for (_,x),(_,y) in zip(odd[1],odd[5]))
        assert all(y==-1 for _,y in odd[6])
        assert all(y<-1 for _,y in odd[Q(25,4)])
        a,b = panels("passive")
        levels = [1,5,6,Q(25,4)]
        paths = [[(-.1,1),(6,1),(6,.38)],[(2,.38),(2,1)],free,limited,[(2,1)]]
        paths += [[limited[int(16*c)]] for c in levels]
        assert len(paths)==len(children(a,"line2d"))
        curves(a,(-.10,7.12,.38,2.34),dict(enumerate(paths)))
        paths = [[(.72,0),(9.30,0)]]+[odd[c] for c in levels]
        assert len(paths)==len(children(b,"line2d"))
        curves(b,(.72,9.30,-1.89,1.07),dict(enumerate(paths)))
        for i,group in enumerate(children(b,"line2d")[1:]):
            raw = points(group)[1 if i>=2 else 0:]
            marks = group.findall(".//{*}use")
            assert len(marks)==len(raw)
            for mark,(x,y) in zip(marks,raw):
                assert abs(float(mark.get("x"))-x)<.00003
                assert abs(float(mark.get("y"))-y)<.00003
        svg = (HERE/"passive.svg").read_text(encoding="utf8")
        for text in ("Sharp gain bounds","Error at odd updates","Scaled probe error",
                     "One-step gain","Number of updates","Signed modal error",
                     "Unrestricted","Positive semidefinite","Plateau  0.75",
                     "Level 1","Level 5","Level 6","Level 6.25"):
            assert caption(100, text) in svg, text

    positive_reactions()


    def minimax_trace():
        # Compute the cost branch by branch at the exact clipping thresholds.
        # The scalar comparison only needs the square of the error allowance.
        from bisect import bisect_left
        data = rows(HERE/"allowance.csv")
        names = ("allowance","left_limit","corner","required_floor","attained_floor",
                 "score","relative_loss","scale1","scale2","scale3","scale4","scale5","scale6")
        assert len(data)==337 and tuple(data[0])==names
        knots = [Q(264,265),Q(825,827),Q(715,716),Q(1485,1486),Q(4620,4621)]
        ends = [knots[0]-Q(2,25*265)]+knots+[Q(1)]
        detail = [(u*(40-k)+v*k)/40 for u,v in zip(ends,ends[1:]) for k in range(40)]+[Q(1)]
        jump = Q(1,25)
        levels = [Q(k,800) for k in range(1,33)]
        levels += [(jump*(48-k)+detail[0]*k)/48 for k in range(48)]
        levels += detail+[Q(k,160) for k in range(161,177)]
        assert len(set(levels))==336 and levels[31]==levels[32]==jump
        existing = {165*Q(r["required_gain"]):(Q(r["score"]),Q(r["relative_loss"]))
                    for r in rows(HERE/"corners.csv")}
        assert sorted(existing)==detail
        initial = Q(171007200,927004397)
        terminal = Q(17100720,92932807)
        assert 1-terminal/initial==Q(211243,84484370)
        h = list(range(24,30))
        floor,loss,zoom,dots = [],[],[],[]
        for index,(z,row) in enumerate(zip(levels,data,strict=True)):
            # Below unit squared error and above 25 the minimax design
            # needs the largest floor. At the two endpoints use the plateau.
            c2 = 25*z
            omitted = int(index==31)
            d = Q(1,165) if c2<1 or c2>25 or omitted else c2/(25*165)
            m = bisect_left(knots,165*d)
            a = sum(Q(1,1+u) for u in h[:m])
            b = sum(1+u for u in h[:m])
            H = sum(h[m:])
            C = 1+sum(Q(1,u) for u in h[m:])
            score = 36*d*(1-b*d)/(a*(1-b*d)+C*H*d)
            x = [d*(1+u) for u in h[:m]]+[(1-b*d)*u/H for u in h[m:]]
            assert sum(x)==1 and min(x)>0
            attained = max(Q(8,1325),d)
            assert attained==min(p/(1+u) for p,u in zip(x,h))
            # The measured squared error divided by the attained floor
            # gives the squared operator radius for this allocation.
            radius2 = c2/(165*attained)
            assert radius2>=c2
            if 1<=c2<=25:
                assert radius2<=25 and c2/(165*d)<=25
            else:
                assert radius2==c2
            assert (score==terminal)==(d==Q(1,165))
            assert (score==initial)==(d<=Q(8,1325))
            r = 100*(1-score/initial)
            assert [Q(row[key]) for key in names]==[z,omitted,int(z in knots),d,attained,score,r,*x]
            floor.append((float(z),float(165*d)))
            loss.append((float(z),float(r)))
            if z in existing:
                assert existing[z]==(score,r)
                zoom.append(loss[-1])
            if z in knots:
                dots.append(loss[-1])
        assert len(zoom)==241 and len(dots)==5
        a,b,sub = panels("allowance")
        for panel,seq,lo,hi in ((a,floor,-.04,1.105),(b,loss,-.023,.282)):
            assert seq[31][0]==seq[32][0] and seq[31][1]>seq[32][1]
            paths = [seq[:32],seq[32:],[seq[31]],[seq[32]]]
            assert len(paths)==len(children(panel,"line2d"))
            curves(panel,(0,1.125,lo,hi),dict(enumerate(paths)))
            marks = [g.find(".//{*}use") for g in children(panel,"line2d")[2:]]
            assert "fill: #ffffff" in marks[0].get("style","")
            assert "fill: #b5440d" in marks[1].get("style","")
        paths = [[(v,-.021),(v,.277)] for v,_ in dots]+[zoom,dots]
        assert len(paths)==len(children(sub,"line2d"))
        curves(sub,(.99584,1.00028,-.021,.277),dict(enumerate(paths)))
        svg = (HERE/"allowance.svg").read_text(encoding="utf8")
        for text in ("Required directional floor","Trace loss at minimum gain",
                     "Normalized floor","Relative score loss","Normalized allowance",
                     "(0.04, 1)","(0.04, 0.04)","Five interior corners",
                     "Left limit","Value at the jump","Interior corner"):
            assert caption(101, text) in svg, text

    minimax_trace()


    def nested_cancellation():
        # Reconstruct every field from the explicit affine fixed point and powers.
        names = ("outer_error","inner_error","defect","step","iterate","inner_value",
                 "perturbed_inner","outer_value","next_iterate","limit","norm_bound")
        data = rows(HERE/"nested.csv")
        assert tuple(data[0])==names and len(data)==41*8
        histories,limits,bounds = {},[],[]
        for i in range(41):
            delta = Q(i,40)
            c = Q(i-20,50)
            u = Q(i+20,30)
            assert abs(c)<u and (c==0)==(delta==Q(1,2))
            assert 5*c==4*delta-2 and 3*u==4*delta+2
            limits.append((float(delta),float(c)))
            bounds.append((float(delta),float(u)))
            history = []
            for m in range(8):
                x = c+(1-c)*Q(-1,4)**m
                y = c+(1-c)*Q(-1,4)**(m+1)
                exact = [delta,1,Q(i-20,40),m,x,x/2,1+x/2,y-delta,y,c,u]
                assert [Q(data[8*i+m][k]) for k in names]==exact
                assert (x==Q(-1,4)**m)==(i==20 or m==0)
                history.append((m,float(x)))
            histories[i] = history
        assert [limits[i][1] for i in (0,20,40)]==[-.4,0,.4]
        a,b = panels("nested")
        paths = [[(-.2,0),(7.45,0)]]+[histories[i] for i in (0,20,40)]+[[(0,1)]]
        assert len(children(a,"line2d"))==len(paths)
        curves(a,(-.20,8.90,-.91,1.12),dict(enumerate(paths)))
        paths = [[(-.04,0),(1.04,0)],[(.5,0),bounds[20]],bounds,limits]
        paths += [[limits[i]] for i in (0,20,40)]
        paths += [[bounds[20]]]
        assert len(children(b,"line2d"))==len(paths)
        curves(b,(-.04,1.04,-.62,2.18),dict(enumerate(paths)))
        for group in children(a,"line2d")[1:4]:
            marks = group.findall(".//{*}use")
            raw = points(group)[1:]
            assert len(raw)==len(marks)==7
            for mark,(x,y) in zip(marks,raw):
                assert abs(float(mark.get("x"))-x)<.00003
                assert abs(float(mark.get("y"))-y)<.00003
        svg = (HERE/"nested.svg").read_text(encoding="utf8")
        for text in ("Nested iterates","Limit and error bound","Iteration","Signed error",
                     "Outer error","Error","Limit","−0.4","0","0.4","Absolute error bound",
                     "Signed limit","Cancellation","4/3","Outer error 0","Outer error 0.5",
                     "Outer error 1"):
            assert caption(102, text) in svg, text

    nested_cancellation()


    def oblique_threshold():
        fields = ("panel","weight","left","right","second","first","cosine","lower_sq","cost_sq")
        table = rows(HERE/"oblique.csv")
        assert tuple(table[0])==fields and len(table)==372
        # Generate the three decades independently, then check the signed slopes.
        knots = sorted(Q(i,d)*k for k in (1,10,100)
                       for d,start,end in ((20,20,40),(10,20,50),(4,20,40))
                       for i in range(start,end))+[Q(1000)]
        assert len(set(knots))==211
        threshold,profile = [],[]
        selected = None
        previous = None
        for i,r in enumerate(table):
            g,l,h,b,a,t,lo,hi = (Q(r[name]) for name in fields[1:])
            assert 0<=l<=b<=h<=2 and 2*b==l+h
            assert 2<a<=4 and (a-2)*(b+2)==4
            assert lo==4*(h+4)**2/(h+2)**2 + g*l*l
            assert hi==a*a + g*b*b and 0<=hi-lo<Q(1,10**12)
            # A=R diag(a,b), with rotation cosine t. The two symmetric
            # matrices below are positive semidefinite and singular.
            assert -1<=t<=1 and (a+b)*t==2-a+b
            cross = (a-b)**2*(1-t*t)
            p,z = 2-2*a*t,2-2*b*t
            assert p>=0 and z>=0 and p*z==cross
            p,z = 12-a*a-4*a*t,12-b*b-4*b*t
            assert p>=0 and z>=0 and p*z==4*cross
            if i<211:
                assert r["panel"]=="threshold" and g==knots[i]
                assert (h-l)*2**48==1 and (l*2**48).denominator==1
                def slope(w):
                    return 2*g*w-16*(w+4)/(w+2)**3
                assert slope(l)<=0<=slope(h)
                assert hi<16 and (previous is None or previous<lo)
                previous = hi
                threshold.append((float(g),sqrt(float(hi))))
                if g==1:
                    assert lo<=12<=hi and (1+l)**2<=5<=(1+h)**2
                    assert Q(3464095,10**6)**2<lo<=hi<Q(3464105,10**6)**2
                if g==25:
                    # The dyadic enclosures lie inside both intervals from
                    # polar_root_bracket and polar_cost_bracket.
                    assert Q(1358345673678,10**13)<l<h<Q(1358345673679,10**13)
                    assert Q(1545988830143,10**11)<lo<=hi<Q(1545988830144,10**11)
                    # Certify every annotated decimal with rational bounds.
                    assert Q(135825,10**6)<l<h<Q(135835,10**6)
                    assert Q(15459885,10**6)<lo<=hi<Q(15459895,10**6)
                    assert Q(3931905,10**6)**2<lo<=hi<Q(3931915,10**6)**2
                    selected = b,hi
            else:
                assert r["panel"]=="profile" and g==25 and l==h==Q(i-211,500)
                assert lo==hi and selected and hi>selected[1]
                profile.append((float(b),float(hi)))
        u,v = map(float,selected)
        assert len(profile)==161 and profile[0]==(0,16)
        assert profile[67][0]<u<profile[68][0]
        assert threshold[knots.index(25)]==(25,sqrt(v))
        a,b = panels("oblique")
        assert len(children(a,"line2d"))==len(children(b,"line2d"))==4
        curves(a,(.8,1250,3.4,4.065),
               {0:[(1,4),(1000,4)],1:threshold,2:[threshold[0]],3:[(25,sqrt(v))]},"x")
        curves(b,(-.012,.332,15.34,16.5),
               {0:[(0,16),(.32,16)],1:profile,2:[profile[0]],3:[(u,v)]})
        svg = (HERE/"oblique.svg").read_text(encoding="utf8")
        for text in ("Loss of strict contraction","Squared cost at weight 25","Second column weight",
                     "Critical cost","Second column norm","Squared cost","3.46410","3.93191",
                     "16","(0.13583, 15.45989)","First column only","Optimum at weight 25"):
            assert caption(103, text) in svg, text

    oblique_threshold()


    def spectral_threshold():
        from math import comb
        names = ("panel","weight","norm_cost_sq_upper","pair_cost_sq","real_cost_sq",
                 "spectral_cost_sq","power","scalar","factor","gain_offset","gain_radicand",
                 "rotation_scalar","rotation_factor","rotation_gain_sq")
        table = rows(HERE/"spectral.csv")
        assert tuple(table[0])==names and len(table)==154
        prior = [r for r in rows(HERE/"oblique.csv")
                 if r["panel"]=="threshold" and Q(r["weight"])<=100]
        assert len(prior)==141
        norm,spectral_curve,knots = [],[],[]
        for r,old in zip(table[:141],prior):
            assert r["panel"]=="threshold" and all(r[name]=="" for name in names[6:])
            g,n,c,d,s = (Q(r[name]) for name in names[1:6])
            assert g==Q(old["weight"]) and n==Q(old["cost_sq"])
            assert c==1+7+g*(7+1) and d==(-6)**2
            assert s==(c if 2*g<7 else d) and n<s
            if c==d:
                knots.append((g,s))
            norm.append((float(g),sqrt(float(n))))
            spectral_curve.append((float(g),sqrt(float(s))))
        assert knots==[(Q(7,2),36)] and spectral_curve[0]==(1,4)
        assert spectral_curve[-1]==(100,6)

        # Use T^4=-I/4 for the first matrix and a binomial expansion for
        # the second, independently of the two recurrences in the generator.
        history,rotation = [],[]
        for k,r in enumerate(table[141:]):
            assert r["panel"]=="power" and Q(r["weight"])==1
            assert all(r[name]=="" for name in names[2:6])
            j,a,b,o,w,u,v,gain_sq = (Q(r[name]) for name in names[6:])
            assert j==k
            q,m = divmod(k,4)
            s,t = ((1,0),(Q(1,2),Q(1,4)),(0,Q(1,4)),(-Q(1,4),Q(1,8)))[m]
            assert (a,b)==(s*Q(-1,4)**q,t*Q(-1,4)**q)
            # The larger eigenvalue of (aI+bA)^T(aI+bA) is (o+sqrt(w))^2.
            # Check the trace, determinant and nonnegative square-root term.
            trace = 2*a*a+12*b*b
            det = (a*a+4*b*b)**2
            assert o>=0 and w>=o*o and 2*(o*o+w)==trace
            assert (w-o*o)**2==det
            def coefficient(parity):
                return sum(Q(comb(k,i)*3**(k-i)*(-7)**(i//2),4**k)
                           for i in range(parity,k+1,2))
            assert (u,v)==(coefficient(0),coefficient(1))
            assert gain_sq==u*u+7*v*v==1
            gain = (1,1,(1+sqrt(5))/4,.5)[m]/4**q
            assert abs(gain-(float(o)+sqrt(float(w))))<1e-14
            history.append((k,gain))
            rotation.append((k,1))
        assert history[::4]==[(0,1),(4,.25),(8,1/16),(12,1/64)]
        a,b = panels("spectral")
        assert [len(children(ax,"line2d")) for ax in (a,b)]==[6,2]
        curves(a,(.8,128,3,6.35),{0:[(3.5,3),(3.5,6)],1:norm,2:spectral_curve,
               3:[norm[0]],4:[spectral_curve[0]],5:[(3.5,6)]},"x")
        curves(b,(-.48,12.48,1/85,1.38),{0:rotation,1:history},"y")
        for group in children(b,"line2d"):
            marks = group.findall(".//{*}use")
            assert len(marks)==13
            for mark,(x,y) in zip(marks,points(group)):
                assert abs(float(mark.get("x"))-x)<.00003
                assert abs(float(mark.get("y"))-y)<.00003
        svg = (HERE/"spectral.svg").read_text(encoding="utf8")
        for text in ("Critical costs","Matrix powers at weight 1","Second column weight",
                     "Measurement cost","Number of steps","Worst gain","Switch at 3.5",
                     "Norm boundary","Spectral boundary"):
            assert caption(104, text) in svg, text
        for text in ("1/4","1/16","1/64"):
            assert svg.count(caption(104, text))==2, text

    spectral_threshold()


    def spectral_limits():
        fields = ("weight","cost","real_bound","pair_bound","supremum","attained","mode")
        table = rows(HERE/"spectral_cap.csv")
        assert tuple(table[0])==fields and len(table)==2307
        weights = (Q(1),Q(7,2),Q(25))
        grid = {g:{} for g in weights}
        for i,r in enumerate(table):
            j,k = divmod(i,769)
            g,c,t,m = (Q(r[name]) for name in ("weight","cost","real_bound","supremum"))
            assert g==weights[j] and c==(Q(k,40) if k<=320 else Q(k-256,8))
            assert t*(c+2)==2
            if c:
                assert Q(r["pair_bound"])*c*c==2*(1+g)
            else:
                assert r["pair_bound"]==""
            # At the supremum the two stability margins and the cap slack
            # are nonnegative, with at least one zero. Strict margins decide
            # whether the supremum itself belongs to the feasible interval.
            x,y,z = 2-m*(c+2),2*(1+g)-m*c*c,1-2*m
            assert 0<m and min(x,y,z)==0
            assert r["attained"]==str(int(x>0 and y>0))==str(int(c<2))
            expected = "cap" if c<2 else "tie" if x==y==0 else "pair" if y==0 else "real"
            assert r["mode"]==expected
            if c>=2:
                assert (x==0)==(c*c<=(1+g)*(c+2))
                assert (y==0)==(c*c>=(1+g)*(c+2))
            grid[g][c] = m
        assert [grid[g][4] for g in weights]==[Q(1,4),Q(1,3),Q(1,3)]
        assert all(grid[g][0]==grid[g][2]==Q(1,2) for g in weights)
        assert grid[Q(7,2)][6]==Q(1,4)
        # Exact roots of c^2=(1+g)(c+2), independent of the plotted formula.
        changes = [1+sqrt(5),6,13+sqrt(221)]
        for g,n in ((1,3236),(25,27866)):
            l,h = Q(2*n-1,2000),Q(2*n+1,2000)
            assert l*l<(1+g)*(2+l) and h*h>(1+g)*(2+h)
        def paths(right):
            end = min(right,changes[-1])
            shared = [(float(x),float(y)) for x,y in grid[25].items() if 2<=x<end]
            shared.append((end,2/(end+2)))
            values = [shared]
            for g,d in zip(weights,changes):
                if d<right:
                    pts = [(float(x),float(y)) for x,y in grid[g].items() if d<x<=right]
                    values.append([(d,2/(d+2))]+pts)
            return values
        a,b = panels("spectral_cap")
        left = paths(8)+[[(0,.5),(2,.5)],[(4,.018),(4,1/3)],
                         [(0,.5)],[(2,.5)],[(4,1/3)],[(4,.25)]]
        right = paths(64)+[[(2,.5)]]+[[(x,2/(x+2))] for x in changes]
        assert [len(children(ax,"line2d")) for ax in (a,b)]==[len(left),len(right)]
        curves(a,(-.24,8.24,.018,.59),dict(enumerate(left)))
        curves(b,(1.77,72,.000715,.95),dict(enumerate(right)),"xy")
        for ax,count in ((a,3),(b,4)):
            for group in children(ax,"line2d")[-count:]:
                mark, = group.findall(".//{*}use")
                assert "fill: #ffffff" in mark.get("style","")
        svg = (HERE/"spectral_cap.svg").read_text(encoding="utf8")
        for text in ("Admissible relaxation","Changes of critical mode","Measurement cost",
                     "Relaxation limit","Included","1/3","1/4","3.236","6","27.866",
                     "Real mode","Weight 1","Weight 3.5","Weight 25"):
            assert caption(105, text) in svg, text

    spectral_limits()


    def least_completion():
        names = ("curve","parameter","upper","lower","cost","work_slack","tangent_slack")
        table = rows(HERE/"completion.csv")
        assert tuple(table[0])==names and len(table)==831
        boundary,profile,level = [],[],[]
        for i,r in enumerate(table):
            t,u,v,z,p,q = (Q(r[name]) for name in names[1:])
            assert z==1+3**2+u*u+v*v and q==v-u-2
            assert p==4*q-(u+1)**2
            if i<=500:
                assert r["curve"]=="boundary" and t==u==Q(i-400,100)
                # The quadratic work form has leading coefficient one.
                # Its determinant vanishes at the least feasible v.
                assert v==((u+3)/2)**2 and p==0 and q>=0
                assert z-12==(u+1)**2*((u+5)**2+24)/16
                assert (z==12)==(u==-1) and (v==0)==(u==-3)
                boundary.append((float(u),float(v)))
                profile.append((float(u),float(z)))
            else:
                assert r["curve"]=="level" and t==Q(i-701,200)
                assert z==12 and u*u+v*v==2 and u<=1 and v>=-Q(1,2)
                # Invert the half-angle parametrization to fix the arc order.
                assert 2+v-u>0 and t*(2+v-u)==-u-v
                assert q<=0 and (p>=0)==(t==0)==(u==-1 and v==1)
                level.append((float(u),float(v)))
        assert boundary[100]==(-3,0) and profile[100]==(-3,19)
        assert boundary[300]==level[200]==(-1,1) and profile[300]==(-1,12)
        level.append((-sqrt(7)/2,-.5))
        a,b = panels("completion")
        limits = (-4,1,-.5,4.5)
        square = points(children(a,"patch")[0])
        xs,ys = zip(*square)
        assert abs(max(xs)-min(xs)-max(ys)+min(ys))<.00003
        assert len(children(a,"line2d"))==5 and len(children(b,"line2d"))==3
        curves(a,limits,{0:boundary,1:level,2:[(-2.5,-.5),(1,3)],
                         3:[boundary[100]],4:[boundary[300]]})
        curves(a,limits,{1:boundary+[(1,4.5),(-4,4.5)]},family="patch")
        curves(b,(-4,1,10,28),{0:profile,1:[profile[100]],2:[profile[300]]})
        svg = (HERE/"completion.svg").read_text(encoding="utf8")
        for text in ("Feasible second columns","Least cost at fixed upper entry","Upper right entry",
                     "Lower right entry","Squared Frobenius norm","Feasible set","(−3, 0)",
                     "(−1, 1)","19","12","Cost 12","Tangent","Lower entry zero","Minimum"):
            assert caption(106, text) in svg, text

    least_completion()


    def threshold_separation():
        names = ("weight","relaxation","shift","root_left","root_right",
                 "gain_sq_lower","gain_sq_upper","spectral_sq")
        table = rows(HERE/"gainwindow.csv")
        assert tuple(table[0])==names and len(table)==402
        axes = panels("gainwindow")
        assert len(axes)==2
        for j,ax in enumerate(axes):
            first,second = [],[]
            for i,row in enumerate(table[j*201:(j+1)*201]):
                g,w,t,a,b,lo,hi,v = (Q(row[k]) for k in names)
                assert g==(1,25)[j] and w==Q(i+50,500) and w*(t+2)==1
                assert 0<=a<=b<=4 and b-a==(Q(1,2**52) if t else 0)
                # The half derivative is increasing. Its sign fixes the root
                # bracket independently of the polynomial used for bisection.
                def length(x):
                    return 2*(2+x+t)/(2+x)
                def slope(x):
                    return g*x-2*t*length(x)/(2+x)**2
                assert slope(a)<=0<=slope(b)
                assert not t or (slope(a)<0 and (2**52*a).denominator==1)
                z = (a+b)/2
                assert lo==length(b)**2+g*a*a and hi==length(z)**2+g*z*z
                assert 0<=hi-lo<Q(1,10**12)
                # Evaluate both stability margins at the candidate budget.
                assert v>0 and hi<=v and (hi==v)==(w==Q(1,2))
                p = 4*(1-w)**2-w*w*v
                q = 2*(1+g)-w*v
                assert p>=0 and q>=0 and p*q==0
                if g==1:
                    assert lo<=4*(1+t)<=hi
                if w==Q(1,4):
                    assert v==(16,36)[j]
                    center = Q((346410,393191)[j],10**5)
                    delta = Q(1,2*10**5)
                    assert (center-delta)**2<lo<=hi<(center+delta)**2
                if not t:
                    assert a==b==0 and lo==hi==v==4
                first.append((float(w),sqrt(float(hi))))
                second.append((float(w),sqrt(float(v))))
            assert len(children(ax,"line2d"))==5
            limits = (.09,.515,1.7,20)
            curves(ax,limits,{0:first,1:second,2:[first[75]],3:[second[75]],
                              4:[(.5,2)]},"y")
            curves(ax,limits,{1:first+second[-2::-1]},"y",family="patch")
        svg = (HERE/"gainwindow.svg").read_text(encoding="utf8")
        for text in ("Equal weights","Second column weight 25","Relaxation",
                     "Measurement cost","3.46410","3.93191","One-step threshold",
                     "Spectral threshold"):
            assert caption(107, text) in svg, text

    threshold_separation()

    def alternating_exchange():
        from decimal import Decimal as D, localcontext
        history = rows(HERE/"cycle.csv")
        names = ("step","fixed_x","fixed_y","alternating_x","alternating_y",
                 "fixed_norm","alternating_norm")
        assert tuple(history[0])==names and len(history)==13
        fixed,cycle = [],[]
        with localcontext() as ctx:
            ctx.prec = 80
            # Use the first four unnormalized powers and T^4 = -I/4,
            # independently of both step-by-step matrix recurrences.
            h = D(5).sqrt()
            states = ((h+1,h-1),(h-1,h+1),((h-3)/2,(h+3)/2),(-1,1))
            def rounded(value):
                return D(format(value,".28g"))
            for j,r in enumerate(history):
                scale = (-D(1)/4)**(j//4)/D(12).sqrt()
                u,v = states[j%4]
                a,b = states[j%2]
                ref = (u*scale,v*scale,a/D(12).sqrt(),b/D(12).sqrt(),
                       D((12,12,7,2)[j%4]).sqrt()*abs(scale),D(1))
                assert r["step"]==str(j)
                assert [D(r[k]) for k in names[1:]]==[rounded(v) for v in ref]
                fixed.append((j,float(ref[4])))
                cycle.append((j,1))
            assert fixed[::4]==[(0,1),(4,.25),(8,1/16),(12,1/64)]
            table = rows(HERE/"cycle_thresholds.csv")
            keys = ("relaxation","squared_spectral_cost","squared_return_cost")
            assert tuple(table[0])==keys and len(table)==402
            samples = sorted([D(i)/1000 for i in range(100,501)]+[2/(3+h)])
            spectral,budget = [],[]
            for r,w in zip(table,samples):
                # Compare a negative unit root with the conjugate-pair determinant.
                v = min((2*(1-w)/w)**2,4/w)
                a = 1+(2/w-3).sqrt()
                b = a-2
                z = a*a+b*b
                assert [D(r[k]) for k in keys]==[rounded(x) for x in (w,v,z)]
                assert (z<v if w<D(".5") else z==v==4)
                spectral.append((float(w),float(v)))
                budget.append((float(w),float(z)))
            assert spectral[150]==(.25,16) and budget[150]==(.25,12)
        a,b = panels("switching")
        assert [len(children(ax,"line2d")) for ax in (a,b)]==[2,4]
        curves(a,(-.48,12.48,1/85,1.42),{0:cycle,1:fixed},"y")
        for group in children(a,"line2d"):
            marks = group.findall(".//{*}use")
            assert len(marks)==13
            for mark,(x,y) in zip(marks,points(group)):
                assert abs(float(mark.get("x"))-x)<.00003
                assert abs(float(mark.get("y"))-y)<.00003
        limits = (.088,.512,0,43)
        curves(b,limits,{0:spectral,1:budget,2:[spectral[150]],3:[budget[150]]})
        curves(b,limits,{1:spectral+budget[-2::-1]},family="patch")
        svg = (HERE/"switching.svg").read_text("utf8")
        for text in ("Error over twelve exchanges","Critical measurement budgets",
                     "Relative error norm","Exchange count","Relaxation parameter",
                     "Squared cost","12","16","Fixed operator","Alternating pair"):
            assert caption(108, text) in svg, text

    alternating_exchange()

    def balanced_probes():
        import json
        from decimal import Decimal as D, localcontext

        def decimal(x):
            with localcontext() as ctx:
                ctx.prec = 28
                return D(x.numerator)/D(x.denominator)

        def scalar(g):
            # Locate the stationary point by decimal Newton iteration.
            # Recover the dyadic cell and certify the derivative signs exactly.
            with localcontext() as ctx:
                ctx.prec = 90
                weight = D(g.numerator)/D(g.denominator)
                root = 4/weight
                for _ in range(16):
                    a = 2+root
                    root -= (weight*root*a**3-8*(root+4))/(weight*a*a*(2+4*root)-8)
                den = 2**107
                lo = Q(int(root*den),den)
            hi = lo+Q(1,den)
            def length(x):
                return (8+2*x)/(2+x)
            def slope(x):
                return g*x-4*length(x)/(2+x)**2
            assert g>1 and 0<=lo<hi<=2 and slope(lo)<0<=slope(hi)
            mid = (lo+hi)/2
            return length(hi)**2+g*lo**2,length(mid)**2+g*mid**2,mid

        def evaluate(n,tau):
            k = 4*n+1
            v = 1/(n*(9*n+1)//2+k*(tau-1))
            u = v*tau
            a,b,r = scalar((k+1)/tau)
            c,d,s = scalar(k*tau)
            return (u*a,u*b),(v*c,v*d),u,v,r,s

        cert = json.loads((HERE/"balance_exact.json").read_text("utf8"))
        dims = (2,3,4,5,6,8,12,16,32,64)
        columns = ("tau_lo","tau_hi","tau_trial","u","v","first_length","other_length",
                   "optimum_lo","optimum_hi","baseline_lo","baseline_hi",
                   "gain_percent_lo","gain_percent_hi")
        examples = rows(HERE/"balance_examples.csv")
        assert tuple(examples[0])==("n",*columns)
        assert tuple(int(r["n"]) for r in examples)==dims
        assert set(cert)=={str(n) for n in dims}
        gains,losses = [],[]
        for n,record in zip(dims,examples):
            k,total = 4*n+1,n*(9*n+1)//2
            witness = {name:Q(v) for name,v in cert[str(n)].items()}
            multipliers = [f"multiplier_{i+1}" for i in range(n)]
            assert set(witness)==set(columns)|set(multipliers)
            assert all(D(record[key])==decimal(witness[key]) for key in columns)
            left,right,tau,u,v,r,s,z,Z,f,F,g,G = (witness[key] for key in columns)
            assert Q(3,4)<left<tau<right<1 and left+right==2*tau and right-left==Q(1,2**77)
            first,other,*_ = evaluate(n,left)
            assert first[1]<other[0]
            first,other,*_ = evaluate(n,right)
            assert first[0]>other[1]
            first,other,*parameters = evaluate(n,tau)
            assert parameters==[u,v,r,s] and z==min(first[0],other[0])
            assert k*u+(total-k)*v==1 and 0<u<v<k*u<(k+1)*v
            # Sum the trial inequalities by columns. Each resulting coefficient
            # must equal the corresponding cost in the probe energy constraint.
            coeff = [Q(0)]*n
            weights = [witness[key] for key in multipliers]
            assert min(weights)>0
            for i,weight in enumerate(weights):
                length = s if i else r
                target = 0 if i else 1
                coeff[i] += weight*(2+4/(2+length))**2
                coeff[target] += weight*(k+target)*length**2
            assert coeff==list(range(k,k+n)) and Z*sum(weights)==1
            assert 0<=Z-z<Q(1,10**21)
            assert (f*total,F*total)==scalar(Q(k))[:2] and 0<f<=F<z
            assert g==100*(z/F-1) and G==100*(Z/f-1)
            assert 0<g<=G<100*(1-total*u)
            gains.append((n,float(g)))
            losses.append((n,float(100*(1-total*u))))
        for result in (gains,losses):
            assert all(a[1]>b[1] for a,b in zip(result,result[1:]))

        six = cert["6"]
        ref = Q(six["baseline_lo"])
        peak = Q(six["tau_trial"])
        grid = sorted([Q(i,10000) for i in range(9950,10001)]+[peak])
        near = rows(HERE/"near_peak.csv")
        keys = ("ratio","first_lo","first_hi","other_lo","other_hi","lower")
        assert len(near)==len(grid)==52 and tuple(near[0])==keys
        view = []
        for tau,record in zip(grid,near):
            first,other,*_ = evaluate(6,tau)
            lower = min(first[0],other[0])
            assert [D(record[key]) for key in keys]==[
                decimal(x) for x in (tau,*first,*other,lower)]
            if tau>=Q(9985,10000):
                view.append((float(tau),float(100*(lower/ref-1))))
        assert len(view)==17 and view[0][1]<0<view[1][1] and view[-1]==(1,0)
        maximum = max(view,key=lambda p:p[1])
        assert maximum[0]==float(peak) and abs(maximum[1]-gains[4][1])<1e-15
        a,b = panels("optimal-probes")
        assert [len(children(ax,"line2d")) for ax in (a,b)]==[4,22]
        limits = (.99842,1.00008,-.010,.020)
        curves(a,limits,{0:[(.99842,0),(1.00008,0)],1:view,2:[(1,0)],3:[maximum]})
        (x0,y0),(x1,y1) = view[:2]
        zero = (x0*y1-x1*y0)/(y1-y0)
        curves(a,limits,{1:[(zero,0)]+view[1:]},family="patch")
        markers = {i+2:[p] for i,p in enumerate(losses+gains)}
        curves(b,(1.73,73,5e-6,1),{0:gains,1:losses,**markers},"xy")
        svg = (HERE/"optimal-probes.svg").read_text("utf8")
        for text in ("Allocation with six probes","Dependence on dimension","Allocation ratio",
                     "Relative margin change","Dimension","Relative change","Equal retained strengths",
                     "One-step margin change","Spectral margin loss",f"Peak at {float(peak):.6f}",
                     f"{gains[4][1]:.6f}%",f"{losses[4][1]:.6f}%"):
            assert caption(109, text) in svg, text

        # Sample the active frontier uniformly in spectral margin. Recover
        # tau by solving S = 36*tau/(25*tau+140), independently of balance.py.
        chord = rows(HERE/"probe-chord.csv")
        names = ("fraction","ratio","spectral","contraction_lo","contraction_hi","gap_lo","gap_hi")
        assert len(chord)==101 and tuple(chord[0])==names
        start = Q(six["tau_hi"])
        left = 36*start/(140+25*start)
        right = Q(36,165)
        f0 = evaluate(6,start)[1]
        f1 = evaluate(6,Q(1))[1]
        frontier,gaps,intervals = [],[],[]
        for j,row in enumerate(chord):
            t,tau,s,l,h,d,e = (Q(row[name]) for name in names)
            assert t==Q(j,100) and s==(1-t)*left+t*right
            assert tau==140*s/(36-25*s) and start<=tau<=1
            first,active,u,v,*_ = evaluate(6,tau)
            assert first[0]>active[1] and s==36*u and 25*u+140*v==1
            assert l<=active[0]<=active[1]<=h and 0<h-l<=Q(2,10**29)
            if j in (0,100):
                assert d==e==0
            else:
                lower = active[0]-f0[1]+t*(f0[1]-f1[1])
                upper = active[1]-f0[0]+t*(f0[0]-f1[0])
                assert 0<d<=lower<=upper<=e and 0<e-d<=Q(2,10**29)
            intervals.append((l,h))
            frontier.append((float(s),float((l+h)/2)))
            gaps.append((float(s),float((d+e)*10**9/2)))
        # Strictly decreasing margins and strictly decreasing secant slopes.
        assert all(a[0]>b[1] for a,b in zip(intervals,intervals[1:]))
        assert all(2*b[0]>a[1]+c[1] for a,b,c in zip(intervals,intervals[1:],intervals[2:]))
        assert abs(gaps[50][1]-.9061608124468127)<1e-13
        a,b = panels("probe-chord")
        assert [len(children(ax,"line2d")) for ax in (a,b)]==[4,5]
        xlim = (.21794,.21820)
        limits = (*xlim,-.055,1.055)
        curves(a,(*xlim,.093695,.093712),
               {0:frontier,1:frontier[:1],2:[frontier[50]],3:frontier[-1:]})
        curves(b,limits,{0:gaps,1:[gaps[0],gaps[-1]],2:gaps[:1],3:[gaps[50]],4:gaps[-1:]})
        curves(b,limits,{1:gaps},family="patch")
        svg = (HERE/"probe-chord.svg").read_text("utf8")
        for text in ("Frontier for six probes","Deviation from linear interpolation",
                     "Spectral margin","Contraction margin","Excess over chord",
                     "Near crossing","Midpoint","Equal retention","0.90616"):
            assert caption(112, text) in svg, text

    balanced_probes()

    def weighted_switch():
        table = rows(HERE/"weighted-switch.csv")
        fields = "panel shift critical_budget sufficient_weight necessary_weight step x y euclidean_sq weighted_sq bound".split()
        assert tuple(table[0])==tuple(fields) and len(table)==207
        critical,sufficient,necessary = [],[],[]
        for i,r in enumerate(table[:201]):
            assert r["panel"]=="range" and all(not r[f] for f in fields[5:])
            t,b,g,h = (Q(r[f]) for f in fields[1:5])
            assert t==Q(i,50)
            # A negative crossing has shifted eigenvalue -(t+2).
            assert (t-(2*t+2))/(t+2)==-1 and b==4*t*t+8*t+4
            assert g==4*t**4+20*t**3+33*t*t+20*t+4 and g>=b
            assert h==b/4 and h>=1
            necessary.append((float(t),float(h)))
            critical.append((float(t),float(b)))
            sufficient.append((float(t),float(g)))
        assert critical[100]==(2,36) and sufficient[100]==(2,400) and necessary[100]==(2,9)
        # Choose the square roots first so the two-step obstruction
        # can be checked entirely in rational arithmetic.
        for i in range(17):
            for j in range(1, 17):
                p, z = 1 + Q(i, 4), Q(j, 8)
                t, g = p - 1 + z*z/2, p*p
                M = 2*t+2
                eps = z*z/(2*p)
                a, b, c = -M+eps, z/p, -z
                cost = a*a+c*c+g*b*b
                assert 1 <= g < (t+1)**2 and (b+c)**2 <= 4*(1-a)
                assert cost == M*M-eps*(2*z*z-eps) < M*M
                if M*M <= (2*t+4)*(1+g):
                    assert cost < min(M*M, (2*t+4)*(1+g))
                x, y = Q(1), c/2
                for sign in (1, -1):
                    x, y = (((t+a)*x+sign*b*y)/(t+2), (sign*c*x+t*y)/(t+2))
                    assert (x, y) == (-sign, c/2)
        # For a quarter step at normalized cost 25 the uniform comparison
        # factor reaches one at the following sine of the inter-axis angle.
        assert (1+19*Q(11, 5871))*Q(309, 320) == 1
        euclidean,weighted,bounds = [],[],[]
        # The work deficit is (2x-y)^2. Independently check that the
        # weighted Lyapunov difference is positive definite at budget 25.
        a,b,c,d = -3,0,4,0
        assert (1-a, -(b+c), 1-d)==(4,-4,1)
        assert a*a+c*c+400*(b*b+d*d)==25
        rate = 1-Q(36-25,5*4**3)
        p,q,u,v = Q(2+a,4),Q(b,4),Q(c,4),Q(2+d,4)
        h,k,l = 20*rate-20*p*p-u*u,-20*p*q-u*v,rate-20*q*q-v*v
        assert h>0 and h*l>k*k and rate==Q(309,320)
        for n,row in enumerate(table[201:]):
            assert row["panel"]=="orbit"
            t,B,g,needed,i,x,y,normal,energy,limit = (Q(row[f]) for f in fields[1:])
            assert (t,B,g,needed,i)==(2,36,400,9,n)
            # Closed form of the lower-triangular matrix power.
            assert x==p**n and y==u*(v**n-p**n)/(v-p)
            assert normal==x*x+y*y and energy==x*x+y*y/20
            assert energy<=limit==rate**n
            if n==1:
                assert normal==Q(17,16) and energy==Q(9,80)
            for seq,z in ((euclidean,normal),(weighted,energy),(bounds,limit)):
                seq.append((n,float(z)))
        a,b = panels("weighted-switch")
        assert [len(children(ax,"line2d")) for ax in (a,b)]==[6,4]
        curves(a,(-.1,4.1,.8,4200),
               {0:critical,1:[critical[100]],2:sufficient,3:[sufficient[100]],
                4:necessary,5:[necessary[100]]},"y")
        curves(b,(-.18,5.18,-.075,1.30),{0:euclidean,1:weighted,2:bounds,3:[(0,1)]})
        svg = (HERE/"weighted-switch.svg").read_text("utf8")
        for text in ("Uniform decay under switching","Growth in the first exchange",
                     "Relaxation shift","Parameter value","Exchange count","Normalized squared norm",
                     "Critical budget","Sufficient weight","Necessary weight","Euclidean","Weighted","Energy bound",
                     "36","400","9","17/16","9/80"):
            assert caption(113, text) in svg, text

    weighted_switch()

    def varied_exchanges():
        from decimal import Decimal as D, localcontext
        fields = ("panel","schedule","step","budget","relaxation","a11","a12","a21","a22",
                  "input_x","input_y","output_x","output_y","norm","excess","lower")
        table = rows(HERE/"varied-exchanges.csv")
        assert tuple(table[0])==fields and len(table)==140
        with localcontext() as ctx:
            ctx.prec = 80
            eps = D("1e-24")
            half,quarter = D(".5"),D(".25")
            opt = (3-D(3).sqrt())/12
            best = (5*D(3).sqrt()-3)/6
            # At B = 16 the sharp coefficient (1-G^2)/v^2 has a closed form.
            penalty = (1-best**2)/opt**2
            assert abs(penalty-(8*D(3).sqrt()-4))<eps

            def step(item):
                B,w,a,b,c,d,x,y,u,v,norm = (D(item[name]) for name in fields[3:14])
                assert 0<w<=half and abs(a*a+b*b+c*c+d*d-B)<eps
                # The symmetric part of I-A has nonnegative principal minors.
                assert max(a,d)<=1+eps and 4*(1-a)*(1-d)>=(b+c)**2-eps
                dx,dy = (a-2)*x+b*y,c*x+(d-2)*y
                assert abs(u-x-w*dx)<eps and abs(v-y-w*dy)<eps
                assert norm>=0 and abs(u*u+v*v-norm*norm)<eps
                return w,a,b,c,d,x,y,u,v,norm,dx,dy

            paths = []
            for i,(name,odd,even,even_gain) in enumerate([
                    ("half",half,half,D(2)),("quarter",quarter,quarter,(D(10).sqrt()-1)/2),
                    ("optimal",half,opt,best)]):
                data = table[i*13:i*13+13]
                assert tuple(data[0].values())==("path",name,"0","","","","","","","1","0","1","0","1","","")
                x,y,ratio = D(1),D(0),D(1)
                path = [(0,1)]
                for k,item in enumerate(data[1:],1):
                    assert (item["panel"],item["schedule"],item["step"],item["budget"])==(
                        "path",name,str(k),"1" if k%2 else "16")
                    assert not item["excess"] and not item["lower"]
                    w,a,b,c,d,x0,y0,u,v,norm,_,_ = step(item)
                    assert (x0,y0)==(x,y) and abs(w-(odd if k%2 else even))<eps
                    gain = 1-odd if k%2 else even_gain
                    # The roots of the two-dimensional characteristic polynomial of TᵀT
                    # independently check that the observed direction is maximizing.
                    p,q,r,s = 1+w*(a-2),w*b,w*c,1+w*(d-2)
                    trace = p*p+q*q+r*r+s*s
                    det = p*s-q*r
                    assert abs(gain**4-trace*gain**2+det**2)<eps and 2*gain**2>=trace-eps
                    ratio *= gain
                    assert abs(ratio-norm)<eps
                    path.append((k,float(ratio)))
                    x,y = u,v
                paths.append(path)
            samples = sorted({D(i)/200 for i in range(1,101)} | {opt})
            fixed = None
            excess,lower = [],[]
            for item,target in zip(table[39:],samples,strict=True):
                assert tuple(item.values())[:4]==("response","fixed","","16")
                w,a,b,c,d,x,y,u,v,norm,dx,dy = step(item)
                assert abs(target-w)<eps and abs(x*x+y*y-1)<eps
                if fixed is None:
                    fixed = (a,b,c,d,x,y)
                assert (a,b,c,d,x,y)==fixed
                # The exact stationary weight minimizes the scalar quadratic along this line.
                curvature = dx*dx+dy*dy
                assert abs(curvature-penalty)<eps
                assert abs(x*dx+y*dy+opt*curvature)<eps
                gap,floor = D(item["excess"]),D(item["lower"])
                assert abs(norm**2-best**2-gap)<eps
                assert abs(floor-(target-opt)**2)<eps and abs(gap-floor*curvature)<eps
                assert gap>=floor>=0 and (gap==0)==(target==opt)
                excess.append((float(target),float(gap)))
                lower.append((float(target),float(floor)))
        a,b = panels("varied-exchanges")
        assert [len(children(ax,"line2d")) for ax in (a,b)]==[4,3]
        curves(a,(-.4,12.5,.007,1.6),{0:paths[0],1:paths[1],2:paths[2],3:[(0,1)]},"y")
        curves(b,(-.012,.516,-.08,1.66),{0:excess,1:lower,2:[(float(opt),0)]})
        svg = (HERE/"varied-exchanges.svg").read_text("utf8")
        for text in ("Alternating budgets","One matrix for all weights","Exchange count",
                     "Cumulative gain","Relaxation weight","Excess squared gain","Half step",
                     "Quarter step","Optimal weights","Sharp penalty","Unit penalty",
                     f"{paths[2][-1][1]:.5f}",f"{opt:.5f}"):
            assert caption(114, text) in svg, text


    varied_exchanges()

    def redundant_frame():
        table = rows(HERE/"redundant-frame.csv")
        fields = "panel loss first_pair least root_left root_right gain_lower gain_upper flip rotation spectral"
        assert len(table)==262 and tuple(table[0])==tuple(fields.split())
        axes = panels("redundant-frame")
        matched = []
        for ax,tag,part,j in zip(axes,("loss","allocation"),(table[:121],table[121:]),(100,70)):
            gain,spec,switches = [],[],[]
            for i,row in enumerate(part):
                assert row["panel"]==tag
                loss,share,a,l,h,lo,hi,flip,rot,s = (Q(row[name]) for name in fields.split()[1:])
                assert (loss,share)==((Q(i,120),Q(1,2)) if tag=="loss" else (Q(5,6),Q(i,140)))
                # Symmetric outer products in the order (xx,xy,yy).
                p,q = share/2,(1-share)/4
                dyads = [(p,0,0),(0,0,p),(q,q,q),(q,-q,q)]
                least = []
                for z in range(4):
                    xx,xy,yy = (sum((1-loss*(k==z))*v for k,v in enumerate(col))
                                for col in zip(*dyads))
                    # One root of the characteristic polynomial stays at 1/2.
                    assert (2*xx-1)*(2*yy-1)==4*xy**2
                    least.append(xx+yy-Q(1,2))
                assert a==min(least) and 0<a<=Q(1,2)
                assert flip==36*a and rot==4+8*a and s==min(flip,rot)
                # The derivative is strictly increasing. Refine its bracket
                # independently, then enclose the minimum by monotone terms.
                def derivative(x):
                    return x-16*a*(x+4)/(x+2)**3
                assert 0<h-l<=Q(1,2**54) and derivative(l)<0<=derivative(h)
                assert (derivative(h)==0)==(tag=='loss' and i==78 and h==1)
                center = (l+h)/2
                assert hi==4*a*((center+4)/(center+2))**2+center**2/2
                for _ in range(12):
                    r = (l+h)/2
                    if derivative(r)>0:
                        h = r
                    else:
                        l = r
                assert 0<hi-lo<Q(1,10**14) and hi<s
                assert lo<=a*(2+4/(2+h))**2+l*l/2
                # A convex tangent gives an independent lower bound.
                val = a*(2+4/(2+l))**2+l*l/2
                assert lo<=val+derivative(l)*(h-l)<=hi
                x = float(loss if tag=="loss" else share)
                gain.append((x,float(hi)))
                spec.append((x,float(s)))
                if flip==rot:
                    switches.append(spec[-1])
            assert [k for k,v in enumerate(spec) if v in switches]==([] if tag=="loss" else [20,120])
            assert all(u[1]>v[1] for seq in (gain,spec)
                       for u,v in zip(seq if tag=="loss" else seq[70:],seq[1:] if tag=="loss" else seq[71:]))
            if tag=="allocation":
                assert all([y for _,y in seq]==[y for _,y in reversed(seq)] for seq in (gain,spec))
            matched.append((gain[j][1],spec[j][1]))
            paths = {0:gain,1:spec,2:[gain[j]],3:[spec[j]]}
            if switches:
                paths[4] = switches
            assert len(children(ax,"line2d"))==len(paths)
            curves(ax,(-.04,1.04,0,8.55),paths)
        assert matched[0]==matched[1] and matched[0][1]==float(Q(19,3))
        svg = (HERE/"redundant-frame.svg").read_text("utf8")
        for text in ("Equal probe energies","Fixed partial loss","Fraction of energy lost",
                     "Energy in the first pair","Squared failure cost","Spectral branch change",
                     "Contraction margin","Spectral margin","1/7","6/7",
                     f"{matched[0][0]:.4f}",f"{matched[0][1]:.4f}"):
            assert caption(115, text) in svg, text

    redundant_frame()

    def exchange_bounds():
        from decimal import Decimal as D, localcontext
        fields = ("panel","budget","step","a11","a12","a21","a22",
                  "input_x","input_y","output_x","output_y","gain")
        table = rows(HERE/"exchange-envelope.csv")
        assert tuple(table[0])==fields and len(table)==440
        curve = []
        histories = {k:[] for k in (8,12,16)}
        with localcontext() as ctx:
            ctx.prec = 80
            eps = D("1e-24")
            grid = [D(i*i)/625 for i in range(26)]+[D(i)/25 for i in range(26,401)]
            samples = [("single",b,1) for b in grid]
            samples.extend(("powers",D(b),k) for b in histories for k in range(13))
            before = {}
            for item,(panel,B,k) in zip(table,samples):
                assert item["panel"]==panel and D(item["budget"])==B
                assert item["step"]==str(k)
                a,b,c,d,u,v,x,y,norm = (D(item[name]) for name in fields[3:])
                assert a==d and abs(a*a+b*b+c*c+d*d-B)<eps
                assert a+abs(b+c)/2<=1+eps and abs(u*u+v*v-1)<eps
                assert u>0 and v>0 and c>=b
                if B<=1:
                    assert a==b==c==d and u==v
                else:
                    assert abs(2*a+b+c-2)<eps
                # Compute the largest singular value from the trace and
                # determinant of T^T T, independently of the maximizing input.
                p,q,r,s = (a+2)/4,b/4,c/4,(d+2)/4
                trace = p*p+q*q+r*r+s*s
                det = p*s-q*r
                singular = ((trace+((trace-2*det)*(trace+2*det)).sqrt())/2).sqrt()
                sharp = (2+B.sqrt())/4 if B<=1 else ((24+B).sqrt()-2)/4
                assert abs(singular-sharp)<eps
                assert abs(p*u+q*v-sharp*v)<eps and abs(r*u+s*v-sharp*u)<eps
                target = sharp**k
                assert norm==D(format(target,".28g"))
                x0,y0 = (v,u) if k%2 else (u,v)
                assert abs(x-target*x0)<eps and abs(y-target*y0)<eps
                if panel=="single":
                    curve.append((float(B),float(sharp)))
                else:
                    if k:
                        matrix,old_x,old_y = before[B]
                        assert matrix==(a,b,c,d,u,v)
                        h,t = (q,r) if k%2 else (r,q)
                        assert abs(x-p*old_x-h*old_y)<eps and abs(y-t*old_x-s*old_y)<eps
                    before[B] = ((a,b,c,d,u,v),x,y)
                    histories[B].append((k,float(target)))
        assert curve[25]==(1,.75) and curve[300]==(12,1)
        a,b = panels("exchange-envelope")
        assert [len(children(ax,"line2d")) for ax in (a,b)]==[7,4]
        curves(a,(-.55,16.55,.43,1.16),{0:[(1,.43),(1,.75)],1:[(-.55,1),(12,1)],
               2:curve,3:[curve[25]],4:[curve[200]],5:[curve[300]],6:[curve[400]]})
        curves(b,(-.48,12.48,.25,4),{0:histories[8],1:histories[12],2:histories[16],
               3:[(0,1)]},"y")
        for group in children(b,"line2d")[:3]:
            marks = group.findall(".//{*}use")
            assert len(marks)==12
            for mark,(x,y) in zip(marks,points(group)[1:]):
                assert abs(float(mark.get("x"))-x)<.00003
                assert abs(float(mark.get("y"))-y)<.00003
        svg = (HERE/"exchange-envelope.svg").read_text("utf8")
        for text in ("Maximum gain in one exchange","Maximum gain after repeated exchanges",
                     "Measurement budget","One-step gain","Exchange count","Cumulative gain",
                     "0.75","Budget 8","Budget 12","Budget 16"):
            assert caption(110, text) in svg, text

    exchange_bounds()

    def optimal_relaxation():
        from decimal import Decimal as D, localcontext
        columns = ("budget","relaxation","optimal_gain","quarter_gain")
        table = rows(HERE/"optimal-exchange.csv")
        assert tuple(table[0])==columns and len(table)==603
        with localcontext() as ctx:
            ctx.prec = 80
            transition = (D(5).sqrt()-1)**2
            tie = 18-2*D(41).sqrt()
            samples = [D(i*i)/625 for i in range(26)]+[D(i)/25 for i in range(26,601)]
            samples = sorted(samples+[transition,tie])
            ratio = (D(5).sqrt()-1)/2
            half = D(".5")
            opts,best,quarter = [],[],[]
            for rec,B in zip(table,samples):
                def gain(w):
                    # Evaluate in the shift coordinate, with the right limit at zero.
                    if not w:
                        return D(1)
                    t = 1/w-2
                    if B<=1:
                        return (t+B.sqrt())/(t+2)
                    return ((4*t*(t+1)+B).sqrt()-t)/(t+2)

                z,w,m,f = (D(rec[name]) for name in columns)
                assert z==D(format(B,".28g")) and 0<w<=half
                assert (w==half)==(B<=transition)
                assert f==D(format(gain(D(".25")),".28g"))
                assert m==D(format(gain(w),".28g")) and 0<=m<1
                assert (m==f if B==tie else m<f)
                # A golden-section search does not use the stationary equation.
                left,right = D(0),half
                x,y = right-ratio*half,ratio*half
                fx,fy = gain(x),gain(y)
                for _ in range(145):
                    if fx<fy:
                        right,y,fy = y,x,fx
                        x = right-ratio*(right-left)
                        fx = gain(x)
                    else:
                        left,x,fx = x,y,fy
                        y = left+ratio*(right-left)
                        fy = gain(y)
                assert right-left<D("1e-29")
                assert left-D("1e-27")<w<right+D("1e-27")
                assert abs(min(fx,fy,gain(half),gain(0))-m)<D("1e-27")
                opts.append((float(B),float(w)))
                best.append((float(B),float(m)))
                quarter.append((float(B),float(f)))
            knot = samples.index(transition)
            cross = samples.index(tie)
            j = samples.index(12)
            assert opts[cross][1]==.25 and best[cross]==quarter[cross]
            assert quarter[j]==(12,1)
        a,b = panels("optimal-exchange")
        assert [len(children(ax,"line2d")) for ax in (a,b)]==[5,4]
        curves(a,(-.65,24.65,0,.56),{0:opts,1:[(z,.25) for z,_ in opts],
               2:[opts[j]],3:[(12,.25)],4:[opts[knot]]})
        curves(b,(-.65,24.65,-.055,1.35),{0:best,1:quarter,2:[best[j]],3:[quarter[j]]})
        svg = (HERE/"optimal-exchange.svg").read_text("utf8")
        for text in ("Relaxation by budget","Minimum and quarter-step gains",
                     "Measurement budget","Relaxation parameter","One-step gain",
                     f"{opts[knot][0]:.5f}",f"{opts[j][1]:.5f}",f"{best[j][1]:.5f}",
                     "Optimal relaxation","Quarter step"):
            assert caption(111, text) in svg, text

    optimal_relaxation()

    print(f"Reconciled {checked} SVG samples, 64 matrix cells, 36 mesh cells and 3,362 link cells.")


def pages():
    import pymupdf
    with pymupdf.open(HERE/"scaling.pdf") as doc:
        assert len(doc) == len(PANELS)
        for page in doc:
            assert not page.get_images()
            fonts = page.get_fonts()
            assert fonts and all(("TimesNewRomanPS" in f[3] or "STIXGeneral" in f[3])
                                 and doc.extract_font(f[0])[3] for f in fonts)
            spans = [s for b in page.get_text("dict")["blocks"] for l in b["lines"] for s in l["spans"]]
            assert all("TimesNewRomanPS" in s["font"] or
                       (s["font"] == "STIXGeneral-BoldItalic" and abs(s["size"]-24.8) < .01) or
                       (page.number == 6 and s["font"] in {"STIXGeneral-Regular", "STIXGeneral-Italic"}) for s in spans)
            assert all(s["color"] == 0 and page.rect.contains(s["bbox"]) for s in spans)
            labels = ["(a)", "(b)"] + (["(c)", "(d)"] if page.number == 6 else [])
            for i, letter in enumerate(labels):
                marker, = [s for s in spans if s["text"] == letter]
                assert "Bold" in marker["font"] and abs(marker["size"]-24.8) < .01
                x = 246 + 432*(i%2)
                if page.number==4 or (page.number==6 and i<2):
                    x = 216 + 432*(i%2)
                if page.number==37 and i==0:
                    x = 251.5
                if page.number==40 and i==0:
                    x = 258.5
                title, = [s for s in spans if abs(s["origin"][1]-marker["origin"][1]) < .5
                          and s["text"] not in ("(a)", "(b)") and
                          abs((s["bbox"][0]+s["bbox"][2])/2-x) < 2]
                assert "Bold" in title["font"]
                assert marker["bbox"][2]+8 < title["bbox"][0]
    print(f"{len(PANELS)} PDF sheets with embedded Times and STIX fonts and centered panel headings.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf-dir", type=Path)
    parser.add_argument("--plates", action="store_true")
    opt = parser.parse_args()
    sources(opt.pdf_dir)
    check_data()
    check_coordinates()
    if opt.plates:
        from check_planar import scan
        scan()
        pages()
