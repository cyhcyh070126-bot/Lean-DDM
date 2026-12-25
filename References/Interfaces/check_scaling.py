"""Audit the scalar BDDC plates, experiment rows, source editions and page markers."""
import argparse
import csv
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import re
import unicodedata
from xml.etree import ElementTree as ET

HERE = Path(__file__).resolve().parent
PANELS = ["envelope", "patches", "saddle", "conductance", "blocks", "price", "deluxe", "links", "gap", "bounded", "excess", "layer", "finite", "phase", "primal", "fan", "mixed", "sharp", "contact", "tilt", "blocktest"]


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
    assert len(entries) == 93
    assert len({(r["url"],r["pdf_page"],r["marker"]) for r in entries}) == len(entries)
    for row in entries:
        url, page, marker = row["url"], int(row["pdf_page"]), row["marker"]
        assert page > 0 and re.fullmatch("[0-9a-f]{64}", row["sha256"])
        assert editions.setdefault(url, row["sha256"]) == row["sha256"]
        label = f'{row["authors"]} ({row["year"]}), {marker}'
        assert article.count(f'[{label}]({url}#page={page})') == 1, row
        if url.startswith("https://arxiv.org/"):
            code, v = url.split("/")[-1].split("v")
            assert code == row["document"]
            assert "v"+v in abstracts[code]["cited_versions"].split()
    assert len(editions) == len(set(editions.values())) == 69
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
                *(name+".svg" for name in PANELS)}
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
    print("Twenty-one vector plates, nineteen tables and both generators checked.")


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
        assert abs((x0+x1)/2-tx-3.625) < .02 and abs(ty-(y0+y1)/2-3.48) < .02
        boxes[i] = [(r+dx,n+dy) for dx,dy in
                    ((-.475,-.475),(.475,-.475),(.475,.475),(-.475,.475))]
    boxes[37] = [(.52,2.52),(3.48,2.52),(3.48,3.48),(.52,3.48),(.52,2.52)]
    curves(b,(.45,8.55,.45,8.55),boxes,family="patch")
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
                       (page.number == 6 and "STIXGeneral" in s["font"]) for s in spans)
            assert all(s["color"] == 0 and page.rect.contains(s["bbox"]) for s in spans)
            labels = ["(a)", "(b)"] + (["(c)", "(d)"] if page.number == 6 else [])
            for i, letter in enumerate(labels):
                marker, = [s for s in spans if s["text"] == letter]
                assert "Bold" in marker["font"] and abs(marker["size"]-17) < .01
                x = (0.084 + 0.501*(i%2) + .385/2)*page.rect.width
                title, = [s for s in spans if abs(s["origin"][1]-marker["origin"][1]) < .5
                          and s["text"] not in ("(a)", "(b)") and
                          abs((s["bbox"][0]+s["bbox"][2])/2-x) < 2]
                assert "Bold" in title["font"]
                assert marker["bbox"][2]+8 < title["bbox"][0]
    print("Twenty-one PDF sheets with embedded Times and STIX fonts and centered panel headings.")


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
        pages()
