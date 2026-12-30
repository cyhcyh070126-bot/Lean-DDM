"""Check all computed rows, the actual vector coordinates and the publication type."""
from collections import Counter
import csv
from hashlib import sha256
import math
from pathlib import Path
import sys
from xml.etree import ElementTree as ET

import pdfplumber

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "Visualization"))
from check_typography import check_svg


def read(name, count):
    with (HERE / (name + ".csv")).open(encoding="utf-8") as f:
        rows = list(csv.reader(f))[1:]
    assert len(rows) == count
    return [list(map(float, r)) for r in rows]


def close(x, y, eps=2e-11):
    assert math.isfinite(x) and abs(x-y) < eps, (x, y)


def check_cuts():
    from fractions import Fraction as Q
    sys.path.insert(0, str(HERE.parent))
    import check_stencil
    measured = {}
    assert check_stencil.verify(measured) == (220, 715, 6578)
    table = read("cuts", 715)
    groups = {}
    for row in table:
        m, L, a, b = key = tuple(map(int, row[:4]))
        assert tuple(row[:4]) == key and len(row) == 8
        left, right, q = measured.pop(key)
        value = max(left, right)
        for x, y in zip(row[4:], (left, right, q, value), strict=True):
            close(x, float(y))
        assert value == q*max(Q(m,b), Q(L-1-m,L-a))
        groups.setdefault((L,a,b), {})[m] = value
    assert not measured and len(groups) == 220
    ratios = []
    for (L,a,b), values in groups.items():
        x = Q(b*(L-1), L-a+b)
        best = min(values.values())
        assert b <= x <= a-1
        assert best == min(values[math.floor(x)], values[math.ceil(x)])
        central = min(values[(a+b-1)//2], values[(a+b)//2])
        ratios.append(central / best)
    assert sum(r > 1 for r in ratios) == 60 and max(ratios) == Q(9,5)
    panels = []
    for b in (2, 1):
        block = [r for r in table if r[1:4] == [12, b+6, b]]
        assert [r[0] for r in block] == list(range(b,b+6))
        assert [i for i,r in enumerate(block) if r[7] == min(s[7] for s in block)] == [b-1,b]
        panels.append((block,[6,4,5],(b-.25,b+5.25),(0,.42)))
    return panels


def data():
    mass, stiff = read("trace", 13), read("penalty", 181)
    for i,(n,a,b) in enumerate(mass):
        assert n == 2**i and a == 1
        close(3*n*b*b,4)
    # Smallest root in (.30, cap) of the characteristic factor. Its
    # derivative is negative here for every nonnegative penalty.
    for i,(k,t,cap) in enumerate(stiff):
        close(k/10**(-3+i/30),1)
        close(3*(4-cap)**2,40)
        assert .30 < t < cap < .35 and (i == 0 or t > stiff[i-1][1])
        a = t**4-16*t**3+80*t*t-128*t+32
        b = -6*t**3+72*t*t-208*t+64
        close((a+k*b)/(1+k),0,3e-10)
    close(stiff[90][1],.33369072750506)
    robin = read("transmission",301)
    for i,(p,u,v,w,r,s,t) in enumerate(robin):
        close(p,(20+i)/40)
        close(u*(p+1)**2,(p-1)**2)
        close(v*(p+16)**2,(p-16)**2)
        close(math.sqrt(r)-math.sqrt(u),4/9)
        close(s,v)
        close(w,max(u,v))
        close(t,max(r,s))
    for col,p,y in [(3,4,9/25),(6,2,49/81)]:
        best = min(robin, key=lambda row:row[col])
        assert best[0] == p
        close(best[col],y)
    close(robin[140][-1],(47/45)**2)
    powers = read("powers",128)
    vals = []
    for i,(n,r,w,lim) in enumerate(powers):
        assert n == i+1 and lim == .6
        # T^n = .6^n [[1, 2n],[0, 1]]. Its largest singular value is known.
        v = .6 * math.exp(math.asinh(n)/n)
        vals.append(v)
        close(r,v)
        close(w, math.fsum(a*math.exp(a) for a in vals)/math.fsum(map(math.exp,vals)))
    dirs = read("directions",181)
    for i,(deg,y,upper,true) in enumerate(dirs):
        assert deg == i/2 and true == 1.2
        close(y,1.2*math.cos(math.radians(min(deg,90-deg))))
        close(upper**2,2*y*y)
        assert true <= upper+1e-14
    assert dirs[90][1] < 1 < dirs[90][3]
    sites, half = read("sites",6), read("halvings",6)
    for i, (j,e,u,v) in enumerate(sites):
        assert j == i and e == [0,.5,1,1,.5,0][i]
        close(4*u,e)
        close(16*v,e)
    for i,(n,y,pair) in enumerate(half):
        assert n == i
        close(y,2*i)
        close(pair,4*i)
    # The local inverse has diagonal 100/91 and off-diagonal 30/91.
    # Every entry of each update is nonnegative, so apply it to the
    # all-ones vector to obtain the infinity norm by row sums.
    three, bound = read("three_sites",101),read("row_bound",81)
    for i,(e,a,m) in enumerate(three):
        close(200*e,i)
        t = (10*e+3)/7
        r, s = (e+.3)*t, e+.3*t
        close(a,max((1+t)/2,t))
        close(m,max(t,(100*r+30*s)/91,(30*r+100*s)/91))
        if i < len(bound):
            u,y,z = bound[i]
            close(u,e)
            close(y,1-.5*(1-.6-e))
            close(z,.6+e)
            assert a <= y+1e-12 and m <= z+1e-12
        if i == 80:
            close(a,1)
            close(m,1)
        else:
            assert (a<1) == (m<1) == (i<80)
    slopes, gaps = read("slopes",176),read("gaps",101)
    for i,(x,y,z) in enumerate(slopes):
        close(100*x,i-125)
        close(y-x,1)
        close(z-y,x)
    for i,(t,a,b,c) in enumerate(gaps):
        close(200*t,i)
        close(2*a,1+3*t)
        close(b,2*t)
        close(c,0)
    pairs = read("pairing",261)
    for i,(p,x,y,z) in enumerate(pairs):
        close(20*p,i+60)
        close(x*(p+1),abs(p-1))
        close(y*(p+16),abs(p-16))
        close(z*(p+1),abs(p-16))
    for col,star,q in [(2,4,.6),(3,8.5,15/19)]:
        opt = min(pairs,key=lambda r:max(r[1],r[col]))
        assert opt[0]==star
        close(opt[1],q)
        close(opt[col],q)
    close(pairs[20][3],2.4)
    # Independent elimination of the full residual on each of the two local grids.
    from fractions import Fraction
    retained = read("retained",13)
    evol = [[Fraction(int(0 < i < 12)) for i in range(13)]]
    for _ in range(3):
        e = evol[-1]
        f = [2*e[i]-e[i-1]-e[i+1] for i in range(1,12)]
        def green(k, n, rhs):
            return sum(min(k,r)*(n-max(k,r))*v/n for r,v in enumerate(rhs,1))
        evol.append([e[i] - (green(i,8,f[:7]) if i <= 5 else green(i-2,10,f[2:]))
                     for i in range(13)])
    for i,(j,x,y,u,v) in enumerate(retained):
        assert j == i
        for observed, expected in zip((x,y,u,v),(evol[0][i],10*evol[2][i],evol[1][i],10*evol[3][i])):
            close(observed, float(expected))
        close(u,v)
        if i in [2,8]:
            close(x,y)
    close(retained[5][2],2.5)
    return [
        ("increments", [(mass,[1,2],None,(-.03,1.23)),(stiff,[1],None,(.300,.356))]),
        ("transmission", [(robin,[1,2],(.38,8.12),(0,1.62)),(robin,[4,5],(.38,8.12),(0,1.62))]),
        ("sampling", [(powers,[1,2],None,(.52,1.56)),(dirs,[1,2],(-1,91),(.72,1.78))]),
        ("parallel",[(sites,[1,2,3],(-.12,5.12),(-.055,1.07)),(half,[1,2],(-.1,5.1),(-.6,21))]),
        ("weighted",[(three,[(bound,i),i],(-.008,.508),(.35,1.37)) for i in [1,2]]),
        ("newton",[(slopes,[1,2],(-1.25,.5),(-1.62,2.15)),
                   (gaps,[1,2,3],(-.008,.508),(-.045,1.32))]),
        ("unpaired",[(pairs,[1,2],(2.82,16.18),(-.027,1.09)),
                     (pairs,[1,3],(2.82,16.18),(-.093,3.51))]),
        ("retained",[(retained,cols,(-.38,12.38),(-.1,2.74)) for cols in ([1,2],[3,4])]),
        ("cuts",check_cuts())]


def marked(name, panel, ax, traces):
    # (plotted series, sample index). Exclude legend symbols.
    picks = {
        ("increments",1): [(0,90)],
        ("transmission",0): [(0,140)],
        ("transmission",1): [(0,60),(0,140)],
        ("sampling",1): [(0,90)],
        ("weighted",0): [(1,80)], ("weighted",1): [(1,80)],
        ("newton",0): [(0,25),(1,75),(0,125)],
        ("unpaired",0): [(0,20)],
        ("unpaired",1): [(0,110),(1,20)],
        ("cuts",0): [(2,1),(1,2)], ("cuts",1): [(2,0),(1,1)]}
    coords = [(float(n.get("x")), float(n.get("y"))) for g in ax.findall(".//{*}g")
              if g.get("id","").startswith("PathCollection_") for n in g.findall(".//{*}use")]
    selected = picks.get((name,panel),[])
    assert len(coords)==len(selected), (name,panel,coords)
    for (x,y),(line,idx) in zip(coords,selected,strict=True):
        sx,sy=traces[line][idx]
        close(x,sx,1.1e-6)
        close(y,sy,1.1e-6)
    return len(coords)


def pdf_paths(name, page, traces):
    lines = [c["pts"] for c in page.curves if c["width"] > 200 and len(c["pts"]) >= 6]
    assert len(lines)==len(traces), (name,len(lines),len(traces))
    for path, points in zip(lines,traces,strict=True):
        for (x,y),(u,v) in zip(path,points,strict=True):
            close(x,u,1.1e-6)
            close(y,v,1.1e-6)


def vectors(plates, book):
    total = highlights = 0
    for (name, panels), page in zip(plates,book.pages,strict=True):
        traces = []
        path = HERE/(name+".svg")
        check_svg(path,2)
        root = ET.parse(path).getroot()
        _,_,width,height = map(float,root.get("viewBox").split())
        close(width,864)
        for j,(rows,cols,bounds,ylim) in enumerate(panels):
            left, span = ((81,327) if name=="newton" and not j else (90,312))
            left += j*432
            ax = root.find(".//{*}g[@id='axes_"+str(j+1)+"']")
            paths = [p.get("d").split() for p in ax.findall(".//{*}path")
                     if p.get("clip-path") and len(p.get("d").split())>7]
            assert len(paths)==len(cols)
            if name == "cuts":
                from fractions import Fraction
                guide = ax.find(".//{*}g[@id='crossing-"+str(2-j)+"']/{*}path")
                cmd,x,y,line,x2,y2 = guide.get("d").split()
                assert (cmd,line)==("M","L")
                cross = Fraction(11,3) if j==0 else Fraction(11,6)
                pos = left+span*(float(cross)-bounds[0])/(bounds[1]-bounds[0])
                close(float(x),pos,1e-6)
                close(float(x2),pos,1e-6)
                close(abs(float(y2)-float(y)),239,1e-6)
                assert any(abs(t["x0"]-pos)<1e-6 and abs(t["height"]-239)<1e-6
                           for t in page.lines)
            offset = len(traces)
            for pts,col in zip(paths,cols):
                points = []
                traces.append(points)
                series,col = col if isinstance(col,tuple) else (rows,col)
                assert len(pts)==3*len(series), (name, j, col, len(pts), len(series))
                for i,r in enumerate(series):
                    cmd,x,y = pts[i*3:i*3+3]
                    assert cmd==("M" if i==0 else "L")
                    if bounds:
                        u=(r[0]-bounds[0])/(bounds[1]-bounds[0])
                    else:
                        u=(math.log(r[0]/rows[0][0])/math.log(rows[-1][0]/rows[0][0])+.05)/1.1
                    v=(r[col]-ylim[0])/(ylim[1]-ylim[0])
                    assert 0 <= u <= 1 and 0 <= v <= 1, (name,j,i,u,v)
                    close(float(x),left+span*u,1e-6)
                    close(float(y),55+239*(1-v),1e-6)
                    points.append((float(x),float(y)))
                    total+=1
            highlights+=marked(name,j,ax,traces[offset:])
        pdf_paths(name,page,traces)
    print("Verified",total,"vertices in both formats and", highlights, "highlight markers in SVG")


def pdf():
    with pdfplumber.open(HERE/"examples.pdf") as book:
        assert len(book.pages)==9
        for i, page in enumerate(book.pages):
            assert not page.images
            colors = Counter()
            letters = [[], []]
            for ch in page.chars:
                font = ch["fontname"].split("+")[-1]
                assert font in ("TimesNewRomanPSMT","TimesNewRomanPS-BoldMT",
                                "STIXGeneral-BoldItalic","STIXGeneral-Bold","STIXGeneral-Regular")
                x,y = ch["x0"],ch["top"]
                assert 0 <= x <= ch["x1"] <= page.width and 0 <= y <= ch["bottom"] <= page.height
                if y < 38:
                    col = int(x >= page.width/2)
                    assert font == "TimesNewRomanPS-BoldMT"
                    if x < 45 + 432*col:
                        letters[col].append(ch["text"])
                    close(ch["size"],24.8)
                elif ch["upright"]:
                    assert round(ch["size"],1) in {17.7,18.2,24.8}
                shade = ch["non_stroking_color"]
                if isinstance(shade,(int,float)):
                    shade=(shade,)
                if any(shade):
                    assert y>38 and (font.endswith("BoldMT") or font == "STIXGeneral-BoldItalic")
                    colors["".join(f"{round(255*x):02x}" for x in shade)] += 1
            assert set(colors)==[{"006e6a"},{"006e6a","b5440d"},set(),set(),
                                    {"006e6a"},{"006e6a"},{"006e6a","b5440d"},set(),set()][i]
            assert ["".join(chars) for chars in letters] == ["(a)", "(b)"]
            axes=ticks=0
            for s in page.lines:
                length=max(s["width"],s["height"])
                if ((s["linewidth"]==1.2 and length>200) or
                    (s["linewidth"]==1.1 and abs(length-4)<1e-6)):
                    axes+=int(length>200)
                    ticks+=int(length<10)
                    assert s["stroking_color"] in (0.0,(0.0,0.0,0.0))
            assert axes==4 and ticks>=20


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    for line in (HERE/"SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest,filename = line.split()
        assert sha256((HERE/filename).read_bytes()).hexdigest()==digest, filename
    with pdfplumber.open(HERE/"examples.pdf") as book:
        vectors(data(),book)
    pdf()
    print("Checked all fourteen tables, embedded fonts, panel letters and text colors")
