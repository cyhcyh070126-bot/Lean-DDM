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
PANELS = ["envelope", "patches", "saddle", "conductance", "blocks", "price", "deluxe", "links", "gap"]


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
    assert len(entries) == 52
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
    assert len(editions) == len(set(editions.values())) == 45
    if folder:
        import pymupdf
        available = {digest(p):p for p in folder.glob("*.pdf")}
        for row in entries:
            p = available[row["sha256"]]
            with pymupdf.open(p) as doc:
                text = doc[int(row["pdf_page"])-1].get_text()
                assert normalize(row["marker"]) in normalize(text), p
        print("Matched 45 PDF digests and all 52 page markers.")
    else:
        print("Checked 45 edition records and 52 links without fetching PDFs.")


def check_data():
    expected = {"scaling.pdf", "scaling.py", "draw_scaling.py",
                "corrections.csv", "penalty.csv", "contrast.csv", "parity.csv", "patches.csv", "links.csv", "gap.csv",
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
    print("Nine vector plates, seven tables and both generators checked.")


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

    def curves(ax, limits, xy, logs=""):
        nonlocal checked
        corners = points(children(ax, "patch")[0])
        x, y = zip(*corners)
        x0, x1, y0, y1 = limits

        def scale(t, a, b, code):
            return log(t/a)/log(b/a) if code in logs else (t-a)/(b-a)

        for index, values in xy.items():
            group = children(ax, "line2d")[index]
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
    print("Nine PDF sheets with embedded Times and STIX fonts and centered panel headings.")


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
