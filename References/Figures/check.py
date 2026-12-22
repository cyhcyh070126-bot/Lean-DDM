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
    return [
        ("increments", [(mass,[1,2],None,(-.03,1.23)),(stiff,[1],None,(.300,.356))]),
        ("transmission", [(robin,[1,2],(.38,8.12),(0,1.62)),(robin,[4,5],(.38,8.12),(0,1.62))]),
        ("sampling", [(powers,[1,2],None,(.52,1.56)),(dirs,[1,2],(-1,91),(.72,1.78))])]


def vectors(plates):
    total = 0
    for name, panels in plates:
        path = HERE/(name+".svg")
        check_svg(path,2)
        root = ET.parse(path).getroot()
        _,_,width,height = map(float,root.get("viewBox").split())
        close(width,864)
        for j,(rows,cols,bounds,ylim) in enumerate(panels):
            ax = root.find(".//{*}g[@id='axes_"+str(j+1)+"']")
            paths = [p.get("d").split() for p in ax.findall(".//{*}path")
                     if p.get("clip-path") and len(p.get("d").split())>7]
            assert len(paths)==len(cols)
            for pts,col in zip(paths,cols):
                assert len(pts)==3*len(rows)
                for i,r in enumerate(rows):
                    cmd,x,y = pts[i*3:i*3+3]
                    assert cmd==("M" if i==0 else "L")
                    if bounds:
                        u=(r[0]-bounds[0])/(bounds[1]-bounds[0])
                    else:
                        u=(math.log(r[0]/rows[0][0])/math.log(rows[-1][0]/rows[0][0])+.05)/1.1
                    v=(r[col]-ylim[0])/(ylim[1]-ylim[0])
                    close(float(x),width*(.086+.502*j+.384*u),1e-6)
                    close(float(y),height*(1-.279-.57*v),1e-6)
                    total+=1
    print("Verified",total,"vector vertices in three SVGs")


def pdf():
    with pdfplumber.open(HERE/"examples.pdf") as book:
        assert len(book.pages)==3
        for i, page in enumerate(book.pages):
            assert not page.images
            colors = Counter()
            for ch in page.chars:
                font = ch["fontname"].split("+")[-1]
                assert font in ("TimesNewRomanPSMT","TimesNewRomanPS-BoldMT")
                x,y = ch["x0"],ch["top"]
                assert 0 <= x <= ch["x1"] <= page.width and 0 <= y <= ch["bottom"] <= page.height
                if y < 38:
                    assert font.endswith("BoldMT")
                    close(ch["size"],17)
                elif ch["upright"]:
                    assert round(ch["size"],1) in {12.5,13.5}
                shade = ch["non_stroking_color"]
                if isinstance(shade,(int,float)):
                    shade=(shade,)
                if any(shade):
                    assert y>38 and font.endswith("BoldMT")
                    colors["".join(f"{round(255*x):02x}" for x in shade)] += 1
            assert set(colors)==[{"006e6a"},{"006e6a","b5440d"},set()][i]
            axes=ticks=0
            for s in page.lines:
                length=max(s["width"],s["height"])
                if s["linewidth"]==1 and (length>200 or abs(length-4)<1e-6):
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
    vectors(data())
    pdf()
    print("Checked all five tables, embedded fonts, panel letters and text colors")
