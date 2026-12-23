"""Check the release figures and all numerical statements used in the main text."""
from fractions import Fraction as F
from hashlib import sha256
import csv
from pathlib import Path
from xml.etree import ElementTree as ET

from check_selector import check_selectors
from verify import HERE, audit, chain, profiles_by_cut, CUTS, b

NAMES = ("graded","straight","limits","reacting","amplitude","proof","movement")
THRESHOLDS = ("0.050","0.056","0.061","0.070","0.100","0.160")


def run():
    if not __debug__:
        raise SystemExit("Enable assertions")
    check_selectors()
    csvtext, studies = audit((HERE/"witnesses.json").read_bytes())
    from movement import table
    assert table(studies) == (HERE/"movement.csv").read_text(encoding="utf8")
    assert csvtext == (HERE/"gains.csv").read_text(encoding="utf8")
    assert len(csvtext.splitlines()) == 121
    expected = {(0,1):(9, "0.0552041200","0.0552041299"),
                (1,1):(9, "0.04365222","0.04365224"),
                (1,4):(10,"0.02325955","0.02325957"),
                (1,16):(11,"0.00845298","0.00845299")}
    for s,t,L,R,k,rowcuts,bounds in studies:
        low,high = [max(bounds[i][k-b])/t for i in (-1,1)]
        if (s,t) in expected:
            kk,lower,upper = expected.pop((s,t))
            assert k == kk and F(lower) <= low <= high <= F(upper)
        if s == 0:
            assert rowcuts == [10,10,10,10,9,7,7,7,7]
            left,right = [max(map(max,profiles_by_cut(L[i],R[i],rowcuts))) for i in (-1,1)]
            assert F("0.0468281172") <= left <= right <= F("0.0468281271")
            assert F("0.1517") < 1-right/low <= 1-left/high < F("0.1518")
            for tol,accepted in zip(map(F,THRESHOLDS),[[],[9],[9,10],list(range(9,13)),
                                                       list(range(7,13)),list(range(4,13))],strict=True):
                for sign in (-1,1):
                    assert [m for m in CUTS if max(bounds[sign][m-b]) <= tol] == accepted
    assert not expected
    X,y,v = chain()
    assert X == [0,1,2,3,8,10,12,14,15,16,17,18,19] and y == F(19,2)
    assert [v[i]*256 for i in (4,5,6)] == [27,30,36]
    files = set()
    for line in (HERE/"SHA256SUMS").read_text().splitlines():
        digest,name = line.split()
        raw = (HERE/name).read_bytes()
        if not name.endswith(".pdf"):
            raw = raw.replace(b"\r\n",b"\n")
        assert sha256(raw).hexdigest() == digest, name
        files.add(name)
    for n in NAMES:
        assert n+".svg" in files
        root = ET.parse(HERE/(n+".svg")).getroot()
        assert not any(el.tag.split("}")[-1] in ("image","script","foreignObject") for el in root.iter())
    assert {"draw.py","movement.py","movement.csv","solve.py","verify.py","column_graph.csv","witnesses.json","gains.csv","columns.pdf"} <= files
    print("Seven vector plates, 120 straight and 120 constrained gain intervals, four displayed bounds and six tolerance levels checked")


if __name__ == "__main__":
    run()
