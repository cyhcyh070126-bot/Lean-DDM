"""Audit text in the numerical SVGs and PDFs without installing any fonts."""
from pathlib import Path
import re
from xml.etree import ElementTree as ET

import pdfplumber

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT / "assets/readme"
FIG = ROOT / "Experiments/Figures"
HREF = "{http://www.w3.org/1999/xlink}href"
FONTS = {"TimesNewRomanPSMT", "TimesNewRomanPS-BoldMT",
         "TimesNewRomanPS-ItalicMT", "TimesNewRomanPS-BoldItalicMT"}
PLATES = {
    FIG / "first_exchange.svg": 2, FIG / "transfer.svg": 2, FIG / "fields.svg": 2,
    **{FIG / (name+".svg"): 4 for name in
       ["learned", "overlap", "projections", "relaxation", "stopping"]},
    ROOT / "Supplements/Atlas/nonlinear.svg": 5,
    ART / "reaction-bounds.svg": 4, ART / "material-catalogue.svg": 2,
    ART / "tube-balance.svg": 2, ART / "tube-section.svg": 5,
    ART / "trace-fields.svg": 8, ART / "trace-loads.svg": 3,
}


def check_svg(path, count):
    parser = ET.XMLParser(target=ET.TreeBuilder(insert_comments=True))
    root = ET.parse(path, parser=parser).getroot()
    width = float(root.get("viewBox").split()[2])
    assert not root.findall(".//{*}text"), path
    # Only two mathematical symbols in these plates need other outlines.
    exceptions = {"nonlinear.svg": "STIXGeneral-Regular-22c6",
                  "relaxation.svg": "STIXGeneral-Regular-22a4"}
    groups = {}
    for container in root.iter():
        if len(container) != 2 or container[0].tag is not ET.Comment:
            continue
        name = container[0].text.strip()
        label = container[1]
        glyphs = [g.get(HREF).removeprefix("#") for g in label.findall(".//{*}use")]
        assert glyphs, (path, name)
        for key in glyphs:
            assert key.rsplit("-", 1)[0] in FONTS or key == exceptions.get(path.name), (path, name, key)
        scale = re.search(r"scale\(([\d.]+)", label.get("transform", ""))
        assert scale, (path, name)
        points = float(scale[1])*100*864/width
        if re.fullmatch(r"\([a-z]\)", name):
            assert all(k.startswith("TimesNewRomanPS-BoldMT-") for k in glyphs)
            assert "".join(chr(int(k.rsplit("-", 1)[1], 16)) for k in glyphs) == name
        groups.setdefault(name, []).append(points)

    letters = sorted(k for k in groups if re.fullmatch(r"\([a-z]\)", k))
    assert letters == [f"({chr(97+i)})" for i in range(count)], (path, letters)
    sizes = {letter: 17 for letter in letters}
    if path.stem == "reaction-bounds":
        sizes.update(dict.fromkeys(["Diffusivity on nonmatching P1 grids", "Trace correction for seed 617",
                                    "Error bounds for five trials", "Repeated queries at updated centers"], 17))
        sizes.update(dict.fromkeys(["Horizontal coordinate", "Trace value", "Squared energy error",
                                    "Compliance width"], 14.5))
        sizes.update(dict.fromkeys(["617", "0.001", "Trial interval", "Corrected upper bound",
                                    "Target FE", "90 digits"], 13.5))
    if path.stem == "material-catalogue":
        sizes.update({"Reference correction": 17, "Conditioned correction": 17,
                      "Material": 13.5, "Pass, certified": 13.5})
    for name, expected in sizes.items():
        value, = groups[name]
        assert abs(value-expected) < .002, (path, name, value)


def check_books():
    pages = 0
    for name, n in [("reaction-bounds", 1), ("material-catalogue", 1),
                    ("solver-figures", 7), ("poisson-figures", 8)]:
        with pdfplumber.open(ART / (name+".pdf")) as doc:
            assert len(doc.pages) == n
            for page in doc.pages:
                assert page.chars
                for c in page.chars:
                    font = c["fontname"].split("+")[-1]
                    if font == "STIXGeneral-Regular" and c["text"] == "∇":
                        continue
                    assert font in FONTS, (name, page.page_number, font, c["text"])
                pages += 1
    return pages


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for path, count in PLATES.items():
        check_svg(path, count)
    print(f"Checked {len(PLATES)} SVGs, {sum(PLATES.values())} panel labels and {check_books()} PDF pages.")
