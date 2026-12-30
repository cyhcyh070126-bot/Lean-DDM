"""Audit text in the numerical SVGs and PDFs without installing any fonts."""
from collections import Counter, defaultdict
from pathlib import Path
import re
from xml.etree import ElementTree as ET

import pdfplumber

if __package__:
    from .axis_labels import check_project
else:
    from axis_labels import check_project

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT / "docs/figures"
FIG = ROOT / "Experiments/Figures"
HREF = "{http://www.w3.org/1999/xlink}href"
FONTS = {"TimesNewRomanPSMT", "TimesNewRomanPS-BoldMT",
         "TimesNewRomanPS-ItalicMT", "TimesNewRomanPS-BoldItalicMT"}
PLATES = {
    ART / "reaction-check.svg": 2,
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
    # Standalone mathematical labels use the embedded STIX outlines.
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
            face = key.rsplit("-", 1)[0]
            math = (re.search(r"\$[^$]+\$", name) and
                    face in {"STIXGeneral-Italic", "STIXGeneral-Regular",
                             "STIXGeneral-Bold", "STIXGeneral-BoldItalic"})
            assert face in FONTS or math or key == exceptions.get(path.name), (path, name, key)
        scale = re.search(r"scale\(([\d.]+)", label.get("transform", ""))
        assert scale, (path, name)
        points = float(scale[1])*100
        if re.fullmatch(r"\([a-z]\)", name):
            assert all(k.startswith("TimesNewRomanPS-BoldMT-") for k in glyphs)
            assert "".join(chr(int(k.rsplit("-", 1)[1], 16)) for k in glyphs) == name
        groups.setdefault(name, []).append(points)

    letters = sorted(k for k in groups if re.fullmatch(r"\([a-z]\)", k))
    assert letters == [f"({chr(97+i)})" for i in range(count)], (path, letters)
    stem = path.stem.removesuffix("-mobile")
    panel = 14.7 if stem in STRIP_TITLES else 24.8
    sizes = {letter: panel for letter in letters}
    if stem == "reaction-check":
        sizes.update({"Direct prediction": panel, "With FE fallback": panel,
                      "Displacement update": 18.2, "FE force imbalance": 18.2,
                      "First FE correction": 17.7, "5.45%": 17.7})
    if stem == "reaction-bounds":
        sizes.update(dict.fromkeys(["Nonmatching grids", "Trace correction",
                                    "Five trial bounds", "Updated centers"], panel))
        sizes.update(dict.fromkeys([r"$\mathbfit{x}$", r"$\mathbfit{t}$", "Squared energy error",
                                    "Compliance width"], 24.8))
        sizes.update(dict.fromkeys(["617", "0.001", "Trial interval", "Corrected upper bound",
                                    "Target FE", "90 digits"], 18.2))
    if stem == "material-catalogue":
        sizes.update({"Reference correction": panel, "Conditioned correction": panel,
                      "Material": 18.2, "Pass, certified": 18.2})
    for name, expected in sizes.items():
        copies = 2 if name == "Material" else 1
        assert len(groups[name]) == copies and all(abs(v-expected) < .002 for v in groups[name]), (path, name, groups[name])


# Per-figure counts make an accidental all-black export fail, too. These
# colors are allowed only on tagged annotations, never on ticks or headings.
DATA_INK = {
    FIG / "first_exchange.svg": {"#006e89": 3, "#b34821": 2, "#654176": 1, "#5b447f": 1},
    FIG / "projections.svg": {"#763e86": 1, "#2858a2": 1, "#006f69": 1},
    FIG / "relaxation.svg": {"#ba4a17": 1, "#006f69": 1, "#763e86": 1},
    FIG / "stopping.svg": {"#763e86": 1, "#006f69": 1},
    ROOT / "Supplements/Interfaces/visibility.svg": {"#2b65a1": 2},
    ROOT / "Supplements/Refinement/effort.svg": {"#315c9b": 5},
    ROOT / "Supplements/Refinement/strips.svg": {"#b4411d": 1},
    ART / "reaction-check.svg": {"#ab4216": 2, "#17668b": 1},
    ART / "tube-balance.svg": {"#b54611": 3},
    ART / "tube-section.svg": {"#255a9b": 1, "#b54611": 1},
    ART / "material-catalogue.svg": {"#084f50": 115, "#623a0c": 81},
}


SCALING_PLATES = {ROOT / "References/Interfaces" / (stem+".svg") for stem in
                  ("blocks", "blocktest", "bounded", "conductance", "contact", "deluxe", "envelope", "excess", "fan", "finite", "gap", "layer", "links", "mixed", "patches", "phase", "price", "primal", "saddle", "sharp", "tilt",
                   "retention", "allocation", "direction", "frontier", "switches", "corners", "step", "passive", "allowance", "nested", "oblique", "spectral", "spectral_cap", "completion", "gainwindow",
                   "switching", "optimal-probes", "exchange-envelope", "optimal-exchange", "probe-chord",
                   "weighted-switch", "varied-exchanges", "redundant-frame")}


STRIP_TITLES = {
    "strip-field": ("Mesh and shear moduli", "Absolute error", "Global solution", "Fourth iterate"),
    "strip-trace": ("Trace displacement", "Force balance"),
    "strip-order": ("Left receiver", "Right receiver"),
}


def check_strip_panels(path, headings):
    """Compare the individual PDF headings with the axes in the companion SVG."""
    import fitz
    count = len(headings)
    check_svg(path, count)
    check_ink(path)
    xml = ET.parse(path).getroot()
    mobile = path.stem.endswith("-mobile")
    width = float(xml.get("viewBox").split()[2])
    assert abs(width-(90 if mobile else 180)*72/25.4) < .01
    size = 14.7
    rects = sorted({tuple(float(node.get(k)) for k in ("y", "x", "width"))
                    for node in xml.findall(".//{*}clipPath/{*}rect") if float(node.get("height")) > 14})
    assert len(rects) == count, path
    parser = ET.XMLParser(target=ET.TreeBuilder(insert_comments=True))
    svg = ET.parse(path, parser=parser).getroot()
    heading_labels = []
    for group in svg.iter():
        if len(group) != 2 or group[0].tag is not ET.Comment:
            continue
        uses = group[1].findall(".//{*}use")
        if group[0].text.strip() in headings or re.fullmatch(r"\([a-z]\)", group[0].text.strip()):
            assert all("TimesNewRomanPS-BoldMT" in u.get(HREF) for u in uses)
            scale = float(re.search(r"scale\(([\d.]+)", group[1].get("transform"))[1])
            assert abs(scale*100-size) < .001
            heading_labels.append(group[0].text.strip())
    assert heading_labels == [s for i, title in enumerate(headings)
                               for s in (f"({chr(97+i)})", title)]
    if mobile:
        roles = {"matplotlib.axis_": 14.7, "xtick_": 10.75, "ytick_": 10.75, "legend_": 10.75}
        for group in xml.iter():
            role = next((k for k in roles if group.get("id", "").startswith(k)), None)
            if role:
                for label in group:
                    if label.get("id", "").startswith("text_"):
                        scale = float(re.search(r"scale\(([\d.]+)", label[-1].get("transform"))[1])
                        assert abs(100*scale-roles[role]) < .002, (path, role)
    with fitz.open(path.with_suffix(".pdf")) as doc:
        page = doc[0]
        assert len(doc) == 1 and not page.get_images() and abs(page.rect.width-width) < .01
        assert all(doc.extract_font(face[0])[3] for face in page.get_fonts())
        spans = [s for b in page.get_text("dict")["blocks"] for line in b.get("lines", [])
                 for s in line["spans"]]
        assert spans and all(s["color"] == 0 for s in spans), path
        bold = [s for s in spans if "Bold" in s["font"] and s["text"] in heading_labels]
        assert [s["text"] for s in bold] == heading_labels
        for (y, x, w), label, heading in zip(rects, bold[::2], bold[1::2], strict=True):
            assert abs(label["size"]-size) < .002 and abs(heading["size"]-size) < .002
            assert abs(label["origin"][1]-heading["origin"][1]) < .01
            assert abs(y-heading["origin"][1]-4.4*72/25.4) < .01
            assert label["bbox"][2]+6 < min(x, heading["bbox"][0])
            assert abs(sum(heading["bbox"][::2])/2-x-w/2) < .6, (path, heading)
    return count


def check_theory_panels():
    """Check letter, heading and ink independently in each theory comparison."""
    n = 0
    for folder in ["Columns", "Figures", "Interfaces"]:
        for path in sorted((ROOT / "References" / folder).glob("*.svg")):
            if path.name in ("weighted_proof.svg", "cut_proof.svg"):
                continue
            strip = path.stem.removesuffix("-mobile")
            if strip in STRIP_TITLES:
                n += check_strip_panels(path, STRIP_TITLES[strip])
                continue
            expected = 3 if path.name in ("reacting.svg", "proof.svg") else 2
            if path.name == "deluxe.svg":
                expected = 4
            check_svg(path, expected)
            parser = ET.XMLParser(target=ET.TreeBuilder(insert_comments=True))
            root = ET.parse(path, parser=parser).getroot()
            top = []
            for group in root.iter():
                if len(group) != 2 or group[0].tag is not ET.Comment:
                    continue
                trans = group[1].get("transform", "")
                match = re.search(r"translate\(([\d.]+) ([\d.]+)\) scale\(([\d.]+)", trans)
                if not match:
                    continue
                y0 = float(match[2])
                if y0 > 40 and not (expected == 4 and 270 <= y0 <= 280):
                    continue
                x, y, scale = map(float, match.groups())
                title = group[0].text.strip()
                letter = bool(re.fullmatch(r"\([a-z]\)", title))
                font = "TimesNewRomanPS-BoldMT"
                assert abs(scale-.248) < 1e-5, (path, title, scale)
                assert group[1].get("style", "") in ("", "fill: #000000"), (path, title)
                glyphs = group[1].findall(".//{*}use")
                assert glyphs and all(g.get(HREF).startswith("#"+font+"-") for g in glyphs), (path, title)
                top.append((x, y, letter))
            assert len(top) == 2*expected, (path, top)
            top.sort(key=lambda row: (row[1] > 100, row[0]))
            for (x, y, letter), (u, v, heading) in zip(top[::2], top[1::2]):
                assert letter and not heading and u-x > 24 and abs(y-v) < 1, (path, top)
            n += expected
    print("Verified separate letters and heading weights on", n, "theory panels.")


def check_axis_sizes():
    """Measure actual glyph outlines in every full-width Matplotlib SVG."""
    counts = Counter()
    plates = 0
    roles = {"matplotlib.axis_": 24.8, "xtick_": 18.2, "ytick_": 18.2, "legend_": 18.2}
    for directory in ("References", "Experiments", "Supplements", "docs/figures"):
        for path in sorted((ROOT / directory).rglob("*.svg")):
            # Native exports and stacked mobile SVGs preserve the type sizes in points.
            if b"matplotlib.axis_" not in path.read_bytes():
                continue
            root = ET.parse(path).getroot()
            width = float(root.get("viewBox").split()[2])
            plates += 1
            for parent in root.iter():
                role = next((r for r in roles if parent.get("id", "").startswith(r)), None)
                if not role:
                    continue
                for group in parent:
                    if not group.get("id", "").startswith("text_"):
                        continue
                    scale = re.search(r"scale\(([\d.]+)", group[-1].get("transform", ""))
                    assert scale, (path, group.get("id"))
                    points = float(scale[1])*100
                    number = role != "matplotlib.axis_"
                    if ROOT / "References" in path.parents and not path.stem.startswith("strip-"):
                        expected = 18.2 if number else 24.8
                        glyphs = group[-1].findall(".//{*}use")
                        font = ("#TimesNewRomanPSMT-",) if number else (
                            "#TimesNewRomanPS-BoldMT-", "#STIXGeneral-BoldItalic-",
                            "#STIXGeneral-Bold-", "#STIXGeneral-Regular-2f",
                            "#STIXGeneral-Regular-28", "#STIXGeneral-Regular-29")
                        assert glyphs and all(g.get(HREF).startswith(font) for g in glyphs), (path,role)
                        assert group[-1].get("style","") in ("", "fill: #000000"), path
                    elif path.stem.startswith("strip-"):
                        expected = 10.75 if number else 14.7
                    else:
                        expected = roles[role]
                    assert abs(points-expected) < .002, (path, group.get("id"), points)
                    counts[role] += 1
    assert plates >= 47 and counts["matplotlib.axis_"] >= 225 and all(counts[r] for r in roles)
    print(f"Checked type sizes in {plates} plates and {sum(counts.values())} labels.")


def check_ink(path):
    """Read the published vector styles independently of Matplotlib settings."""
    parser = ET.XMLParser(target=ET.TreeBuilder(insert_comments=True))
    root = ET.parse(path, parser=parser).getroot()
    labels = spines = ticks = reverse = 0
    colored = Counter()
    canonical = path.with_name(path.name.replace("-mobile.svg", ".svg"))
    if canonical.stem == "first-exchange":
        canonical = FIG / "first_exchange.svg"
    structural = {child for group in root.iter()
                  if group.get("id", "").startswith(("matplotlib.axis_", "legend_"))
                  for child in group.iter()}
    for group in root.iter():
        name = group.get("id", "")
        if len(group) >= 2 and group[-2].tag is ET.Comment and group[-1].get("transform"):
            # Matplotlib emits no fill attribute for default SVG black.
            style = group[-1].get("style", "")
            cell = canonical == ART / "material-catalogue.svg" and name.endswith("-value")
            data = name.startswith("data-label-") or cell
            if group in structural or re.fullmatch(r"\([a-z]\)", group[-2].text.strip()):
                assert not data and style in ("", "fill: #000000"), (path, name, style)
            if style == "fill: #ffffff":
                reverse += 1
            elif data:
                color = style.removeprefix("fill: ")
                assert color in DATA_INK[canonical], (path, name, color)
                colored[color] += 1
            else:
                assert style in ("", "fill: #000000"), (path, group[-2].text, style)
            labels += 1
        if name.startswith(("xtick_", "ytick_")):
            for mark in group.findall(".//{*}use"):
                style = mark.get("style", "")
                if "stroke:" in style:
                    assert "stroke: #000000" in style, (path, name, style)
                    ticks += 1
        if name.startswith("patch_"):
            for line in group.findall("{*}path"):
                style = line.get("style", "")
                if "fill: none" in style and "stroke-linejoin: miter" in style and "stroke-linecap: square" in style:
                    assert "stroke: #000000" in style, (path, name, style)
                    spines += 1
    assert labels, path
    assert reverse == {"learned.svg": 2, "trace-loads.svg": 12,
                       "material-catalogue.svg": 28}.get(canonical.name, 0), (path, reverse)
    assert colored == DATA_INK.get(canonical, {}), (path, colored)
    return labels, reverse, spines, ticks, sum(colored.values())


def check_palette():
    plots = set(PLATES) | set((ROOT / "Supplements").glob("*/*.svg"))
    for path in PLATES:
        mobile = ART / "first-exchange-mobile.svg" if path.stem == "first_exchange" else path.with_name(path.stem+"-mobile.svg")
        assert mobile.exists(), mobile
        check_svg(mobile, PLATES[path])
        plots.add(mobile)
    counts = [check_ink(path) for path in sorted(plots)]
    labels, reverse, spines, ticks, colored = map(sum, zip(*counts))
    history = ET.parse(ROOT / "Experiments/traces.svg").getroot()
    assert history.find("{*}g").get("fill") == "#000000"
    assert all(t.get("fill", "#000000") == "#000000" for t in history.iterfind(".//{*}text"))
    strokes = [e.get("stroke") for e in history.iterfind(".//{*}path")
               if e.get("d") == "M86 41V445H876" or e.get("d", "").endswith("445v5")]
    assert strokes == ["#000000"]*10
    print(f"Checked ink in {len(plots)} plates and the trace history. "
          f"{labels-reverse-colored} black labels, {colored} colored labels, {reverse} white overlays, "
          f"{spines} spines, {ticks} tick marks.")


def check_text_colors(name, page):
    # Compare the actual PDF text per color. Other pages use black text or
    # embed complete SVG illustrations as paths, checked on their own above.
    visible = defaultdict(str)
    for c in page.chars:
        shade = c["non_stroking_color"]
        if isinstance(shade, (float, int)):
            shade = [shade]
        if set(shade) == {0}:
            continue
        assert len(shade) in (1, 3), (name, shade)
        rgb = list(shade)*3 if len(shade) == 1 else shade
        color = "#" + "".join(f"{round(v*255):02x}" for v in rgb)
        visible[color] += c["text"]
    if name == "material-catalogue":
        assert set(visible) == {"#084f50", "#623a0c", "#ffffff"}
        assert all(value.isdigit() for value in visible.values())
        return
    expected = {
        ("reaction-check", 1): {"#ab4216": "5.45%1.40×10−8", "#17668b": "6.51×10−9"},
        ("poisson-figures", 1): {"#007365": "ΩL", "#772e91": "ΩR"},
        ("poisson-figures", 6): {"#255a9b": "24", "#b54611": "188", "#007365": "m=15"},
    }
    assert visible == expected.get((name, page.page_number), {}), (name, page.page_number, visible)


def check_books():
    pages = 0
    for name, n in [("reaction-check", 1), ("reaction-bounds", 1), ("material-catalogue", 1),
                    ("solver-figures", 7), ("poisson-figures", 8)]:
        with pdfplumber.open(ART / (name+".pdf")) as doc:
            assert len(doc.pages) == n
            for page in doc.pages:
                assert page.chars
                check_text_colors(name, page)
                for c in page.chars:
                    font = c["fontname"].split("+")[-1]
                    if font.startswith("STIXGeneral-"):
                        assert font in {"STIXGeneral-Regular", "STIXGeneral-Italic",
                                        "STIXGeneral-Bold", "STIXGeneral-BoldItalic"}
                        continue
                    assert font in FONTS, (name, page.page_number, font, c["text"])
                pages += 1
    return pages


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    check_project()
    check_axis_sizes()
    check_theory_panels()
    check_palette()
    for path, count in PLATES.items():
        check_svg(path, count)
    print(f"Checked {len(PLATES)} SVGs, {sum(PLATES.values())} panel labels and {check_books()} PDF pages.")
