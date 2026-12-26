"""Stack intact SVG panels for the narrow README layout. No plot is resampled."""
import argparse
from pathlib import Path
from xml.etree import ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT / "docs/figures"

# Each window consists of an input rectangle, destination origin and uniform scale.
# Coordinates are in the original SVG user units. Repeat the material column for
# the second table. Both halves use the original legend and the same units.
LAYOUT = {
    ART / "reaction-check.svg": (
        (864, 360), (432, 660), [
            (0, 0, 432, 309, 0, 0, 1),
            (432, 0, 432, 309, 0, 307, 1),
            (216, 309, 432, 51, 0, 609, 1),
        ]),
    ROOT / "Experiments/Figures/first_exchange.svg": (
        (864, 338.4), (432, 627), [
            (0, 0, 432, 289, 0, 0, 1),
            (432, 0, 432, 289, 0, 286, 1),
            (216, 289, 432, 49, 0, 576, 1),
        ]),
    ART / "reaction-bounds.svg": (
        (864, 630), (432, 1240), [
            (0, 0, 432, 315, 0, 0, 1),
            (432, 0, 432, 315, 0, 308, 1),
            (0, 315, 432, 315, 0, 616, 1),
            (432, 315, 432, 315, 0, 924, 1),
        ]),
    # Keep the two displacement fields together above their shared color bar.
    ART / "tube-section.svg": (
        (784.8, 608.4), (520, 1290), [
            (0, 0, 520, 332, 0, 0, 1),
            (520, 0, 264.8, 332, 122, 342, 1),
            (0, 334, 390, 230, 23, 684, 1.20),
            (392, 334, 392, 230, 11, 963, 1.20),
            (195, 565, 395, 43, 23, 1230, 1.20),
        ]),
    ART / "material-catalogue.svg": (
        (864, 547.2), (472, 1012), [
            (0, 0, 472, 465, 0, 0, 1),
            (0, 0, 81, 465, 0, 472, 1),
            (473.4, 0, 390.6, 465, 81, 472, 1),
            (130, 465, 604, 82, 2, 939, .775),
        ]),
}


# Data panels keep their axes, annotations and legends at the source scale.
# Shared keys sit below the last panel. Split long keys only in the blank
# space between entries, so that a marker always stays with its label.
def two(folder, name, height, end=None, keys=()):
    path = ROOT / "References" / folder / (name + ".svg")
    stop = end or height
    frames = [(0, 0, 432, stop, 0, 0, 1), (432, 0, 432, stop, 0, stop+6, 1)]
    bottom = 2*stop + 6
    for x, y, width, depth, scale in keys:
        frames.append((x, y, width, depth, (432-width*scale)/2, bottom, scale))
        bottom += depth*scale
    LAYOUT[path] = ((864, height), (432, round(bottom+7, 4)), frames)


for stem in ("increments", "parallel", "newton", "sampling", "unpaired"):
    two("Figures", stem, 357.12)
for stem, height in (("refinement", 452.16), ("correction", 421.2), ("weight_detail", 428.4)):
    two("Interfaces", stem, height)
for stem in ("envelope", "conductance", "price"):
    two("Interfaces", stem, 357.12)
two("Interfaces", "links", 534.24)
two("Interfaces", "fan", 397.44, 354, [(141,361,333,28,1), (479,361,244,28,1)])
two("Interfaces", "finite", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "sharp", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "retention", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "allocation", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "direction", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "frontier", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "switches", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "corners", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "step", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "passive", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "allowance", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "nested", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "oblique", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "spectral", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "spectral_cap", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "completion", 489.6, 441, [(216,441,432,48.6,1)])
two("Interfaces", "gainwindow", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "switching", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "optimal-probes", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "exchange-envelope", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "optimal-exchange", 397.44, 354, [(216,354,432,43,1)])
two("Interfaces", "probe-chord", 397.44, 354, [(216,354,432,43,1)])
# Keep the three parameter curves together on one legend row. Trim only
# the gaps between keys so every glyph and marker retains its print scale.
LAYOUT[ROOT / "References/Interfaces/weighted-switch.svg"] = ((864,397.44), (432,783), [
    (0,0,432,354,0,0,1), (432,0,432,354,0,360,1),
    (38,360,131,31,6,714,1), (177,360,144,31,137,714,1), (329,360,146,31,281,714,1),
    (480,360,350,31,41,745,1)])
two("Interfaces", "varied-exchanges", 397.44, 354, [(113,360,381,31,1), (490,360,261,31,1)])
two("Interfaces", "redundant-frame", 397.44, 354, [(182,360,312,31,1), (502,360,177,31,1)])
LAYOUT[ROOT / "References/Interfaces/blocktest.svg"] = ((864,397.44), (432,812), [
    (0,0,432,354,0,0,1), (166,354,326,43,53,354,1),
    (432,0,432,354,0,408,1), (493,354,204,43,114,762,1)])
LAYOUT[ROOT / "References/Interfaces/tilt.svg"] = ((864,397.44), (432,812), [
    (0,0,432,354,0,0,1), (127,354,388,43,22,354,1),
    (432,0,432,354,0,408,1), (516,354,220,43,106,762,1)])
LAYOUT[ROOT / "References/Interfaces/contact.svg"] = ((864,397.44), (432,764), [
    (0,0,427,354,5,0,1), (427,0,432,354,0,360,1), (216,354,432,43,0,714,1)])
LAYOUT[ROOT / "References/Interfaces/mixed.svg"] = ((864,397.44), (432,812), [
    (0,0,432,354,0,0,1), (127,354,335,43,48.5,354,1),
    (432,0,432,354,0,408,1), (463,354,274,43,79,762,1)])
LAYOUT[ROOT / "References/Interfaces/phase.svg"] = ((864,397.44), (432,812), [
    (0,0,432,354,0,0,1), (157,354,287,43,18,354,1), (587,354,117,43,302,354,1),
    (432,0,432,354,0,408,1), (447,354,256,43,88,762,1)])
LAYOUT[ROOT / "References/Interfaces/primal.svg"] = ((864,397.44), (432,841), [
    (0,0,432,354,0,0,1), (85,354,164,43,134,354,1),
    (432,0,432,354,0,408,1), (250,354,264,43,84,762,1), (514,354,266,43,83,791,1)])
LAYOUT[ROOT / "References/Interfaces/bounded.svg"] = ((864,397.44), (432,812), [
    (0,0,432,354,0,0,1), (153,354,416,43,8,354,1),
    (432,0,432,354,0,408,1), (570,354,140,43,146,762,1)])
LAYOUT[ROOT / "References/Interfaces/excess.svg"] = ((864,397.44), (432,812), [
    (0,0,432,354,0,0,1), (33,354,400,43,16,354,1),
    (432,0,432,354,0,408,1), (433,354,400,43,16,762,1)])
LAYOUT[ROOT / "References/Interfaces/layer.svg"] = ((864,397.44), (432,812), [
    (0,0,432,354,0,0,1), (133,354,317,43,16,354,1), (647,354,85,43,333,354,1),
    (432,0,432,354,0,408,1), (350,354,383,43,24.5,762,1)])
LAYOUT[ROOT / "References/Interfaces/gap.svg"] = ((864,397.44), (432,812), [
    (0,0,432,354,0,0,1), (130,354,344,43,44,354,1),
    (432,0,432,354,0,408,1), (480,354,252,43,90,762,1)])
two("Interfaces", "patches", 342.72, 285, [(242, 285, 380, 56, 1)])
two("Interfaces", "saddle", 403.2, 357, [(228, 357, 408, 46, 1)])
LAYOUT[ROOT / "References/Interfaces/deluxe.svg"] = ((864,561.6), (432,1118), [
    (0,0,432,218,0,0,1), (432,0,432,218,0,225,1),
    (0,219,432,300,0,452,1), (432,219,432,300,0,756,1),
    (198,520,468,41,.72,1066,.92)])
two("Interfaces", "blocks", 296.64, 246, [(248, 246, 368, 50, 1)])
for stem, left, split, right in (("weighted", 138, 505, 761),
                                  ("retained", 139, 548, 727),
                                  ("cuts", 104, 373, 760),
                                  ("transmission", 120, 405, 748)):
    two("Figures", stem, 357.12, 313,
        [(left, 322, split-left, 34, 1), (split, 322, right-split, 34, 1)])
two("Interfaces", "grounding", 416.16, 361, [(226, 363, 412, 52, 1)])
two("Interfaces", "assembly", 374.4, 305, [(200, 328, 464, 44, .9)])
two("Interfaces", "coarse", 399.6, 295, [(189, 303, 518, 88, .81)])
two("Interfaces", "spectra", 380.16, 339,
    [(135, 342, 400, 35, 1), (535, 342, 194, 35, 1)])
two("Columns", "straight", 391.68, 291, [(198, 292, 468, 97, .9)])
two("Columns", "movement", 370.8, 331, [(230, 333, 416, 37, 1)])
two("Columns", "graded", 370.8, 331, [(194, 333, 476, 37, .88)])
two("Columns", "amplitude", 370.8, 331,
    [(181, 335, 243, 33, 1), (424, 335, 260, 33, 1)])
LAYOUT[ROOT / "References/Columns/reacting.svg"] = (
    (864, 334.8), (432, 1096), [
        (i*288, 0, 288, 255, 36, 321*i, 1.25) for i in range(3)
    ] + [(192, 255, 480, 78, 12, 986, .85)])


two("Columns", "limits", 370.8, 331,
    [(165, 335, 257, 33, 1), (422, 335, 278, 33, 1)])
LAYOUT[ROOT / "References/Columns/proof.svg"] = (
    (864, 464.4), (300, 1396),
    [(i*288+2, 0, 284, 460, 8, 465*i, 1) for i in range(3)])


def stack(path, size, canvas, windows):
    source = path.read_text(encoding="utf8")
    w, h = canvas
    assert tuple(map(float, ET.fromstring(source).get("viewBox").split())) == (0, 0, *size)
    # Share the original paths, clip paths and glyph definitions across windows.
    inner = source.split("<svg ", 1)[1].split(">", 1)[1].rsplit("</svg>", 1)[0]
    assert inner.count('id="figure_1"') == 1
    result = [f'<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" '
              f'width="{w}pt" height="{h}pt" viewBox="0 0 {w} {h}">',
              f'<defs>{inner}</defs>', '<rect width="100%" height="100%" fill="white"/>']
    for x, y, dx, dy, u, v, scale in windows:
        assert 0 <= x < x+dx <= size[0] and 0 <= y < y+dy <= size[1]
        assert 0 <= u < u+scale*dx <= w and 0 <= v < v+scale*dy <= h
        result.append(f'<svg x="{u}" y="{v}" width="{dx*scale:g}" height="{dy*scale:g}" '
                      f'viewBox="{x} {y} {dx} {dy}" overflow="hidden">'
                      '<use xlink:href="#figure_1"/></svg>')
    result.append('</svg>\n')
    output = '\n'.join(result)
    ET.fromstring(output)
    return output


# Reuse the outlined labels from the print artwork. Each path below is one
# direct reference from the same verified edge set as the landscape plate.
def proof_view(stem):
    import re
    import sys
    sys.path.insert(0, str(ROOT / "References/Figures"))
    import branch

    if stem == "weighted_proof":
        layout, links, height = branch.LAYOUT, branch.LINKS, 838
        rows = [
            ("row", "maximum"), ("estimate", "shrink"), ("rows", "unique"),
            ("stationary", "exact_patch"), ("obstruction", "split"), ("sharp", "scaling"),
            ("visits", "additive"), ("multiplicative", "limit"),
            ("successive_limit", "parallel_limit"),
        ]
        pos = {key: (108 + 216*i, 24 + 84*j)
               for j, row in enumerate(rows) for i, key in enumerate(row)}
        pos["full"] = (216, 790)
        routes = {
            ("shrink","visits"): [(306,139),(212,160),(212,489),(115,522)],
            ("shrink","additive"): [(334,108),(408,108),(408,492),(332,522)],
            ("exact_patch","full"): [(334,276),(391,276),(391,763),(227,788)],
            ("scaling","full"): [(306,475),(237,498),(237,739),(217,780)],
            ("additive","parallel_limit"): [(334,528),(406,528),(406,675),(334,696)],
        }
    else:
        layout, links, height = branch.CUT_LAYOUT, branch.CUT_LINKS, 824
        rows = [("step_left","step_right"), ("pair_left","pair_right"),
                ("gain_upper","gain_lower"), ("right_dominates","left_dominates"),
                ("before","after")]
        pos = {key: (121 + 190*i, 24 + 80*j + (80 if j>=3 else 0))
               for j,row in enumerate(rows) for i,key in enumerate(row)}
        pos.update(exact_gain=(216,264), admissible=(320,494),
                   strict_outside=(121,574), neighbors=(320,574),
                   minimizers=(142,672), optimal=(281,775))
        routes = {
            ("exact_gain","optimal"): [(226,264),(412,264),(412,738),(290,772)],
            ("exact_gain","minimizers"): [(206,264),(20,264),(20,641),(133,669)],
            ("admissible","strict_outside"): [(307,525),(133,573)],
            ("strict_outside","minimizers"): [(121,604),(139,663)],
            ("after","strict_outside"): [(295,454),(178,492),(126,564)],
            ("strict_outside","optimal"): [(135,605),(270,665),(277,766)],
        }
    names = branch.select(layout, links, stem)
    assert set(pos) == set(names) and routes.keys() <= set(links)
    source = (branch.HERE / (stem+".svg")).read_text(encoding="utf8")
    assert re.findall(r"<!-- (.*?) -->", source) == [item[3] for item in layout]
    inner = source.split("<svg ", 1)[1].split(">", 1)[1].rsplit("</svg>", 1)[0]
    colors = {key:branch.COLORS[tint] for key,_,_,_,tint in layout}
    art = [f'<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" '
           f'width="432pt" height="{height}pt" viewBox="0 0 432 {height}">',
           f'<defs>{inner}']
    for key, color in sorted(branch.COLORS.items()):
        art.append(f'<marker id="tip-{key}" markerWidth="7" markerHeight="7" refX="6" '
                   f'refY="3.5" orient="auto"><path d="M0 0L6 3.5L0 7Z" fill="{color}"/></marker>')
    art.append('</defs><rect width="100%" height="100%" fill="white"/>')
    for a,b in links:
        x,y = pos[a]
        t,u = pos[b]
        sign = (t>x)-(t<x)
        default = ([(x+9*sign,y),(t-9*sign,u)] if y == u else
                   [(x+13*sign,y+31),(t-8*sign,u-8)])
        points = " ".join(f"{i},{j}" for i,j in routes.get((a,b), default))
        color = colors[a if b == "full" else b]
        tip = next(c for c,v in branch.COLORS.items() if v == color)
        art.append(f'<polyline data-from="{names[a]}" data-to="{names[b]}" points="{points}" '
                   f'fill="none" stroke="{color}" stroke-width="1.4" stroke-linejoin="round" '
                   f'marker-end="url(#tip-{tip})"/>')
    for num,(key,x,y,label,tint) in enumerate(layout,1):
        u,v = pos[key]
        art.append(f'<circle cx="{u}" cy="{v}" r="{5 if tint=="result" else 4}" fill="{colors[key]}"/>')
        art.append(f'<use xlink:href="#text_{num}" transform="translate({u-x} {v-y})"/>')
    art.append("</svg>\n")
    svg = "\n".join(art)
    ET.fromstring(svg)
    return svg


def output(path, result, write):
    target = ART / (path.stem.replace("_", "-")+"-mobile.svg")
    if write:
        target.write_bytes(result.encode("utf8"))
    if target.read_text(encoding="utf8") != result:
        raise ValueError(f"Stale mobile figure for {path.name}")
    print(target.name, "OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for path, settings in LAYOUT.items():
        output(path, stack(path, *settings), args.write)
    for stem in ("weighted_proof", "cut_proof"):
        output(Path(stem), proof_view(stem), args.write)
