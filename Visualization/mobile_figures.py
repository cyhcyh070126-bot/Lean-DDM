"""Stack intact SVG panels for the narrow README layout. No plot is resampled."""
import argparse
from pathlib import Path
from xml.etree import ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT / "docs/figures"

# The studies with their own narrow exports are checked separately below.
# Only the reference plates carry a printed crop schedule.

# The drawing code exports cut lines after it has measured the key widths.
# All rectangles refer to the original vector paths.
INTERFACE = (
    "References/Figures/increments.svg",
    "References/Figures/transmission.svg",
    "References/Figures/sampling.svg",
    "References/Figures/parallel.svg",
    "References/Figures/weighted.svg",
    "References/Figures/newton.svg",
    "References/Figures/unpaired.svg",
    "References/Figures/retained.svg",
    "References/Figures/cuts.svg",
    "References/Columns/graded.svg",
    "References/Columns/straight.svg",
    "References/Columns/limits.svg",
    "References/Columns/reacting.svg",
    "References/Columns/amplitude.svg",
    "References/Columns/proof.svg",
    "References/Columns/movement.svg",
    "References/Interfaces/grounding.svg",
    "References/Interfaces/spectra.svg",
    "References/Interfaces/assembly.svg",
    "References/Interfaces/coarse.svg",
    "References/Interfaces/refinement.svg",
    "References/Interfaces/correction.svg",
    "References/Interfaces/weight_detail.svg",
    "References/Interfaces/envelope.svg",
    "References/Interfaces/patches.svg",
    "References/Interfaces/saddle.svg",
    "References/Interfaces/conductance.svg",
    "References/Interfaces/blocks.svg",
    "References/Interfaces/price.svg",
    "References/Interfaces/deluxe.svg",
    "References/Interfaces/links.svg",
    "References/Interfaces/gap.svg",
    "References/Interfaces/bounded.svg",
    "References/Interfaces/excess.svg",
    "References/Interfaces/layer.svg",
    "References/Interfaces/finite.svg",
    "References/Interfaces/phase.svg",
    "References/Interfaces/primal.svg",
    "References/Interfaces/fan.svg",
    "References/Interfaces/mixed.svg",
    "References/Interfaces/sharp.svg",
    "References/Interfaces/contact.svg",
    "References/Interfaces/tilt.svg",
    "References/Interfaces/blocktest.svg",
    "References/Interfaces/retention.svg",
    "References/Interfaces/allocation.svg",
    "References/Interfaces/direction.svg",
    "References/Interfaces/frontier.svg",
    "References/Interfaces/switches.svg",
    "References/Interfaces/corners.svg",
    "References/Interfaces/step.svg",
    "References/Interfaces/passive.svg",
    "References/Interfaces/allowance.svg",
    "References/Interfaces/nested.svg",
    "References/Interfaces/oblique.svg",
    "References/Interfaces/spectral.svg",
    "References/Interfaces/spectral_cap.svg",
    "References/Interfaces/completion.svg",
    "References/Interfaces/gainwindow.svg",
    "References/Interfaces/switching.svg",
    "References/Interfaces/optimal-probes.svg",
    "References/Interfaces/exchange-envelope.svg",
    "References/Interfaces/optimal-exchange.svg",
    "References/Interfaces/probe-chord.svg",
    "References/Interfaces/weighted-switch.svg",
    "References/Interfaces/varied-exchanges.svg",
    "References/Interfaces/redundant-frame.svg",
)


def schedule(path):
    import json
    data = ET.fromstring(path.read_bytes()).find(".//{http://purl.org/dc/elements/1.1/}description")
    assert data is not None, path
    table = json.loads(data.text)
    w, h = table["canvas"]
    assert w == 432 and h == sum(r[3]*r[6] for r in table["windows"])
    return table["size"], table["canvas"], table["windows"]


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
            ("shrink","additive"): [(334,108),(425,108),(425,492),(332,522)],
            ("exact_patch","full"): [(334,276),(414,276),(414,763),(227,788)],
            ("scaling","full"): [(306,475),(237,498),(237,739),(217,780)],
            ("additive","parallel_limit"): [(334,528),(425,528),(425,675),(334,696)],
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
            ("exact_gain","optimal"): [(226,264),(426,264),(426,738),(290,772)],
            ("exact_gain","minimizers"): [(206,264),(12,264),(12,641),(133,669)],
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
    for name in INTERFACE:
        path = ROOT / name
        output(path, stack(path, *schedule(path)), args.write)
    for stem in ("weighted_proof", "cut_proof"):
        output(Path(stem), proof_view(stem), args.write)
