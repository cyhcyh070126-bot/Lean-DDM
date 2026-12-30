"""Typeset the module maps without altering import or membership edges.

Use the label anchors emitted by the two graph generators. The narrow view
indexes the same callouts in a two-column key under the drawing.
"""
from copy import deepcopy
from pathlib import Path
import re
import sys
import xml.etree.ElementTree as ET

ART = Path(__file__).resolve().parent
NS = "http://www.w3.org/2000/svg"
ET.register_namespace("", NS)
FAMILY = "Times New Roman, Times, Liberation Serif, serif"


def elem(parent, tag, **attrs):
    data = {k.replace("_", "-"): str(x) for k, x in attrs.items()}
    return ET.SubElement(parent, f"{{{NS}}}{tag}", data)


def coords(node):
    return [float(x) for x in re.findall(r"-?\d+(?:\.\d+)?", node.get("d"))]


def unpack(source, atlas):
    root = ET.fromstring(source)
    if atlas:
        body = root.find(".//*[@id='fixed-graph-geometry']")
        trans = body.get("transform")
        assert trans.startswith("translate(")
        dx, dy = map(float, re.findall(r"-?\d+(?:\.\d+)?", trans))
        lines = root.find(".//*[@id='callout-leaders']")
        labels = root.find(".//*[@id='concept-labels']")
        pairs = zip(lines[::2], labels, strict=True)
    else:
        body = root[2][1]
        dx = dy = 0
        pairs = zip(root[2][2::3], root[2][4::3], strict=True)
    groups = [[], []]
    for path, name in pairs:
        x, y = coords(path)[:2]
        side = int(name.get("text-anchor") == "end")
        groups[side].append((x-dx, y-dy, name.text, path.get("stroke"), name.get("fill")))
    assert sum(map(len, groups)) == (52 if atlas else 17)
    for side in groups:
        side.sort(key=lambda r: (r[1], r[0]))
    return root, body, groups


def sheet(root, body, groups, atlas, small):
    longest = max(map(len, groups))
    if small:
        w, fs, sy = 432, 18.2, 0.29 if atlas else .635
        top, bottom = (61, 697) if atlas else (44, 540)
        first = bottom+53
        h = first+(longest-1)*29+21
        dx, dy = (48, 159) if atlas else (-95, 22)
        end = 36
    elif atlas:
        w, h, fs, sy = 2250, 1740, 46, 1
        top, bottom, dx, dy, end = 145, 1684, 564, 171, 509
    else:
        w, h, fs, sy = 980, 855, 20.7, 1
        top, bottom, dx, dy, end = 51, 791, 0, 0, 202
    out = ET.Element("{"+NS+"}svg", width=str(w), height=str(h),
                     viewBox=f"0 0 {w} {h}", role="img")
    for item in root:
        if item.tag in (f"{{{NS}}}title", f"{{{NS}}}desc"):
            out.append(deepcopy(item))
    elem(out, "rect", width=w, height=h, fill="white")
    graph = deepcopy(body)
    if atlas:
        graph.set("transform", f"translate({dx} {dy}) scale({sy})")
    elif small:
        holder = elem(out, "g", transform=f"translate({dx} {dy}) scale({sy})")
        holder.append(graph)
    if atlas or not small:
        out.append(graph)
    leaders = elem(out, "g", id="callout-leaders")
    text = elem(out, "g", id="concept-labels")
    numbered = elem(out, "g", id="key") if small else None
    sequence = 0
    for col, entries in enumerate(groups):
        prior = -100
        for row, (x, y, name, color, ink) in enumerate(entries):
            anchor = "end" if col else "start"
            sequence += 1
            px, py = sy*x+dx, sy*y+dy
            gutter = w-end if col else end
            if small or atlas:
                target = top+(bottom-top)*row/(len(entries)-1)
                ay = round(target, 3)
            else:
                adj = 32 if name == "Search subspaces" else 0
                ay = max(prior+43, top, min(bottom-43*(len(entries)-1-row), py+adj))
            assert ay-prior >= 1.24*fs
            prior = ay
            mid = .44*gutter+.56*px
            d = f"M{px:.3f},{py:.3f} C{mid:.2f},{py:.3f} {mid:.2f},{ay:.3f} {gutter},{ay:.3f}"
            elem(leaders, "path", d=d, stroke=color, stroke_width=.76 if small else fs/23,
                 fill="none", opacity=.65, stroke_linecap="round")
            elem(leaders, "circle", cx=gutter, cy=ay, r=1.5 if small else fs/13,
                 fill=color, opacity=.88)
            edge = 8 if small else 27 if atlas else 10
            node = elem(text, "text", x=w-edge if col else edge, y=round(ay+.33*fs, 3),
                        font_family=FAMILY, font_size=fs, fill=ink, id=f"heading-{sequence-1}",
                        text_anchor=anchor)
            if not small:
                node.text = name
            else:
                node.text = str(sequence)
                cell = 216*col
                for xx, alignment, value in ((22, "end", str(sequence)), (29, "start", name)):
                    elem(numbered, "text", x=cell+xx, y=first+29*row, fill=ink,
                         font_family=FAMILY, text_anchor=alignment, font_size=fs).text = value
    if atlas:
        elem(out, "text", id="artwork-title", x=w/2, y=30 if small else 74,
             font_weight="bold", font_size=25 if small else 66, fill="#000000",
             text_anchor="middle", font_family=FAMILY).text = "Lean-DDM"
    assert len(leaders) == 2*sequence and len(text) == sequence
    return ET.tostring(out, encoding="utf-8")+b"\n"


def publish(source, atlas):
    out = ART / ("Website/atlas.svg" if atlas else "schwarz.svg")
    source, body, groups = unpack(source, atlas)
    for small in [True, False]:
        dest = out.with_name(out.stem+"-mobile.svg") if small else out
        dest.write_bytes(sheet(source, body, groups, atlas, small))


if __name__ == "__main__":
    publish(sys.stdin.buffer.read(), False)
