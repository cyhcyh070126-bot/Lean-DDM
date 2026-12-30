"""Typeset the manuscript diagrams. Keep every label and directed edge from the source."""

import collections
import itertools
import json
import math
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from xml.sax.saxutils import escape

from fontTools.pens.svgPathPen import SVGPathPen
from fontTools.ttLib import TTFont
from matplotlib.font_manager import FontProperties, findfont

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


class Face:
    def __init__(self, weight):
        prop = FontProperties(family="Times New Roman", weight=weight)
        font = TTFont(findfont(prop, fallback_to_default=False))
        self.upem = font["head"].unitsPerEm
        self.chars = font.getBestCmap()
        self.glyphs = font.getGlyphSet()

    def width(self, txt, pt):
        return sum(self.glyphs[self.chars[ord(c)]].width for c in txt) * pt / self.upem


NORMAL, BOLD = Face("normal"), Face("bold")
LABEL = 19.5
GAP = 18


def parse(src):
    lines = src.splitlines()
    assert lines.pop(0) in ("flowchart TD", "flowchart LR", "flowchart TB")
    bands = collections.defaultdict(list)
    group = ""
    names = {}
    for line in lines:
        line = line.strip()
        g = re.fullmatch(r'subgraph (\w+)\["(.+)"\]', line)
        if g:
            group = g[2]
            continue
        if line == "end":
            group = ""
            continue
        chain = []
        for term in line.split(" --> "):
            m = re.fullmatch(r'([\w.]+)(?:\["(.+)"\])?', term)
            assert m, term
            if m[2]:
                names[m[1]] = m[2]
            names.setdefault(m[1], m[1])
            chain.append(m[1])
        bands[group] += list(zip(chain, chain[1:]))
    for section, edges in bands.items():
        labels = {k: names[k] for k in names if any(k in pair for pair in edges)}
        yield section, labels, edges
    assert set(names) == {n for ed in bands.values() for e in ed for n in e}, names


def wrap(txt, cap):
    # The line breaks leave underscores and dots in the identifiers.
    if NORMAL.width(txt, LABEL) <= cap:
        return [txt]
    div = [j for j in range(1, len(txt)) if txt[j - 1] in " _·." and txt[j] != "·"]
    for n in (1, 2, 3):
        opts = (
            list(map(str.strip, (txt[i:j] for i, j in zip((0, *pos), (*pos, len(txt))))))
            for pos in itertools.combinations(div, n)
        )
        scored = [
            (max(NORMAL.width(p, LABEL) for p in parts), parts)
            for parts in opts
            if min(map(len, parts)) > 0
        ]
        if scored and (min(scored)[0] <= cap or len(div) == n):
            return min(scored)[1]
    return [txt]


def partition(nodes, edges):
    used = set()
    for first in nodes:
        if first in used:
            continue
        bag = {first}
        old = set()
        while bag != old:
            old = set(bag)
            for a, b in edges:
                if a in bag or b in bag:
                    bag.update((a, b))
        used.update(bag)
        yield [e for e in edges if e[0] in bag]


@dataclass
class Plan:
    lines: dict
    ids: list
    pairs: list
    flow: str
    cap: float

    def dot(self):
        bits = [
            "digraph {",
            f'graph [rankdir={self.flow} nodesep=".26" ranksep=".46" margin=0 pad=0]',
            'edge [arrowsize=".93"]',
            'node [shape=box label="" fixedsize=true]',
        ]
        for j, k in enumerate(self.ids):
            lines = self.lines[k]
            w = max(68, 23 + max(NORMAL.width(t, LABEL) for t in lines))
            h = 40 + 23 * (len(lines) - 1)
            bits.append(f'n{j} [width="{w/72:.6f}" height="{h/72:.6f}"]')
        bits += [f"n{self.ids.index(a)} -> n{self.ids.index(b)}" for a, b in self.pairs]
        return "\n".join(bits + ["}"])

    def read(self, text):
        self.box = {}
        self.curves = {}

        def name(v):
            return self.ids[int(v[1:])]

        for row in text.splitlines():
            parts = row.split()
            if parts[0] == "graph":
                self.w, self.h = [float(t) * 72 for t in parts[2:]]
            if parts[0] == "node":
                x, y, w, h = (float(t) * 72 for t in parts[2:6])
                self.box[name(parts[1])] = x, self.h - y, w, h
            if parts[0] == "edge":
                n = int(parts[3])
                c = list(map(float, parts[4 : 4 + 2 * n]))
                self.curves[name(parts[1]), name(parts[2])] = [
                    (x * 72, self.h - y * 72) for x, y in zip(c[::2], c[1::2])
                ]
        assert len(self.curves) == len(self.pairs) and set(self.curves) == set(self.pairs)
        return self


def plans(group):
    section, nodes, edges = group
    for comp in partition(nodes, edges):
        keys = [item for item in nodes if any(item in e for e in comp)]
        yield [
            Plan({k: wrap(nodes[k], cap) for k in keys}, keys, comp, flow, cap)
            for cap in (340, 190, 136, 107, 82)
            for flow in ("TB", "LR")
        ]


def lay(parts):
    flat = [plan for lst in parts for plan in lst]
    process = subprocess.run(
        ["node", str(HERE / "route.cjs")],
        input=json.dumps([p.dot() for p in flat]).encode(),
        stdout=subprocess.PIPE,
        check=True,
    )
    for p, v in zip(flat, json.loads(process.stdout), strict=True):
        p.read(v)


# A long chain remains legible on a phone. Where two branches share a
# junction, a repeated label stands for the same node, with no extra edge.
# Each set is defined by its source rows in the manuscript (one-based).
SECTIONS = {
    1: [[1, 2, 3, 4, 5]],
    3: [[1, 2, 3]],
    4: [[1, 2, 3, 4, 6, 9, 10, 14]],
    10: [[1, 2, 3, 4]],
    12: [[1, 2, 4]],
    16: [[1, 2, 3]],
    17: [[2, 3]],
    22: [[1, 2, 8, 9, 10]],
    23: [[1, 2, 3, 4, 5], [6, 11]],
    25: [[1, 6, 9, 10, 11, 12, 13]],
    42: [[1, 2, 3, 4, 5], [6, 8, 10]],
    44: [[1, 2, 7]],
    67: [[1, 2, 3, 4]],
}


def variants(index, src):
    full = list(parse(src))
    if index not in SECTIONS:
        return full, full
    section, labels, edges = full[0]
    assert len(full) == 1 and not section
    orders = SECTIONS[index]
    split = [[] for _ in range(len(orders) + 1)]
    for i, row in enumerate(src.splitlines()[1:], 1):
        group = next((j for j, rows in enumerate(orders) if i in rows), len(orders))
        terms = [s.split("[")[0].strip() for s in row.split(" --> ")]
        split[group].extend(zip(terms, terms[1:]))
    assert collections.Counter(edge for es in split for edge in es) == collections.Counter(edges)
    chunks = []
    for es in split:
        ids = {n for e in es for n in e}
        chunks.append(("", {n: t for n, t in labels.items() if n in ids}, es))
    if index in (23, 44, 67):
        chunks.reverse()
    return full, chunks


def linepoints(curve):
    for i in range(0, len(curve) - 1, 3):
        q, r, s, t = curve[i : i + 4]
        for k in range(11):
            u = k / 10
            yield tuple(
                (1 - u) ** 3 * a + 3 * (1 - u) ** 2 * u * b + 3 * (1 - u) * u * u * c + u**3 * d
                for a, b, c, d in zip(q, r, s, t)
            )


def cost(plan):
    # Avoid crossing branches and arrow tips that enter neighboring boxes.
    def sign(u, v, w):
        return (v[0] - u[0]) * (w[1] - u[1]) - (v[1] - u[1]) * (w[0] - u[0])

    cloud = {}
    penalty = 0
    for edge, c in plan.curves.items():
        pts = list(linepoints(c))
        for v in plan.box:
            if v in edge:
                continue
            x, y, w, h = plan.box[v]
            dx = min(max(abs(px - x) - w / 2, abs(py - y) - h / 2) for px, py in pts)
            penalty += max(0, 4 - dx) * 40
        for e, seg in cloud.items():
            if set(e) & set(edge):
                continue
            if any(
                sign(a, b, c) * sign(a, b, d) < 0 and sign(c, d, a) * sign(c, d, b) < 0
                for a, b in zip(pts, pts[1:])
                for c, d in zip(seg, seg[1:])
            ):
                penalty += 95
        cloud[edge] = pts
    wrapped = sum(len(lines) - 1 for lines in plan.lines.values())
    return penalty + (14 if plan.cap >= 135 else 23) * wrapped


def pack(opts, available):
    # Optimize consecutive rows of disconnected components. No edge is cut.
    alternatives = []
    for group in opts:
        valid = [p for p in group if p.w <= available]
        if not valid:
            raise ValueError((group[0].ids, min(p.w for p in group), available))
        unique = {}
        for p in valid:
            if (p.w, p.h) not in unique:
                p.score = cost(p)
                unique[p.w, p.h] = p
        alternatives.append(list(unique.values()))
    states = {0: (0, [])}
    for i in range(len(alternatives)):
        base, rows = states[i]
        combos = [([], 0)]
        for j in range(i, len(alternatives)):
            combos = [
                (prev + [p], w + p.w + (GAP + 9 if prev else 0))
                for prev, w in combos
                for p in alternatives[j]
                if w + p.w + (GAP + 9 if prev else 0) <= available
            ]
            if not combos:
                break
            for row, w in combos:
                h = max(p.h for p in row)
                total = base + sum(p.score for p in row) + h + GAP + 12 + (available - w) * 0.12
                if j + 1 not in states or states[j + 1][0] > total:
                    states[j + 1] = total, rows + [(row, w, h)]
    return states[len(alternatives)][1]


def fmt(x):
    return "%g" % round(x, 3)


class Vector:
    def __init__(self, width):
        self.width = width
        self.defs = {}
        self.doc = []
        self.edges = []
        self.boxes = []
        self.ids = set()

    def text(self, x, y, label, pt=LABEL, face=NORMAL):
        x -= face.width(label, pt) / 2
        scale = pt / face.upem
        px = 0
        self.doc.append(
            f'<g fill="#000000" transform="translate({fmt(x)} {fmt(y)}) scale({scale:.9f} -{scale:.9f})" aria-label="{escape(label)}">'
        )
        for c in label:
            k = ("b" if face == BOLD else "r") + str(ord(c))
            gly = face.glyphs[face.chars[ord(c)]]
            if not c.isspace():
                if k not in self.defs:
                    pen = SVGPathPen(face.glyphs)
                    gly.draw(pen)
                    self.defs[k] = f'<path id="{k}" d="{pen.getCommands()}"/>'
                self.doc.append(f'<use xlink:href="#{k}" x="{px}"/>')
            px += gly.width
        self.doc.append("</g>")

    def tile(self, p, x0, y0, s, labels, starts, ends):
        def xy(pair):
            return " ".join(map(fmt, pair))

        self.doc.append(f'<g transform="translate({fmt(x0)} {fmt(y0)}) scale({fmt(s)})">')
        for name, (x, y, w, h) in p.box.items():
            self.boxes.append((x0 + s * x, y0 + s * y, w * s, h * s))
            self.ids.add(name)
            lines = p.lines[name]
            assert max(NORMAL.width(t, LABEL) for t in lines) <= w - 20, (lines, w)
            fill, stroke = (
                ("#d5eeec", "#17635f")
                if name in starts
                else ("#ffffff", "#46637d") if name in ends else ("#edf2fa", "#546496")
            )
            self.doc.append(f'<g data-node="{name}"><title>{escape(labels[name])}</title>')
            self.doc.append(
                f'<rect x="{fmt(x-w/2)}" y="{fmt(y-h/2)}" width="{fmt(w)}" height="{fmt(h)}" rx="6" fill="{fill}" stroke="{stroke}" stroke-width="1.5"/>'
            )
            for l, txt in enumerate(lines):
                self.text(x, y + 5.7 + 23 * (l - (len(lines) - 1) / 2), txt)
            self.doc.append("</g>")
        for (a, b), curve in p.curves.items():
            self.edges.append((a, b))
            d = "M " + xy(curve[0]) + " C " + " ".join(map(xy, curve[1:]))
            x, y = curve[-1]
            x0b, y0b = next(q for q in curve[-2::-1] if math.dist(q, (x, y)) > 0.001)
            t = math.degrees(math.atan2(y - y0b, x - x0b))
            self.doc.append(f'<g data-from="{a}" data-to="{b}">')
            self.doc.append(f'<path d="{d}" stroke="#fff" stroke-width="5" fill="none"/>')
            self.doc.append(f'<path d="{d}" stroke="#244157" stroke-width="1.75" fill="none"/>')
            self.doc.append(
                f'<path d="M -1 -4 L 9 0 L -1 4 Z" transform="translate({xy((x,y))}) rotate({fmt(t)})" fill="#244157"/></g>'
            )
        self.doc.append("</g>")

    def build(self, title, expected, h):
        for i, (x, y, w, t) in enumerate(self.boxes):
            assert (
                x - w / 2 >= 3
                and x + w / 2 <= self.width - 3
                and y - t / 2 >= 3
                and y + t / 2 <= h - 3
            )
            assert all(
                abs(b - x) > (w + d) / 2 + 6 or abs(c - y) > (t + e) / 2 + 6
                for b, c, d, e in self.boxes[:i]
            )
        assert collections.Counter(self.edges) == collections.Counter(expected)
        assert self.ids == {z for e in expected for z in e}
        defs = "".join(self.defs.values())
        return "\n".join(
            [
                f'<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" viewBox="0 0 {self.width} {math.ceil(h)}" width="{self.width}" height="{math.ceil(h)}" role="img">',
                f"<title>{escape(title)}</title>",
                f"<defs>{defs}</defs>",
                '<rect width="100%" height="100%" fill="white"/>',
                *self.doc,
                "</svg>",
                "",
            ]
        )


def render(title, groups, grid, width):
    raw = [e for name, labels, edges in groups for e in edges]
    begin = {a for a, b in raw} - {b for a, b in raw}
    end = {b for a, b in raw} - {a for a, b in raw}
    svg = Vector(width)
    inner = width - 12
    y = 12
    for j, ((heading, labels, edges), sub) in enumerate(zip(groups, grid, strict=True)):
        if j:
            svg.doc.append(
                f'<path d="M 12 {fmt(y+16)} H {width-12}" stroke="#afc3c8" stroke-width="1.2" stroke-dasharray="4 5"/>'
            )
            y += 44
        if heading:
            assert BOLD.width(heading, 25) < width - 95
            svg.text(20, y + 17, f"({chr(97+j)})", 25, BOLD)
            svg.text(width / 2, y + 17, heading, 25, BOLD)
            y += 43
        parts = pack(sub, inner)
        scale = min(inner / max(w for r, w, h in parts), 1.11 if width < 500 else 1.18)
        scale = math.floor(scale * 1000) / 1000
        for a, (r, w, h) in enumerate(parts):
            if a > 0:
                y += GAP + 7
            x = (width - w * scale) / 2
            for plan in r:
                svg.tile(plan, x, y + scale * (h - plan.h) / 2, scale, labels, begin, end)
                x += (plan.w + GAP + 9) * scale
            y += scale * h
    return svg.build(title, raw, y + 12)


def main():
    from check_diagrams import diagrams, verify

    records = list(diagrams())
    views = [variants(i, source) for i, (_, _, _, source) in enumerate(records, 1)]
    choices = [[[list(plans(k)) for k in pieces] for pieces in item] for item in views]
    lay([g for ps in choices for case in ps for band in case for g in band])
    for (base, title, page, src), item, layout in zip(records, views, choices, strict=True):
        base.parent.mkdir(exist_ok=True)
        for wide, groups, parts in zip((True, False), item, layout, strict=True):
            name = base if wide else base.with_name(base.stem + "-mobile.svg")
            data = render(title, groups, parts, 864 if wide else 432)
            if "--write" in sys.argv:
                name.write_bytes(data.encode("utf8"))
            else:
                assert name.read_text(encoding="utf8") == data, name
    verify("--write" in sys.argv)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    main()
