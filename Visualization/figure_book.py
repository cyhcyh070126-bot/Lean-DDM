"""Assemble and verify the static figure collection from the repository root."""

import argparse
import base64
import hashlib
import json
import os
from itertools import groupby
from pathlib import Path
import subprocess
from dataclasses import dataclass

import pymupdf as pdf


ROOT = Path(__file__).resolve().parents[1]
LIST = ROOT / "Visualization/plates.txt"
TARGET = ROOT / "docs/FigureBook.pdf"
REV = "1a517456fcec17ccbb0e599f71f03de3066f95df"
HOME = "https://github.com/cyhcyh070126-bot/Lean-DDM"
W, M = 960, 14
ART_TOP = 111
CAP_SIZE, LEADING = 20, 26
BLACK, TEAL, INK = (0, 0, 0), (0, .34, .39), (.16, .24, .29)
RULE = (.77, .82, .82)
FONTS = {}


@dataclass(frozen=True)
class Plate:
    section: str
    path: str
    title: str
    note: str
    study: str
    master: str = ""

    def links(self):
        prefix = f"{HOME}/blob/{REV}/"
        return [prefix + self.path, prefix + self.study]


def inventory():
    rows = []
    for line in LIST.read_text(encoding="utf8").splitlines():
        if line.startswith("# "):
            section = line[2:]
        elif line:
            rows.append(Plate(section, *line.split("|")))
    # Pairs of equivalent files count once. The graph's still represents the animation.
    if (ROOT / ".git").exists():
        paths = set(subprocess.check_output(
            ["git", "ls-files", "--", "*.png", "*.svg"], cwd=ROOT, text=True).splitlines())
    else:
        paths = {p.relative_to(ROOT).as_posix() for ext in ("*.png", "*.svg")
                 for p in ROOT.rglob(ext) if not p.relative_to(ROOT).parts[0].startswith(".")
                 and "node_modules" not in p.parts}
    # Both animations reproduce the same network as the static printed plate.
    paths.difference_update({"docs/figures/proof-graph.svg", "docs/figures/proof-graph-motion.svg"})
    paths = {k for k in paths if not k.endswith(("-mobile.png", "-mobile.svg"))
             and not (k.endswith(".png") and k[:-4] + ".svg" in paths)}
    assert sorted(r.path for r in rows) == sorted(paths), paths ^ {r.path for r in rows}
    digest = hashlib.sha256(LIST.read_bytes().replace(b"\r\n", b"\n"))
    for name in sorted(paths | {r.master.split("@")[0] for r in rows if r.master}):
        data = (ROOT / name).read_bytes()
        digest.update(data.replace(b"\r\n", b"\n") if name.endswith(".svg") else data)
    for r in rows:
        assert (ROOT / r.study.split("#")[0]).is_file(), r.study
    return rows, digest.hexdigest()


def sources(rows):
    names = [r.path for r in rows if not r.master]
    output = subprocess.run(["node", "Visualization/print_plate.cjs"], cwd=ROOT,
                            input=json.dumps(names).encode(), stdout=subprocess.PIPE,
                            check=True).stdout.splitlines()
    docs = {}
    for name, line in zip(names, output, strict=True):
        doc = pdf.open(stream=base64.b64decode(line), filetype="pdf")
        assert len(doc) == 1, name
        docs[name] = doc
    for r in rows:
        name, _, idx = (r.master or r.path).partition("@")
        if name not in docs:
            docs[name] = pdf.open(ROOT / name)
        page = docs[name][int(idx or 1) - 1]
        clip = page.rect
        if name.endswith("poisson-figures.pdf"):
            # The print edition has its own running head and caption outside the plate.
            clip.y0 += 60
            clip.y1 -= 174
        yield docs[name], page.number, clip


def fonts():
    directory = Path(os.getenv("DDM_TIMES", Path(os.getenv("WINDIR", "C:/Windows")) / "Fonts"))
    for family, fn in (("BookR", "times.ttf"), ("BookB", "timesbd.ttf")):
        path = str(directory / fn)
        FONTS[family] = (path, pdf.Font(fontfile=path))


def label(page, x, y, text, size, color=BLACK, bold=False, right=False, limit=W-2*M):
    family = "BookB" if bold else "BookR"
    path, ft = FONTS[family]
    length = ft.text_length(text, fontsize=size)
    if right:
        x -= length
    assert length <= limit and x >= M - .01 and x + length <= W - M + .01, (text, length)
    # Keep ASCII spaces and hyphens searchable. Superscript exponents need a
    # Unicode font resource, since the simple encoding would print dots.
    cursor = x
    for simple, chars in groupby(text, str.isascii):
        run = "".join(chars)
        page.insert_text((cursor, y), run, fontsize=size, fontname=family if simple else family+"U",
                         fontfile=path, color=color, set_simple=simple)
        cursor += ft.text_length(run, fontsize=size)
    return pdf.Rect(x, y - size, x + length, y + .28 * size)


def rule(page, y, color=RULE):
    page.draw_line((M, y), (W - M, y), color=color, width=.85)


def link(page, box, dst):
    if isinstance(dst, int):
        page.insert_link({"kind": pdf.LINK_GOTO, "from": box, "page": dst, "to": pdf.Point(0, 0)})
    else:
        page.insert_link({"kind": pdf.LINK_URI, "from": box, "uri": dst})


def contents(page, rows, groups):
    label(page, M, 40, "LEAN-DDM     /     FIGURES", 13, TEAL, True)
    label(page, W-M, 40, f"{len(rows)} plates     /     {len(groups)} sections", 14, INK, right=True)
    rule(page, 54, TEAL)
    label(page, M, 105, "Convergence and error in domain decomposition", 35, bold=True)
    label(page, M, 137, "Choose a title to open a plate. Each plate links to its original figure and the accompanying study.", 17, INK)
    split, _ = contents_layout(rows)
    for col, (start, end) in enumerate(((0, split), (split, len(rows)))):
        x = M + col * 452
        y = 151
        for i in range(start, end):
            r = rows[i]
            if i == start or r.section != rows[i-1].section:
                y += 41
                label(page, x, y, r.section, 20, TEAL, True, limit=412)
                y += 6
            y += 21
            label(page, x, y, f"{i+1:02}", 13.5, TEAL)
            label(page, x + 30, y, r.title, 15.6, limit=384)
            link(page, pdf.Rect(x, y-16, x+412, y+4), i+1)
        assert y < page.rect.height - 70
    rule(page, page.rect.height - 56)
    label(page, M, page.rect.height - 29, "Plates 1–145 cover the methods and computations. Plates 146–223 reproduce the chapter diagrams.", 15, INK)


def contents_layout(rows):
    """Keep topics together and size the page for the longer column."""
    def used(part):
        return 21*len(part) + 47*len({r.section for r in part})
    split = min((i for i in range(1,len(rows)) if rows[i].section != rows[i-1].section),
                key=lambda i: max(used(rows[:i]), used(rows[i:])))
    return split, max(1600, 244 + max(used(rows[:split]), used(rows[split:])))


def caption_rows(index, note):
    """Set full lines to the art width. Keep the figure number with the first word."""
    run = []
    width = 0.
    space = FONTS["BookR"][1].text_length(" ", fontsize=CAP_SIZE)
    for j, word in enumerate([f"Fig. {index}."] + note.split()):
        font = FONTS["BookR" if j else "BookB"][1]
        assert all(font.has_glyph(ord(c)) for c in word), word
        advance = font.text_length(word, fontsize=CAP_SIZE)
        if run and width + advance + len(run) * space > W - 2*M:
            yield run, (W - 2*M - width) / (len(run)-1)
            run, width = [], 0.
        run.append((word, advance, j == 0))
        width += advance
    yield run, space


def put_caption(page, top, lines):
    for i, (run, space) in enumerate(lines):
        x = M
        for word, length, bold in run:
            label(page, x, top + i*LEADING, word, CAP_SIZE, bold=bold)
            x += length + space


def build(rows, digest):
    fonts()
    out = pdf.open()
    out.set_metadata({"title": "Lean-DDM | Convergence and error in domain decomposition",
                      "subject": "Proof maps, interface laws and solver experiments",
                      "keywords": digest})
    groups = list(dict.fromkeys(r.section for r in rows))
    out.new_page(width=W, height=contents_layout(rows)[1])
    toc = [[1, "Contents", 1]]
    for i, (r, (src, n, clip)) in enumerate(zip(rows, sources(rows), strict=True), 1):
        if i == 1 or r.section != rows[i-2].section:
            toc.append([1, r.section, i+1])
        toc.append([2, f"{i:02}   {r.title}", i+1])
        bottom = ART_TOP + (W - 2*M) * clip.height / clip.width
        lines = list(caption_rows(i, r.note))
        foot = bottom + 32 + len(lines)*LEADING
        page = out.new_page(width=W, height=foot + 53)
        label(page, M, 35, f"LEAN-DDM     /     {groups.index(r.section)+1:02}     {r.section}", 14, TEAL, True)
        label(page, W-M, 35, f"Plate {i:02}    /    {len(rows)}", 14, INK, right=True)
        rule(page, 47, TEAL)
        left = (W-FONTS["BookB"][1].text_length(r.title, fontsize=29))/2
        label(page, left, 87, r.title, 29, bold=True)
        page.show_pdf_page(pdf.Rect(M, ART_TOP, W-M, bottom), src, n, clip=clip)
        put_caption(page, bottom + 32, lines)
        rule(page, foot)
    # Page links are added after all destination pages exist.
    contents(out[0], rows, groups)
    for i, r in enumerate(rows, 1):
        page = out[i]
        y = page.rect.height - 27
        link(page, label(page, M, y, "Contents", 15, TEAL, True), 0)
        if i > 1:
            link(page, label(page, M+102, y, "Previous", 15, TEAL), i-1)
        if i < len(rows):
            link(page, label(page, M+202, y, "Next", 15, TEAL), i+1)
        art, notes = r.links()
        link(page, label(page, W-M-125, y, "Original figure", 15, TEAL, right=True), art)
        link(page, label(page, W-M, y, "Study notes", 15, TEAL, True, True), notes)
    out.set_toc(toc)
    out.subset_fonts()
    return out.tobytes(garbage=4, deflate=True, use_objstms=1, no_new_id=True)


def verify(data, rows, digest):
    book = pdf.open(stream=data, filetype="pdf")
    assert len(book) == len(rows)+1 and book.metadata["keywords"] == digest
    expected = [[1, "Contents", 1]]
    for i, r in enumerate(rows, 1):
        if i == 1 or rows[i-2].section != r.section:
            expected.append([1, r.section, i+1])
        expected.append([2, f"{i:02}   {r.title}", i+1])
    assert book.get_toc() == expected
    assert [a["page"] for a in book[0].get_links()] == list(range(1, len(rows)+1))
    for i, r in enumerate(rows, 1):
        p = book[i]
        links = p.get_links()
        assert [t["uri"] for t in links if t["kind"] == pdf.LINK_URI] == r.links()
        assert sorted(t["page"] for t in links if t["kind"] == pdf.LINK_GOTO) == (
            [0] + [j for j in (i-1, i+1) if 1 <= j <= len(rows)])
        text = " ".join(p.get_text().split())
        assert r.title in text and f"Fig. {i}. {r.note}" in text, (r.path, text[-420:])
        assert p.get_xobjects() and len(p.get_drawings()) > 10, r.path
        assert all(p.rect.contains(t["from"]) for t in links)
    print(f"Verified {len(rows)} plates, {len(book)} pages, {len(rows)*2} source links and internal navigation.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="rebuild the PDF before verification")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    plates, key = inventory()
    binary = build(plates, key) if args.write else TARGET.read_bytes()
    verify(binary, plates, key)
    if args.write:
        TARGET.write_bytes(binary)
