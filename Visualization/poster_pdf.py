"""Render and audit the single graph as a vector PDF. Run in Visualization."""
import io
import json
import subprocess
from pathlib import Path

from pypdf import PdfReader
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent
OUTPUT = HERE.parent / "assets/readme/proof-graph.pdf"


def render(scene):
    w, h = scene["w"], scene["h"]
    # Use the bundled Bitstream Vera font so the PDF does not depend on system fonts.
    pdfmetrics.registerFont(TTFont("Vera", "Vera.ttf"))
    out = io.BytesIO()
    scale = 0.75
    c = Canvas(out, pagesize=(w * scale, h * scale), pageCompression=1,
               invariant=1, pdfVersion=(1, 4), initialFontName="Vera")
    c.setTitle("Lean-DDM | Domain decomposition in Lean 4")
    c.setAuthor("Lean-DDM")
    c.setSubject("Module dependencies and theorem locations from Schur elimination to hybrid solvers")
    c.scale(scale, scale)
    c.setFillColorRGB(1, 1, 1)
    c.rect(0, 0, w, h, stroke=0, fill=1)
    c.setLineCap(1)
    labels = []
    for mode, color, opacity, size, xy in scene["paths"]:
        if mode == "text":
            x, y, label, side = xy
            size *= 0.96  # Vera is wider than the browser's Arial.
            width = pdfmetrics.stringWidth(label, "Vera", size)
            if width > 180 or not size < y < h - size:
                raise ValueError(f"Label crosses the drawing margin: {label}")
            c.setFillColor(HexColor(color), alpha=opacity)
            c.setFont("Vera", size)
            c.drawString(x if side == "left" else x - width, h - y, label)
            labels.append(label)
            continue
        fill = mode == "fill"
        if fill:
            c.setFillColor(HexColor(color), alpha=opacity)
        else:
            c.setStrokeColor(HexColor(color), alpha=opacity)
            c.setLineWidth(size)
        if len(xy) == 3:
            x, y, r = xy
            c.circle(x, h - y, r, stroke=int(not fill), fill=int(fill))
        elif len(xy) == 4:
            x, y, u, v = xy
            c.line(x, h - y, u, h - v)
        else:
            x, y, a, b, d, e, u, v = xy
            c.bezier(x, h - y, a, h - b, d, h - e, u, h - v)
    c.showPage()
    c.save()
    data = out.getvalue()
    pages = PdfReader(io.BytesIO(data)).pages
    if len(pages) != 1 or pages[0].images:
        raise ValueError("Expected one page of vector graphics")
    if len(set(labels)) != 22 or pages[0].extract_text().splitlines() != labels:
        raise ValueError("Label extraction failed")
    fonts = pages[0]["/Resources"]["/Font"].get_object()
    if not all("/FontFile2" in f.get_object()["/FontDescriptor"] for f in fonts.values()):
        raise ValueError("Expected embedded TrueType fonts")
    return data


if __name__ == "__main__":
    scene = json.loads(subprocess.check_output(["node", "poster.cjs", "--paths"], cwd=HERE))
    pdf = render(scene)
    OUTPUT.write_bytes(pdf)
    print(f"{OUTPUT.name}: one vector page, 22 searchable labels, {len(pdf):,} bytes.")
