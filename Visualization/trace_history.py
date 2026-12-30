"""Standalone vector plot of the four published seven-node reaction histories."""
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]/"Experiments"
data = json.loads((HERE/"trace_results.json").read_bytes())["traces"]


def draw(mobile):
    w, h = (452, 658) if mobile else (914, 600)
    span = w-124
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}" role="img" aria-labelledby="title desc">',
           '<title id="title">Relative residual of the original FE interface equations</title>',
           '<desc id="desc">The direct surrogate stalls above one percent. Hollow symbols mark fallback or refresh decisions on the next step.</desc>',
           f'<rect width="{w}" height="{h}" fill="white"/>',
           '<g font-family="Times New Roman, Liberation Serif, serif" font-size="19" fill="#000000">']
    keys = [
        ('FE-FE','FE–FE','#205b96','',94),
        ('FE-NO','Direct surrogate','#bd450d','10 4',267),
        ('guarded','Guarded','#006c64','6 4',488),
        ('cached','Cached increments','#714497','2 4',657)
    ]
    for power in range(0, 13, 2):
        y = 48 + 397*power/12
        exp = str(-power).replace("-", "−")
        out.append(f'<path d="M86 {y}H{w-38}" stroke="#d4dee7"/>')
        out.append(f'<text x="78" y="{y+6}" text-anchor="end">10<tspan dy="-8" font-size="14">{exp}</tspan></text>')
    for step in range(0, 33, 4):
        x = 86+span*step/32
        out.append(f'<path d="M{x} 445v5" stroke="#000000" stroke-width="1.5"/>')
        out.append(f'<text x="{x}" y="470" text-anchor="middle">{step}</text>')
    out.extend([f'<path d="M86 41V445H{w-38}" fill="none" stroke="#000000" stroke-width="1.5"/>',
                f'<text font-weight="bold" font-style="italic" x="{86+span/2}" y="501" text-anchor="middle" font-size="26.5">k</text>',
                '<text transform="translate(24 247) rotate(-90)" text-anchor="middle" font-size="26.5" font-weight="bold">Relative FE residual</text>'])
    for j,(key, title, color, dash, x0) in enumerate(keys):
        pts, dots = [], []
        for i,row in enumerate(data[key]):
            assert row["k"] == i and 1e-12 <= row["residual"] <= 1
            x, y = 86+span*i/32, 48-397*math.log10(row["residual"])/12
            pts.append(f"{x} {y}")
            face = "white" if row["action"] in {"fallback","refresh"} else color
            tip = f'{title} · k={i} · {row["residual"]:.7e}'
            dots.append(f'<circle cx="{x}" cy="{y}" r="4" stroke="{color}" stroke-width="1.9" fill="{face}"><title>{tip}</title></circle>')
        style = f'fill="none" stroke="{color}" stroke-width="2.5"'
        if dash:
            style += f' stroke-dasharray="{dash}"'
        out.append(f'<path id="{key}" d="M{" L".join(pts)}" {style}/>')
        out.extend(dots)
        if mobile:
            x0 = [18, 207][j%2]
        y0 = 536+36*(j//2) if mobile else 540
        out.append(f'<path d="M{x0} {y0}h38" {style}/>')
        out.append(f'<text x="{x0+47}" y="{y0+6}">{title}</text>')
    note = ("Hollow markers denote a fallback or refresh", "for the next update.")
    if mobile:
        for i, line in enumerate(note):
            out.append(f'<text x="{w/2}" y="{613+24*i}" text-anchor="middle">{line}</text>')
    else:
        out.append(f'<text x="{w/2}" y="582" text-anchor="middle">{" ".join(note)}</text>')
    out.append('</g></svg>')
    name = "traces-mobile.svg" if mobile else "traces.svg"
    (HERE/name).write_bytes(("\n".join(out)+"\n").encode("utf8"))


if __name__ == "__main__":
    draw(False)
    draw(True)
