"""Typeset the eight film captions as STIX vector outlines on a common baseline."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from build import STOPS

HERE = Path(__file__).resolve().parent
OUTPUT = HERE / "scene_math.json"
# Each pair corresponds to the short caption in the source index. Typeset the
# same equation for the annotated film and the self-contained route browser.
EQUATIONS = (
    ("S = D − Bᵀ A⁻¹ B", r"S = D - B^{\mathsf{T}} A^{-1} B"),
    ("eₙ = qⁿ e₀", r"e_n=q^n\,e_0"),
    ("ω∗ = 2 / (a + b)", r"\omega_{\ast}=2/(a+b)"),
    ("‖S‖² = 1 − 1 / (1 + c∗)", r"\Vert S\Vert^2=1-1/(1+c_{\ast})"),
    ("‖x − z(y)‖² = Φ(g)", r"\Vert x-z(y)\Vert^2=\Phi(g)"),
    ("Uₙ ≤ ε²", r"U_n \leq \varepsilon^2"),
    ("‖e‖²ₖ ≤ pᵀ N⁻¹ p", r"\Vert e\Vert_K^2 \leq p^{\mathsf{T}} N^{-1} p"),
    ("0 ≤ d < 4ab / (a + b)²", r"0\leq d < 4ab/(a+b)^2"),
)


def generated():
    import matplotlib as mpl
    from matplotlib.path import Path as Glyph
    from matplotlib.textpath import TextPath

    paths = []
    letters = {Glyph.MOVETO: "M", Glyph.LINETO: "L", Glyph.CURVE3: "Q", Glyph.CURVE4: "C"}
    with mpl.rc_context({"mathtext.fontset": "stix"}):
        for caption, tex in EQUATIONS:
            shape = TextPath((0, 0), "$"+tex+"$", size=100)
            pieces = []
            for xy, kind in shape.iter_segments(curves=True, simplify=False):
                if kind == Glyph.CLOSEPOLY:
                    pieces.append("Z")
                    continue
                coords = (value if j % 2 == 0 else -value for j, value in enumerate(xy))
                pieces.append(letters[kind] + " ".join(f"{z:.2f}" for z in coords))
            rect = shape.get_extents()
            paths.append(dict(caption=caption, tex=tex, path="".join(pieces),
                              box=[round(v, 2) for v in (rect.x0-3, -rect.y1-3,
                                                         rect.width+6, rect.height+6)]))
    return (json.dumps(paths, ensure_ascii=False, indent=2) + "\n").encode()


def validate():
    data = json.loads(OUTPUT.read_bytes())
    for row, source, (caption, tex) in zip(data, STOPS, EQUATIONS, strict=True):
        assert row["caption"] == source[2] == caption and row["tex"] == tex
        assert row["path"].startswith("M") and "Z" in row["path"]
        assert 0 < row["box"][2]*.45 < 630 and 0 < row["box"][3]*.45 < 62


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    opts = parser.parse_args()
    result = generated()
    if opts.write:
        OUTPUT.write_bytes(result)
    validate()
    assert OUTPUT.read_bytes().replace(b"\r\n", b"\n") == result
    print("Eight scene equations match the captions and STIX paths.")
