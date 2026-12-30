"""Check axis titles separately from tick values, panel titles and legends."""
from pathlib import Path
import ast
import re
from xml.etree import ElementTree as ET

if __package__:
    from .plate_keys import SYMBOLS, SPECIFIC, math_key
else:
    from plate_keys import SYMBOLS, SPECIFIC, math_key

ROOT = Path(__file__).resolve().parents[1]
# A coordinate can stand alone on a spatial plot. It cannot follow a name.
COORDINATES = {"x", "y", "z", "$x$", "$y$", "$z$"}


# The sweep animation indexes the maximum absolute nodal error by the sweep number.
SWEEP_ERROR = r"$\mathbfit{E}_{\mathbfit{n}}$"
SYMBOL_LABELS = {math_key(s) for s in (*SYMBOLS.values(), *SPECIFIC.values())} | {SWEEP_ERROR}


def check_label(value, where):
    name = " ".join(value.split())
    if not name or name in COORDINATES or name in SYMBOL_LABELS:
        return
    if (re.search(r"[,，;；:·()\[\]$%°=\\]", name)
            or re.search(r"\s(?:[a-zA-Zα-ωΑ-Ω]|mm|cm|km|ms|kg|Pa|kPa|MPa|GPa|kN|MN|Hz|kHz|rad|deg|degrees|1/\w+)$", name)):
        raise ValueError(f"{where} — move the symbol, unit or explanation to the caption: {name!r}")


def check_svg(path):
    parser = ET.XMLParser(target=ET.TreeBuilder(insert_comments=True))
    root = ET.parse(path, parser=parser).getroot()
    count = 0
    for axis in root.iter():
        if not axis.get("id", "").startswith("matplotlib.axis_"):
            continue
        # Matplotlib groups ticks underneath xtick_* and ytick_*.
        # The label is a direct child of the axis, including on color bars.
        for group in axis:
            if not group.get("id", "").startswith("text_"):
                continue
            texts = [n.text for n in group if n.tag is ET.Comment]
            if not texts:
                texts = ["".join(n.itertext()) for n in group.iter("{*}text")]
            if not texts:
                raise ValueError(f"Missing axis text in {path}, {group.get('id')}")
            for value in texts:
                check_label(value, f"{path.name} {axis.get('id')}")
                count += 1
    return count


def check_literals(path):
    # GIF and PNG exports have no text nodes. Also inspect the plotting code.
    count = 0
    for call in ast.walk(ast.parse(path.read_text(encoding="utf8"))):
        if not isinstance(call, ast.Call):
            continue
        args = [kw.value for kw in call.keywords if kw.arg in {"xlabel", "ylabel", "zlabel"}]
        if isinstance(call.func, ast.Attribute) and call.func.attr in (
                "set_xlabel", "set_ylabel", "set_zlabel", "set_label"):
            args += call.args[:1]
        for arg in args:
            if isinstance(arg, ast.Constant) and isinstance(arg.value, str):
                check_label(arg.value, f"{path.name} line {arg.lineno}")
                count += 1
    return count


def check_project():
    for name in ("Reciprocal element length, 1/h", "Curvature penalty, k",
                 "Residual coefficient, s", "Projection angle (degrees)",
                 "Error $E_n$", "Error " + SWEEP_ERROR, SWEEP_ERROR + " [%]",
                 "Load [N]", "Force kN", "Patch width, $k$"):
        try:
            check_label(name, "test")
        except ValueError:
            continue
        raise AssertionError(f"Missed axis suffix in {name!r}")
    for name in ("Reciprocal element length", "Curvature penalty", "Residual coefficient",
                 "Relative trace error", "Cells per direction", "$x$", *SYMBOL_LABELS):
        check_label(name, "test")
    counts = {}
    literals = 0
    for folder in ("Experiments", "References", "Supplements", "Visualization", "docs/figures"):
        for path in (ROOT / folder).rglob("*.svg"):
            if "node_modules" not in path.parts:
                counts[path] = check_svg(path)
        for path in (ROOT / folder).rglob("*.py"):
            if "node_modules" not in path.parts:
                literals += check_literals(path)
    assert counts[ROOT / "References/Figures/increments.svg"] == 4
    print(f"Axis titles checked in {len(counts)} SVGs, {sum(counts.values())} labels and {literals} plotting literals")


if __name__ == "__main__":
    check_project()
