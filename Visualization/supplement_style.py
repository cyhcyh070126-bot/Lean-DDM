"""Extract print versions of the embedded Matplotlib scripts. No code is executed."""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
# The localization chapter uses the refinement chapter's style module.
SCRIPTS = {
    "Acceleration": ["charts.py"],
    "Defects": ["plots.py"],
    "Equilibration": ["fields.py"],
    "Inexact": ["figures.py"],
    "Interfaces": ["figures.py"],
    "Reactions": ["panels.py"],
    "Refinement": ["style.py"],
}


def style_panels(fig, chapter, stem):
    """Export the single-column sheet and prepare the full-width original."""
    from Visualization.study_plates import STUDIES, compose
    from Visualization.typography import configure

    configure(export=True)
    compose(fig, STUDIES[chapter, stem], stem+"-mobile.svg")


def extract(chapter, output):
    source = (ROOT / "Supplements" / chapter / "README.md").read_text(encoding="utf8")
    for filename in SCRIPTS[chapter]:
        code, = re.findall(r"^```python " + re.escape(filename) + r"\n(.*?)^```$",
                           source, re.MULTILINE | re.DOTALL)
        # Keep the experiment, annotation colors and original export settings.
        marker = "    fig.savefig("
        first = code.index(marker)
        stem = {"Acceleration": '"checks"', "Equilibration": '"elasticity"'}.get(chapter, "name")
        code = (code[:first] + "    from Visualization.supplement_style import style_panels\n"
                f"    style_panels(fig, {chapter!r}, {stem})\n" + code[first:])
        compile(code, filename, "exec")
        output.mkdir(exist_ok=True, parents=True)
        with (output / filename).open("x", encoding="utf8", newline="\n") as stream:
            stream.write(code)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("chapter", choices=sorted(SCRIPTS))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    extract(args.chapter, args.output)
