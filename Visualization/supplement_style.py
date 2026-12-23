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


def style_panels(fig):
    """Split the embedded scripts' combined labels, preserving their vertical spacing."""
    from matplotlib.transforms import offset_copy
    from Visualization.typography import size, style_axes

    style_axes(fig)
    letters = []
    for ax in fig.axes:
        # Older plots use either an axes title, text in axes coordinates,
        # or a heading embedded in the spring diagram in data coordinates.
        left = ax.get_title(loc="left")
        if left:
            ax.set_title("", loc="left", pad=size(fig, 17))
            ax.title.set_text(left)
        elif ax.get_title():
            ax.set_title(ax.get_title(), pad=size(fig, 17))
        for title in (ax.title, *ax.texts):
            name = title.get_text()
            match = re.match(r"^(?:\((\w)\)|\$\\mathbf\{\((\w)\)\}\$)\s+(.+)$", name)
            if not match:
                continue
            a, b, text = match.groups()
            letter = a or b
            letters.append(letter)
            title.set_text(text)
            title.set_ha("center")
            coords = title.get_transform()
            if coords is ax.transData:
                x0, x1 = ax.get_xlim()
            else:
                x0, x1 = 0., 1.
            title.set_x((x0+x1)/2)
            ax.text(x0, title.get_position()[1], f"({letter})",
                    transform=offset_copy(coords, fig=fig, x=-size(fig, 4), units="points"),
                    ha="right", va=title.get_va(), fontsize=title.get_fontsize(),
                    weight="bold", color="black")
    # The deformed-mesh plates already have separate panel numbers.
    if not letters:
        for ax in fig.axes:
            for tag, title in zip(ax.texts, ax.texts[1:]):
                if re.fullmatch(r"\([a-d]\)", tag.get_text()):
                    letters.append(tag.get_text()[1])
                    title.set_x(.5)
    assert letters and sorted(letters) == list("abcdefghi"[:len(letters)]), letters


def extract(chapter, output):
    source = (ROOT / "Supplements" / chapter / "README.md").read_text(encoding="utf8")
    for filename in SCRIPTS[chapter]:
        code, = re.findall(r"^```python " + re.escape(filename) + r"\n(.*?)^```$",
                           source, re.MULTILINE | re.DOTALL)
        # Keep the experiment, annotation colors and original export settings.
        marker = "    fig.savefig("
        first = code.index(marker)
        code = (code[:first] + "    from Visualization.supplement_style import style_panels\n"
                "    style_panels(fig)\n" + code[first:])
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
