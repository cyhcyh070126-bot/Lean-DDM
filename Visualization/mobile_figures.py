"""Stack intact SVG panels for the narrow README layout. No plot is resampled."""
import argparse
from pathlib import Path
from xml.etree import ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT / "assets/readme"

# Each window consists of an input rectangle, destination origin and uniform scale.
# Coordinates are in the original SVG user units. Repeat the material column for
# the second table. Both halves use the original legend and the same units.
LAYOUT = {
    ART / "reaction-check.svg": (
        (864, 360), (432, 660), [
            (0, 0, 432, 309, 0, 0, 1),
            (432, 0, 432, 309, 0, 307, 1),
            (216, 309, 432, 51, 0, 609, 1),
        ]),
    ROOT / "Experiments/Figures/first_exchange.svg": (
        (864, 338.4), (432, 627), [
            (0, 0, 432, 289, 0, 0, 1),
            (432, 0, 432, 289, 0, 286, 1),
            (216, 289, 432, 49, 0, 576, 1),
        ]),
    ART / "reaction-bounds.svg": (
        (864, 630), (432, 1240), [
            (0, 0, 432, 315, 0, 0, 1),
            (432, 0, 432, 315, 0, 308, 1),
            (0, 315, 432, 315, 0, 616, 1),
            (432, 315, 432, 315, 0, 924, 1),
        ]),
    # Keep the two displacement fields together above their shared color bar.
    ART / "tube-section.svg": (
        (784.8, 608.4), (520, 1290), [
            (0, 0, 520, 332, 0, 0, 1),
            (520, 0, 264.8, 332, 122, 342, 1),
            (0, 334, 390, 230, 23, 684, 1.20),
            (392, 334, 392, 230, 11, 963, 1.20),
            (195, 565, 395, 43, 23, 1230, 1.20),
        ]),
    ART / "material-catalogue.svg": (
        (864, 547.2), (472, 1012), [
            (0, 0, 472, 465, 0, 0, 1),
            (0, 0, 81, 465, 0, 472, 1),
            (473.4, 0, 390.6, 465, 81, 472, 1),
            (130, 465, 604, 82, 2, 939, .775),
        ]),
}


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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for path, settings in LAYOUT.items():
        result = stack(path, *settings)
        target = ART / (path.stem.replace("_", "-")+"-mobile.svg")
        if args.write:
            target.write_bytes(result.encode("utf8"))
        if target.read_text(encoding="utf8") != result:
            raise ValueError(f"Stale mobile figure for {path.name}")
        print(target.name, "OK")
