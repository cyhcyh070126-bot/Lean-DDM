"""Read exported text and cell coordinates from the three reader PDFs."""
import csv
from pathlib import Path
import re

import pdfplumber

HERE = Path(__file__).resolve().parent
ART = HERE.parent / "assets" / "readme"


def clean(page):
    text = page.extract_text()
    assert text and "\ufffd" not in text and "(cid:" not in text
    return text


def check_materials():
    with (HERE / "catalogue.csv").open(encoding="utf8", newline="") as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 112
    with pdfplumber.open(ART / "material-catalogue.pdf") as doc:
        page, = doc.pages
        clean(page)
        words = page.extract_words(x_tolerance=1, y_tolerance=1)

    def near(x, y):
        hits = [a["text"] for a in words
                if abs((a["x0"] + a["x1"])/2 - x*.72) < 3
                and abs((a["top"] + a["bottom"])/2 - y*.72) < 4]
        assert len(hits) == 1, (x, y, hits)
        return hits[0]

    titles = ["617", "618", "619", "620", "621", "FE", "Ref."]
    keys = titles[:5] + ["Nominal FE", "Reference"]
    for n, r in enumerate(rows):
        i, j = divmod(n, 7)
        y = 111 + 34*i
        assert near(81, y) == r["material"] == f"{i:04b}"
        assert r["start"] == keys[j]
        for h, key in enumerate(["reference", "center"]):
            x = 160 + h*545 + j*73 + 6*(j >= 5)
            assert near(x, 80) == titles[j]
            assert near(x, y) == r[key + "_ceiling_1e6"], (i, j, h)


def check_labels():
    section = (HERE / "README.md").read_text(encoding="utf8").split(
        "## Theory labels", 1)[1].split("## Follow a proof", 1)[0]
    labels = re.findall(r"\| \[([^]]+)\]\(", section)
    assert len(set(labels)) == len(labels) == 22
    with pdfplumber.open(ART / "proof-graph.pdf") as doc:
        page, = doc.pages
        text = clean(page)
        for label in labels:
            assert text.count(label) == 1, label
            text = text.replace(label, "")
        assert not text.strip(), text


def check_captions():
    titles = [
        "How overlap changes the number of sweeps",
        "Three reconstructions at the same interface update",
        "A small trace step can leave a large field error",
        "Stress transfer and displacement error",
        "Local Newton calls with matched Picard corrections",
        "Faster convergence of the learned interface map",
        "Checking force balance without a global solution",
    ]
    with pdfplumber.open(ART / "solver-figures.pdf") as doc:
        for i, (page, title) in enumerate(zip(doc.pages, titles, strict=True), 1):
            text = clean(page)
            assert text.splitlines()[1] == title and text.endswith(f"{i} / 7")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    check_materials()
    check_labels()
    check_captions()
    print("PDF text checked for 224 material bounds, 22 graph labels and 7 solver headings.")
