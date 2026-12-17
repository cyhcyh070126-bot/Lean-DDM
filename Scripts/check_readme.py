"""Check the landing page, figure index, proof sources and published media without a browser."""
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from urllib.parse import unquote, urlsplit
import csv
import json
import re

ROOT = Path(__file__).resolve().parents[1]
ATLAS = ROOT / "Supplements/Atlas"
MOTION = ROOT / "Animations"


@lru_cache(None)
def read(path):
    return path.read_text(encoding="utf8")


def prose(path):
    # The proof companion contains entire Lean and Python modules in fences.
    return re.sub(r"^(```|~~~)[^\n]*\n.*?^\1[ \t]*$", "", read(path), flags=re.M | re.S)


@lru_cache(None)
def anchors(path):
    source = prose(path)
    ids = set(re.findall(r'<\w+ (?:id|name)="([^"]+)"', source))
    for heading in re.findall(r"^#{1,6} +(.+)$", source, flags=re.M):
        tag = re.sub(r"[^\w -]", "", heading.lower()).replace(" ", "-")
        ids.add(tag)
    return ids


def links(page):
    # Only the inline links and raw HTML used on the index pages are needed.
    pattern = r'\]\(([^)\s]+)\)|(?:href|src|srcset)="([^"]+)"'
    for match in re.finditer(pattern, prose(page)):
        ref = match[1] or match[2]
        url = urlsplit(ref)
        if url.scheme or url.netloc:
            continue
        target = (page.parent / unquote(url.path)).resolve() if url.path else page
        assert target.is_relative_to(ROOT) and target.exists(), (page, ref)
        tag = unquote(url.fragment)
        if re.fullmatch(r"L\d+", tag):
            assert 0 < int(tag[1:]) <= len(read(target).splitlines()), (page, ref)
        elif tag:
            assert tag in anchors(target), (page, ref)
        yield target


def check():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    files = ["README.md", "Foundations.md", "FIGURES.md", "Proofs.md", "Animations/README.md", "Supplements/Atlas/Paths.md"]
    targets = [ref for name in files for ref in links(ROOT / name)]
    gallery = set(links(ROOT / "FIGURES.md"))
    for folder in ["assets/readme", "Figures", "Experiments", "Supplements", "Website"]:
        for path in (ROOT / folder).rglob("*"):
            if path.suffix in {".svg", ".png"}:
                assert path in gallery, path
    print(len(targets), "local links and embeds checked across", len(files), "documents")

    main = read(ROOT / "README.md")
    counts = json.loads(read(MOTION / "manifest.json"))["counts"]
    with (ATLAS / "declarations.csv").open(encoding="utf8", newline="") as f:
        records = list(csv.DictReader(f))
    names = {r["id"]: r["module"] for r in records}
    with (ATLAS / "dependencies.csv").open(encoding="utf8", newline="") as f:
        edges = {(r["prerequisite"], r["user"]) for r in csv.DictReader(f) if r["prerequisite"] != r["user"]}
    totals = dict(nodes=len(set(names.values())), decl=len(names), deps=len(edges),
                  links=len({(names[u], names[v]) for u, v in edges if names[u] != names[v]}),
                  leaves=sum(1 for r in records if r["module_line"] and r["kind"] == "theorem"))
    for key, value in totals.items():
        assert counts[key] == value and f"{value:,}" in main, (key, value)
    # Serve one rotating graph by default and a still on reduced-motion devices.
    hero = main.split("<picture>", 1)[1].split("</picture>", 1)[0]
    sources = re.findall(r'<source media="([^"]+)"[^>]*srcset="([^"]+)"', hero)
    assert sources == [
        ("(prefers-reduced-motion: reduce) and (max-width: 680px)", "assets/readme/proof-graph-mobile.png"),
        ("(prefers-reduced-motion: reduce)", "assets/readme/proof-graph.png"),
        ("(max-width: 680px)", "Animations/proof-graph-mobile.webp"),
    ]
    assert re.findall(r'<img src="([^"]+)"', hero) == ["Animations/proof-graph.webp"]
    for _, image in sources[:2]:
        data = (ROOT / image).read_bytes()
        assert data.startswith(b"\x89PNG\r\n\x1a\n") and b"acTL" not in data.split(b"IDAT", 1)[0]
    for name in ["proof-graph.webp", "proof-graph-mobile.webp"]:
        data = (MOTION / name).read_bytes()
        assert data[:4] == b"RIFF" and data[8:12] == b"WEBP"
        assert int.from_bytes(data[4:8], "little") + 8 == len(data)
        frames, loops, offset = 0, None, 12
        while offset < len(data):
            tag = data[offset:offset+4]
            size = int.from_bytes(data[offset+4:offset+8], "little")
            if tag == b"ANIM":
                loops = int.from_bytes(data[offset+12:offset+14], "little")
            if tag == b"ANMF":
                assert int.from_bytes(data[offset+20:offset+23], "little") == 50
                frames += 1
            offset += 8 + size + size % 2
        assert offset == len(data) and loops == 0 and frames == 200, name
    assert 'href="Animations/orbit.mp4"' in main
    paths = sum(s.startswith("- ") for s in read(ATLAS / "Paths.md").splitlines())
    assert f"{paths} proof paths" in main
    for name, digest in json.loads(read(MOTION / "manifest.json"))["inputs"].items():
        assert sha256((ATLAS / name).read_bytes()).hexdigest() == digest, name
    published = set(links(MOTION / "README.md")) | gallery
    for line in read(MOTION / "SHA256SUMS").splitlines():
        digest, name = line.split()
        path = MOTION / name
        assert path in published and sha256(path.read_bytes()).hexdigest() == digest, name
    print("Graph counts, atlas inputs and published media match.", totals)


if __name__ == "__main__":
    check()
