"""Check the landing page, figure index, proof sources and published media without a browser."""
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from urllib.parse import unquote, urlsplit
import subprocess
import sys
import json
import re

ROOT = Path(__file__).resolve().parents[2]
ATLAS = ROOT / "Supplements/Atlas"
MOTION = ROOT / "Visualization"
sys.path.insert(0, str(MOTION))
from build import build, table, companions
from single import bundle
import refresh


@lru_cache(None)
def read(path):
    return path.read_text(encoding="utf8")


@lru_cache(None)
def lines_of(path):
    """Split large Lean sources once per run, even for a long theorem index."""
    return read(path).splitlines()


def prose(path):
    # The proof companion contains entire Lean and Python modules in fences.
    return re.sub(r"^(```|~~~)(?!</pre>)[^\n]*\n.*?^\1[ \t]*$", "", read(path), flags=re.M | re.S)


@lru_cache(None)
def anchors(path):
    source = prose(path)
    ids = set(re.findall(r'<\w+ (?:id|name)="([^"]+)"', source))
    for heading in re.findall(r"^#{1,6} +(.+)$", source, flags=re.M):
        tag = re.sub(r"[^\w -]", "", heading.lower()).replace(" ", "-")
        ids.add(tag)
    return ids


LINK_PATTERN = r'\]\((<[^>]*>|[^)\s]+)\)|(?:href|src|srcset)="([^"]+)"'

def markdown_files():
    if (ROOT / ".git").exists():
        files = subprocess.check_output(
            ["git", "ls-files", "-z", "--", "*.md"], cwd=ROOT
        ).decode("utf8").rstrip("\0").split("\0")
    else:
        files = [p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*.md")
                 if not p.relative_to(ROOT).parts[0].startswith(".")
                 and "node_modules" not in p.parts]
    assert "README.md" in files and "References/Columns/Proofs.md" in files
    return [ROOT / name for name in files]


def links(page):
    source = prose(page)
    for match in re.finditer(LINK_PATTERN, source):
        ref = match[1] or match[2]
        url = urlsplit(ref.strip("<>"))
        if url.scheme or url.netloc:
            continue
        target = (page.parent / unquote(url.path)).resolve() if url.path else page
        assert target.is_relative_to(ROOT) and target.exists(), (page, ref)
        tag = unquote(url.fragment)
        if re.fullmatch(r"L\d+", tag):
            lines = lines_of(target)
            number = int(tag[1:])
            assert 0 < number <= len(lines), (page, ref)
            if page == ROOT / "README.md" and target.suffix == ".lean":
                # A line number can survive an edit and land inside a proof.
                line = lines[number - 1]
                assert re.match(r"\s*(?:(?:private|protected|noncomputable)\s+)*"
                                r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\b",
                                line), ("Expected a Lean declaration", ref, line)
        elif re.fullmatch(r"L\d+-L\d+", tag):
            lo, hi = map(int, tag[1:].split("-L"))
            assert 1 <= lo <= hi <= len(lines_of(target)), (page, ref)
        elif target.suffix == ".pdf" and tag.startswith("page="):
            # Only link indexed pages. The figure audit checks each page against its SVG.
            key = target.relative_to(ROOT).as_posix() + "@" + tag[5:]
            plate = [r.partition("|")[0] for r in read(MOTION / "plates.txt").splitlines()
                     if r.endswith("|" + key)]
            assert len(plate) == 1, (page, ref)
            if match[2]:
                image = re.match(r'[^>]*>\s*<picture>.*?<img src="([^"]+)"',
                                 source[match.end():], flags=re.S)
                assert image and (page.parent / image[1]).resolve() == ROOT / plate[0], (page, ref)
        elif tag:
            assert tag in anchors(target), (page, ref)
        yield target


def check_rotation(path, counts, mobile):
    from collections import Counter
    from xml.etree import ElementTree as ET

    svg = ET.parse(path).getroot()
    ns = "{http://www.w3.org/2000/svg}"
    assert svg.tag == ns + "svg" and int(svg.attrib["width"]) >= 2160
    assert not any(node.tag in {ns + "script", ns + "image", ns + "foreignObject"} for node in svg.iter())
    kinds = Counter()
    for stroke in svg.iter(ns + "path"):
        kinds[stroke.attrib["data-kind"]] += stroke.attrib["d"].count("M")
    assert kinds["edge"] + kinds["spine"] == counts["links"]
    assert kinds["theorem"] == kinds["tip"] == counts["leaves"]
    assert kinds["module"] == counts["nodes"]
    assert kinds["leader"] == kinds["focus"] == 31
    labels = list(svg.iter(ns + "text"))
    assert len(labels) == (62 if mobile else 31)
    for node in list(svg.iter(ns + "path")) + labels:
        anim = node.find(ns + "animate")
        assert anim is not None and anim.attrib["repeatCount"] == "indefinite"
        key = "y" if node.tag == ns + "text" else "d"
        assert anim.attrib["attributeName"] == key and anim.attrib["dur"] == "20s"
        values = anim.attrib["values"].split(";")
        assert len(values) == 29 and values[0] == values[-1] == node.attrib[key]
        assert len(set(values)) > 1
        if key == "d":
            assert len({v.count("M") for v in values}) == 1


def check_collapsed_math(path, source):
    # GitHub renders inline math inside details, but can leave display blocks as text.
    for section in re.finditer(r"<details\b[^>]*>.*?</details\s*>", source, re.I | re.S):
        display = re.search(r"^[ \t]*(?:\$\$|(?:```|~~~)math\b)", section[0], re.I | re.M)
        if display:
            line = source.count("\n", 0, section.start() + display.start()) + 1
            raise AssertionError(f"{path}:{line}: move the display formula outside <details>")



def check_vertex_data():
    """Compare the printed columns with rational predictions independently of SciPy."""
    from csv import DictReader
    from fractions import Fraction as Q
    from itertools import product

    base = ROOT / "References/Interfaces"
    names = {"weight_detail.svg", "assembly.svg", "coarse.svg", "refinement.svg", "correction.svg",
             "correction.csv", "refinement.csv", "draw_mesh.py", "mesh.py", "mesh.pdf"}
    saved = read(base / "mesh.sha256").splitlines()
    assert {line.split()[1] for line in saved} == names
    for line in saved:
        digest, path = line.split()
        assert sha256((base / path).read_bytes()).hexdigest() == digest, path
    rows = list(DictReader(read(base / "refinement.csv").splitlines()))
    cases = set(product((2, 4, 8, 16, 32, 64), (1, 4, 16, 64, 256), ("equal", "coefficient")))
    sweep = {Q(i, 40) for i in range(41)}
    assert len(rows) == len(cases) + len(sweep)
    for r in rows:
        n, b, rule = int(r["n"]), int(r["contrast"]), r["rule"]
        if rule == "sweep":
            assert (n, b) == (16, 16)
            t = Q(r["left_weight"])
            sweep.remove(t)
        else:
            cases.remove((n, b, rule))
            t = Q(1, 2) if rule == "equal" else Q(1, 1+b)
        assert abs(t-Q(r["left_weight"])) < Q(1, 10**13)
        assert (int(r["coarse_dofs"]), int(r["fine_dofs"])) == (2, n-1)
        k = (1+b)*(t*t + (1-t)**2/b)
        assert Q(r["measured_min"]) == 1
        for col in ("measured_max", "measured_ratio", "formula"):
            assert abs(k-Q(r[col])) <= Q(1, 10**8)
    assert not cases and not sweep
    scan = [(Q(row["measured_ratio"]), Q(row["left_weight"])) for row in rows
            if row["rule"] == "sweep"]
    assert min(scan) == (1 + Q(9, 6400), Q(1, 20))
    assert sum(v == min(scan)[0] for v, t in scan) == 1
    assert sum(Q(32,1000) <= t <= Q(87,1000) for v,t in scan) == 2
    data = list(DictReader(read(base / "correction.csv").splitlines()))
    assert len(data) == 17
    for i, r in enumerate(data):
        assert Q(r["height"]) == Q(i, 16)
        c, d = Q(r["corner_part"]), Q(r["fine_part"])
        assert abs(Q(r["reference"])-c-d) < Q(2, 10**10)
        assert abs(Q(r["equal_average"])-c-Q(289, 64)*d) < Q(4, 10**10)
        assert abs(Q(r["coefficient_average"])-c-d) < Q(2, 10**10)
    errors = [Q(r["equal_average"])-Q(r["reference"]) for r in data]
    assert max(errors) == errors[4] == Q(495,256)
    assert min(errors) == errors[12] == -Q(495,256)
    print("Vertex BDDC checked on 101 spectral rows and 17 trace nodes.")


def check_landing_math(source):
    """Leave space for two mounts of the README before the first paint.

    GitHub's math-renderer charges one unit per expression and per opening
    brace. The 2,000-unit total was observed in the client in January 2027.
    Check the page as a whole, including content inside closed disclosures.
    """
    parts = re.finditer(
        r"^(\x60{3}|~~~)([^\n]*)\n([\s\S]*?)^\1[ \t]*$|\$([^$\n]+)\$", source, re.M
    )
    expressions = [m[3] if m[1] else m[4] for m in parts
                   if not m[1] or m[2].strip() == "math"]
    units = sum(1 + expr.count("{") for expr in expressions)
    if 2 * units > 2000:
        raise ValueError(f"README mathematics may be truncated on a second render ({units} per pass)")
    if source.count("<var>") != source.count("</var>"):
        raise ValueError("Unpaired inline variable in README")
    print(f"README mathematics: {len(expressions)} expressions, {units} units per pass.")


def check():
    check_vertex_data()
    from check_diagrams import verify
    verify()
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    files = markdown_files()
    for page in files:
        check_collapsed_math(page.relative_to(ROOT), read(page))
    targets = [ref for page in files for ref in links(page)]
    gallery = set(links(ROOT / "docs/FIGURES.md"))
    for folder in ["References/Interfaces/Coupling/figures", "References/Figures", "References/Columns", "docs/figures", "Experiments", "Supplements", "Visualization/Website", "Visualization/routes"]:
        for path in (ROOT / folder).rglob("*"):
            if path.suffix in {".svg", ".png"}:
                assert path in gallery, path
    print(len(targets), "local links and embeds checked across", len(files), "documents")

    main = read(ROOT / "README.md")
    check_landing_math(main)
    for block in re.findall(r"<picture>(.*?)</picture>", main, flags=re.S):
        assert "max-width:" in block and "-mobile." in block, block[:120]
    graph, manifest = build()
    assert manifest == json.loads(read(MOTION / "manifest.json"))
    counts = manifest["counts"]
    assert read(MOTION / "proof-graph.html") == bundle(graph)
    template = read(MOTION / "viewer.html.in")
    from scene_math import validate
    validate()
    template = template.replace("/*EQUATIONS*/", read(MOTION / "scene_math.json"))
    template = template.replace("/*ENGINE*/", read(MOTION / "tree.js"))
    template = template.replace("/*VOLUME*/", read(MOTION / "volume.js"))
    payload = json.dumps(graph, separators=(",", ":"), ensure_ascii=False).replace("</", "<\\/")
    assert template.replace("/*DATA*/", payload) == read(MOTION / "explorer.html")
    records = table("declarations.csv")
    names = {r["id"]: r["module"] for r in records}
    edges = {(r["prerequisite"], r["user"]) for r in table("dependencies.csv")
             if r["prerequisite"] != r["user"]}
    module_edges = {(names[u], names[v]) for u,v in edges if names[u] != names[v]}
    roots = set(names.values()) - {v for _,v in module_edges}
    assert f"{len(roots)} root modules" in main
    totals = dict(nodes=len(set(names.values())), decl=len(names), deps=len(edges),
                  links=len(module_edges),
                  leaves=sum(1 for r in records if r["module_line"] and r["kind"] == "theorem"))
    for key, value in totals.items():
        assert counts[key] == value and f"{value:,}" in main, (key, value)
    extra = ATLAS.parent / "Probes"
    merged = json.loads(read(extra / "counts.json"))
    ref = companions("declarations.csv")
    ext = {r["id"] for r in ref}
    added = dict(nodes=len({r["module"] for r in ref}), decl=len(ext),
                 deps=sum(v in ext for u,v in edges), leaves=sum(bool(r["module_line"]) for r in ref))
    assert added == dict(nodes=42, decl=8412, deps=34509, leaves=3914)
    assert f"{added['leaves']:,} entries" in main
    assert f"{counts['routes']} step-by-step proofs" in main
    assert len({r['id'] for r in ref if r['module_line'] and r['module'] == 'Ref.ColumnCut'}) == 71
    assert len({r['id'] for r in ref if r['module_line'] and r['module'] == 'Ref.DualPrimal'}) == 1735
    assert len({r['id'] for r in ref if r['module_line'] and r['module'] == 'Ref.ForceLoop'}) == 1821
    assert {graph["decl"][i][0] for i in graph["snippets"]} & ext == {
        r["id"] for r in ref if r["module_line"]}
    assert sum(a.startswith("Ref.") for a,b in module_edges) == 55
    assert sum(b.startswith("Ref.") for a,b in module_edges) == 81
    for name, digest in manifest["companion_inputs"].items():
        assert sha256((ROOT / "References" / name).read_bytes()).hexdigest() == digest, name
    for key, group in [("nodes", "modules"), ("decl", "declarations"),
                       ("deps", "dependencies"), ("leaves", "located_theorems")]:
        assert totals[key] == merged["total_" + group] + added[key], group
    for name, digest in manifest["probe_inputs"].items():
        assert sha256((extra / name).read_bytes()).hexdigest() == digest, name
    # Test both picture elements. The AVIF sequences remain standalone downloads.
    from svg_motion import check_picture, verify_motion
    from image_sequence import check_loop
    base = "docs/figures/proof-graph"
    gallery_page = read(MOTION / "README.md")
    for doc, prefix in ((main, ""), (gallery_page, "../")):
        hero = doc.split("<picture>", 1)[1].split("</picture>", 1)[0]
        check_picture(hero, prefix + base, 680, "{}.png")
    for suffix, dims in (("", (1200, 960)), ("-mobile", (720, 1320))):
        ref = ROOT / f"{base}{suffix}.svg"
        check_rotation(ref, counts, bool(suffix))
        motion = ROOT / f"{base}-motion{suffix}.svg"
        verify_motion(ref.read_bytes(), motion.read_bytes())
        sequence = f"{base}{suffix}.avif"
        assert f"](../{sequence})" in gallery_page, sequence
        check_loop(ROOT / sequence, dims, fps=70)
        image = f"{base}{suffix}.png"
        data = (ROOT / image).read_bytes()
        assert data.startswith(b"\x89PNG\r\n\x1a\n") and b"acTL" not in data.split(b"IDAT", 1)[0]
    for name in ["proof-graph.webp", "proof-graph-mobile.webp"]:
        data = (MOTION / "media" / name).read_bytes()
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
    assert 'Visualization/media/orbit.mp4' in read(ROOT / 'docs/FIGURES.md')
    paths = sum(s.startswith("- ") for s in read(ATLAS / "Paths.md").splitlines())
    assert f"{paths} proof paths" in main
    assert "31&nbsp;theory&nbsp;labels" in main
    for name, digest in json.loads(read(MOTION / "manifest.json"))["inputs"].items():
        assert sha256((ATLAS / name).read_bytes()).hexdigest() == digest, name
    # Check the generated reading index against its source before verifying the figures.
    subprocess.run([sys.executable, "Verification/Scripts/site.py", "--check"], cwd=ROOT, check=True)
    refresh.check()
    refresh.verify_book()
    published = set(links(MOTION / "README.md")) | gallery
    for line in read(MOTION / "SHA256SUMS").splitlines():
        digest, name = line.split()
        path = MOTION / name
        assert path in published, name
    print("Graph counts, atlas inputs and published media match.", totals)


if __name__ == "__main__":
    check()
