"""Cross-check source IDs, theorem coverage, Markdown links and DOI metadata offline."""
from collections import Counter, defaultdict
from datetime import date
from hashlib import sha256
from pathlib import Path
from urllib.parse import unquote, urlsplit
import argparse
import csv
import html
import json
import re
import sys
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "Verification/Scripts"))
from check_readme import LINK_PATTERN, anchors, lines_of, markdown_files, prose, read
from bibliography import publication_fields


def data(path):
    return json.loads((ROOT / path).read_bytes())


def table(path):
    with (ROOT / path).open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f))


def normalize(text):
    text = html.unescape(re.sub("<[^>]*>", "", text))
    return re.sub("[^a-z0-9]", "", unicodedata.normalize("NFKD", text.lower()))


def catalog():
    items = data("References/crossref.json")["entries"]
    graph = {row["doi"].lower(): row for row in items}
    assert len(graph) == len(items)
    for item in data("References/aliases.json")["matches"]:
        row = item["returned"]
        graph.setdefault(row["doi"].lower(), row)
    return graph


def check_math_markup(source, rel):
    """Catch known GitHub Markdown collisions in prose outside code fences."""
    # The order matters. Recognize protected math before ordinary code spans.
    spans = re.compile(r"\$`([^`\n]+)`\$|`+[^`]*`+|\\\$|\$([^$\n]+)\$|\$")
    for line in re.sub(r"\$\$.*?\$\$", "", source, flags=re.S).splitlines():
        if "$" not in line:
            continue
        # Two unprotected signs after punctuation may form a single emphasis span.
        signed = sum(len(re.findall(r"(?<!\w)_[+-]", m[2])) for m in spans.finditer(line) if m[2])
        assert signed < 2, (rel, "protect paired sign subscripts with backticks inside the dollar signs")
        for span in spans.finditer(line):
            assert span[0] != "$", (rel, "unmatched dollar", line[:120])
            value = span[1] or span[2]
            if value is None:
                continue
            # A table may consume even the backslash of a protected norm.
            assert not (line.lstrip().startswith("|") and "|" in value), (
                rel, span[0], "use named vertical delimiters in a table")
            if span[2] is not None:
                assert "*" not in value and not re.search(r"\\[^\w\s]", value), (
                    rel, span[0], "protect inline TeX with backticks inside the dollar signs")


def links():
    result = defaultdict(set)
    counts = Counter()
    for page in sorted(markdown_files()):
        rel = page.relative_to(ROOT).as_posix()
        source = prose(page)
        counts["pages"] += 1
        check_math_markup(source, rel)
        for token in re.findall(r"https?://(?:dx\.)?doi\.org/([^\s)>]+)", source, re.I):
            result[unquote(token).lower()].add(rel)
        for match in re.finditer(LINK_PATTERN, source):
            value = (match[1] or match[2]).strip("<>")
            assert "`" not in value, (rel, value)
            url = urlsplit(value)
            if url.scheme or url.netloc:
                continue
            counts["local links"] += 1
            path = (page.parent / unquote(url.path)).resolve() if url.path else page
            assert path.is_relative_to(ROOT) and path.exists(), (rel, value)
            tag = unquote(url.fragment)
            if re.fullmatch(r"L\d+(?:-L?\d+)?", tag):
                counts["line anchors"] += 1
                if path.suffix == ".md":
                    assert "plain=1" in url.query.split("&"), (rel, value, "open the source view")
                lines = lines_of(path)
                lo, *hi = [int(n) for n in re.findall(r"\d+", tag)]
                assert 1 <= lo <= (hi or [lo])[0] <= len(lines), (rel, value)
                named = re.search(r"\[`([\w.]+)`\]\($", source[max(0, match.start()-160):match.start()+2])
                if named and path.suffix in (".lean", ".md") and not named[1].startswith("_private."):
                    assert named[1].split(".")[-1] in lines[lo-1], (rel, value, named[1])
            elif tag and path.suffix == ".md":
                counts["heading anchors"] += 1
                assert tag in anchors(path), (rel, value)
    print("Markdown", dict(counts))
    return result


def registry():
    graph = catalog()
    uses = links()
    rows = table("References/doi_registry.csv")
    ids = {r["doi"] for r in rows}
    assert len(ids) == len(rows) and ids == set(uses) | set(graph), sorted(ids ^ (set(uses) | set(graph)))
    updates = {}
    for r in rows:
        d = r["doi"]
        assert d == r["canonical_doi"].lower() and r["title"].strip()
        assert r["registry"] in ("Crossref", "DataCite") and date.fromisoformat(r["checked_utc"])
        assert r["linked_from"] == " ".join(sorted(uses.get(d, ()))), d
        assert int(r["citation_graph"]) == int(d in graph)
        if d in graph:
            title, year = publication_fields(d, r["title"], r["issued_year"])
            assert normalize(graph[d]["title"]) == normalize(title), d
            assert graph[d]["year"] and str(graph[d]["year"]) == str(year), d
        updates[d] = (r["updates"], r["updated_by"])
    for first, second, kind in [("10.1016/j.cma.2017.02.006", "10.1016/j.cma.2017.10.031", "erratum"),
                                ("10.1016/j.cam.2014.03.031", "10.1016/j.cam.2015.04.031", "addendum")]:
        assert updates[first][1] == kind + " " + second
        assert updates[second][0] == kind + " " + first
    print(len(graph), "historical records,", len(uses), "linked identifiers,", len(ids), "in the union")


def core(mathlib=None):
    items = data("Verification/TheoremInventory.json")
    refs = items["sources"]
    assert refs == {r["id"]:r for r in data("References/reading.json")}
    rev = next(p["rev"] for p in data("lake-manifest.json")["packages"] if p["name"] == "mathlib")
    library = table("References/mathlib.csv")
    assert {x["source_id"] for x in library} == {k for k, v in refs.items() if "mathlib4/blob/" in v["url"]}
    for x in library:
        base = "https://github.com/leanprover-community/mathlib4/blob/" + rev + "/" + x["path"]
        assert x["permalink"] == base + "#L" + x["line"]
        assert refs[x["source_id"]]["url"].split("#")[0] == base
        if mathlib:
            path = (mathlib / x["path"]).resolve()
            assert path.is_relative_to(mathlib.resolve())
            content = read(path)
            assert sha256(content.encode()).hexdigest() == x["sha256_lf"], path
            assert x["declaration"].split(".")[-1] in content.splitlines()[int(x["line"])-1], x
    direct = {(x["source_id"], x["declaration"]) for x in library}
    notes, mappings = data("docs/Blueprint/review.json"), data("docs/Blueprint/sources.json")
    kernel = {v["id"]:v for v in data("Verification/kernel.json")}
    types = {x["id"]:x for x in table("Verification/Proofs.csv")}
    counts = Counter()
    for item in items["records"]:
        if item["kind"] != "theorem":
            continue
        k = item["id"]
        claim = mappings.get(k)
        r = types[k]
        assert r["lean_type"] == " ".join(item["statement"].split()) == " ".join(kernel[k]["type"].split())
        assert int(r["line"]) == item["line"] and r["source"] == item["lean_file"]
        assert item["summary_scope"] == "declaration"
        for title, field in (("formula","formula"), ("assumptions","assumptions"), ("argument","proof_summary")):
            assert notes[k][title].strip() and notes[k][title] == item[field], k
        if not claim:
            counts["background"] += 1
            assert item["source_status"] == "background_only" and r["source_status"] == "core_background"
            assert not r["source_id"] and not r["locator"]
            continue
        assert claim == item["crosswalk"] and claim["source"] == r["source_id"] in refs
        assert r["source_status"] == claim["relation"] and r["locator"] == claim["locator"]
        if claim["relation"] == "direct_library_use":
            assert (claim["source"], claim["locator"]) in direct
            assert claim["locator"] in kernel[k]["bodyRefs"]
            counts["direct library"] += 1
        else:
            counts["other source relations"] += 1
    assert counts == {"background":76, "direct library":50, "other source relations":331}, counts
    assert len(types) == 2104
    print("Core theorem notes", dict(counts))
    print("Library locators", len(library), "source files checked" if mathlib else "metadata only")


def originals(folder, files=None):
    for r in data("References/reading.json"):
        if not r.get("sha256"):
            continue
        ext = ".ps" if r["url"].lower().endswith(".ps") else ".pdf"
        path = Path(files[r["id"]]) if files else folder / (r["id"] + ext)
        raw = path.read_bytes()
        assert sha256(raw).hexdigest() == r["sha256"], r["id"]
        if ext == ".ps":
            pages = int(re.search(rb"%%Pages: (\d+)", raw)[1])
        else:
            import fitz
            with fitz.open(stream=raw, filetype="pdf") as pdf:
                pages = len(pdf)
        assert pages == r["pages"], r["id"]
        print(r["id"], pages, "pages verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="checkout containing the Mathlib directory")
    parser.add_argument("--originals", type=Path, help="locally held PDFs and PS named by reading ID")
    parser.add_argument("--file-map", type=Path, help="private JSON map from reading IDs to local files")
    args = parser.parse_args()
    core(args.mathlib)
    registry()
    if args.originals or args.file_map:
        originals(args.originals, json.loads(args.file_map.read_bytes()) if args.file_map else None)
