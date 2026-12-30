"""Join source comparisons without promoting bibliography entries to proofs."""
import argparse
from collections import Counter, defaultdict
import csv
from datetime import date
from hashlib import sha256
import io
import json
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "Verification/Scripts"))
from bibliography import pattern, publication_fields
from check_readme import markdown_files, read


def data(rel):
    return json.loads((root / rel).read_bytes())


def rows(rel):
    with (root / rel).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def emit(name, table, write):
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerows(table)
    path = root / "References" / name
    if write:
        path.write_text(buf.getvalue(), encoding="utf-8", newline="\n")
    assert path.read_text(encoding="utf-8") == buf.getvalue(), name + " is stale"


def titles(write):
    # Keep the original screen unchanged. The extra vocabulary is a search aid only.
    extra = {
        "interface": r"\bfeti\b|\bbddc\b|balancing domain|substructur|mortar|steklov|poincar[eé] operator|schur complement|interface problem",
        "subspaces": r"projection[s]? (method|algorithm|on|onto)|alternat(ing|e).*project|product.*projection|subspace decomposition|space decomposition|subspace iteration|alternier|alterniren",
        "multilevel": r"multigrid|multi.grid|multilevel|multi.level|coarse (space|grid|correction)|stable decomposition",
        "acceleration": r"aitken|anderson acceleration|quasi.newton|secant|gmres|krylov|precondition|conjugate gradient|waveform relaxation",
        "coupling": r"neural operator|operator learning|deeponet|operator inference|physics.informed|fluid.structure|partitioned (procedure|solver|method)|non.intrusive|co.simulation",
    }
    graph = data("References/history.json")
    metadata = rows("References/doi_registry.csv")
    for row in metadata:
        title, year = publication_fields(row["doi"], row["title"], row["issued_year"])
        row.update(title=title, issued_year=str(year))
    ids = set(graph["nodes"])
    assert ids == {r["doi"] for r in metadata if r["citation_graph"] == "1"}
    table = [["doi", "year", "title", "original_match", "additional_topics"]]
    old = new = 0
    for r in sorted(metadata, key=lambda x: (x["issued_year"], x["doi"])):
        if r["doi"] not in ids:
            continue
        title = r["title"]
        hit = bool(re.search(pattern, title, re.I))
        tags = [k for k, rx in extra.items() if re.search(rx, title, re.I)]
        old += int(hit)
        new += int(not hit and bool(tags))
        table.append([r["doi"], r["issued_year"], title, int(hit), " ".join(tags)])
    assert len(table) == len(ids)+1
    emit("screen.csv", table, write)
    return len(ids), old, new


def check_preprints():
    """Check identifiers and version suffixes against the archived arXiv metadata."""
    refs = defaultdict(Counter)
    pattern = re.compile(
        r"https?://arxiv\.org/(?:abs|pdf|html)/"
        r"(\d{4}\.\d{4,5}|[a-z.-]+/\d{7})(v\d+)?(?=\.pdf\b|[^\w.]|$)"
    )
    for path in markdown_files():
        for key, version in pattern.findall(read(path)):
            refs[key][version] += 1

    records = rows("References/preprints.csv")
    assert len(records) == len(refs)
    assert {r["arxiv_id"] for r in records} == set(refs)
    for r in records:
        key = r["arxiv_id"]
        assert r["landing_page"] == "https://arxiv.org/abs/" + key
        assert r["title"] and r["authors"] and date.fromisoformat(r["first_submitted"]), key
        assert r["checked_local_date"] in {"2026-12-23", "2026-12-25", "2026-12-26", "2026-12-27", "2026-12-30"}, key
        history = r["version_history"].split()
        assert history and history == [f"v{i+1}" for i in range(len(history))], key
        cited = set(refs[key]) - {""}
        assert cited <= set(history), (key, cited - set(history))
        assert r["cited_versions"].split() == [v for v in history if v in cited], key
        assert int(r["unversioned_links"]) == refs[key][""], key
        assert int(r["versioned_links"]) == sum(refs[key][v] for v in cited), key
    print(len(records), "arXiv records,", sum(sum(c.values()) for c in refs.values()), "references")


def check_retrievals():
    """Group the seven inventories by the SHA-256 digest of the edition consulted."""
    files = [r for r in data("References/reading.json") if r.get("sha256")]
    for path in ("editions.csv", "Archive/reading.csv", "passages.csv", "schur_sources.csv"):
        files.extend(rows("References/" + path))
    for study in ("Recovery", "SolverBridge"):
        for r in data(f"Supplements/{study}/sources.json")["sources"]:
            if r.get("pdf_sha256"):
                files.append(dict(id=r["id"], sha256=r["pdf_sha256"],
                                  url=r.get("retrieved_from") or r["read_from"]))

    editions = defaultdict(set)
    for r in files:
        key = r.get("id") or r["edition"]
        url = r["url"].partition("#")[0].replace("https://arxiv.org/abs/", "https://arxiv.org/pdf/")
        assert re.fullmatch("[a-f0-9]{64}", r["sha256"]), key
        editions[r["sha256"]].add((key, url))

    records = rows("References/retrieval.csv")
    assert len(records) == len(editions) == len({r["edition"] for r in records})
    assert {r["recorded_sha256"] for r in records} == set(editions)
    for r in records:
        key, digest = r["edition"], r["retrieved_sha256"]
        assert (key, r["url"]) in editions[r["recorded_sha256"]], key
        assert r["checked_local_date"] == "2026-12-23", key
        assert r["download_url"].startswith("https://"), key
        if r["download_url"] != r["url"]:
            assert r["status"] == "match", key
        if digest:
            assert re.fullmatch("[a-f0-9]{64}", digest), key
            assert r["status"] == ("match" if digest == r["recorded_sha256"] else "different"), key
        else:
            assert r["status"] in {"access_page", "connection_error"}, key
    totals = Counter(r["status"] for r in records)
    assert totals == dict(match=113, different=2, access_page=4, connection_error=2), totals
    # Keep the original retrieval outcomes even when a later copy is readable.
    followup = rows("References/retrieval_followup.csv")
    exceptions = {r["edition"]: r for r in records if r["status"] != "match"}
    assert len(followup) == len(exceptions) == 8
    assert {r["edition"] for r in followup} == set(exceptions)
    assert Counter(r["followup_mode"] for r in followup) == {
        "pdf_text": 4, "scan_review": 1, "indexed_pdf_text": 3}
    for r in followup:
        key = r["edition"]
        original = exceptions[key]
        assert r["original_status"] == original["status"], key
        assert r["recorded_sha256"] == original["recorded_sha256"], key
        assert r["prior_retrieved_sha256"] == original["retrieved_sha256"], key
        assert r["checked_local_date"] == "2026-12-26", key
        assert r["url"].startswith("https://") and r["locator"] and r["observation"], key
        if r["followup_mode"] == "indexed_pdf_text":
            assert not any(r[f] for f in ("followup_sha256", "pdf_pages", "pdf_locators")), key
        else:
            assert re.fullmatch("[a-f0-9]{64}", r["followup_sha256"]), key
            assert r["followup_sha256"] != r["recorded_sha256"], key
            pages = [int(x) for x in r["pdf_locators"].split(",")]
            assert pages and 1 <= min(pages) <= max(pages) <= int(r["pdf_pages"]), key
    print("Cross-checked follow-up records for 5 alternate PDFs and 3 indexed texts.")
    print(len(files), "source records,", len(records), "files,", totals["match"], "matching digests")


def download_digest(url):
    from urllib.request import Request, urlopen

    req = Request(url, headers={"User-Agent": "LeanDDM-reference-check/1.0"})
    with urlopen(req, timeout=35) as response:
        first = response.read(1024)
        if b"%PDF-" not in first and not first.startswith(b"%!PS"):
            raise ValueError("expected a PDF or PostScript file")
        h = sha256(first)
        for chunk in iter(lambda: response.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def retrieve(key):
    """Stream a single edition without writing to the historical record."""
    from http.client import HTTPException
    from time import sleep

    index = {r["edition"]: r for r in rows("References/retrieval.csv")}
    if key not in index:
        raise SystemExit("Choose an edition from References/retrieval.csv")
    r = index[key]
    # Prefer the copy used for the comparison. Retry transient connection failures.
    for url in dict.fromkeys((r["download_url"], r["url"])):
        for attempt in range(2):
            try:
                digest = download_digest(url)
            except ValueError as err:
                print(url, err, file=sys.stderr)
                break
            except (OSError, HTTPException) as err:
                print(url, err, file=sys.stderr)
                if attempt == 0:
                    sleep(4)
                continue
            print(key, digest, url)
            if digest != r["recorded_sha256"]:
                raise SystemExit("File differs from the cited edition. Check the passage and pagination.")
            return
    raise SystemExit("No file was obtained. The digest comparison is inconclusive.")


def main():
    if not __debug__:
        raise SystemExit("Assertions are required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--pdf-map", type=Path, help="private JSON object mapping edition IDs to files")
    parser.add_argument("--retrieve", metavar="EDITION", help="compare one live download with the original digest")
    args = parser.parse_args()
    check_retrievals()
    check_preprints()
    if args.retrieve:
        return retrieve(args.retrieve)
    mapping = json.loads(args.pdf_map.read_bytes()) if args.pdf_map else {}
    proofs = rows("Verification/Proofs.csv")
    index = {r["id"]: r for r in proofs}
    assert len(index) == len(proofs)
    supp = {k for k, r in index.items() if r["source_status"] == "supplement_chapter"}
    core = index.keys() - supp
    # This audit covers the atlas and reaction exports, even when a
    # kernel theorem is really the projection of a field from a structure.
    sys.path.insert(0, str(root / "Visualization"))
    from importlib.util import module_from_spec, spec_from_file_location
    spec = spec_from_file_location("point_kinds", root / "Visualization/check_sources.py")
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    points, kinds = mod.classify()
    sources = {r["module"]: r for r in rows("Supplements/Probes/sources.csv")}
    probes = set()
    for item in rows("Supplements/Probes/claims.csv"):
        if item["kind"] != "theorem" or not item["module_line"]:
            continue
        source = sources[item["module"]]
        name = item["id"]
        assert name not in index
        index[name] = dict(source=source["source"], source_id="", source_status="probe_chapter",
                           line=str(int(source["offset"]) + int(item["module_line"])))
        probes.add(name)
    # Require a disjoint, exhaustive partition of the rendered graph. Companion
    # roles and source comparisons are checked separately by check_paths.py and the chapter verifiers.
    ref_rows = mod.companion_records()
    other = {r["theorem"] for r in ref_rows}
    assert len(other) == len(ref_rows) == 3914
    assert not other.intersection(index)
    assert set(points.values()) == set(index) | other
    assert len(points) == len(index) + len(other)
    for r in ref_rows:
        loc = (root / r["source"], int(r["line"]))
        assert points[loc] == r["theorem"] and mod.lines(loc[0])[loc[1]-1].startswith("theorem ")
    category = {}
    for name, p in index.items():
        loc = (root / p["source"], int(p["line"]))
        assert points[loc] == name
        token = mod.lines(loc[0])[loc[1]-1].split()[0]
        category[name] = ("theorem" if token in ("theorem", "private") else
                          "instance" if token == "instance" else "field_projection")
    editions = {}
    comparisons = defaultdict(list)
    previous = set()
    for group in ("Recovery", "SolverBridge"):
        items = data("Supplements/" + group + "/sources.json")["sources"]
        assert len(items) == len({r["id"] for r in items})
        for r in items:
            name = r["declaration"]
            p = index[name]
            anchor = r.get("source_path", "Supplements/SolverBridge/" + r.get("target", ""))
            assert anchor == p["source"] + "#L" + p["line"], (group, name)
            assert r["comparison"] and (r.get("locations") or r.get("passage"))
            comparisons[name].append(group + "/" + r["id"])
            previous.add(name)

    entries = rows("References/passages.csv")
    assert len({r["key"] for r in entries}) == len(entries)
    reading = {r["id"]:r for r in data("References/reading.json")}
    selected = set()
    categories = {"variant", "edition", "model", "contrast", "comparison", "counterexample"}
    for r in entries:
        k = r["edition"]
        sig = (r["sha256"], r["pdf_pages"], r["url"])
        assert sig == editions.setdefault(k, sig)
        assert r["url"].startswith("https://") and re.fullmatch("[0-9a-f]{64}", r["sha256"])
        assert 1 <= int(r["page"]) <= int(r["pdf_pages"])
        assert r["locator"] and r["relation"] in categories and r["scope"]
        if k in reading and "sha256" in reading[k]:
            assert reading[k]["sha256"] == sig[0]
        names = r["declarations"].split()
        assert names and len(set(names)) == len(names)
        for name in names:
            assert name in index, name
            selected.add(name)
            comparisons[name].append("Passage/" + r["key"])

    if args.pdf_map:
        for k, (digest, _, _) in editions.items():
            assert sha256(Path(mapping[k]).read_bytes()).hexdigest() == digest, k
        print("Local PDF hashes matched", len(editions))

    links = rows("Supplements/Atlas/dependencies.csv") + rows("Supplements/Probes/edges.csv")
    inputs = defaultdict(set)
    for r in links:
        if r["in_body"] == "1" and r["self_reference"] == "0" and r["prerequisite"] in index:
            inputs[r["user"]].add(r["prerequisite"])
    coverage = [["id", "category", "file", "line", "register_status", "register_source",
                 "comparison_keys", "direct_theorem_inputs"]]
    grouped = defaultdict(Counter)
    for name, p in sorted(index.items()):
        c = grouped[p["source"]]
        c["statements"] += 1
        c["core"] += int(name in core)
        c["earlier"] += int(name in previous)
        c["selected"] += int(name in selected)
        c["unmapped"] += int(name not in core and not comparisons[name])
        coverage.append([name, category[name], p["source"], p["line"], p["source_status"], p["source_id"],
                         " ".join(comparisons[name]), " ".join(sorted(inputs[name]))])
    emit("coverage.csv", coverage, args.write)
    summary = [["file", "statements", "core", "earlier", "selected", "unmapped"]]
    summary += [[k] + [v[f] for f in summary[0][1:]] for k, v in sorted(grouped.items())]
    emit("by_file.csv", summary, args.write)
    stats = (len(index), len(core), len(supp), len(previous & supp), len((selected & supp) - previous),
             len(supp - previous - selected), len(entries), len(editions), len(selected), len(probes), len(probes & selected),
             kinds["theorem"] + kinds["private theorem"] - len(other), *titles(args.write))
    assert sum(r[-1] for r in summary[1:]) == stats[5] + stats[9] - stats[10]
    print("Register, core, supplement, previous, added, unassigned, passages, editions,"
          " selected, probes, selected probes, explicit theorems, titles, original, extra", stats)
    # Audit counts on the reader's page are intentionally fixed to this revision.
    note = (root / "References/ClaimAudit.md").read_text(encoding="utf-8")
    assert "<!-- checked-counts " + " ".join(map(str, stats)) + " -->" in note, "Review audit counts"
    for r in entries:
        name = r["declarations"].split()[0]
        p = index[name]
        path = p["source"] + ("?plain=1" if p["source"].endswith(".md") else "")
        label = name.removeprefix("DDM.")
        row = (f"| {r['key']} | [{r['authors']} ({r['year']})](<{r['url']}#page={r['page']}>)"
               f" · {r['locator']} | {r['scope']} | [`{label}`](../{path}#L{p['line']}) |")
        assert note.splitlines().count(row) == 1, r["key"]


if __name__ == "__main__":
    main()
