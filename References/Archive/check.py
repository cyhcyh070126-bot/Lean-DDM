"""Compare two specific Bjørstad BibTeX snapshots with deposited metadata.

Run without arguments for the offline audit. The --early and --later modes parse
the two byte-pinned inputs. The parser is intentionally limited to those files.
"""
import argparse
from collections import Counter, defaultdict
import csv
from hashlib import sha256
import html
import io
import json
from pathlib import Path
import re
import unicodedata
from urllib.parse import unquote

HERE = Path(__file__).resolve().parent
EARLY = "219787337e25f51a1f781e6bc462dac920f331cba545be2e507e8223b43d4969"
LATER = "e0526428787336bf9c3be268303ae45128dbc70e84bbf0a209e1a202e91d113c"
TOPICS = {
    "Schwarz": r"schwar[t]?z",
    "overlap": r"overlap|nonoverlap",
    "substructure": r"substructur|schur complement|steklov|poincar.{1,3} operator",
    "transmission": r"interface|transmission|robin|neumann|dirichlet",
    "balancing": r"\bfeti|\bbddc|balanc(ing|ed)",
    "nonmatching": r"mortar|non[- ]?match|non[- ]?conform|non[- ]?coincid",
    "iterative": r"precondit|krylov|conjugate grad|gmres",
    "multilevel": r"multigrid|multi[- ]?level|coarse|hierarch",
    "inexact": r"inexact|approximat|incomplete",
    "nonlinear": r"non[- ]?linear|newton",
    "evolution": r"parabolic|hyperbolic|wave |time[- ]",
    "mechanics": r"elastic|deform|fracture|plastic|solid mechani",
    "parallel": r"parallel|distributed|asynchron",
}


def norm(s):
    s = html.unescape(re.sub("<[^>]+>", " ", s))
    s = s.replace(r"\o", "o").replace(r"\ss", "ss")
    return re.sub(r"[^a-z0-9]", "", unicodedata.normalize("NFKD", s.casefold()))


def digest(s):
    return sha256(s.encode()).hexdigest()


def field(part, name):
    match = re.search(r'(?mi)^  ' + name + r'\s*=\s*"((?:[^"\\]|\\[\s\S])*)"', part)
    return " ".join(match[1].split()) if match else ""


def inputs(path, checksum):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == checksum
    text = raw.decode("latin1")
    entries = list(re.finditer(r"(?m)^@(\w+)\s*\{([^,\n]+),", text))
    for i, start in enumerate(entries):
        typ, key = start.groups()
        if typ in ("String", "Comment", "Preamble"):
            continue
        p = text[start.start():entries[i+1].start() if i+1 < len(entries) else None]
        title, year, doi = (field(p, name) for name in ("title", "year", "DOI"))
        assert title and year
        original = re.split(r"\.\s*\(\{(?:German|French|Russian)\}", title)[0]
        topics = " ".join(t for t, pat in TOPICS.items() if re.search(pat, title, re.I))
        yield dict(key=key, kind=typ, year=year, title_hash=digest(norm(title)),
                   native_hash=digest(norm(original)), pages=field(p, "pages"), topics=topics,
                   input_doi=unquote(re.sub(r"^https?://(?:dx\.)?doi\.org/", "", doi)).lower())


def read(path):
    with (HERE / path).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def emit(path, rows, write):
    result = io.StringIO()
    w = csv.DictWriter(result, fieldnames=list(rows[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    if write:
        (HERE/path).write_text(result.getvalue(), encoding="utf-8", newline="\n")
    assert (HERE/path).read_text(encoding="utf-8") == result.getvalue(), path


def registry(directory, later):
    for d in sorted(r["input_doi"] for r in later if r["input_doi"]):
        q = json.loads((directory / (digest(d)+".json")).read_bytes())
        issued = q["issued"]["date-parts"][0][0]
        yield dict(input_doi=d, resolved_doi=q["DOI"].lower(),
                   title=(q.get("title") or [""])[0],
                   issued=str(issued) if issued else "", first_family=(q["author"] or [""])[0],
                   volume=q.get("volume") or "", page=q.get("page") or "")


def reconcile(early, later, works):
    index = read("../doi_registry.csv")
    labels = {digest(norm(a["title"])):a for a in index if a["title"]}
    project = {a["canonical_doi"]:a for a in index}
    assert len(labels) == len(project) == len(index) == 550
    work = {r["input_doi"]:r for r in works}
    assert len(work) == len(works) == len({r["resolved_doi"] for r in works}) == 503
    assert set(work) == {r["input_doi"] for r in later if r["input_doi"]}
    buckets = defaultdict(list)
    for r in later:
        buckets[(r["year"],r["kind"],r["native_hash"])].append(r["key"])
    old = {}
    for r in early:
        ids = buckets[(r["year"],r["kind"],r["native_hash"])]
        if len(ids) > 1:
            assert set(ids)=={"Boergers:1989:NDD","Borgers:1989:NDD"} and r["key"] in ids
            candidate = r["key"]
        else:
            assert len(ids) == 1, r["key"]
            candidate = ids[0]
        assert candidate not in old
        old[candidate] = r["key"]
    assert len(old) == len(early) == 238
    for r in later:
        q = work.get(r["input_doi"], {})
        resolved = q.get("resolved_doi", "")
        title_hit = labels.get(r["native_hash"], {})
        title_id = title_hit.get("canonical_doi", "")
        # Keep title-only candidates separate even when the year agrees.
        if not resolved:
            status = "no crosswalk link" if not title_id else "title lead"
        elif r["key"]=="Cai:1996:ODD":
            assert "aid-nla79" in resolved and "aid-nla80" in title_id
            status = "wrong work in bibliography"
        elif r["key"]=="Bramble:1988:CPE":
            assert resolved=="10.2307/2008756" and title_id.endswith("0935071-x")
            status = "parallel identifiers"
        elif resolved in project:
            status = "identifier match"
        else:
            status = "outside frozen index"
        if not resolved:
            field_state = "absent"
        elif not q["title"]:
            field_state = "untitled metadata"
        elif r["title_hash"] == digest(norm(q["title"])):
            field_state = "normalized match"
        else:
            field_state = "inspect difference"
        pages = q.get("page", "")
        bib_start = r["pages"].split("-")[0].lower()
        page_check = "missing" if not pages else (
            "same start" if pages.split("-")[0].lower() == bib_start else "inspect start")
        yield dict(key=r["key"], year=r["year"], kind=r["kind"], key_1998=old.get(r["key"],""),
                   relation=status, resolved_doi=resolved, title_candidate=title_id,
                   candidate_year=title_hit.get("issued_year", ""), title_check=field_state,
                   issued=q.get("issued",""), page_check=page_check if resolved else "", topics=r["topics"])


def dates(result, directory, write):
    flagged = [r for r in result if r["resolved_doi"] and r["issued"] != r["year"]]
    if directory:
        data = []
        for r in flagged:
            doi = r["resolved_doi"]
            q = json.loads((directory / (digest(doi) + ".json")).read_bytes())
            assert q["DOI"].lower() == doi

            def date(k):
                parts = (q.get(k) or {}).get("date-parts", [[]])[0]
                return "-".join(str(x) for x in parts if x)

            data.append(dict(key=r["key"], doi=doi, year=r["year"], issued=date("issued"),
                             print_date=date("published-print"), online_date=date("published-online")))
    else:
        data = read("dates.csv")
    emit("dates.csv", data, write)
    assert len(data) == len(flagged) == 71
    for a, b in zip(data, flagged, strict=True):
        assert (a["key"], a["doi"], a["year"], a["issued"][:4]) == (
            b["key"], b["resolved_doi"], b["year"], b["issued"])
    assert sum(not r["issued"] and not r["print_date"] and not r["online_date"] for r in data) == 54
    assert sum(r["year"] == r["print_date"][:4] and r["issued"] == r["online_date"]
               for r in data) == 11
    assert sum(bool(r["issued"]) and not r["print_date"] for r in data) == 2
    assert sum(bool(r["print_date"]) and r["year"] != r["print_date"][:4] for r in data) == 4


def exceptions(result):
    records = read("exceptions.csv")
    expect = [r["key"] for r in result if r["title_check"] in
              {"untitled metadata", "inspect difference"} or r["page_check"] == "inspect start"]
    assert len(expect) == 36 and [r["key"] for r in records] == expect
    assert all(r["observation"] and r["decision"] for r in records)
    assert [r["key"] for r in records if r["decision"] == "reject DOI"] == ["Cai:1996:ODD"]
    assert Counter(r["page_check"] for r in result if r["resolved_doi"]) == {
        "same start": 457, "inspect start": 19, "missing": 27}
    assert sum(not r["topics"] for r in result) == 796
    assert sum("Schwarz" in r["topics"] and r["relation"] == "outside frozen index"
               for r in result) == 25


def reading(file):
    entries = read("reading.csv")
    notes = (HERE / "Reading.md").read_text(encoding="utf-8")
    locations = json.loads(file.read_bytes()) if file else None
    by_id = {r["edition"] for r in entries}
    assert len(by_id) == len(entries) == 7
    if file:
        assert by_id == locations.keys()
    old = {row["sha256"] for fn in ("passages", "schur_sources", "editions")
           for row in read("../" + fn + ".csv")}
    assert len(old) == 55
    leads = {r["key"] for r in read("comparison.csv") if r["relation"] == "outside frozen index"}
    assert {r["record"] for r in entries} & leads == {"Bru:2004:OAM", "Dohrmann:2008:DDL"}
    for r in entries:
        assert r["url"] + "#page=" + r["page"] in notes
        assert 1 <= int(r["page"]) <= int(r["pdf_pages"])
        assert re.fullmatch("[0-9a-f]{64}", r["sha256"]) and r["sha256"] not in old
        if file:
            assert sha256(Path(locations[r["edition"]]).read_bytes()).hexdigest() == r["sha256"]
        old.add(r["sha256"])
    print("Distinct fingerprints across four source comparisons", len(old))


def main():
    if not __debug__:
        raise SystemExit("Assertions required")
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--pdf-map",type=Path)
    arg.add_argument("--early",type=Path)
    arg.add_argument("--later",type=Path)
    arg.add_argument("--crossref-dir",type=Path)
    arg.add_argument("--date-dir",type=Path)
    arg.add_argument("--write",action="store_true")
    args=arg.parse_args()
    if args.write:
        assert args.early and args.later and args.crossref_dir and args.date_dir
    early = list(inputs(args.early,EARLY)) if args.early else read("early.csv")
    later = list(inputs(args.later,LATER)) if args.later else read("later.csv")
    works = list(registry(args.crossref_dir,later)) if args.crossref_dir else read("works.csv")
    for name,rows in [("early.csv",early),("later.csv",later),("works.csv",works)]:
        emit(name,rows,args.write)
    assert len(later) == len({r["key"] for r in later}) == 1811
    assert len({r["key"] for r in early}) == 238
    assert sum(r["year"]=="19xx" for r in later)==2
    assert len({r["key"] for r in early} & {r["key"] for r in later}) == 230
    result=list(reconcile(early,later,works))
    emit("comparison.csv",result,args.write)
    same=sum(r["key"]==r["key_1998"] for r in result)
    bykey={r["key"]:r for r in result}
    assert same==228 and bykey["Smith:1990:DDAa"]["key_1998"]=="Smith:1990:DDAb"
    assert bykey["Smith:1990:DDAb"]["key_1998"]=="Smith:1990:DDAa"
    assert sum(r["input_doi"]!=r["resolved_doi"] for r in works)==3
    assert sum(bool(r["input_doi"]) for r in later)==503
    assert Counter(r["relation"] for r in result) == {
        "identifier match":20, "outside frozen index":481, "title lead":52,
        "parallel identifiers":1, "wrong work in bibliography":1, "no crosswalk link":1256}
    assert Counter(r["title_check"] for r in result) == {
        "absent":1308, "normalized match":474, "inspect difference":27, "untitled metadata":2}
    assert sum(1 for r in result if r["relation"]=="title lead" and
               r["year"]!=r["candidate_year"])==13
    assert sum(not r["issued"] for r in works)==54
    assert sum(r["year"]!=r["issued"] for r in result if r["issued"])==17
    dates(result, args.date_dir, args.write)
    exceptions(result)
    reading(args.pdf_map)
    print("Page comparison",Counter(r["page_check"] for r in result))
    print("Cross-edition keys",len(early),same,"unchanged")
    print("Project comparison",Counter(r["relation"] for r in result))
    print("Title comparison",Counter(r["title_check"] for r in result))
    print("Years absent or different",sum(not r["issued"] for r in works),
          sum(r["year"]!=r["issued"] for r in result if r["issued"]))


if __name__=="__main__":
    main()
