"""Check the source index and optionally the exact PDF editions used in the study."""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
import unicodedata
from urllib.parse import quote, urlsplit


HERE = Path(__file__).resolve().parent


def normal(s):
    return " ".join(unicodedata.normalize("NFKC", s).split()).casefold()


def check_pdf(r, path):
    import pymupdf

    with path.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    assert digest == r["sha256"], (path, digest, "edition mismatch")
    with pymupdf.open(path) as document:
        assert len(document) == r["pages"], path
        for page, marker in r["markers"]:
            content = normal(document[page - 1].get_text())
            assert normal(marker) in content, (path, page, marker)


def identifier(r):
    first = [a.partition(",")[0] for a in r["authors"]]
    if len(first) > 2:
        return first[0] + " et al."
    return " and ".join(first)


def render(records):
    groups = defaultdict(list)
    for r in records:
        groups[r["topic"]].append(r)
    lines = [
        "# Source passages for nonlinear coupling",
        "",
        "The [comparison](Reading.md) relates these passages to the results. "
        "Page numbers count PDF sheets from one. Each title opens the first listed sheet. "
        "A publication link may lead to a revision with different numbering. "
        "The dates of arXiv records refer to first submission. "
        "Version suffixes identify the PDFs used.",
        "",
        "The [machine-readable index](sources.json) records the PDF digests and "
        "short page markers. [The checker](sources.py) can compare the exact files "
        "with those records. A matching marker locates a passage. Assessing its hypotheses "
        "and the interpretation below requires reading the passage in context.",
        "",
        " · ".join(f"[{title}](#{title.lower().replace(',', '').replace(' ', '-')})"
                   for title in groups),
        "",
    ]
    for group, rows in groups.items():
        lines += ["## " + group, ""]
        for r in rows:
            sheets = sorted({n for n, _ in r["markers"]})
            pp = "p. " if len(sheets) == 1 else "pp. "
            title = r["title"].replace("[", r"\[").replace("]", r"\]")
            dest = r["url"] + "#page=" + str(sheets[0])
            edition = r["date"]
            if r["url"].startswith("https://arxiv.org/"):
                edition += ", arXiv " + r["id"]
            lines += [
                f"**{identifier(r)}** ({edition}). [{title}](<{dest}>).",
                "",
                r["locator"] + ", " + pp + ", ".join(map(str, sheets)) + ". " + r["comparison"],
                "",
            ]
            if r["publication"]:
                link = r["publication"]
                if link.startswith("10."):
                    link = "https://doi.org/" + quote(link, safe="/._-")
                lines[-2] += f" [Publication]({link})"
    lines += ["[Study](README.md) · [Comparison](Reading.md) · [Data and verification](Data.md)", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--render", action="store_true", help="write Sources.md from sources.json")
    parser.add_argument("--pdf-dir", type=Path, help="directory containing <id>.pdf for each edition")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Use an interpreter with assertions enabled")
    records = json.loads((HERE / "sources.json").read_bytes())
    assert len(records) == len({r["id"] for r in records}) == len({r["sha256"] for r in records})
    assert len(records) == len({r["url"] for r in records})
    for r in records:
        tag = r["id"]
        assert re.fullmatch(r"[A-Za-z0-9_.-]+", tag) and ".." not in tag
        assert re.fullmatch("[0-9a-f]{64}", r["sha256"]), tag
        u = urlsplit(r["url"])
        assert u.scheme == "https" and u.hostname and not u.fragment, tag
        assert not u.username and not u.password, tag
        if u.hostname == "arxiv.org":
            assert re.fullmatch(r"\d{4}\.\d{4,5}v[1-9]\d*", tag), tag
            assert u.path == "/pdf/" + tag
        assert r["authors"] and all(r["authors"]) and r["title"] and r["date"]
        assert r["locator"] and r["comparison"] and r["topic"]
        assert not r["publication"] or r["publication"].startswith(("10.", "https://"))
        assert r["markers"] and all(1 <= n <= r["pages"] and s for n, s in r["markers"])
        if args.pdf_dir is not None:
            check_pdf(r, args.pdf_dir / (tag + ".pdf"))
    summary = render(records)
    path = HERE / "Sources.md"
    if args.render:
        path.write_bytes(summary.encode("utf-8"))
    assert path.read_text(encoding="utf-8") == summary, "stale source index"
    print(len(records), "PDF editions,", sum(len(r["markers"]) for r in records),
          "page markers,", len({r["publication"] for r in records if r["publication"]}),
          "distinct publication links")
    if args.pdf_dir is not None:
        print("Matched the edition digests, page counts and page markers")


if __name__ == "__main__":
    main()
