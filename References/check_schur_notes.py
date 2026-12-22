"""Review all statement locations in the Schur supplement against its argument map."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
from check_passages import emit, rows, root


def main():
    if not __debug__:
        raise SystemExit("Assertions are required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate the line register")
    parser.add_argument("--pdf-map", type=Path)
    args = parser.parse_args()
    chapter = "Supplements/Schur/README.md"
    lines = (root / chapter).read_text(encoding="utf-8").splitlines()
    doc = (root / "References/SchurAudit.md").read_text(encoding="utf-8")
    papers = rows("References/schur_sources.csv")
    keys = {p["key"] for p in papers}
    assert len(keys) == len(papers) == 8
    local = json.loads(args.pdf_map.read_bytes()) if args.pdf_map else None
    for p in papers:
        assert 0 < int(p["pdf_page"]) <= int(p["pages"])
        link = f"{p['url']}#page={p['pdf_page']}"
        assert link in doc and p["comparison"] in doc, p["key"]
        if local is not None:
            assert sha256(Path(local[p["edition"]]).read_bytes()).hexdigest() == p["sha256"]
    if local is not None:
        print("Local Schur references matched", len(papers))

    groups = rows("References/schur_groups.csv")
    assert len({g["group"] for g in groups}) == len(groups) == 24
    counts = Counter()
    table = [["id", "source_line", "group", "role", "reading_context", "direct_theorem_inputs"]]
    points = [r for r in rows("References/coverage.csv") if r["file"] == chapter]
    assert len(points) == 125 and len({r["id"] for r in points}) == 125
    for p in sorted(points, key=lambda r: int(r["line"])):
        n = int(p["line"])
        assert p["category"] == "theorem"
        assert lines[n-1].split()[:2] == ["theorem", p["id"].rsplit(".", 1)[-1]]
        (g,) = [r for r in groups if int(r["first"]) <= n <= int(r["last"])]
        assert set(g["context"].split()) <= keys
        counts[g["group"]] += 1
        table.append([p["id"], n, g["group"], g["role"], g["context"], p["direct_theorem_inputs"]])
    for g in groups:
        assert counts[g["group"]] and g["argument"] in doc
        assert all(any(p["line"] == g[a] for p in points) for a in ("first", "last"))
    emit("schur_steps.csv", table, args.write)
    print(len(points), "Schur theorems in", len(groups), "disjoint groups")


if __name__ == "__main__":
    main()
