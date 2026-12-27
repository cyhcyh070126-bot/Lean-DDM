"""Check the source line and category of every labeled theorem point."""
import csv
from build import build, nested
from collections import Counter
from functools import lru_cache
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SUP = ROOT / "Supplements"


def rows(path):
    with path.open(encoding="utf8", newline="") as stream:
        yield from csv.DictReader(stream)


@lru_cache(None)
def lines(file):
    return file.read_text(encoding="utf8").splitlines()


def companion_records():
    records = list(rows(ROOT / "References/companion_theorems.csv"))
    assert len(records) == 167
    chapters = nested()
    files = {r["module"]: r["source"] for r in chapters["locations.csv"]}
    records.extend(dict(source=files[r["module"]], line=r["module_line"], theorem=r["id"])
                   for r in chapters["declarations.csv"] if r["kind"] == "theorem")
    return records


def classify():
    count = Counter()
    points = {}
    names = set()
    for chapter, files, claims in [
        ("Atlas", "locations.csv", "declarations.csv"),
        ("Probes", "sources.csv", "claims.csv"),
    ]:
        by_module = {r["module"]: r for r in rows(SUP / chapter / files)}
        for item in rows(SUP / chapter / claims):
            name = item["id"]
            assert name not in names, name
            names.add(name)
            if item["kind"] != "theorem":
                continue
            if not item["module_line"]:
                count["no location"] += 1
                continue
            source = by_module[item["module"]]
            line = int(source["offset"]) + int(item["module_line"])
            file = ROOT / source["source"]
            assert 1 <= line <= len(lines(file))
            txt = lines(file)[line-1].strip()
            local = name.rsplit(".", 1)[-1]
            assert (file, line) not in points, (name, file, line)
            points[file, line] = name
            tokens = txt.split()
            if tokens[0] == "theorem" and ("."+name).endswith("."+tokens[1]):
                count["theorem"] += 1
            elif tokens[:3] == ["private", "theorem", local]:
                count["private theorem"] += 1
            elif tokens[:2] == ["instance", local]:
                count["instance"] += 1
            elif tokens[:2] == [local, ":"]:
                count[name.rsplit(".", 1)[0]] += 1
            else:
                raise ValueError((name, file, line, txt))
    records = companion_records()
    for r in records:
        path, n, name = ROOT / r["source"], int(r["line"]), r["theorem"]
        assert name not in names and (path, n) not in points
        assert path.stem == name.split(".")[0]
        tokens = lines(path)[n-1].split()
        assert tokens[0] == "theorem" and name.endswith("." + tokens[1]), name
        names.add(name)
        points[path,n] = name
        count["theorem"] += 1
    assert count == Counter({
        "theorem": 2334 + len(records), "private theorem": 1, "instance": 1,
        "DDM.TraceAssembly.Model": 4, "DDM.Probes.Game.Split": 9,
        "no location": 1657,
    }), count
    return points, count


def check_excerpts(points):
    graph, _ = build()
    reviewed = set()
    for index, excerpt in graph["snippets"].items():
        name, module, line, kind = graph["decl"][index]
        src = ROOT / graph["nodes"][module]["src"]
        assert points[src, line] == name and kind == "theorem", name
        reviewed.add((src, line))
        source = lines(src)
        first = source[line - 1].strip()
        if first.startswith(("theorem ", "private theorem ", "instance ")):
            # No line or character cap, no first-line-only treatment for namespace members.
            last = excerpt.splitlines()[-1]
            assert ":=" in last and "let " not in last.split(":=", 1)[0], name
            end = line + len(excerpt.splitlines()) - 1
            assert excerpt == "\n".join(s.rstrip() for s in source[line - 1:end]), name
        else:
            # A single proof-field projection must not absorb its neighbors.
            assert first.startswith(name.split(".")[-1] + " :") and first == excerpt, name
    assert reviewed == set(points)
    return graph["revision"]


def check_labels(points):
    table = (HERE / "README.md").read_text(encoding="utf8").split(
        "## Theory labels", 1)[1].split("## Follow a proof", 1)[0]
    entries = re.findall(r"\| \[([^]]+)\]\(([^?#]+)(?:\?plain=1)?#L(\d+)\)", table)
    assert len({label for label, _, _ in entries}) == len(entries) == 31
    ids = [points[(HERE/path).resolve(), int(number)] for _, path, number in entries]
    assert len(set(ids)) == 31


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the source locations")
    points, counts = classify()
    check_labels(points)
    print('Checked all excerpts against source files pinned at', check_excerpts(points))
    print(len(points), "source positions and 31 label targets checked", counts)
