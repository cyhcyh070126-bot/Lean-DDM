"""Check the source line and category of every labeled theorem point."""
import csv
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
    records = list(rows(ROOT / "References/companion_theorems.csv"))
    assert len(records) == 144
    for r in records:
        path, n, name = ROOT / r["source"], int(r["line"]), r["theorem"]
        assert name not in names and (path, n) not in points
        assert path.stem == name.split(".")[0]
        assert lines(path)[n-1].split()[:2] == ["theorem", name.split(".")[-1]]
        names.add(name)
        points[path,n] = name
        count["theorem"] += 1
    assert count == Counter({
        "theorem": 2478, "private theorem": 1, "instance": 1,
        "DDM.TraceAssembly.Model": 4, "DDM.Probes.Game.Split": 9,
        "no location": 1657,
    }), count
    return points, count


def check_labels(points):
    table = (HERE / "README.md").read_text(encoding="utf8").split(
        "## Theory labels", 1)[1].split("## Follow a proof", 1)[0]
    entries = re.findall(r"\| \[([^]]+)\]\(([^?#]+)(?:\?plain=1)?#L(\d+)\)", table)
    assert len({label for label, _, _ in entries}) == len(entries) == 26
    ids = [points[(HERE/path).resolve(), int(number)] for _, path, number in entries]
    assert len(set(ids)) == 26


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the source locations")
    points, counts = classify()
    check_labels(points)
    print(len(points), "source positions and 26 label targets checked", counts)
