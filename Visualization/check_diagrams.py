"""Compare the two illustrated editions to the directed graphs in the chapters."""

import hashlib
import json
import re
from collections import Counter
from pathlib import Path
from xml.etree import ElementTree as ET

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ROWS = HERE / "plates.txt"
LOCK = HERE / "chapter-diagrams.json"


def diagrams():
    for s in ROWS.read_text(encoding="utf8").splitlines():
        if s.startswith("Visualization/routes/"):
            path, title, note, ref = s.split("|")
            chapter, key = ref.split("#")
            src = (ROOT / chapter).read_text(encoding="utf8")
            assert src.count(f'id="{key}"') == 1
            start = src.split(f'id="{key}"', 1)[1]
            header, tail = start.split("<pre>```mermaid\n", 1)
            body = tail.split("\n```</pre></details>", 1)[0]
            base = ROOT / path
            assert base.name in header and base.stem + "-mobile.svg" in header
            yield base, title, chapter, body


def references(body):
    labels = {}
    edges = []
    for line in body.splitlines()[1:]:
        text = line.strip()
        if text.startswith("subgraph ") or text == "end":
            continue
        nodes = []
        for token in text.split(" --> "):
            label = re.fullmatch(r'([.\w]+)(?:\["([^"]+)"\])?', token)
            if not label:
                raise ValueError(token)
            nodes.append(label[1])
            if label[2]:
                labels[label[1]] = label[2]
            labels.setdefault(label[1], label[1])
        edges.extend(zip(nodes, nodes[1:]))
    return labels, Counter(edges)


def signature(s):
    return hashlib.sha256(s.encode("utf8")).hexdigest()


def inventory():
    ns = "{http://www.w3.org/2000/svg}"
    checks = {}
    node_count = edge_count = 0
    for base, title, chapter, body in diagrams():
        labels, arcs = references(body)
        assert arcs, chapter
        node_count += len(labels)
        edge_count += sum(arcs.values())
        digests = [signature(body)]
        for suffix in ("", "-mobile"):
            f = base.with_name(base.stem + suffix + ".svg")
            data = f.read_text(encoding="utf8")
            root = ET.fromstring(data)
            assert root.findtext(ns + "title") == title
            assert root.get("width") == ("432" if suffix else "864")
            assert not any(t.tag in (ns + "script", ns + "foreignObject") for t in root.iter())
            edges = Counter()
            seen = set()
            for g in root.iter(ns + "g"):
                if "data-node" in g.attrib:
                    name = g.get("data-node")
                    seen.add(name)
                    label = labels[name]
                    assert g.findtext(ns + "title") == label
                    printed = "".join(x.get("aria-label", "") for x in g.iter(ns + "g"))
                    assert printed.replace(" ", "") == label.replace(" ", ""), (base, name)
                if "data-from" in g.attrib:
                    edges[g.get("data-from"), g.get("data-to")] += 1
                    assert len(g.findall(ns + "path")) == 3
            assert edges == arcs and seen == labels.keys(), base
            digests.append(signature(data))
        checks[base.stem] = digests
    assert len(checks) == 78
    files = {p.stem for p in (HERE / "routes").glob("*.svg")}
    assert files == set(checks) | {k + "-mobile" for k in checks}
    print(
        len(checks), "chapter diagrams in two layouts,", node_count, "nodes,", edge_count, "arrows"
    )
    return dict(
        sources={
            f: signature((HERE / f).read_text(encoding="utf8"))
            for f in ("route.cjs", "chapter_diagrams.py")
        },
        diagrams=checks,
    )


def verify(write=False):
    data = inventory()
    if write:
        LOCK.write_bytes((json.dumps(data, indent=2, sort_keys=True) + "\n").encode())
    assert data == json.loads(
        LOCK.read_bytes()
    ), "Regenerate the diagrams after editing a chapter graph"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    verify()
