"""Assemble the offline single-graph viewer from the same verified Lean export."""
from pathlib import Path
import json
from build import build

HERE = Path(__file__).resolve().parent


def bundle(graph):
    html = (HERE / "single.html.in").read_text(encoding="utf8")
    for name in ("tree", "volume", "pair", "single"):
        key = "ENGINE" if name == "tree" else name.upper()
        html = html.replace("/*" + key + "*/", (HERE / (name + ".js")).read_text(encoding="utf8"))
    payload = json.dumps(graph, separators=(",", ":"), ensure_ascii=False).replace("</", "<\\/")
    return html.replace("/*DATA*/", payload)


if __name__ == "__main__":
    graph, _ = build()
    (HERE / "proof-graph.html").write_bytes(bundle(graph).encode("utf8"))
    print("Bundled", len(graph["snippets"]), "theorem excerpts.")
