"""Regression checks for classical results and their proof-body dependencies.

The declaration export comes from the Lean audit. The expected links below
are tests of reachability. They never add edges or determine proof status.
"""
from collections import Counter, defaultdict
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def read(path):
    return json.loads((ROOT / path).read_text(encoding="utf-8"))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_history():
    raw = read("References/crossref.json")
    require("\ufffd" not in json.dumps(raw, ensure_ascii=False), "Invalid Crossref character")
    graph = read("References/history.json")
    matches = read("References/aliases.json")["matches"]
    aliases = {m["requested"]: m["returned"]["doi"] for m in matches}
    expected = Counter((c["cited"], c["citing"], c["position"])
                       for c in raw["citations"] if c["cited"])
    actual = Counter((e.get("original_doi", e["source"]), e["target"], e["position"])
                     for e in graph["edges"])
    require(actual == expected, "Citation or position lost during DOI resolution")
    nodes = set(graph["nodes"])
    active = set(raw["unresolved"]).intersection(aliases)
    require(set(graph["unresolved"]) == set(raw["unresolved"]) - active, "Unresolved DOI set")
    for e in graph["edges"]:
        require({e["source"], e["target"]} <= nodes, "Unknown citation node")
        if "original_doi" in e:
            require(e["original_doi"] in active and aliases[e["original_doi"]] == e["source"],
                    "Missing DOI match")
    require({e["original_doi"] for e in graph["edges"] if "original_doi" in e} == active,
            "Inactive DOI match in the snapshot")
    print(len(nodes), "citation nodes,", len(active), "verified identifier mappings")


def verify():
    check_history()
    raw = {r["id"]: r for r in read("Verification/kernel.json")}
    graph = read("Verification/dependency_graph.json")
    groups = read("Verification/formalization.json")
    records = {r["id"]: r for r in read("Verification/TheoremInventory.json")["records"]}
    snapshot = read("Verification/snapshot.json")["commit"]
    require(snapshot == graph["commit"] == groups["commit"], "Mixed snapshots")
    require(set(records) == {i for i in raw if raw[i]["line"]}, "Named coverage")
    parents = defaultdict(set)
    types = {"typeRefs": "formal_type", "bodyRefs": "formal_proof"}
    expected = set()
    for name, row in raw.items():
        for field, kind in types.items():
            for source in set(row[field]).intersection(raw):
                expected.add((source, name, kind))
                if source != name and field == "bodyRefs":
                    parents[name].add(source)
    exported = graph["edges"] + graph["recursion"]
    edges = {(e["source"], e["target"], e["kind"]) for e in exported}
    require(len(edges) == len(exported) and edges == expected, "Kernel edge mismatch")
    formal = set()
    for group in groups["mapping"]:
        for name in group["items"]:
            row = records[name]
            require(name not in formal and row["group"] == group["id"], name)
            formal.add(name)
            require(row["statement"] == raw[name]["type"] and row["commit"] == snapshot, name)
            require(row["status"] == "kernel_checked" and row["summary_scope"] == "declaration", name)
            require(all(row[k] for k in ("source_locator", "source_code", "assumptions",
                                        "proof_summary", "formula")), name)
    # Theorem statement references alone must not satisfy these paths.
    paths = {
        "ClosedSum.convergence": ["ClosedSum.lift", "Projection.lower_of_stable"],
        "Cyclic.halperin": ["Cyclic.complement", "Cyclic.regular", "Many.split_drop"],
        "LocalLimit.local_uniform": ["Dirichlet.uniform_limit"],
        "Samples.accept": ["Stopping.accept", "Samples.cover"],
        "Samples.blind_grid": ["Thin.zero_solution", "Samples.orbit", "Samples.invisible"],
        "Contrast.physical_iff": ["Layers.solution", "Layers.one_round"],
        "XZ.identity": ["Projection.weak_solution", "XZ.coercive", "XZ.minimum", "XZ.attain"],
        "XZ.dense_proper": ["Cyclic.dense_iff", "XZ.strict_iff"],
        "SharpDN.dirichlet_neumann": ["Interface.wellposed", "SharpDN.extrema",
                                      "SharpDN.upper_mode", "SharpDN.optimal"],
        "MetricExample.optimal_step": ["SharpDN.optimal", "SharpDN.convergence_iff"],
        "Slow.arbitrarily_slow": ["XZ.strong_iff", "XZ.strict_iff", "Slow.perturb", "Slow.horizons"],
        "Planes.example_slow": ["ClosedSum.lift", "Planes.dense", "Planes.forced", "Slow.simultaneous"],
        "Threshold.step_two_insufficient": ["Threshold.choose_indices", "Threshold.separate",
                                            "Threshold.missed", "Obstruction.nonclosed"],
        "Obstruction.step_three": ["Obstruction.witness", "Obstruction.nonclosed",
                                   "Obstruction.recurrence", "ClosedSum.lift"],
        "MetricExample.transient": ["SharpDN.link", "MetricExample.data"],
    }
    for result, names in paths.items():
        root = "DDM." + result
        require(root in formal, root)
        seen, stack = set(), [root]
        while stack:
            node = stack.pop()
            if node not in seen:
                seen.add(node)
                stack.extend(parents[node])
        for name in names:
            require("DDM." + name in seen, f"Missing body path from {name} to {result}")
    print(len(edges), "classified links including recursion,",
          sum(map(len, paths.values())), "required proof paths,", len(formal),
          "classical entries", dict(Counter(raw[i]["kind"] for i in sorted(formal))))


if __name__ == "__main__":
    verify()
