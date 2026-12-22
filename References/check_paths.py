"""Generate an index from direct proof-body references between explicit companion theorems."""
import argparse
from collections import defaultdict
import csv
from graphlib import TopologicalSorter
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def read(name):
    with (ROOT / name).open(encoding="utf-8", newline="") as src:
        return list(csv.DictReader(src))


def load():
    ts = read("companion_theorems.csv")
    by_name = {r["theorem"]: r for r in ts}
    assert len(by_name) == len(ts)
    direct = {(e["prerequisite"], e["dependent"]) for e in read("companion_edges.csv")
              if e["prerequisite"] in by_name and e["dependent"] in by_name and e["body"] == "1"}
    expected = {(a,b) for b,r in by_name.items() for a in r["body_inputs"].split() if a in by_name}
    assert direct == expected
    return by_name,direct


def index(by_name, edges):
    modules = defaultdict(list)
    inputs = {n:set() for n in by_name}
    uses = {n:set() for n in by_name}
    for a,b in edges:
        inputs[b].add(a)
        uses[a].add(b)
    order = list(TopologicalSorter(inputs).static_order())
    assert set(order)==set(by_name)
    # Sort within each module by longest internal path and then by name.
    depth = {}
    for n in order:
        depth[n] = max((depth[a] + 1 for a in inputs[n]),default=0)
        modules[n.split(".")[0]].append(n)

    def link(name, mod):
        r = by_name[name]
        label = name.split(".",1)[1] if name.startswith(mod+".") else name
        return f'[`{label}`]({Path(r["source"]).name}#L{r["line"]})'

    def links(names,mod):
        return " · ".join(link(n,mod) for n in sorted(names)) or "—"

    titles = [
        "WeightedRows", "SchwarzPatch", "WeightedSweep", "SchwarzRate", "HSchwarz",
        "SchwarzEndpoint", "TwoPass", "PoissonFour", "RestrictedNewton", "NewtonDefect",
        "NewtonBudget", "FieldStop", "SchurCeiling", "RobinBand", "ModeBudget",
        "UnpairedRobin", "PowerMean", "DenseDraws", "PowerProbe", "PowerTest", "ProbeCaps", "ProbeSets"
    ]
    assert set(titles)==set(modules)
    out = [
        "# Theorem index", "",
        "[Results](Companions.md) · [Full list of direct project references](companion_edges.csv)"
        " · [Export with Mathlib inputs](companion_theorems.csv)", "",
        f"Follow **{len(edges)} direct proof references** among **{len(by_name)} explicit theorems** "
        f"in {len(modules)} companion files. Each name opens the declaration in Lean. "
        "An empty cell means no direct neighbor in this selection. A theorem may still use "
        "definitions, generated equations, Mathlib or the main atlas. Depth counts the longest "
        "chain of selected references ending at the theorem, starting at zero.", "",
        "![Selected direct dependencies for the two weighted Schwarz limits and the endpoint example.](Figures/weighted_proof.svg)",
        "", "[Derivation](WeightedSchwarz.md) · [Vector map](Figures/weighted_proof.pdf?raw=1)", ""
    ]
    for label,group in [("Overlapping Schwarz",titles[:6]), ("Parallel rates",titles[6:8]),
                        ("Newton methods",titles[8:11]), ("Stopping and stiffness",titles[11:13]),
                        ("Transmission",titles[13:16]), ("Sampling",titles[16:])]:
        out.extend(["**"+label+"**  "+ " · ".join(f"[{t}](#{t.lower()})" for t in group),""])
    for mod in titles:
        names = modules[mod]
        guide = Path(by_name[names[0]]["guide"]).name
        assert all(Path(by_name[n]["guide"]).name == guide for n in names)
        out.extend(["## "+mod,"",f"[Mathematical statement and assumptions]({guide}) · [Source]({mod}.lean)","",
                    "| Depth | Theorem | Directly uses | Used directly by |","|---:|---|---|---|"])
        for n in sorted(names,key=lambda x:(depth[x], x)):
            out.append(f"| {depth[n]} | {link(n,mod)} | {links(inputs[n],mod)} | {links(uses[n],mod)} |")
        out.append("")
    return "\n".join(out)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    data, pairs = load()
    content = index(data,pairs)
    page = ROOT / "ProofIndex.md"
    if args.write:
        page.write_bytes(content.encode())
    if page.read_text(encoding="utf-8") != content:
        raise SystemExit("Stale proof index")
    print(len(data), "theorem locations and", len(pairs), "proof-body edges checked in both directions")
