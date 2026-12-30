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


CATEGORIES = {
    "Source": "a specific conclusion or step in a source, with the stated restrictions",
    "Extension": "a deduction here with a changed question, hypothesis or conclusion",
    "Auxiliary": "a step supporting the derivation, such as a norm estimate or construction",
    "Test": "a witness, obstruction or sharpness check, sometimes for our own bound",
}


def evidence(by_name):
    """Editorial comparisons are independent of the Lean dependency graph."""
    sources = {}
    for file in ("passages.csv", "editions.csv", "Archive/reading.csv", "mechanics_sources.csv"):
        for item in read(file):
            key = item["edition"]
            if key in sources:
                assert sources[key]["sha256"] == item["sha256"]
            sources[key] = item

    def cite(ref):
        key, raw_page = ref.rsplit(":", 1)
        page = int(raw_page)
        if key == "solid-workpair":
            # A linked passage. No file digest is claimed for this online reading.
            assert page == 81
            return "[Gatzhammer, (2.211)–(2.217)](https://www5.in.tum.de/pub/Gatzhammer2014_preCICE.pdf#page=81)"
        if key == "chain-local":
            path = "Supplements/Schur/README.md"
            lines = (ROOT.parent / path).read_text(encoding="utf-8").splitlines()
            assert 1 <= page <= len(lines) and lines[page - 1].strip()
            return f"[Four-piece model, line {page}](../{path}?plain=1#L{page})"
        item = sources[key]
        assert 1 <= page <= int(item["pdf_pages"])
        assert len(bytes.fromhex(item["sha256"])) == 32
        url = item["url"].split("#", 1)[0]
        assert url.startswith("https://")
        edition = f" {key}" if key[0].isdigit() else ""
        return f'[{item["authors"]}{edition}, PDF p. {page}]({url}#page={page})'

    groups = defaultdict(list)
    roles = {}
    totals = dict.fromkeys(CATEGORIES, 0)
    for entry in read("roles.csv"):
        mod, kind = entry["module"], entry["kind"]
        targets = entry["theorems"].split()
        refs = entry["locators"].split()
        scope = entry["scope"].strip()
        assert targets and scope and refs and len(set(refs)) == len(refs)
        code = kind[0] + str(len(groups[mod]) + 1)
        citations = " · ".join(cite(r) for r in refs)
        groups[mod].append(f"- **{code} · {kind}.** {scope} {citations}")
        for target in targets:
            name = f"{mod}.{target}"
            assert name in by_name and name not in roles, name
            assert Path(by_name[name]["source"]).stem == mod
            roles[name] = code
            totals[kind] += 1
    assert roles.keys() == by_name.keys(), by_name.keys() - roles.keys()
    return groups, roles, totals


def index(by_name, edges):
    groups, roles, totals = evidence(by_name)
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
        "SchwarzEndpoint", "TwoPass", "PoissonFour", "OptimalCut", "RestrictedNewton", "NewtonDefect",
        "NewtonBudget", "FieldStop", "SchurCeiling", "RobinBand", "ModeBudget",
        "UnpairedRobin", "PowerMean", "DenseDraws", "PowerProbe", "PowerTest", "ProbeCaps", "ProbeSets",
        "Elasticity", "Antiplane", "AxialShear", "ReducedWork", "ConsistentLoad", "Triangle", "LegMesh", "RigidPatch",
        "Triangulation", "Strip", "StripModes", "ModeRange", "StripTest", "Receiver", "LayerOrder", "GlobalStrip"
    ]
    assert set(titles)==set(modules)
    out = [
        "# Theorem index", "",
        "[Results](Companions.md) · [Full list of direct project references](companion_edges.csv)"
        " · [Export with Mathlib inputs](companion_theorems.csv)", "",
        f"Follow **{len(edges)} direct proof references** among **{len(by_name)} explicit theorems** "
        f"in {len(modules)} companion files. Each name opens the declaration in Lean. "
        "A dash means no direct neighbor in this selection. A theorem may still use "
        "definitions, generated equations, Mathlib or the main atlas. Depth counts the longest "
        "chain of selected references ending at the theorem, starting at zero.", "",
        '<p align="center"><a href="Figures/weighted_proof.svg">'
        '<picture>'
        '<source media="(max-width: 680px)" srcset="../docs/figures/weighted-proof-mobile.svg">'
        '<img src="Figures/weighted_proof.svg" width="1080" alt="Selected direct dependencies for '
        'the two weighted Schwarz limits and the endpoint example."></picture></a></p><p>'
        '<strong>Fig. 1.</strong> The 19 '
        'theorems share 21 direct references. Each arrow points '
        'from a prerequisite to a proof that uses it.</p>',
        "", "[Derivation](WeightedSchwarz.md) · [Vector map](Figures/weighted_proof.pdf?raw=1)", ""
    ]
    out.extend([
        "## How to read the evidence", "",
        "The **Role** column points to a note above each table. Codes restart in each module. "
        "The [comparisons](roles.csv) are editorial judgments. A link gives the passage to compare, "
        "including cases in which our hypotheses differ. Only the last two columns of the module tables track direct "
        "uses in Lean proofs.", "",
        "| Role | Theorems | Interpretation |", "|---|---:|---|",
        *(f"| {kind} | {totals[kind]} | {meaning} |" for kind, meaning in CATEGORIES.items()), "",
        "The [mechanics passages](mechanics_sources.csv) give the editions used for the shear problem. "
        "The linked transpose rule is identified by equation number in Gatzhammer’s dissertation. "
        "No category implies an originality claim or a check of an entire paper. Page numbers count "
        "from the first PDF page. The Schur calculation refers to a local model. "
        "For the exact files see the [algorithm and theory passages](passages.csv), "
        "[design and sampling texts](editions.csv) and [archive readings](Archive/reading.csv).", "",
        "## Modules", ""
    ])
    for label,group in [("Overlapping Schwarz",titles[:6]), ("Parallel rates",titles[6:9]),
                        ("Newton methods",titles[9:12]), ("Stopping and stiffness",titles[12:14]),
                        ("Transmission",titles[14:17]), ("Sampling",titles[17:23]),
                        ("Mechanics and assembly",titles[23:31]), ("Layered strips",titles[31:])]:
        out.extend(["**"+label+"**  "+ " · ".join(f"[{t}](#{t.lower()})" for t in group),""])
    for mod in titles:
        names = modules[mod]
        guide = Path(by_name[names[0]]["guide"]).name
        assert all(Path(by_name[n]["guide"]).name == guide for n in names)
        out.extend(["## "+mod,"",f"[Mathematical statement and assumptions]({guide}) · [Source]({mod}.lean)","",
                    *groups[mod], "",
                    "| Role | Depth | Theorem | Directly uses | Used directly by |","|---|---:|---|---|---|"])
        for n in sorted(names,key=lambda x:(depth[x], x)):
            out.append(f"| {roles[n]} | {depth[n]} | {link(n,mod)} | {links(inputs[n],mod)} | {links(uses[n],mod)} |")
        out.append("")
    return "\n".join(out)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    import subprocess
    import sys
    subprocess.run([sys.executable, str(ROOT/"Columns"/"check.py")],check=True)
    from check_stencil import verify
    assert verify() == (220, 715, 6578)
    print("Discrete trace transfer and cubic identity checked on 6,578 columns")
    data, pairs = load()
    content = index(data,pairs)
    page = ROOT / "ProofIndex.md"
    if args.write:
        page.write_bytes(content.encode())
    if page.read_text(encoding="utf-8") != content:
        raise SystemExit("Stale proof index")
    print(len(data), "theorem locations and", len(pairs), "proof-body edges checked in both directions")
