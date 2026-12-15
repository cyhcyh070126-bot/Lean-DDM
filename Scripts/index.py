"""Build provenance records from the Lean export. No inference of proof edges from text."""
from pathlib import Path
from collections import defaultdict
from graphlib import TopologicalSorter
import hashlib
import json
import re
import sys
from xml.etree import ElementTree as ET

def read(path):
    return Path(path).read_text(encoding="utf-8-sig")

def data(path):
    return json.loads(read(path))

def emit(path, value):
    if not isinstance(value, str):
        value = json.dumps(value, indent=2, ensure_ascii=False)
    value = value.rstrip() + "\n"
    if "--check" in sys.argv:
        if read(path) != value:
            raise SystemExit("Stale output: " + path)
    else:
        Path(path).write_text(value, encoding="utf-8", newline="\n")

def lean_path(module):
    return module.replace(".", "/")+".lean"

def chunk(entry):
    short = entry["id"].split(".")[-1]
    lines = read(lean_path(entry["module"])).splitlines()
    i = entry["line"] - 1
    if not re.match(r"^(?:theorem|lemma|abbrev|def) " + re.escape(short) + r"(?: |$)", lines[i]):
        raise ValueError("Outdated source location for " + entry["id"])
    j = i + 1
    while j < len(lines) and (not lines[j] or lines[j][0].isspace() or lines[j].startswith("|")):
        j += 1
    return "\n".join(lines[i:j]).strip()

def index():
    raw = data("Verification/kernel.json")
    ids = {r["id"] for r in raw}
    assert len(ids) == len(raw) and ids
    named = {r["id"] for r in raw if r["line"]}
    refs = {s["id"]:s for s in data("References/reading.json")}
    modules = data("Blueprint/modules.json")
    modules_seen = {r["module"] for r in raw}
    assert modules_seen == {"DDM."+name for name in modules}
    assert modules_seen == {"DDM."+p.stem for p in Path("DDM").glob("*.lean")}
    evidence = data("Verification/snapshot.json")
    allowed = {"Classical.choice", "propext", "Quot.sound"}
    for m in sorted(modules_seen | {"DDM"}):
        src = read(lean_path(m))
        assert not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", src), m
        fingerprint = hashlib.sha256(src.encode()).hexdigest()
        assert fingerprint == evidence["sources"][m], "Refresh the audited snapshot for " + m
        if m != "DDM":
            names = re.findall(r"^(?:lemma|theorem|abbrev|def) (\w+)",src,re.M)
            assert len(set(names)) == len(names)
            assert set(names) == set(modules[m[4:]]["names"]), m
            assert set(names) == {r["id"].split(".")[-1] for r in raw if r["module"] == m and r["line"]}
    for m,model in modules.items():
        model["focus"] = next(r["id"] for r in raw if r["module"]=="DDM."+m
                              and r["line"] and r["id"].endswith("."+model["focus"]))
        assert set(model["refs"]) <= set(refs)
    compact, edges, loops, preds, history = [], [], [], defaultdict(set), []
    incoming, outgoing = defaultdict(set), defaultdict(set)
    for r in raw:
        label = r["id"]
        m = r["module"][4:]
        short = label.split(".")[-1]
        assert set(r["axioms"]) <= allowed and r["kind"] != "axiom"
        compact.append(dict(id=label,module=m,line=r["line"],kind=r["kind"],
                            title=modules[m]["names"][short] if label in named else short,
                            generated=label not in named, status="kernel_checked"))
        preds[label]
        for key,kind in (("typeRefs","formal_type"),("bodyRefs","formal_proof")):
            for a in sorted(set(r[key]) & ids):
                edge = dict(source=a,target=label,kind=kind,direct=True,
                            evidence="Verification/kernel.json#"+key)
                if a == label:
                    loops.append(edge)
                else:
                    edges.append(edge)
                    preds[label].add(a)
                    incoming[label].add(a)
                    outgoing[a].add(label)
    order=list(TopologicalSorter({k:sorted(v) for k,v in preds.items()}).static_order())
    reviews=data("Blueprint/review.json")
    assert set(reviews) <= named
    alignment=data("Blueprint/sources.json")
    assert set(alignment) <= named
    for key,claim in alignment.items():
        assert claim["source"] in refs
        if claim["relation"]=="direct_library_use":
            assert claim["locator"] in next(r["bodyRefs"] for r in raw if r["id"]==key)
    records=[]
    by_id={r["id"]:r for r in raw}
    labels={r["id"]:r for r in compact}
    for a in order:
        if a not in named:
            continue
        r=by_id[a]
        module=r["module"][4:]
        sources=modules[module]["refs"]
        records.append(dict(**labels[a],lean_file=lean_path(r["module"]),lean_declaration=a,
            statement=r["type"],assumptions=reviews[a]["assumptions"] if a in reviews else r["type"],
            formula=reviews[a]["formula"] if a in reviews else None,
            source_code=chunk(r),axioms=r["axioms"],commit=evidence["commit"],
            verification_log="Verification/build.txt",replay="Verification/replay.txt",
            title_en=a.split(".")[-1],related_sources=sources,
            source_status=alignment.get(a,{}).get("relation","background_only"),
            crosswalk=alignment.get(a),source_theorem_number=None,year=None,
            proof_summary=reviews[a]["argument"] if a in reviews else modules[module]["desc"],
            summary_scope="declaration" if a in reviews else "module",
            upstream=sorted(incoming[a]),downstream=sorted(outgoing[a])))
    assert len(records)==len(named)
    concepts=data("Blueprint/concepts.json")
    assert all(e["source"] in modules and e["target"] in modules for e in concepts)
    bib=data("References/crossref.json")
    dois={x["doi"] for x in bib["entries"]}
    for cite in bib["citations"]:
        if cite["cited"]:
            assert cite["citing"] in dois and cite["cited"] in dois | set(bib["unresolved"])
            history.append(dict(source=cite["cited"],target=cite["citing"],kind="historical",
                                evidence="Crossref",position=cite["position"]))
    graph=dict(direction="prerequisite_to_dependent",nodes=compact,edges=edges,
               recursion=loops,topological_order=order,commit=evidence["commit"])
    emit("dependency_graph.json",graph)
    emit("TheoremInventory.json",dict(version=1,scope="named declarations",sources=refs,records=records))
    emit("References/history.json",dict(direction="cited_to_citing",edges=history,
        nodes=sorted(dois | set(bib["unresolved"])),unresolved=bib["unresolved"]))
    xml=ET.Element("graphml",xmlns="http://graphml.graphdrawing.org/xmlns")
    ET.SubElement(xml,"key",id="k",**{"for":"edge","attr.name":"kind","attr.type":"string"})
    number={a:"v"+str(i) for i,a in enumerate(order)}
    ET.SubElement(xml,"key",id="n",**{"for":"node","attr.name":"declaration","attr.type":"string"})
    G=ET.SubElement(xml,"graph",edgedefault="directed",id="DDM")
    for a in order:
        v=ET.SubElement(G,"node",id=number[a])
        ET.SubElement(v,"data",key="n").text=a
    for edge in edges+loops:
        e=ET.SubElement(G,"edge",source=number[edge["source"]],target=number[edge["target"]])
        ET.SubElement(e,"data",key="k").text=edge["kind"]
    emit("Website/dependencies.graphml",ET.tostring(xml,encoding="unicode"))
    print(len(raw),"kernel entries,",len(records),"named,",len(edges),"typed edges,",
          sum(map(len,preds.values())),"distinct pairs,",len(loops),"recursive self references,",
          len(history),"DOI citation records")
    return raw, graph, records, modules, refs, concepts, bib, history

if __name__=="__main__":
    index()
