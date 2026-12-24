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
    if not re.match(r"^(?:theorem|lemma|abbrev|def|instance) " + re.escape(short) + r"(?: |$)", lines[i]):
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
    modules = data("docs/Blueprint/modules.json")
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
            names = re.findall(r"^(?:lemma|theorem|abbrev|def|instance) (\w+)",src,re.M)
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
    reviews=data("docs/Blueprint/review.json")
    assert set(reviews) <= named
    alignment=data("docs/Blueprint/sources.json")
    assert set(alignment) <= named
    for key,claim in alignment.items():
        assert claim["source"] in refs
        if claim["relation"]=="direct_library_use":
            assert claim["locator"] in next(r["bodyRefs"] for r in raw if r["id"]==key)
    # One research result can involve several definitions, local lemmas and final theorems.
    groups=data("docs/Blueprint/classic.json")
    seen=set()
    mapping=[]
    group_ids={g["id"] for g in groups}
    assert len(groups)==len(group_ids)
    named_kinds={r["id"]:r["kind"] for r in raw if r["line"]}
    for gr in groups:
        ids=gr["items"]
        assert gr["source"] in refs and gr["scope"] and gr["locator"] and ids
        assert len(set(ids))==len(ids) and not seen.intersection(ids)
        assert all(item in named and item in reviews and item.startswith("DDM."+gr["module"]+".")
                   and alignment[item]["group"]==gr["id"] for item in ids)
        seen.update(ids)
        mapping.append(dict(**gr,status="kernel_checked",
                    theorems=[i for i in ids if named_kinds[i]=="theorem"],
                    definitions=[i for i in ids if named_kinds[i]=="definition"]))
    assert seen=={r["id"] for r in raw if r["line"] and r["module"][4:] in {g["module"] for g in groups}}
    assert all(not x.get("group") or k in seen for k,x in alignment.items())
    assert all(not ref.get("sha256") or (re.fullmatch("[a-f0-9]{64}",ref["sha256"])
               and ref["pages"]>0) for ref in refs.values())
    emit("Verification/formalization.json",dict(project="Lean-DDM",scope="classical track",
        commit=evidence["commit"],sources="../References/reading.json",mapping=mapping))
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
            title_en=labels[a]["title"],related_sources=sources,
            source_status=alignment.get(a,{}).get("relation","background_only"),
            crosswalk=alignment.get(a),source_theorem_number=alignment.get(a,{}).get("exact_source_theorem"),
            source_locator=alignment.get(a,{}).get("locator"),group=alignment.get(a,{}).get("group"),
            year=refs[alignment[a]["source"]]["year"] if a in alignment else None,
            proof_summary=reviews[a]["argument"] if a in reviews else modules[module]["desc"],
            summary_scope="declaration" if a in reviews else "module",
            upstream=sorted(incoming[a]),downstream=sorted(outgoing[a])))
    assert len(records)==len(named)
    concepts=data("docs/Blueprint/concepts.json")
    assert all(e["source"] in modules and e["target"] in modules for e in concepts)
    bib=data("References/crossref.json")
    # Retain the publisher's original DOI on the edge. The displayed paper
    # uses the DOI returned when querying Crossref for the original identifier.
    lookup=data("References/aliases.json")["matches"]
    by_doi={x["doi"]:x for x in bib["entries"]}
    aliases={}
    for record in lookup:
        original=record["requested"]
        if original not in bib["unresolved"]:
            continue
        work=record["returned"]
        resolved=work["doi"]
        assert original not in aliases and resolved not in bib["unresolved"]
        assert original not in by_doi and work["title"] and record["comparison"]
        entry=by_doi.setdefault(resolved,dict(work))
        assert (entry["title"],entry["year"]) == (work["title"],work["year"])
        entry.setdefault("aliases",[]).append(original)
        aliases[original]=resolved
    bib["entries"]=sorted(by_doi.values(),key=lambda paper:paper["doi"])
    bib["unresolved"]=sorted(set(bib["unresolved"])-set(aliases))
    dois=set(by_doi)
    for cite in bib["citations"]:
        if cite["cited"]:
            original=cite["cited"]
            cited=aliases.get(original,original)
            assert cite["citing"] in dois and cited in dois | set(bib["unresolved"])
            edge=dict(source=cited,target=cite["citing"],kind="historical",
                      evidence="Crossref",position=cite["position"])
            if cited != original:
                edge.update(original_doi=original,lookup="References/aliases.json")
            history.append(edge)
    graph=dict(direction="prerequisite_to_dependent",nodes=compact,edges=edges,
               recursion=loops,topological_order=order,commit=evidence["commit"])
    emit("Verification/dependency_graph.json",graph)
    emit("Verification/TheoremInventory.json",dict(version=2,scope="named declarations",sources=refs,records=records))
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
    emit("Visualization/Website/dependencies.graphml",ET.tostring(xml,encoding="unicode"))
    print(len(raw),"kernel entries,",len(records),"named,",len(edges),"typed edges,",
          sum(map(len,preds.values())),"distinct pairs,",len(loops),"recursive self references,",
          len(history),"DOI citation records")
    return raw, graph, records, modules, refs, concepts, bib, history

if __name__=="__main__":
    index()
