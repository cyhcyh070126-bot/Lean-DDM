"""Assemble a single offline HTML file. SVG topology and labels are validated."""
import ast
import json
import re
from xml.etree import ElementTree as ET
from bibliography import ACCESS, bibliography
from index import data, read, emit, index

raw,graph,records,modules,refs,concepts,bib,history = index()
atlas = read("Visualization/Website/atlas.svg").split("?>")[-1].strip()
svg = ET.fromstring(atlas)
titles = [t.text for t in svg.iter("{http://www.w3.org/2000/svg}title")]
leaves = sorted(v.split(" contains ")[1] for v in titles if " contains " in v)
assert leaves == sorted(d["id"] for d in records)
imports = sorted(v for v in titles if " imports " in v)
expected=[]
for module in ["DDM"]+["DDM."+name for name in modules]:
    text=read(module.replace(".","/")+".lean")
    expected += [module+" imports "+s for s in re.findall(r"^(?:public )?import (DDM\.\w+)",text,re.M)]
assert sorted(expected)==imports
rows = next(ast.literal_eval(node.value) for node in ast.parse(read("Verification/Scripts/atlas.py")).body
            if isinstance(node,ast.Assign) and getattr(node.targets[0],"id","")=="rows")
labels={info[0]:m[4:] for m,info in rows.items() if m!="DDM"}
assert labels.keys() <= {t.text for t in svg.iter("{http://www.w3.org/2000/svg}text")}
entry = {r["id"]:r for r in raw}
named = {r["id"]:r for r in records}
review = data("docs/Blueprint/review.json")
nodes=graph["nodes"]
for n in nodes:
    a=n["id"]
    k=entry[a]
    n.update(rank=graph["topological_order"].index(a),axioms=k["axioms"],type=k["type"],
             external=sorted((set(k["typeRefs"])|set(k["bodyRefs"]))-set(entry)),
             code=named.get(a,{}).get("source_code"),crosswalk=named.get(a,{}).get("crosswalk"),
             review=review.get(a))
pairs={}
for edge in graph["edges"]:
    key=edge["source"],edge["target"]
    pairs[key]=pairs.get(key,"")+("t" if edge["kind"]=="formal_type" else "b")
classic = data("Verification/formalization.json")["mapping"]
emit("References/ClassicIndex.md", bibliography(classic, refs, bib, records))
dataset = dict(access=ACCESS, classics=classic,experiment=data("Experiments/trace_results.json"),nodes=nodes,modules=modules,refs=refs,concepts=concepts,books=bib["entries"],
               cites=[[e["source"],e["target"]] for e in history],atlas=atlas,labels=labels,
               edges=[[a,b,k] for (a,b),k in pairs.items()],commit=graph["commit"])
payload=json.dumps(dataset,ensure_ascii=False,separators=(",",":")).replace("<",r"\u003c")
js="\n".join(read("Visualization/Website/"+f+".js") for f in ("graph","views","demo"))
page=read("Visualization/Website/template.html").replace("@@STYLE@@",read("Visualization/Website/style.css"))
page=page.replace("@@APP@@",js).replace("@@DATA@@",payload)
assert "@@" not in page
emit("Visualization/Website/index.html",page)
print(len(leaves),"SVG leaves,",len(imports),"imports,",len(review),"individual proof notes")
