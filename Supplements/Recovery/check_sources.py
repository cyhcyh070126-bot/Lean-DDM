"""Check the local declaration crosswalk and identifiers in the source register."""
from pathlib import Path
import hashlib,json,re,sys
from urllib.parse import urlsplit
if not __debug__: raise RuntimeError("Enable assertions.")
if len(sys.argv)!=2:raise SystemExit("Pass a Recovery replay directory")
root=Path.cwd()
here=Path(__file__).resolve().parent
graph=json.loads((Path(sys.argv[1])/"combined.json").read_bytes())
nodes={r["id"]:r for r in graph["nodes"]}
reg=json.loads((here/"sources.json").read_bytes())["sources"]
markdown=(here/"Sources.md").read_text(encoding="utf8")
links=set()
for r in reg:
    name=r["declaration"]
    assert name in nodes and nodes[name]["kind"]=="theorem"
    file,line=r["source_path"].split("#L")
    f=root/file
    assert f.resolve().is_relative_to(root.resolve())
    text=f.read_text(encoding="utf8").splitlines()[int(line)-1]
    assert re.match(r"^(?:theorem|lemma) "+re.escape(name.split(".")[-1])+r"(?: |$|\{)",text),(name,text)
    url=urlsplit(r['link'])
    assert url.scheme=="https" and url.netloc
    assert r["link"].replace("(","%28").replace(")","%29") in markdown
    if 'pdf_sha256' in r:
        assert re.fullmatch(r"[0-9a-f]{64}",r["pdf_sha256"])
        assert 1<=int(url.fragment.split("=")[1])<=r["pdf_pages"]
    assert r["locations"] and r["observation"] and r["comparison"]
    assert '<a id="'+r['id'].lower()+'"></a>' in markdown
    assert r['comparison'] in markdown and r['observation'] in markdown
    dest="../"+file[12:] if file.startswith("Supplements/") else "../../"+file
    if dest.endswith(".md"):dest+="?plain=1"
    assert "[`"+name+"`]("+dest+"#L"+line+")" in markdown
    links.add(name)
for fld in ["title","link","id"]:
    assert len(set(r[fld].casefold() for r in reg))==len(reg)
assert len(set(r['pdf_sha256'] for r in reg if 'pdf_sha256' in r))==sum('pdf_sha256' in r for r in reg)
for m,v in json.loads((here/"audit.json").read_bytes())["modules"].items():
    assert hashlib.sha256((here/(m+".lean")).read_text(encoding="utf8").encode()).hexdigest()==v["sha256"]
print(len(reg),"sources,",len(links),"distinct checked theorem targets.")
print("Local links and formats only. No download or assessment of scholarly equivalence.")
