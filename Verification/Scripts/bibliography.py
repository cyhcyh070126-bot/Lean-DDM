"""Generate the Markdown reader's index from checked declarations and source records."""
from collections import Counter
from urllib.parse import quote
import re

# Mechanical title screen only. Translated titles and synonyms can be missed.
pattern = r"Schwarz|domain decomposition|alternating projection|dirichlet.neumann|neumann.neumann|subspace correction"


ACCESS = {
    "xu": ("Johns Hopkins copy", "https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Xu1992.pdf"),
    "history": ("Journal PDF", "https://etna.ricam.oeaw.ac.at/vol.31.2008/pp228-255.dir/pp228-255.pdf"),
    "origins": ("Springer chapter", "https://link.springer.com/chapter/10.1007/978-3-319-05789-7_46"),
    "g7": ("Springer chapter", "https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5"),
}


def alternate(ref):
    if ref["id"] not in ACCESS:
        return ""
    label, url = ACCESS[ref["id"]]
    return f" · [{label}]({url})"


def publication_fields(doi, title, year):
    """Apply publisher readings to specific damaged fields in the DOI snapshots."""
    # Publisher records and the raw register are linked in docs/LiteratureSurvey.md.
    if doi == "10.1007/bf01396415" and title == "Mixed finite elements in ?3":
        title = "Mixed finite elements in ℝ³"
    if doi == "10.1007/bf01410102":
        title = title.replace("element ? Capacitance", "element — Capacitance")
    if not year and doi == "10.1007/3-540-34596-5_1":
        year = 2006
    if not year and doi == "10.1007/978-3-540-34469-8_21":
        year = 2007
    return title, year


def bibliography(groups, refs, bib, records):
    def esc(s):
        return str(s).replace("|", "&#124;").replace("\n", " ").replace("[", r"\[").replace("]", r"\]")

    def doi_url(doi):
        return "https://doi.org/" + quote(doi, safe="/:;")

    def doi_link(ref):
        # GitHub skips TeX inside link labels. Keep a trailing formula outside.
        title = esc(ref["title"])
        url = doi_url(ref["doi"])
        match = re.fullmatch(r"(.+) in \$\$([^$]+)\$\$", title)
        if match:
            return f"[{match[1]}](<{url}>) in ${match[2]}$"
        return f"[{title}](<{url}>)"

    def by_year(r):
        return (r["year"] or 9999, r["title"])

    decl = {r["id"]: r for r in records}
    entries = {r["doi"]: r for r in bib["entries"]}
    seeds = [entries[s] for s in bib["seeds"]]
    counts = Counter(u["citing"] for u in bib["citations"])
    links = Counter(u["citing"] for u in bib["citations"] if u["cited"])
    indexed = [r for r in entries.values() if re.search(pattern, r['title'], re.I)]
    original = [r for r in refs.values() if r.get("sha256")]
    lines = ["# Classical domain decomposition · theorem index", "",
             "[Reading guide](Classical.md) · [Derivations](../docs/Blueprint/Classic.md) · [Home](../README.md)", "",
             "Each group lists the source passage, the hypotheses used in Lean and the declarations that depend on them. Group identifiers belong to this index. The [edition notes](../docs/LiteratureSurvey.md#editions-and-online-access) distinguish manuscript pagination from published pages.",
             "", f"## Results and proofs · {len(groups)} groups", ""]
    for group in groups:
        r = refs[group["source"]]
        lines.extend([f"### {group['id']} · {group['title']}", "",
                      f"[{esc(r['title'])}](<{r['url']}>) · {group['locator']}{alternate(r)}", "",
                      group["conditions"] + " " + group["scope"], ""])
        items = []
        for key in group["items"]:
            d = decl[key]
            kind = "definition" if d["kind"] == "definition" else "theorem"
            items.append(f"[{esc(d['title'])}](../{d['lean_file']}#L{d['line']}) ({kind})")
        lines.extend([" · ".join(items), ""])
    lines.extend([f"## Fingerprinted sources · {len(original)} files", "",
                  "Page counts use the downloaded PDF and PostScript editions. Printed and author page numbers can differ. Fingerprints identify editions without redistributing the texts.", ""])
    for ref in sorted(original, key=by_year):
        lines.extend([f"- {ref['year']} · [{esc(ref['title'])}](<{ref['url']}>) · {ref['pages']} pages{alternate(ref)}",
                      f"  - {ref['location']}", "  - SHA-256 " + chr(96) + ref["sha256"] + chr(96)])
    lines.extend(["", f"## Citation seeds · {len(seeds)} DOI", "",
                  "The last two columns count Crossref reference fields and those with a DOI. A zero means the query returned no fields. Seeds include earlier work on coupling and numerical methods.",
                  "", "| Year | Work | Reference fields | With DOI |", "|---|---|---:|---:|"])
    for r in sorted(seeds, key=by_year):
        lines.append(f"| {r['year'] or 'Unknown'} | {doi_link(r)} | {counts[r['doi']]} | {links[r['doi']]} |")
    lines.extend(["", f"## Title screening · {len(indexed)} / {len(entries)} entries", "",
                  "The lists overlap. The following case-insensitive filter screens titles and does not establish that an item has been read.",
                  "", "    " + pattern, "", "| Year | Authors | Registered title |", "|---|---|---|"])
    for r in sorted(indexed, key=by_year):
        lines.append(f"| {r['year'] or 'Unknown'} | {esc(', '.join(r['authors']))} | {doi_link(r)} |")
    return "\n".join(lines)
