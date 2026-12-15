"""Generate the Markdown reader's index from checked declarations and source records."""
from collections import Counter
from urllib.parse import quote
import re

# Mechanical title screen only. Translated titles and synonyms can be missed.
pattern = r"Schwarz|domain decomposition|alternating projection|dirichlet.neumann|neumann.neumann|subspace correction"


def bibliography(groups, refs, bib, records):
    def esc(s):
        return str(s).replace("|", "&#124;").replace("\n", " ").replace("[", r"\[").replace("]", r"\]")

    def doi_url(doi):
        return "https://doi.org/" + quote(doi, safe="/:;")

    def doi_link(ref):
        return f"[{esc(ref['title'])}](<{doi_url(ref['doi'])}>)"

    def by_year(r):
        return (r["year"] or 9999, r["title"])

    decl = {r["id"]: r for r in records}
    entries = {r["doi"]: r for r in bib["entries"]}
    seeds = [entries[s] for s in bib["seeds"]]
    counts = Counter(u["citing"] for u in bib["citations"])
    links = Counter(u["citing"] for u in bib["citations"] if u["cited"])
    indexed = [r for r in entries.values() if re.search(pattern, r['title'], re.I)]
    original = [r for r in refs.values() if r.get("sha256")]
    lines = ["# 经典域分解检索与定理索引", "",
             "[原文导读](Classical.md) · [公式推导](../Blueprint/Classic.md) · [项目](../README.md)", "",
             "由 Scripts/site.py 从声明和证据清单生成。链接中的行号对应本版本源码。文献中的编号写在定位栏，本地分组用字母和数字标注。",
             "", f"## 命题与证明 · {len(groups)} 组", ""]
    for group in groups:
        r = refs[group["source"]]
        lines.extend([f"### {group['id']}　{group['title']}", "",
                      f"[{esc(r['title'])}](<{r['url']}>) · {group['locator']}", "",
                      group["conditions"] + group["scope"], ""])
        items = []
        for key in group["items"]:
            d = decl[key]
            kind = "定义" if d["kind"] == "definition" else "定理"
            items.append(f"[{esc(d['title'])}](../{d['lean_file']}#L{d['line']})（{kind}）")
        lines.extend([" · ".join(items), ""])
    lines.extend([f"## 带文件指纹的原文 · {len(original)} 份", "",
                  "页数是下载的 PDF 页数。正文印刷页码、作者稿页码和封面偏移须按定位说明区分。指纹用于辨别版本，未在库中分发论文。", ""])
    for ref in sorted(original, key=by_year):
        lines.extend([f"- {ref['year']} · [{esc(ref['title'])}](<{ref['url']}>) · {ref['pages']} 页",
                      f"  - {ref['location']}", "  - SHA-256 " + chr(96) + ref["sha256"] + chr(96)])
    lines.extend(["", f"## 引文检索起点 · {len(seeds)} 个 DOI", "",
                  "后两列为 Crossref 在该次查询中返回的参考文献字段数和其中含 DOI 的字段数。零表示该接口未给出记录，不代表作者没有引用。含前期收集的耦合与计算方法论文。",
                  "", "| 年 | 文献 | 引文字段 | 含 DOI |", "|---|---|---:|---:|"])
    for r in sorted(seeds, key=by_year):
        lines.append(f"| {r['year'] or '待核'} | {doi_link(r)} | {counts[r['doi']]} | {links[r['doi']]} |")
    lines.extend(["", f"## 标题初筛 · {len(indexed)} / {len(entries)} 项", "",
                  "以下清单与前两份有交集。只做标题关键词匹配，可能误收或漏收，不能充当已读清单。大小写不敏感，正则表达式如下。",
                  "", "    " + pattern, "", "| 年 | 作者 | 登记题名 |", "|---|---|---|"])
    for r in sorted(indexed, key=by_year):
        lines.append(f"| {r['year'] or '待核'} | {esc(', '.join(r['authors']))} | {doi_link(r)} |")
    return "\n".join(lines)
