# How much of the historical literature does the index reach?

[Seven source passages](Reading.md) · [Source survey](../../docs/LiteratureSurvey.md) · [Historical sources](../Classical.md) · [Comparison by key](comparison.csv) · [Review of the flagged records](exceptions.csv) · [Date checks](dates.csv)

Two versions of the Bjørstad bibliography provide a test independent of the project's citation graph. We compared [version 1.08, November 1998](https://lsec.cc.ac.cn/pub/netlib/bibnet/subjects/domain-decomp.html) and [version 2.33, August 2025](https://ftp.math.utah.edu/pub/bibnet/subjects/domain-decomp.html) with the [550 distinct identifiers in the project index](../doi_registry.csv). The larger bibliography stops at **2010** by publication year. Neither its revision date nor the number of entries measures coverage of recent research. For work since then see the [source passages](../ClaimAudit.md), [edition notes](../EditionNotes.md) and [nonlinear comparison](../RestrictedNewton.md).

## What the comparison measures

Of 1,811 records in the larger snapshot, 503 have a usable DOI field. We looked up all 503 in Crossref. Some journals and conference volumes are heavily represented and some fields are empty. The unit counted below is a **BibTeX record**. This is a test of discoverability by identifier and title, with no inference about whether an article was read or a result verified.

| Result of the comparison | Records | Interpretation |
|---|---:|---|
| Same resolved identifier | 20 | The DOI occurs in the project index. |
| Parallel identifiers | 1 | Check the JSTOR and AMS versions of Bramble et al. separately. |
| Wrong article in the external DOI field | 1 | The Cai–Saad entry points to its neighbor in the issue. |
| Other resolved DOI | 481 | Leads outside the frozen identifier set. Some may occur elsewhere in the repository under other locators. |
| Title candidate only | 52 | No DOI in the input and an exact normalized title hit. Thirteen years differ. |
| Neither locator gives a match | 1,256 | Includes unindexed books, reports and variant titles. |

The [early export](early.csv) has 238 keys. Of those, 230 strings occur in the [later export](later.csv). Grouping by entry type, year and normalized title before a language gloss gives 228 unchanged key assignments, eight rekeyed entries and two exchanged **Smith** keys. The two spellings `Boergers:1989:NDD` and `Borgers:1989:NDD` coincide in this grouping. They also share volume 55 and pages 123–136. We retain each key to break the tie. Counting both as independent studies would require further evidence.

The 13 tags in [check.py](check.py) come from overlapping title searches. For example, the overlap tag also admits nonoverlap, and the inexact tag catches words such as approximation. Of 106 records with a Schwarz spelling, 25 have a resolved DOI in the 481-lead set. There are 796 records without a tag. The complete table retains them as well as the two entries dated `19xx`.

## When a plausible link is wrong

- **Smith.** In the early snapshot `Smith:1990:DDAa` denotes the [Smith–Widlund paper, pages 1212–1220](https://epubs.siam.org/doi/10.1137/0911069) and `DDAb` the dissertation. The later snapshot reverses the suffixes. The 1996 [book by Smith, Bjørstad and Gropp](https://www.mcs.anl.gov/~bsmith/ddbook.html) also illustrates why a shared short title cannot identify a 1994 chapter.
- **Cai.** `Cai:1996:ODD` carries the DOI of [Cai and Lai, pages 205–220](https://onlinelibrary.wiley.com/doi/abs/10.1002/%28SICI%291099-1506%28199605/06%293%3A3%3C205%3A%3AAID-NLA79%3E3.0.CO%3B2-K). For the overlapping method the reference is [Cai and Saad, pages 221–237](https://onlinelibrary.wiley.com/doi/abs/10.1002/%28SICI%291099-1506%28199605/06%293%3A3%3C221%3A%3AAID-NLA80%3E3.0.CO%3B2-7). The project index already has the latter DOI. We retain the conflict in the comparison and reject the incorrect association.
- **Bramble et al.** `Bramble:1988:CPE` uses [JSTOR 2008756](https://www.jstor.org/stable/2008756). The project uses the AMS identifier ending in `0935071-x` for part III. Both start on page 415. The two identifiers remain visible.
- **Morgenstern.** In `Morgenstern:1956:BAV`, 7–8 belongs to the issue field. The [journal record](https://onlinelibrary.wiley.com/doi/10.1002/zamm.19560360711) gives pages 255–256. A title hit would miss the page error.
- **Bank et al.** The bibliography lists 1818–1842, the [SIAM article's](https://epubs.siam.org/doi/10.1137/S1064827501361425) registry record lists 1817–1841. We preserve both readings pending an issue-page check.

## What the registry can establish

The [Crossref projection](works.csv) records input and returned identifiers. Three input identifiers under `10.2307` resolve to AMS records. On normalization, 474 titles agree, 27 differ and two deposits lack a title. The two untitled deposits are `Du:2002:DDM` and `Gaiffe:2002:DDS`. Matching years, authors and page ranges alone do not supply a missing title. Of 503 first-page comparisons, 457 agree, 27 lack a registry locator and 19 differ. The [36 cases](exceptions.csv) combine the title and first-page flags without counting an entry twice. Article numbers and translated editions need different checks.

We queried the [Crossref Works API](https://www.crossref.org/documentation/retrieve-metadata/rest-api/) again for **all 71** missing or conflicting values of `issued`. Among 17 differences, eleven have an online date equal to the deposited `issued` date and a print year equal to the bibliography year. Two have no print date in the deposit. Four disagree even on print year. For the remaining 54 records none of these three fields supplies a year. The source years are retained. Dates of registry creation are unsuitable substitutes for publication dates.

## Reproduction

Run `python References/Archive/check.py` at the project root to rebuild the comparison from the portable CSV snapshots. The check uses the standard library, verifies assignments and counts, and checks the membership of both exception tables. Evaluating the editorial judgments requires the sources.

For a new extraction, download the [early BibTeX file](https://lsec.cc.ac.cn/pub/netlib/bibnet/subjects/domain-decomp.bib) and the [later file](https://ftp.math.utah.edu/pub/bibnet/subjects/domain-decomp.bib). Their SHA-256 fingerprints are pinned in the script. The parser is specific to those bytes. It normalizes case and accents, removes markup and non-ASCII punctuation, and retains hashes of normalized titles. It does not disambiguate authors.

```sh
python References/Archive/check.py --early old.bib --later new.bib \
  --crossref-dir records --date-dir dates
```

The optional directories hold one UTF-8 JSON object per lookup. Name it with SHA-256 of the lowercase, unquoted DOI plus `.json`. The first uses input DOIs and the fields `DOI`, `issued`, `title`, `volume`, `page` and `author` (a list of family names). The second uses resolved DOIs and the original `DOI`, `issued`, `published-print` and `published-online` fields. A new lookup may differ from these deposits. Review differences before using `--write`.
