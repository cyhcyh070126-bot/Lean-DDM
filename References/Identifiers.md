# Five legacy identifiers in the classical citation graph

[Reading guide](Classical.md) · [Original metadata](crossref.json) · [Lookup results](aliases.json) · [Normalized citation edges](history.json) · [Other gaps](Unlinked.md)

## What was matched

On 2026-12-15 we looked up the five unmatched DOI strings in Crossref's works endpoint. The response to each request supplied a different work DOI. Four of the results already had entries in the frozen index. One result added a paper. Thus 512 raw title records become 513 searchable DOI records. The 646 reference fields with DOIs still give 644 distinct directed pairs. Search in the explorer accepts the original and returned identifiers.

The first four positions below refer to [Xu and Zikatanov (2002)](https://doi.org/10.1090/S0894-0347-02-00398-3). The last one refers to [Cai and Sarkis on restricted additive Schwarz](https://doi.org/10.1137/S106482759732678X). Position means one-based reference-array index. For each of the first four we checked the deposited title, year and first page against the record returned for the legacy DOI. The last record was compared with the [publisher's entry](https://onlinelibrary.wiley.com/doi/abs/10.1002/%28SICI%291099-1506%28199605/06%293%3A3%3C221%3A%3AAID-NLA80%3E3.0.CO%3B2-7).

| Position | Original DOI lookup | Returned work | Connection to the research plan |
|---|---|---|---|
| 7 | [10.2307/2008314](https://api.crossref.org/works/10.2307/2008314) | [Bramble and Pasciak (1987)](https://doi.org/10.1090/S0025-5718-1987-0906174-X) | Multigrid convergence estimates |
| 9 | [10.2307/2938661](https://api.crossref.org/works/10.2307/2938661) | [Bramble, Pasciak, Wang and Xu (1991)](https://doi.org/10.1090/S0025-5718-1991-1079008-4) | Estimates without regularity assumptions |
| 10 | [10.2307/2938660](https://api.crossref.org/works/10.2307/2938660) | [Bramble, Pasciak, Wang and Xu (1991)](https://doi.org/10.1090/S0025-5718-1991-1090464-8) | Product iterations in domain decomposition |
| 11 | [10.2307/2008789](https://api.crossref.org/works/10.2307/2008789) | [Bramble, Pasciak and Xu (1990)](https://doi.org/10.1090/S0025-5718-1990-1023042-6) | Parallel multilevel preconditioning |
| 6 | [Wiley suffix 3.3.CO;2-Z](https://api.crossref.org/works/10.1002/%28sici%291099-1506%28199605/06%293%3A3%3C221%3A%3Aaid-nla80%3E3.3.co%3B2-z) | [Cai and Saad (1996)](https://doi.org/10.1002/%28SICI%291099-1506%28199605/06%293%3A3%3C221%3A%3AAID-NLA80%3E3.0.CO%3B2-7) | Algebraic overlapping subdomains for general sparse matrices |

The 1991 papers share authors, volume and issue. Their page ranges distinguish them. The [Mathematics of Computation contents](https://ftp.math.utah.edu/pub/tex/bib/toc/mathcomp1990.html) give pp. 1–21 for product iterations and pp. 23–45 for estimates without regularity assumptions. [Penn State](https://pure.psu.edu/en/publications/convergence-estimates-for-product-iterative-methods-with-applicat/) also lists pp. 1–21. The frozen records display truncated end pages. We retain the raw metadata and avoid using those end pages as theorem locators.

## What a match establishes

Resolving an identifier is bibliographic work. It does not establish that an estimate applies to the operators formalized here. For the product-iteration paper, compare the local correction, ordering, energy space and geometric constants to [Many](../DDM/Many.lean) and [XZ](../DDM/XZ.lean). For parallel multilevel preconditioning, distinguish positivity and spectral equivalence of a preconditioner from convergence of an iteration with a chosen weight. These paper-level comparisons remain reading tasks.

## Reproduction

The [indexer](../Verification/Scripts/index.py) uses the frozen mapping at build time. The [offline check](../Verification/Scripts/check_classical.py) recovers the original DOI, citing paper and position for every edge and compares the complete multiset with the raw input. A future refresh can change a DOI response or remove a deposited citation. Review those changes before replacing the records.

```sh
python Verification/Scripts/site.py --check
python Verification/Scripts/check_classical.py
```

A separate [worklist](Unlinked.md) preserves positions for all fields without a deposited DOI. We infer no DOI from a loose title match.
