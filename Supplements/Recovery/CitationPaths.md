# Following the references back to Schwarz

[Reading notes](Sources.md) · [BibTeX](references.bib) · [Citation data](citations.csv) · [Lean proof dependencies](audit.json)

A paper can cite an earlier method and use a different transmission condition. The diagram follows selected **citing → cited** links. The tables locate all 40 links checked for this sample. Each page number counts from the start of the **citing PDF**, including any cover. The entry column opens that file at the reference. The other two columns lead to the mathematical passages checked in each work.

<p id="chapter-route-42" align="center"><a href="../../Visualization/routes/chapter-route-42.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-42-mobile.svg"><img src="../../Visualization/routes/chapter-route-42.svg" width="1080" alt="Citation paths to alternating Schwarz"></picture></a></p><p><strong>Fig. A1.</strong> Citation paths to alternating Schwarz. In the narrow layout, identical labels across panels refer to the same node.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    ghosh["Ghosh · inexact Schwarz (2026)"] --> reusken["Reusken · Schwarz–Fourier (2025)"]
    reusken --> cg["Ciaramella & Gander · Part III (2018)"]
    cg --> h["Halperin · products of projections (1962)"]
    cg --> one["Lions I · overlapping corrections (1988)"]
    reusken --> xu["Xu · subspace correction (1992)"]
    wang["Wang et al. · non-overlapping FE–NO (2026)"] --> one
    vig["Viguerie et al. · Dirichlet–Neumann (2021)"] --> three["Lions III · nonoverlapping Robin data (1990)"]
    gander["Gander · survey (2008)"] --> one
    gander --> three
    gander --> old["Schwarz · alternating solves (1870)"]
```</pre></details>

### Transfer of the original argument

* **Transmission conditions.** [Lions I](Sources.md#l1) uses zero extensions and energy projections. [Lions III](Sources.md#li3) combines a trace and its normal derivative. The [FE–NO algorithm](Sources.md#p2) cites Part I and instead reconstructs traction from a stress field. A citation to Part I alone gives no estimate of that reaction error.
* **Products of projections.** [Pazner and Kolev](Sources.md#ko) cite both [Xu](Sources.md#xu) and [Xu and Zikatanov](Sources.md#xz). Their discontinuous Galerkin result requires a decomposition of the finite element space. For a return transfer between grids, the relevant information here is the smallest gain in the mass norms. An upper bound on a correction norm cannot supply that lower bound.
* **Noisy observations.** [Foucart and Liao](Sources.md#fl2) refer back to [their earlier work](Sources.md#fl). In [the recovery proof](README.md), opposite displacements yield a common observation. This step quantifies what any deterministic decoder can learn from that single observation. The [Lean audit](verification.txt) records the actual dependencies of the lower bound.

### A pagination discrepancy

[Ghosh, reference 5](https://arxiv.org/pdf/2610.13793v1#page=14) gives 201–243 for Part III of the growing-chain series. The [first page of the article](https://etna.ricam.oeaw.ac.at/vol.49.2018/pp210-243.dir/pp210-243.pdf#page=1) prints **210–243**. [Reusken, reference 5](https://arxiv.org/pdf/2511.01616v1#page=24) and the [DOI record](https://api.crossref.org/works/10.1553/etna_vol49s210) agree with the article. The bibliography uses the printed range. We kept Parts I and II of that series separate from the Part III match.

### How to reuse the data

The [register](sources.json) identifies the version read. In the [UTF-8 bibliography](references.bib), each key is `ddm` followed by the case-sensitive register ID. Bibliographic fields prefer the publication where identified, while the URL points to the copy consulted. For example, `ddmKP` links to the 2021 preprint revision and gives the 2022 SIAM issue. A preprint and its journal version count as one work.

The [CSV](citations.csv) includes both IDs, the entry label, the PDF page, a direct link and the SHA-256 digest of the citing file. The unit is one ordered pair of works. References were matched by author, title and part where applicable. Unnumbered lists use the cited work to identify the entry. These tables sample direct citations among the 52 readings. An absent link carries no claim about the rest of either bibliography.

## Schwarz iteration and projection methods (14)

Citing work | Entry and PDF page | Cited work
---|---|---
[M. J. Gander (2008)](Sources.md#ga) | [47 · p. 27](https://www.unige.ch/~gander/Preprints/SchwarzHistorical.pdf#page=27) | [P.-L. Lions I (1988)](Sources.md#l1)
[M. J. Gander (2008)](Sources.md#ga) | [49 · p. 27](https://www.unige.ch/~gander/Preprints/SchwarzHistorical.pdf#page=27) | [P.-L. Lions III (1990)](Sources.md#li3)
[M. J. Gander (2008)](Sources.md#ga) | [68 · p. 28](https://www.unige.ch/~gander/Preprints/SchwarzHistorical.pdf#page=28) | [H. A. Schwarz (1870)](Sources.md#schwarz)
[A. Knyazev et al. (2010)](Sources.md#kja) | [15 · p. 22](https://arxiv.org/pdf/0705.1023v2#page=22) | [I. Halperin (1962)](Sources.md#h)
[A. Knyazev et al. (2010)](Sources.md#kja) | [39 · p. 22](https://arxiv.org/pdf/0705.1023v2#page=22) | [J. Xu and L. Zikatanov (2002)](Sources.md#xz)
[P. Zhu and A. V. Knyazev (2013)](Sources.md#zk) | [16 · p. 14](https://arxiv.org/pdf/1209.0523v2#page=14) | [A. Knyazev et al. (2010)](Sources.md#kja)
[M. J. Gander and G. Wanner (2014)](Sources.md#gw) | [4 · p. 8](https://www.unige.ch/~gander/Preprints/gander_mini_11.pdf#page=8) | [M. J. Gander (2008)](Sources.md#ga)
[M. J. Gander and G. Wanner (2014)](Sources.md#gw) | [10 · p. 8](https://www.unige.ch/~gander/Preprints/gander_mini_11.pdf#page=8) | [P.-L. Lions I (1988)](Sources.md#l1)
[M. J. Gander and G. Wanner (2014)](Sources.md#gw) | [12 · p. 8](https://www.unige.ch/~gander/Preprints/gander_mini_11.pdf#page=8) | [P.-L. Lions III (1990)](Sources.md#li3)
[M. J. Gander and G. Wanner (2014)](Sources.md#gw) | [18 · p. 8](https://www.unige.ch/~gander/Preprints/gander_mini_11.pdf#page=8) | [H. A. Schwarz (1870)](Sources.md#schwarz)
[G. Ciaramella and M. J. Gander III (2018)](Sources.md#chain) | [19 · p. 34](https://etna.ricam.oeaw.ac.at/vol.49.2018/pp210-243.dir/pp210-243.pdf#page=34) | [I. Halperin (1962)](Sources.md#h)
[G. Ciaramella and M. J. Gander III (2018)](Sources.md#chain) | [26 · p. 34](https://etna.ricam.oeaw.ac.at/vol.49.2018/pp210-243.dir/pp210-243.pdf#page=34) | [P.-L. Lions I (1988)](Sources.md#l1)
[W. Pazner and T. Kolev (2020)](Sources.md#ko) | [46 · p. 24](https://arxiv.org/pdf/2009.01287v1#page=24) | [J. Xu (1992)](Sources.md#xu)
[W. Pazner and T. Kolev (2020)](Sources.md#ko) | [48 · p. 24](https://arxiv.org/pdf/2009.01287v1#page=24) | [J. Xu and L. Zikatanov (2002)](Sources.md#xz)

## Mortar coupling and mesh transfer (5)

Citing work | Entry and PDF page | Cited work
---|---|---
[B. I. Wohlmuth (2002)](Sources.md#w) | [4 · p. 17](https://www.numdam.org/item/10.1051/m2an:2003002.pdf#page=17) | [F. Ben Belgacem and Y. Maday (1997)](Sources.md#b3)
[R. Unger et al. (2006)](Sources.md#uh) | [16 · p. 11](https://icas.org/icas_archive/ICAS2006/PAPERS/371.PDF#page=11) | [X. Jiao and M. T. Heath (2004)](Sources.md#jh)
[B. P. Lamichhane (2006)](Sources.md#lam) | [26 · p. 184](https://maths-people.anu.edu.au/~lamichh/Thesis/lamichhane_thesis.pdf#page=184) | [F. Ben Belgacem and Y. Maday (1997)](Sources.md#b3)
[B. P. Lamichhane (2006)](Sources.md#lam) | [164 · p. 190](https://maths-people.anu.edu.au/~lamichh/Thesis/lamichhane_thesis.pdf#page=190) | [B. I. Wohlmuth (2002)](Sources.md#w)
[H. H. Kim et al. (2009)](Sources.md#kd) | [2 · p. 20](https://cs.nyu.edu/cs/faculty/widlund/070697859.pdf#page=20) | [F. Ben Belgacem and Y. Maday (1997)](Sources.md#b3)

## Inexact, nonlinear and substructured methods (13)

Citing work | Entry and PDF page | Cited work
---|---|---
[V. Dolean et al. (2016)](Sources.md#ra) | [20 · p. 24](https://arxiv.org/pdf/1605.04419v1#page=24) | [M. J. Gander (2008)](Sources.md#ga)
[V. Dolean et al. (2016)](Sources.md#ra) | [27 · p. 24](https://arxiv.org/pdf/1605.04419v1#page=24) | [P.-L. Lions I (1988)](Sources.md#l1)
[C. Negrello et al. (2016)](Sources.md#x) | [38 · p. 19](https://arxiv.org/pdf/1606.06310v1#page=19) | [V. Rey et al. (2013)](Sources.md#pr)
[F. Chaouqui et al. (2021)](Sources.md#sr) | [15 · p. 21](https://arxiv.org/pdf/2103.16999v1#page=21) | [V. Dolean et al. (2016)](Sources.md#ra)
[F. Chaouqui et al. (2021)](Sources.md#sr) | [18 · p. 21](https://arxiv.org/pdf/2103.16999v1#page=21) | [M. J. Gander (2008)](Sources.md#ga)
[A. Viguerie et al. (2021)](Sources.md#layers) | [39 · p. 20](https://arxiv.org/pdf/2111.11085v1#page=20) | [P.-L. Lions III (1990)](Sources.md#li3)
[A. Reusken (2025)](Sources.md#fourier) | [5 · p. 24](https://arxiv.org/pdf/2511.01616v1#page=24) | [G. Ciaramella and M. J. Gander III (2018)](Sources.md#chain)
[A. Reusken (2025)](Sources.md#fourier) | [9 · p. 24](https://arxiv.org/pdf/2511.01616v1#page=24) | [P.-L. Lions I (1988)](Sources.md#l1)
[A. Reusken (2025)](Sources.md#fourier) | [17 · p. 25](https://arxiv.org/pdf/2511.01616v1#page=25) | [J. Xu (1992)](Sources.md#xu)
[N. Ghosh (2026)](Sources.md#inexact26) | [5 · p. 14](https://arxiv.org/pdf/2610.13793v1#page=14) | [G. Ciaramella and M. J. Gander III (2018)](Sources.md#chain)
[N. Ghosh (2026)](Sources.md#inexact26) | [11 · p. 15](https://arxiv.org/pdf/2610.13793v1#page=15) | [P.-L. Lions I (1988)](Sources.md#l1)
[N. Ghosh (2026)](Sources.md#inexact26) | [14 · p. 15](https://arxiv.org/pdf/2610.13793v1#page=15) | [A. Reusken (2025)](Sources.md#fourier)
[N. Ghosh (2026)](Sources.md#inexact26) | [19 · p. 15](https://arxiv.org/pdf/2610.13793v1#page=15) | [J. Xu (1992)](Sources.md#xu)

## Sampling and optimal recovery (5)

Citing work | Entry and PDF page | Cited work
---|---|---
[B. Adcock et al. (2013)](Sources.md#ahp) | [1 · p. 32](https://arxiv.org/pdf/1301.2831v1#page=32) | [B. Adcock and A. C. Hansen (2010)](Sources.md#ah)
[S. Foucart and C. Liao (2021)](Sources.md#fl) | [unnumbered · p. 28](https://arxiv.org/pdf/2111.02601v1#page=28) | [S. Foucart et al. (2020)](Sources.md#flw)
[S. Foucart and N. Hengartner (2024)](Sources.md#fh) | [30 · p. 26](https://arxiv.org/pdf/2406.14418v1#page=26) | [S. Foucart and C. Liao (2024)](Sources.md#fl2)
[S. Foucart and N. Hengartner (2024)](Sources.md#fh) | [35 · p. 26](https://arxiv.org/pdf/2406.14418v1#page=26) | [S. Foucart and C. Liao (2021)](Sources.md#fl)
[S. Foucart and C. Liao (2024)](Sources.md#fl2) | [unnumbered · p. 23](https://foucart.github.io/publi/OR_L1Noise_v2.pdf#page=23) | [S. Foucart and C. Liao (2021)](Sources.md#fl)

## Neural operators and formalized finite elements (3)

Citing work | Entry and PDF page | Cited work
---|---|---
[N. Kovachki et al. (2022)](Sources.md#n) | [unnumbered · p. 65](https://arxiv.org/pdf/2108.08481v6#page=65) | [S. Lanthaler et al. (2022)](Sources.md#g)
[S. Boldo et al. (2026)](Sources.md#cf) | [19 · p. 65](https://arxiv.org/pdf/2604.20345v1#page=65) | [F. Clément and V. Martin (2024)](Sources.md#la)
[W. Wang et al. (2026)](Sources.md#p2) | [29 · p. 37](https://arxiv.org/pdf/2606.08796v1#page=37) | [P.-L. Lions I (1988)](Sources.md#l1)
