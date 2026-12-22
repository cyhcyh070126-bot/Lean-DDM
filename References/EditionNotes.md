# Theorem statements across editions

[Classical history](Classical.md) · [First source comparisons](ClaimAudit.md) · [Schur review](SchurAudit.md) · [Edition fingerprints](editions.csv) · [New proof register](Companions.md)

A citation can identify a source, supply an assumption, or suggest a proof. The following comparisons record which job each source does. The page links refer to the specified PDFs. Printed pages can differ from PDF indices.

## Elasticity and the variational method

**1936.** [Babuška, bibliography, item 2, p. 342](https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf#page=16) cites the Russian account of Schwarz iteration for elasticity starting at p. 236. The fourth [Sobolev Institute bibliography, printed p. 77](https://old.math.nsc.ru/LBRT/g2/english/ssk/sobolev-bio.pdf#page=79) pairs the Russian paper in volume 4, issue 6, pp. **235–238**, with its French version on pp. **243–246**. The [library catalogue, item 41](https://www.prometeus.nsc.ru/science/schools/sobolev/biblio/page1.ssi) also starts at 235. We adopt the institute's pagination. The language link is bibliographic. Comparing the original mathematical statements remains open.

**1951–1958.** Item 4 of the same Babuška bibliography points to Mikhlin, volume 77, pp. 569–571. The [1956 Morgenstern record](https://onlinelibrary.wiley.com/doi/10.1002/zamm.19560360711) is a separate step. Neither reference alone fixes the closed subspaces or boundary regularity in an elasticity problem. The [Hilbert-space comparison](ClaimAudit.md) uses Babuška's own 1958 statements. Recovering the earlier original hypotheses remains on the reading list.

## Iterative substructuring

**1984 and 1986.** [Gander and Tu, pp. 5–6](https://ddm.org/DD21/homepage/dd21.inria.fr/pdf/gander_mini_4.pdf#page=5) discuss the diagonalization of local Schur complements. Their [references 1 and 2](https://ddm.org/DD21/homepage/dd21.inria.fr/pdf/gander_mini_4.pdf#page=7) distinguish the 1984 proceedings chapter on pp. 245–256 from the 1986 journal paper, listed there on pp. 1093–1120. For the latter use [SIAM Journal on Numerical Analysis 23(6), 1097–1120](https://epubs.siam.org/doi/10.1137/0723075). The [Bjørstad bibliography](https://ftp.math.utah.edu/pub/bibnet/subjects/domain-decomp.html) also gives 1097 for `Bjorstad:1986:IMS`. These records explain the two dates. They do not establish the mesh dependence of any particular implementation.

**2006.** [Gander, Theorem 4.4, p. 708](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=11) gives separate positive- and zero-overlap branches. [RobinBand](RobinBand.md) takes the symbol in (4.12) as its starting point and proves the finite-band zero-overlap optimum (4.15). The factor at positive overlap is controlled by an upper bound. The implicit optimizer (4.14) remains outside the proof. [Helly, Theorem 1.3.3 in the convexity excerpt](https://homepages.math.uic.edu/~suk/helly.pdf#page=2) explains the interval geometry behind the [unequal-error extension](ModeBudget.md).

## Changes in the nonlinear hypotheses

**2017 and 2019.** [Mota, Tezaur and Alleman, original manuscript, p. 14](https://www.sandia.gov/app/uploads/sites/127/2021/10/schwarz.pdf#page=14) list coercivity, Fréchet differentiability, strict convexity, lower semicontinuity and uniform continuity of the derivative on energy sublevels. Their [correction notice](https://www.sandia.gov/research/publications/details/corrigendum-to-the-schwarz-alternating-method-in-solid-mechanics-comput-met-2017-12-06/) says the strict convexity hypothesis in Theorem 1 was relaxed. We verified the original list and the notice. We do not infer the exact replacement assumptions from the notice. Applying the corrected result to a specific nonlinear material still requires the full amendment.

## Sampling conventions

- [Vershynin, Lemma 4.4.1](https://www.math.uci.edu/~rvershyn/papers/HDP-book/HDP-1.pdf#page=97) turns a covering radius into a deterministic one-step operator norm bound. [Halko, Martinsson and Tropp, Lemma 4.1](https://arxiv.org/pdf/0909.4061v2#page=24) instead sample standard Gaussian vectors for a fixed matrix. The vectors in the present proof have unit norm.
- [Bürgisser, Cucker and Lotz](https://arxiv.org/pdf/0712.2816v3#page=1) study the probability that random caps leave some of a sphere uncovered. [Hare and Jarry-Bolduc, Definition 6](https://arxiv.org/pdf/2004.03507v1#page=3) give the cosine measure of a positive spanning set. [Audet, Hare and Jarry-Bolduc, Definitions 5–6](https://arxiv.org/pdf/2401.09609v2#page=4) distinguish ambient and subspace measures. Testing both signs of a direction accounts for the absolute value in our criterion.
- [Wang, Berger and Jungers, Definition 1](https://arxiv.org/pdf/2103.10823v2#page=4) use absolute directional correlations. Their [Lemma 2](https://arxiv.org/pdf/2103.10823v2#page=5) bounds coverage failure in a space that also includes switching modes. Our [simultaneous test](ProbeCoverage.md) takes measurable cells as inputs. It does not implement their controller or estimate their packing number.
- [Taghibakhshi et al., NeurIPS 2022, Theorem 1](https://proceedings.neurips.cc/paper_files/paper/2022/file/2f8928efe957139e9c0efc98f173f4be-Paper-Conference.pdf#page=5) and [ICML 2023, Theorem 3](https://proceedings.mlr.press/v202/taghibakhshi23a/taghibakhshi23a.pdf#page=6) motivate the [joint power test](PowerTests.md). We keep the operator fixed, make the positive failure probability explicit and prove the limit using the same sample stream.
- [Zhang, Gu and Luo, 2026 preprint v1, Section 3.4](https://arxiv.org/pdf/2607.17723v1#page=9) extract the dominant structure of residuals for nonlinear elimination. Their [Algorithm 1](https://arxiv.org/pdf/2607.17723v1#page=5) uses this in a preconditioning step. An evolving residual extractor does not define the single fixed operator in the power test.

## Verification boundary

The [edition table](editions.csv) holds 14 additional PDF fingerprints. The [access notes](../docs/LiteratureSurvey.md#editions-and-online-access) compare each subsequent download with the cited edition. The [earlier passage table](passages.csv) and [Schur source table](schur_sources.csv) retain their own scopes. Bibliographic and correction pages without a locally fingerprinted PDF are linked separately. A matching hash identifies the file used. The judgment that a particular result matches a formal statement must still be checked against its assumptions.
