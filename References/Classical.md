# Schwarz iteration and subspace correction

[Home](../README.md) · [74 theorem groups](ClassicIndex.md) · [Derivations A–N](../docs/Blueprint/Classic.md) · [Explorer](../Visualization/Website/index.html) · [Source records](reading.json) · [Editions and alternative links](../docs/LiteratureSurvey.md#editions-and-online-access)

Two arguments establish convergence of Schwarz iteration under different hypotheses. One estimates the spatial decay of boundary errors. The other measures the energy removed by successive subspace corrections.

| Topic | Source | Formal result |
|---|---|---|
| Agreement of local limits | [Schwarz (1870), p. 280](https://www.e-rara.ch/download/pdf/29398852.pdf#page=11) | [H2](../DDM/Alternating.lean) assumes compatible local harmonic sequences and proves agreement of their uniform limits. |
| Convergence without an explicit rate | [Babuška (1958), pp. 330–332](https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf#page=4) | [V3–V5](../DDM/VonNeumann.lean) identify the limit and characterize convergence to zero. |
| Zero overlap | [Gander, §§2.1–2.2](https://www.unige.ch/~gander/Preprints/7Things.pdf#page=8) | [S3](../DDM/Schwarz.lean) shows stagnation of Dirichlet exchange. [D4](../DDM/Transmission.lean) gives a sharp range after switching to a derivative. |
| Relaxation weights and iteration counts | [Bourgat et al., p. 5](https://www.ddm.org/DD02/Variational_Formulation_and_Algrithm_for_Trace_Operator_in_Domain_Decomposition_Calcula.pdf#page=3) and [Lions III, p. 206](https://www.ddm.org/DD03/On_the_Schwarz_Alternating_Method_III_A_Variant_for_Nonoverlapping_Subdomains_%28Lions%29.pdf#page=5) | [W1–W2](../DDM/Conventions.lean) change conventions. [R2–R3](../DDM/Robin.lean) distinguish sequential and parallel exchange. |

## 1. Constructing a solution in the nineteenth century

[The historical account](https://www.unige.ch/~gander/Preprints/gander_mini_11.pdf#page=5) places the method in the setting of the Dirichlet principle and conformal mapping. A lower bound on energy alone does not establish attainment of its minimum. Schwarz used simpler regions with solvable boundary problems to construct a solution on their union. [Gander’s 2008 review](https://www.unige.ch/~gander/Preprints/SchwarzHistorical.pdf#page=3) cites 1869. The [archived print](https://doi.org/10.3931/e-rara-119443) and Gander–Wanner reference 18 give 1870. We retain both dates and cite printed pages.

| Pages of [Schwarz’s paper](https://www.e-rara.ch/download/pdf/29398852.pdf#page=6) | Argument | Rectangular counterpart |
|---|---|---|
| 275–276 | Bound an interior quantity from its boundary values | [Maximum](../DDM/Maximum.lean) derives comparison from coordinate curvature. |
| 277–278 | Alternate between overlapping regions, illustrated by a disk and a square | [Strips](../DDM/Strips.lean) uses linear barriers on two equal-height rectangles. |
| 279–280 | Estimate increments on the same region | [Alternating](../DDM/Alternating.lean) eliminates fixed exterior values by subtraction. |
| 280 | Sum the increments and compare both limits | [glue](../DDM/Alternating.lean) proves agreement throughout the overlap. |

For cuts $0<b<a<L$, $q=b(L-a)/(a(L-b))$. In one dimension this is the exact error factor because differences are affine. In two dimensions it bounds the transfer. If $M$ bounds the first increment, the tail from index $n$ is bounded by $Mq^n/(1-q)$.

[C2](../DDM/Rectangle.lean#L96) starts directly from four continuous compatible boundary functions and an admissible initial trace. [D6](../DDM/Dirichlet.lean#L102) proves harmonicity of uniform limits on the closed box. The original disk-and-square geometry remains a separate problem.

### From mathematical ingredients to formal statements

| Source | Ingredient | Local proof |
|---|---|---|
| [Chasnov §8.7.1](https://www.math.lamar.edu/faculty/maesumi/Syllabi/differential-equationsJeffreyRChasnov.pdf#page=124) | Separation into sine and hyperbolic sine modes | [E1–E2](../DDM/Edge.lean) approximate continuous traces via a separating algebra. [B2](../DDM/Boundary.lean) restores the corners. |
| [Mathlib, Borel–Carathéodory](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Complex/BorelCaratheodory.lean) | Interior bounds for complex functions | [I2](../DDM/Interior.lean) lifts a real Cauchy estimate to normalized complex representatives. |
| [Gander et al. §4](https://www.unige.ch/~gander/Preprints/fvca2020_recouvrement.pdf#page=5) | Rectangular modes | [T2–T4](../docs/Blueprint/Rectangle.md) combine a sine trajectory with a bound for arbitrary data. |
| [Ali Hassan et al. (2018), abstract](https://doi.org/10.1515/cmam-2018-0010) | A posteriori stopping criteria | [T1](../DDM/Stopping.lean) concerns full-interface changes with exact Dirichlet exchange. The source uses a mixed formulation. |
| [Gander §2.2](https://www.unige.ch/~gander/Preprints/7Things.pdf#page=12) and [heterogeneous diffusion, abstract](https://arxiv.org/abs/2111.11085) | Relaxation and material contrast | [L1–L2](../docs/Blueprint/Layers.md) start from two independent sources and weighted flux continuity. The latter paper uses a different global–local formulation. |

These identifiers are local. Source references identify ingredients and points of comparison. The counterexample and the joint criterion are derived in this library without an attribution of priority.

## 2. From comparison to projection

Follow [Babuška’s account on p. 329](https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf#page=3) and [its bibliography](https://dml.cz/manakin/handle/10338.dmlcz/100308) to separate original arguments from later generalizations.

| Date | Evidence | Scope of the reading |
|---|---|---|
| 1933 / 1950 | [Netyanun and Solmon (2006), p. 644 and reference 13](https://www.math.utoronto.ca/almut/MAT1000/P1P2-2006.pdf#page=2) | The dates of von Neumann’s lecture notes and later publication follow this secondary account. |
| 1936 | Sobolev on elasticity, Babuška [2] and [Gander–Wanner, item 19](https://www.unige.ch/~gander/Preprints/gander_mini_11.pdf#page=8) | The [institute bibliography](EditionNotes.md#elasticity-and-the-variational-method) pairs pp. 235–238 in Russian with pp. 243–246 in French. Babuška gives 236 as the first Russian page. |
| 1951 | Mikhlin, Doklady 77, 569–571, via Babuška [4] | Variational approach. The original boundary hypotheses need checking. |
| 1955–1957 | [Wiener](https://doi.org/10.1007/BF02564273), [Morgenstern](https://doi.org/10.1002/zamm.19560360711), [Babuška’s short paper](https://doi.org/10.1002/zamm.19570370704) | Traced via the footnote on p. 330 and bibliography entries 11, 6 and 8. |
| 1958 | [Babuška, Czechoslovak Mathematical Journal 8, 328–343](https://doi.org/10.21136/CMJ.1958.100308) | Inspected pp. 328–332 and 343. The formalization treats the real Hilbert space results of §1. |
| 1962 | [Halperin on finite products](https://acta.bibl.u-szeged.hu/13958/1/math_023_fasc_001_002_096-099.pdf), pp. 96–99 | [Cyclic](../DDM/Cyclic.lean) proves the real Hilbert projection case of Theorem 1, in list order of application. The broader operator setting of Theorem 2 is separate. |
| 1965 | [Miller on numerical analogues](https://doi.org/10.1007/bf01397683) | Lead for a separate discrete maximum principle. |

For orthogonal projections $P_A,P_B$, Babuška’s Theorem 1 and footnote 1 give the per-vector limit $(P_BP_A)^nx\to P_{A\cap B}x$. The distance estimate in [Bauschke, Matoušková and Reich (2004)](https://www.math.toronto.edu/almut/MAT1000/P1P2-2004.pdf#page=7) yields
```math
\begin{gathered} \|x_m-x_n\|^2\le\|x_n\|^2-\|x_m\|^2,\\[7pt] m\ge n\ge1. \end{gathered}
```
Small successive increments alone would be insufficient. Here decreasing energy controls arbitrary pairs of later terms. The fixed limit and its preserved inner products identify the projection. [Full argument](../DDM/VonNeumann.lean#L127).

Theorem 2 minimizes $`\|x+v\|`$ over $v\in U$. The Pythagorean identity forces the update $x-P_Ux$. Use $A=U^\perp$ and $B=W^\perp$ for [the limits of both half-steps](../DDM/VonNeumann.lean#L211). Taking orthogonal complements gives the [criterion](../DDM/VonNeumann.lean#L229)
```math
\begin{gathered} \left(\forall e,\ [(I-P_W)(I-P_U)]^ne\to0\right)\\[7pt] \Longleftrightarrow\quad \overline{U+W}=H. \end{gathered}
```
### A fixed cycle of any finite length

Halperin's paper points back to von Neumann's 1933–34 lectures and gives two useful locators, *Functional Operators II* (1950), Theorem 13.7, p. 55, and *On rings of operators* (1949), Lemma 22, p. 475. These are secondary leads. We inspected Halperin's proof directly. The [local proof](../docs/Blueprint/ClassicalExtensions.md) bounds the distance across a sweep by the loss in squared norm, first obtains decay on the range of $I-T$, then extends by density. In Schwarz notation this yields [strong convergence to zero exactly for dense sums](../DDM/XZ.lean).

Three later comparisons clarify the scope.

| Reading | What needs a separate argument |
|---|---|
| [Badea, Grivaux and Müller (2010 preprint), Theorem 4.1, pp. 14–15](https://arxiv.org/abs/1006.2047) | We now prove the norm lower bound at every step in the dense proper case. The stronger inner-product condition and essential spectrum statements have separate hypotheses and conclusions. |
| [Badea and Seifert, Theorem 3.3, pp. 10–11](https://arxiv.org/abs/1510.04560) | Their inclination estimate introduces an additional geometric quantity. |
| [Ginat (2018), Theorems 4.2 and 4.4, pp. 24–27](https://arxiv.org/abs/1809.05858) | A repeated finite list may include repeated spaces. A quasiperiodic order need not repeat a fixed list. |

### Reading a correction against the original

1. [Bauschke, Borwein and Lewis](https://people.orie.cornell.edu/aslewis/publications/97-method.ps), Theorem 5.7.16, printed pp. 31–32. The PostScript header dates the file to 1996. The [publication list](https://bauschke.ca/conference-proceedings) gives 1997. We checked the claim in Step 2 and the decomposition displayed in Step 3 in the author-hosted edition. Example 5.7.18 on the same page uses tilting coordinate planes. The [fixed example](../DDM/Planes.lean) uses a related choice of slopes with explicit equations and an independent proof.
2. [Bauschke, Deutsch and Hundal](https://arxiv.org/pdf/0710.2387#page=12), preprint §4, printed pp. 10–12. They repair a construction in Step 2 and exhibit the failure of the decomposition in Step 3. Their Theorem 1.4 retains the rate dichotomy. [Obstruction](../DDM/Obstruction.lean) checks the failure in (4.13) together with the intersection and the nonclosed-sum conditions. [Threshold](../DDM/Threshold.lean) checks the failure with unit pairs for every prescribed sequence of lower inner-product bounds below one. [Detailed comparison](../docs/Blueprint/Obstruction.md).
3. [Badea, Grivaux and Müller](https://arxiv.org/pdf/1006.2047#page=14), Theorem 4.1, particularly (2), (6) and (11). To translate their projections into corrections use $M_i=V_i^\perp$. In the dense-sum case the common fixed space is zero. [Slow](../DDM/Slow.lean) builds one vector by a summable sequence of signed perturbations. The resulting norm inequality holds for every index. The proof uses no spectral representation of the projection product.

### Earlier rate estimates and editions

The 1984 [uniformly convex spaces article](https://doi.org/10.1112/jlms/s2-29.3.545) and the 1986 [Hilbert space article](https://doi.org/10.1016/0022-247X%2886%2990085-5) by Franchetti and Light have different scopes. The former appears in the closed-sum trail. The latter is reference 10 of the correction. The [1988 Kayalar–Weinert result](https://doi.org/10.1007/BF02551235) is the lead for the sharp angle factor, via (1.3) on printed p. 1 of the correction. These three works are bibliographic leads. We used the [2007 preprint](https://arxiv.org/abs/0710.2387) for the page and equation numbers of the correction. Its [journal record](https://doi.org/10.1111/j.1475-3995.2008.00682.x) gives volume 16, pp. 413–425. The [1997 publication](https://doi.org/10.1090/conm/204/02620) has a separate identifier.

## 3. Transmission and sequencing since the 1980s

The bibliography branches through [inner and outer iterations (1985)](https://doi.org/10.1016/0167-8191%2885%2990003-1), [Bjørstad–Widlund (1986)](https://doi.org/10.1137/0723075), [Zanolli](https://doi.org/10.1007/bf02679107), [Canuto–Funaro](https://doi.org/10.1137/0725003), [Funaro–Quarteroni–Zanolli](https://doi.org/10.1137/0725069) and [the overlap question](https://doi.org/10.1137/0910063). For transfer order and correction size we use the following passages.

- [Lions I (1988)](https://www.ddm.org/DD01/On_the_Schwarz_Alternating_Method._I.pdf#page=5), pp. 4–5, (3)–(11), connects boundary exchange to projections on orthogonal complements.
- [Lions II (1989)](https://www.ddm.org/DD02/On_the_Schwarz_Alternating_Method_2_Stochastic_Interpretation_and_Order_properties.pdf#page=5), pp. 49 and 51–52, §2, Proposition 2, (12)–(13), motivates the two barrier comparisons.
- [Bourgat, Glowinski, Le Tallec and Vidrascu](https://www.ddm.org/DD02/Variational_Formulation_and_Algrithm_for_Trace_Operator_in_Domain_Decomposition_Calcula.pdf#page=3), pp. 3 and 5, use half the outward flux sum. [W1](../DDM/Conventions.lean) changes the weight accordingly.
- [Lions III (1990)](https://www.ddm.org/DD03/On_the_Schwarz_Alternating_Method_III_A_Variant_for_Nonoverlapping_Subdomains_%28Lions%29.pdf#page=5), p. 206, II (3)–(4), takes the neighbors’ previous data. Theorem 1 on p. 208 concerns weak convergence. [Robin](../DDM/Robin.lean) treats a one-dimensional continuous source with common positive impedance.
- [Gander (2008), §4.1](https://www.unige.ch/~gander/Preprints/SchwarzHistorical.pdf), (4.1), illustrates sequential Robin transmission. The scheduling choice matters when counting rounds.

## 4. Qualitative convergence versus rates

- **1992–2005.** [Xu, §4.1](https://numerik.mi.fu-berlin.de/wiki/SS_2020/NumericsIII_Dokumente/Xu92.pdf#page=12), [Tang](https://doi.org/10.1137/0913032), [Griebel–Oswald](https://doi.org/10.1007/s002110050115), [Xu–Zikatanov](https://doi.org/10.1090/S0894-0347-02-00398-3) and [Toselli–Widlund, Assumption 2.2](https://doi.org/10.1007/b137868) motivate [Stable](../DDM/Stable.lean). Its exact two-space estimates use a sum-of-squares bound. [Zhang, Corollary 4.21, (4.21)–(4.22)](https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=130) supplies the exact-correction formulation. Our [proof](../docs/Blueprint/XZ.md) derives coercivity from uniform boundedness and constructs a minimizing split through the loss operator. This form of the identity uses exact local projections.
- **1997–2006.** [Symmetrization](https://doi.org/10.1137/s0036142994275743), [restricted additive Schwarz](https://doi.org/10.1137/s106482759732678x), [Deng (1997)](https://doi.org/10.1137/s1064827595286797) and [Deng (2003)](https://doi.org/10.1137/s0036142902401281) are leads. For [Gander (2006)](https://doi.org/10.1137/S0036142903425409) see the [finite-band minimax proof](RobinBand.md). Parallel trace updates, additive subspace correction and matrix preconditioning require different statements.
- **2017–2018.** Ciaramella and Gander [I](https://doi.org/10.1137/16m1065215), [II](https://doi.org/10.1137/17m1115885) and [III](https://etna.ricam.oeaw.ac.at/vol.49.2018/pp210-243.dir/pp210-243.pdf#page=11) study growth in the number of subdomains. Part III, p. 220, Theorem 2.6 relates closedness of a sum, bounded decompositions with $`\max_i\|v_i\|\le C\|v\|`$ and closedness of the sum of orthogonal complements. For two summands the square-sum constant from (2.28) is $2C^2$. Closedness plus density gives the whole space. [ClosedSum](../DDM/ClosedSum.lean) proves these implications and feeds a bound of $1+2C^2$ to Stable to ensure the bound is at least one. Their references [15] (Franchetti and Light, 1984) and [20] (Jameson, 1974) are leads for earlier proofs. These are secondary citations.
- **2022–2024.** [Truncated domains](https://doi.org/10.1017/S0962492922000034), [D–N cross-points](https://doi.org/10.1007/s11075-022-01445-1) and [N–N cross-points](https://doi.org/10.1007/978-3-031-50769-4_13) need further review. A single interface point in one dimension does not cover a junction.
- **2025–2026.** [Reusken, Theorem 5.3, (5.7)–(5.9)](https://arxiv.org/abs/2511.01616) discusses a truncated disk Poisson kernel for $N\ge4$ in a specified interior region. [Ghosh, Theorem 5.3, (5.13)–(5.15)](https://arxiv.org/abs/2610.13793) uses odd $N\ge4$ and an interior radius for the three-dimensional ball. The boundary layer requires separate control. These are reading records.
- **Interval comparison.** [Gander’s manuscript](https://www.unige.ch/~gander/Preprints/7Things.pdf#page=8), §§2.1–2.4, pp. 8–16, (1)–(17) presents the methods on a common model. The [published chapter](https://doi.org/10.1007/978-3-032-17810-7_5) spans pp. 99–144. Groups P, S, A, D, N, F and W use this convention cross-check.

### Limits, sampling and the interface metric

[Menon, Theorem 1.25](https://www.dam.brown.edu/people/menon/publications/notes/pde.pdf#page=21) uses the standing assumption that the sequence consists of harmonic functions. [Axler, Bourdon and Ramey, Theorem 1.23](https://www.axler.net/HFT.pdf#page=24) also discuss derivatives. [LocalLimit](../DDM/LocalLimit.lean) proves the harmonicity conclusion on an arbitrary planar open set by translation to an interior square. [Samples](../DDM/Samples.lean) asks a different question about values observed at finitely many points of an interface. Its invisible mode is a test of the observation rule.

[Quarteroni, Chapter 18, p. 546](https://www.dmsa.unipd.it/~berga/Teaching/NMDE/quarteroni.pdf#page=557) presents a locally preconditioned Schur equation. [SharpDN](../DDM/SharpDN.lean) uses two finite symmetric blocks and proves a sharp all-start convergence range. The optimal factor controls the receiving energy. [MetricExample](../DDM/MetricExample.lean) checks the failure of a stronger Euclidean monotonicity conjecture with rational entries. The matrices are a local example.

## 5. Following the citations

The [source audit](../docs/ScientificReview.md#bibliographic-records) distinguishes the historical graph, linked papers, publisher updates and passages actually checked. The [DOI register](doi_registry.csv) records the identifiers and titles.

The [Lean-PF source list](https://github.com/dazhizhao/Lean-PF/blob/main/verification/sources.json) and [mapping](https://github.com/dazhizhao/Lean-PF/blob/main/verification/formalization.json) informed the separation of edition, locator, informal statement, formal declaration and graph. We inspected these records without replaying that repository.

1. The [Crossref snapshot](crossref.json) starts with 40 DOI seeds. Of 1,041 reference fields, 646 contain DOIs, yielding 644 distinct citation pairs. [Another 395](Unlinked.md) lack DOIs. The [identifier audit](Identifiers.md) resolves five mismatches while preserving the raw lookup strings.
2. One trail runs [Gander (2026)](https://doi.org/10.1007/978-3-032-17810-7_5) → [Chain II](https://doi.org/10.1137/17m1115885) → [Chain I](https://doi.org/10.1137/16m1065215) → [Optimized Schwarz](https://doi.org/10.1137/S0036142903425409) → [Bjørstad–Widlund](https://doi.org/10.1137/0723075). Positions 20, 6, 7 and 1 refer to the returned arrays. The graph draws these arrows in the opposite direction, from cited work to citing work.
3. [Title screening](ClassicIndex.md) finds 167 loose keyword matches among 513 normalized metadata records. Early non-English works, reports without DOIs and missing citations need manual review. We retain discrepancies. Gander item 32 gives volume 35 versus [SIAM volume 25](https://doi.org/10.1137/0725069). Item 76 gives 1988 versus [Calcolo registration in 1987](https://doi.org/10.1007/BF02679107).
4. The [reading index](reading.json) has 69 records, including 19 Mathlib entries. Twenty-three PDFs and one PostScript file have locators and fingerprints. Counts overlap. Reading claims extend only to specified passages.
5. The [74 groups](../Verification/formalization.json) cover 302 classical theorems and 105 definitions with formulae, assumptions, arguments and [correspondences](../docs/Blueprint/sources.json). Local IDs differ from source numbering. Kernel acceptance and mathematical priority are separate questions.
