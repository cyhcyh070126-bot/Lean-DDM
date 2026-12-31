# Dependence of convergence results on the subdomain solver

[Home](../README.md) · [Proof register](coverage.csv) · [By file](by_file.csv) · [Source passages](passages.csv) · [Title search](screen.csv)

Convergence for each initial vector, a contraction factor uniform in the mesh and a computable stopping test require different estimates. The comparisons below identify which estimates the cited results supply. They cover selected papers and specific classes of learned solvers.

The [averaging and probe comparison](Interfaces/ScalingSources.md) has its own register of 203 page locations in 137 PDFs. Its rows compare the mathematics of that study with the literature. They do not enlarge the earlier classification sample.

The [nonlinear reaction comparison](Interfaces/Coupling/Reading.md) identifies 192 page locations in 100 PDF editions. The [study](Interfaces/Coupling/README.md) separates displacement increments, proxy residuals and physical accuracy. Each edition has a digest and a [passage check](Interfaces/Coupling/sources.py). These are edition counts. The earlier registers below retain their original scope.

## What we counted

<!-- checked-counts 2349 457 1647 46 45 1556 34 33 93 245 11 2335 513 167 152 -->

The audit joins the [earlier register](../Verification/Proofs.csv) to the later [reaction measurements](../Supplements/Probes/claims.csv). Every one of the **2,349 source locations in those two exports** has an entry. The [classification](../Visualization/README.md#counting-the-theorem-points) gives **2,335 explicit theorems**, 13 projections of proof fields and one instance. The 167 [companion theorems](ProofIndex.md) have their own audit. The [current graphic](../Visualization/README.md#reading-the-graph) includes both sets and [71 patch and cut theorems](Columns/Proofs.md), [1,735 results on projections, mesh refinement and interface weights, probe design and linear iteration](Interfaces/Proofs.md) and [1,821 results on force errors and nonlinear solvers](Interfaces/ForceProofs.md), for 6,143 source points.

| Population | Evidence attached to individual source locations | Remaining limit |
|---|---|---|
| 457 earlier core locations | 381 have a source relationship in the export. The other 76 have [individual derivation notes](../docs/Blueprint/Origins.md). | The relationships include software lemmas and independent derivations. |
| 1,647 earlier supplementary locations | [Recovery](../Supplements/Recovery/Sources.md) and [SolverBridge](../Supplements/SolverBridge/Sources.md) already identify 46 distinct locations. The new table adds 45 previously unmatched locations. | 1,556 have no individual comparison in these three tables. |
| 245 reaction-study locations | The [chapter bibliography](../Supplements/Probes/Sources.md) covers a wider range of topics. This pass links 11 individual results on positive forms, compression and admissibility. | 234 have no individual comparison in this join. |

The **34 comparisons** below identify **93 distinct declarations** across all three rows, including the 56 new supplementary and reaction-study matches. They use **33 PDF editions**. Repeated authors, preprint revisions and multiple readings of the same page are visible. A comparison can explain a discrepancy, including a negative result. It does not certify that an entire paper has been formalized.

The [file report](by_file.csv) counts `earlier` and `selected` independently. These can overlap. The `unmapped` column counts non-core locations with neither kind of comparison. The highest counts are in [Proofs](../docs/Proofs.md), [Refinement](../Supplements/Refinement/README.md) and [Schur](../Supplements/Schur/README.md). A local algebraic step may only need a derivation record. Assigning a historical source to each such step would confuse provenance with proof reuse.

## Four derivations to check first

### Boundary exchange and projection

In the disk and square construction, [contraction](../docs/Proofs.md?plain=1#L3770) halves a bound on two input fields after one update. A [fixed update](../docs/Proofs.md?plain=1#L3825) requires the prescribed trace and admissibility conditions. The [agreement lemma](../docs/Proofs.md?plain=1#L4046) identifies the fields on the overlap before [gluing](../docs/Proofs.md?plain=1#L4213). This calculation concerns a specific geometry. The printed 1870 work and the 1869 historical date have [separate records](Classical.md).

In a real Hilbert space let $P_A,P_B$ project orthogonally onto closed subspaces and let $P_0$ project onto their intersection. For the Friedrichs cosine $c$ the [sharp power identity](../docs/Proofs.md?plain=1#L1813) reads

```math
\bigl\|(P_B P_A)^{n+1}-P_0\bigr\|=c^{2n+1},\qquad n\ge 0.
```

The source uses powers starting at one. With $c<1$ the right side decays geometrically. When $c=1$ there is no operator-norm decay, even though [each orbit can converge](../DDM/VonNeumann.lean). The [closed-sum criterion](../DDM/ClosedSum.lean) explains the difference. For exact Schwarz error updates take projections onto complements of the correction spaces.

For a finite ordered cover with exact orthogonal corrections the [Xu–Zikatanov formula](../DDM/XZ.lean#L333) gives the squared norm as $1-1/(1+c_0)$. The [inexact version](../docs/Proofs.md?plain=1#L8045) uses $1-1/c_1$ under its `Valid` predicate. In the exact specialization, the cost contains the squared input norm in addition to the tail cost. Restricting to unit inputs gives $c_1=1+c_0$. Replacing one local inverse by a learned map requires fresh hypotheses.

### Displacement exchange and force balance

For positive scalar interface stiffnesses $D,N$, load $f$ and current trace $x$, the raw return is $(f-Dx)/N$. The equilibrium $z=f/(D+N)$ is fixed. Weight the **new** trace by $\omega$ and subtract $z$ to obtain

```math
\begin{gathered} e^+=\bigl(1-\omega(1+D/N)\bigr)e,\\[7pt]
|e^+|<|e|\ \ (e\ne0)\\[7pt]
\Longleftrightarrow\quad 0<\omega<\frac{2N}{D+N}. \end{gathered}
```

At the lower endpoint the multiplier is one. At the upper endpoint it is minus one. With a unit-coefficient bar cut at $c$ in an interval of length $L$, the two stiffnesses are $1/c$ and $1/(L-c)$. Substitution gives $N/(D+N)=c/L$, as in [the interval proof](../DDM/Transmission.lean). A convention weighting the **old** trace uses $1-\omega$. See [the two conventions](../docs/Blueprint/Origins.md#one-interval-and-two-weight-conventions). The [block elimination proof](../DDM/Schur.lean#L101) justifies the linear interface equation. The matrix rate depends on spectral bounds.

### Floating subdomains and the unit eigenvalue

With singular local stiffness $S$, jump map $J$ and multiplier $\mu$, a load $`f-J^*\mu`$ must be orthogonal to $\ker S$. A particular displacement can be adjusted by a null vector to remove its jump precisely when that jump lies in $J(\ker S)$. Projecting onto the orthogonal complement removes the arbitrary choice of inverse on the null space. See the [projected equivalence](../docs/Proofs.md?plain=1#L2103). Redundant constraints can still destroy uniqueness of multipliers.

A different issue arises in the BDDC and FETI-DP comparison. With $p$ assembled coordinates and $d$ independent jumps, the shifted products are $XY$ and $YX$. Comparing their characteristic polynomials gives

```math
\begin{gathered} (z-1)^d\chi_P(z)=(z-1)^p\chi_D(z)\\[7pt]
\Longrightarrow\quad m_D(1)-m_P(1)=d-p. \end{gathered}
```

[The three-coordinate example](../docs/Proofs.md?plain=1#L2268) takes $p=1,d=2$ and identity stiffness. The unit multiplicities are one and two respectively. This tests the second part of Theorem 4.2(b) in **arXiv:0708.4031v1**, restricted to the stated finite matrix model. It leaves the equality away from one intact. The comparison applies to the cited preprint version.

### Stopping tests in the numerical implementations

The two Wang algorithms both sum two volume increments. They exchange different data. Moore et al. use an absolute and a relative test. Rodriguez et al. include time derivatives. Chumbipuma et al. measure an interface maximum norm. A tolerance has meaning only after fixing the observable, the norm and the update convention.

The [worked example](FieldStop.md) proves a sharp one-element trace bound, propagates it through a perturbed contraction, then adds a conforming discretization estimate and a reconstruction defect. It also gives a counterexample with exact contraction factor one half. The volume increments tend to zero with element size while the current trace error stays one. A single step on each mesh suffices. No claim is made about a divergence of the reported experiments.

## Passage by passage

The page links identify the editions used for comparison. The [edition notes](../docs/LiteratureSurvey.md#editions-and-online-access) list alternative sources and record changes in access or file content. The last column links one representative declaration. The [full register](passages.csv) lists all associated declarations, exact locators, the comparison type, page counts and SHA-256 fingerprints. A link to a Lean file is specific to this revision. For embedded proofs, open the source view at the indicated line.

| ID | Edition and passage | Scope of the comparison | Lean example |
|---|---|---|---|
| S | [Schwarz (1870)](<https://www.e-rara.ch/download/pdf/29398852.pdf#page=6>) · Printed pp. 275–280, especially 277–280 | Fixed disk and square. Contraction controls the update, agreement permits gluing and the union problem has a separate uniqueness proof. The factor one half belongs to the chosen geometry. | [`DiskSquare.contraction`](../docs/Proofs.md?plain=1#L3770) |
| B | [Babuška (1958)](<https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf#page=4>) · Section 1, Theorems 1–2 and corollaries, printed pp. 330–332 | Real Hilbert spaces. Distinguish convergence for each initial vector from a uniform rate. | [`VonNeumann.convergence`](../DDM/VonNeumann.lean#L127) |
| H | [Halperin (1962)](<https://acta.bibl.u-szeged.hu/13958/1/math_023_fasc_001_002_096-099.pdf#page=1>) · Theorem 1, pp. 96–99 | Fixed finite ordered product of orthogonal projections. Translate the order of application before reading off a sweep. | [`Cyclic.halperin`](../DDM/Cyclic.lean#L203) |
| C | [Céa (1964)](<https://numdam.org/item/AIF_1964__14_2_345_0.pdf#page=14>) · Ch. I, Section 3.3, pp. 357–359, Theorem 3.2 | Strong convergence uses consistency hypotheses. Our Galerkin orthogonality and fixed-space quasi-optimality are separate deductions. | [`Projection.galerkin`](../DDM/Projection.lean#L30) |
| L1 | [Lions (1988)](<https://www.ddm.org/DD01/On_the_Schwarz_Alternating_Method._I.pdf#page=4>) · Printed pp. 4–5, equations (3)–(11) | An ordered exact correction removes an orthogonal component. The abstract space argument takes the subspaces as inputs. | [`Projection.converge`](../DDM/Projection.lean#L102) |
| L2 | [Lions (1989)](<https://www.ddm.org/DD02/On_the_Schwarz_Alternating_Method_2_Stochastic_Interpretation_and_Order_properties.pdf#page=5>) · Section 2, Proposition 2, printed pp. 49 and 51–52 | The rectangle and thin-overlap examples use explicit comparison estimates. The stopping test and counterexample are local deductions. | [`Rectangle.exchange`](../DDM/Rectangle.lean#L62) |
| N | [Bourgat et al. (1989)](<https://www.ddm.org/DD02/Variational_Formulation_and_Algrithm_for_Trace_Operator_in_Domain_Decomposition_Calcula.pdf#page=3>) · Printed pp. 3 and 5, flux correction | Account for the half-sum of fluxes and the orientation of the normal. An interval response does not imply a mesh-uniform preconditioner bound. | [`Transmission.nn_error`](../DDM/Transmission.lean#L181) |
| L3 | [Lions (1990)](<https://www.ddm.org/DD03/On_the_Schwarz_Alternating_Method_III_A_Variant_for_Nonoverlapping_Subdomains_(Lions).pdf#page=4>) · Part II (1)–(10), especially (4), printed pp. 205–208 | Parallel incoming data and sequential return data have different iteration counts. The interval theorem concerns scalar traces. | [`Robin.parallel_error`](../DDM/Robin.lean#L146) |
| X | [Xu (1992)](<https://numerik.mi.fu-berlin.de/wiki/SS_2020/NumericsIII_Dokumente/Xu92.pdf#page=12>) · Section 4.1, Theorems 4.1 and 4.4, pp. 591–593 | The real orthogonal projection statements use sufficient stability bounds. Condition numbers and iteration factors are different quantities. | [`Many.parallel_bound`](../DDM/Many.lean#L61) |
| F | [Stefanica and Klawonn (1998)](<https://cs.nyu.edu/media/publications/TR1998-773.pdf#page=4>) · Section 3, (2)–(4) and the two projected equations below (4) | Separate solution compatibility, a projected jump and null modes. The algebra permits redundant constraints. It gives no projected CG iteration count. | [`Floating.compatible`](../docs/Proofs.md?plain=1#L1970) |
| K | [Bauschke, Deutsch and Hundal (2007)](<https://arxiv.org/abs/0710.2387#page=3>) · PDF pp. 3–4, (1.3) and Lemma 1.3 | The sharp formula is attributed there to Kayalar and Weinert (1988). Read power n+1 in place of n and subtract the intersection projector. | [`Sharp.friedrichs`](../docs/Proofs.md?plain=1#L1813) |
| M | [Mandel and Sousedík (2007)](<https://arxiv.org/pdf/0708.4031v1#page=8>) · Assumptions (3)–(7), operators (26)–(27), Theorem 4.2(a,b) | Shift the matrix products by the identity. Non-unit eigenvalues and the lower spectral edge need separate arguments. | [`Complement.shifted`](../docs/Proofs.md?plain=1#L2168) |
| MU | [Mandel and Sousedík (2007)](<https://arxiv.org/pdf/0708.4031v1#page=8>) · Theorem 4.2(b), second multiplicity claim | Under the specified finite matrix assumptions the ordering needs d ≤ p. The three-coordinate construction violates the unconditional order for this version. | [`Complement.unit_iff`](../docs/Proofs.md?plain=1#L2230) |
| Q | [Degroote et al. (2010)](<https://backoffice.biblio.ugent.be/download/940207/940246#page=10>) · Section 4, (11a,b)–(16), PDF pp. 10–11, algorithm p. 13 | Stored residual differences and output differences have different roles. Affine exactness and the mismatch bound do not prove convergence of the full FSI loop. | [`Acceleration.affine_exact`](../DDM/Acceleration.lean#L59) |
| D | [Gander and Dubois (2015)](<https://unige.ch/~gander/Preprints/DuboisGander_OSMDiscontCoeff.pdf#page=26>) · Dubois and Gander manuscript, Section 4 and Theorem 11, pp. 26–27 | The relaxation parameter weights the new trace in the two-half-plane problem. The interval and finite-mode models use their own stiffness ratios. | [`Transmission.dn_error`](../DDM/Transmission.lean#L68) |
| SF | [Sebestyén, Tarcsay and Titkos (2014)](<https://arxiv.org/pdf/1406.6635v1#page=3>) · Lemma 1.1 | One-direction shorting realizes the greatest positive minorant annihilating that direction. Monotonicity is a consequence of maximality. | [`Probes.Pos.short_below`](../Supplements/Probes/ReactionForms.lean#L108) |
| R | [Dolean et al. (2016)](<https://arxiv.org/pdf/1605.04419v1#page=3>) · Section 2, (2.2)–(2.6) | The paper uses update minus state. Our gap has opposite sign. A forcing test and a quadratic remainder bound do not supply the local nonlinear solution maps. | [`HybridNewton.residual`](../Supplements/SolverBridge/HybridNewton.lean#L18) |
| G | [Ciaramella and Gander (2018)](<https://etna.ricam.oeaw.ac.at/vol.49.2018/pp210-243.dir/pp210-243.pdf#page=11>) · Theorem 2.6(a–c), printed p. 220 | Closed range and stable splittings concern a fixed pair. Mesh-independent constants require an estimate for the entire family. | [`ClosedSum.closed_iff`](../DDM/ClosedSum.lean#L68) |
| CP | [Contino, Giribet and Maestripieri (2018)](<https://arxiv.org/pdf/1802.01973v1#page=4>) · Theorem 2.1 | A finite-dimensional projection handles degenerate energy. The source characterizes compatibility of a positive operator and a closed Hilbert subspace. | [`Probes.project`](../Supplements/Probes/Compression.lean#L29) |
| A | [Chaudhry, Estep and Tavener (2019)](<https://arxiv.org/pdf/1907.01139v4#page=4>) · Theorems 1–4, equations (13)–(15) and pp. 5–6 | Their goal-oriented adjoint identities separate iteration and discretization errors. The Lean energy split separates two discrete residuals on one system. | [`FieldError.trace_error`](../docs/Proofs.md?plain=1#L1427) |
| SR | [Chaouqui et al. (2021)](<https://arxiv.org/pdf/2103.16999v1#page=12>) · Section 4.2.2, Theorem 4.2 and (4.11) | Equivalence of restricted Newton iterates requires a commuting restriction and compatible initialization. Neither follows from a relative linear residual test. | [`HybridNewton.tangent`](../Supplements/SolverBridge/HybridNewton.lean#L24) |
| XZ | [Zhang (2023)](<https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=128>) · Section 4.3.2, Theorem 4.17, (4.15), and Corollary 4.21, (4.21)–(4.22) | The inexact cost contains the unit term. For exact projections the cost splits off the squared input norm. Check the Valid predicate before invoking the identity. | [`XZ.identity`](../DDM/XZ.lean#L333) |
| P | [Basir and Senocak (2023)](<https://arxiv.org/pdf/2307.12435v1#page=6>) · Algorithm 2 | Optimization of physics-constrained subdomain networks differs from fixing a learned map and iterating it. The witness is a local example. | [`LearnedCycle.witness`](../Supplements/SolverBridge/LearnedCycle.lean#L100) |
| O | [Moore et al. (2024)](<https://arxiv.org/pdf/2409.01433v3#page=3>) · Section 2, (2.4) and the relative test following it | The two increment criteria require both absolute and relative control. The formal stopping proof uses its own dominating quantity. | [`FieldStop.geometric_stop`](../Supplements/Reactions/README.md?plain=1#L983) |
| W | [Wentland et al. (2024)](<https://arxiv.org/pdf/2410.04668v1#page=9>) · Algorithm 1, steps 6–8 and discussion below | Changing the timestamp of the second transmission changes the iteration. The abstract projection bounds require their own hypotheses. | [`Many.parallel_limit`](../DDM/Many.lean#L133) |
| GR | [Bousselmi, Hendrickx and Glineur (2024)](<https://arxiv.org/pdf/2302.08781v3#page=7>) · Theorem 3.3, equation (3.3), v3 dated March 2024 | Symmetric matrix interpolation under scalar spectral bounds is the comparison. The Lean one-measurement update returns an interval of forms with general ordered endpoints. | [`Probes.legal_iff`](../Supplements/Probes/ReactionData.lean#L81) |
| OV1 | [Wang et al. (2025)](<https://arxiv.org/pdf/2504.11383v1#page=10>) · Algorithm 1, lines 8–15 | The volume increment sum on line 15 differs from the supremum of a trace update. | [`Stopping.certificate`](../DDM/Stopping.lean#L34) |
| OV4 | [Wang et al. (2025)](<https://arxiv.org/pdf/2504.11383v4#page=11>) · Algorithm 1, lines 8–15 | Displacement exchange and the same volume stopping observable. Disk and square bounds require an explicit error budget. | [`Stopping.certificate`](../DDM/Stopping.lean#L34) |
| DN | [Rodriguez et al. (2025)](<https://arxiv.org/pdf/2509.12228v2#page=5>) · (3.1)–(3.5) | The transient relative test combines displacement, velocity and acceleration with time-step weights. A stationary scalar factor does not bound this ratio. | [`Transmission.converges_iff`](../DDM/Transmission.lean#L82) |
| NO1 | [Wang et al. (2026)](<https://arxiv.org/pdf/2606.08796v1#page=9>) · Algorithm 1, lines 8–17 | Force balance for two condensed linear systems concerns a discrete solution. The stopping line monitors changes in fields. | [`FieldsDN.mechanical`](../Supplements/SolverBridge/FieldsDN.lean#L33) |
| NO2 | [Wang et al. (2026)](<https://arxiv.org/pdf/2606.08796v2#page=10>) · Algorithm 1, lines 8–17 | Stress mixing followed by normal contraction motivates checking the assembled reaction. An exact discrete lift and a learned displacement gradient have different hypotheses. | [`FieldsDN.mechanical`](../Supplements/SolverBridge/FieldsDN.lean#L33) |
| NI | [Chumbipuma et al. (2026)](<https://arxiv.org/pdf/2609.17841v2#page=8>) · (4.7) and the paragraph following it | An absolute plus relative interface maximum norm test needs a contraction or stability factor to control error. | [`Stopping.certificate`](../DDM/Stopping.lean#L34) |
| RL | [Mondal, Tezaur and Gruber (2026)](<https://arxiv.org/pdf/2609.17837v2#page=12>) · (3.9) and the decision window above it | Selecting a model by cost, error and switching penalty does not establish the hypotheses of a uniform convergence estimate. | [`VaryingTrace.all_schedules`](../Supplements/SolverBridge/VaryingTrace.lean#L111) |
| DNW | [Gander (2026)](<https://www.unige.ch/~gander/Preprints/7Things.pdf#page=12>) · Section 2.2, manuscript p. 12, compare Section 2.3 | Weight on the previous trace must be complemented to compare with a weight on the new trace. | [`Transmission.dn_error`](../DDM/Transmission.lean#L68) |

## Search and reproduction

The [citation graph](history.json) uses directed pairs from cited to citing work. It is a bounded neighborhood around [40 seed identifiers](crossref.json). It contains 513 normalized identifiers and 644 distinct directed pairs. An [unresolved reference field](Unlinked.md) can describe a repeated work, a book or an incomplete record. The 395 fields in that file cannot be added to the paper count.

The [reproducible title pass](screen.csv) visits all 513 records. The original expression matches 167 titles. Five additional topic filters identify another 152, leaving 194 without a match. Terms include FETI, BDDC, mortar, substructuring, coarse spaces, Krylov methods, operator learning and fluid–structure coupling. These are candidates for reading. Both false positives and false negatives are possible. The [code](check_passages.py) exposes the regular expressions. The graph omits much of the historical literature without DOIs and the search does not exhaust recent preprints.

For this edition we followed references from the Schwarz and projection chapters, checked equation numbers against the specified editions, compared arXiv versions of both FE–NO algorithms and searched for work on overlapping and non-overlapping hybrid coupling, operator inference, inverse trace inequalities and a posteriori Schwarz errors. The year refers to the source edition or the year of its publication. For GR, v3 is dated 2024 and the preprint was first posted in 2023. For D and DNW the linked files are author manuscripts. A journal version can differ.

Run these checks from the repository root after building the pinned core.

```sh
python References/check_passages.py
lake env python References/check_field.py
```

The first command reclassifies the plotted points, checks source anchors, joins the comparison tables and regenerates the CSV reports in memory. The `direct_theorem_inputs` column includes only direct **proof-body** references to other source-located theorems in the export. It omits type-only edges and definitions. No references are inherited through citations. For byte verification, pass `--pdf-map FILE` to the first command with a local JSON object mapping each edition ID to its PDF path. The PDFs are not redistributed. The second command elaborates the separate companion, audits its axioms and checks the direct type and proof dependencies. These checks cannot adjudicate fidelity to a paper. That requires comparing the displayed assumptions with the linked source.

**Schur follow-up.** A [separate review](SchurAudit.md) accounts for all 125 source locations in that supplement by argument, including local deductions and constructed examples. Its [24 groups](schur_groups.csv) carry reading context. They do not count as 125 new paper correspondences. The two companion modules are outside the release graph.

**Next checks.** Test uniform estimates for nonmatching refinements. On the hybrid side, prove or measure a stability constant for the actual displacement-to-reaction reconstruction before using a trace certificate. No general result on trained nonlinear materials follows here.
