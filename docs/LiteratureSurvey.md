# Literature survey and formalization choices

## Scalar weights, parallel sums and primal constraints

The [comparison of scalar BDDC weights](../References/Interfaces/ScalingSources.md) records 76 locations in 60 source documents. The argument starts with constrained energy minimization, the auxiliary-space spectral bound and the face eigenproblem. Real matrix orthogonality explains why one stationary jump can suffice at a repeated top eigenvalue. The [four-variable construction](../References/Interfaces/Contrast.md#four-visible-blocks) fixes the observation map and compares each scalar rule to the optimum with full information. The [matrix comparison](../References/Interfaces/ScalingSources.md#matrix-averaging-and-related-optimization-problems) distinguishes the face minimizer of Pechstein and Dohrmann from the sharp relative guarantee for scalar rules. For several weights, [operator subspace criteria](../References/Interfaces/ScalingSources.md#more-than-one-test-direction) explain how a combination of maximizing directions can determine the optimum. The two-weight example evaluates both orders of optimization explicitly.

The [jump-dependent weighting comparison](../References/Interfaces/ScalingSources.md#averaging-a-prescribed-jump) follows the 2010 and 2015 constructions of Čertíková and coauthors. Their objectives explain why observing the jump changes the admissible choice. The [finite-width calculation](../References/Interfaces/Bounded.md) specifies the trace matrices, the primal constraint and the interval for both entries. The [continuity comparison](../References/Interfaces/ScalingSources.md#continuity-at-a-vanishing-jump-component) separates the scalar filter from the energy denominator and the loss of rank on the axes. These comparisons establish context for the model and do not resolve priority.

The 2025–26 comparisons include Biot systems, hybrid polytopal methods, constrained optimal control and complex reaction–diffusion. The distinctions between a positive definite trace form, a Fredholm operator and a GMRES estimate determine which conclusions transfer. The [edition register](../References/Interfaces/scaling_sources.csv) records the exact PDF pages and file digests used for these comparisons.

The [column-cut comparison](../References/Columns/Sources.md) tracks 13 sources on discrete resistance, restricted prolongation, comparison on graphs and nonlinear Schwarz iteration. The uniform-grid rule extends to cumulative resistance. For nonlinear grids the key distinction is between arbitrary bounded responses and order-preserving solves.

The [theorem index](../References/ProofIndex.md#how-to-read-the-evidence) pairs each of the 167 companion results with a comparison passage or the local Schur model. For example, compare [Gander (2006), (2.7)–(2.8)](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=5) with [Gander, Loisel and Szyld (2012), (3.16)](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9). The first source counts pairs of parallel iterations explicitly. The [Poisson calculation](../References/TwoPass.md#count-the-solves-before-comparing-rates) derives the effect of this convention on the predicted rate and distinguishes trace and field errors.

For the 2026 PINN–FEM Robin–Neumann scheme, [the parameter audit](../References/UnpairedRobin.md) compares Theorem 2 with its Appendix D.2. These formulas apply to one unrelaxed exchange. They have a different iteration unit from the two Robin reflections below.

The [weighted maximum norm route](../References/Archive/Reading.md) follows 1990s work on subspace interactions and splittings to H-matrices and parallel rates. The [exact convergence argument](../References/WeightedSchwarz.md) includes both additive and multiplicative Schwarz. The source reading distinguishes the inexact algebraic hypotheses from geometric overlap estimates.

The [comparison of two Bjørstad bibliographies](../References/Archive/README.md) tests coverage against an independent historical list. The larger list ends in 2010. For later theory see [parallel Schwarz rates](../References/TwoPass.md) for Gander, Loisel and Szyld (2012), and [Newton restriction](../References/RestrictedNewton.md) for the development from Dolean et al. (2016) to Chaouqui et al. (2021 preprint). These links lead to derivations and counterexamples as well as source pages.

The [edition review](../References/EditionNotes.md) records pagination conflicts, the mechanics correction and fourteen further source files. Follow [the Robin calculation](../References/RobinBand.md) from the exact symbol to unequal perturbations. For learned solvers, distinguish [estimating a fixed map](../References/PowerTests.md) from [certifying a map selected on the probes](../References/ProbeCoverage.md).

[Passage comparisons and publisher updates](ScientificReview.md#literature-and-scope) · [DOI register](../References/doi_registry.csv) · [Lean statements](../Verification/Proofs.csv)

## What the references support

The [source audit](../References/ClaimAudit.md) compares specific passages against the actual statements, including counterexamples and changes of assumptions. Its [title screen](../References/screen.csv) records leads only. The [individual register](../References/coverage.csv) includes the later reaction study. The [stopping calculation](../References/FieldStop.md) works out one consequence of comparing the volume and interface tests.

The [Schur review](../References/SchurAudit.md) traces the distinction between a condensed equilibrium and a local solve with residual. It compares the four-piece residual estimate with flux-based and goal-oriented error estimators, then derives the strict ceiling for this particular stiffness family.

## Vertex constraints and mesh refinement

The [reflected mesh study](../References/Interfaces/Mesh.md) compares two constructions of the same Schur operator. [Chen, pp. 13–14](https://www.math.uci.edu/~chenlong/Papers/iFEMpaper.pdf#page=13) derives local P1 stiffness assembly. [Dohrmann (2003)](https://epubs.siam.org/doi/10.1137/S1064827502412887) introduces constrained energy minimization for substructuring. [Brenner, equation (8)](https://ddm.org/DD17/homepage/www.ricam.oeaw.ac.at/dd17/proceedings/pdf/brenner_m05.pdf#page=3) gives coefficient averaging. Exponent one yields the weights used for the two squares. Her [Theorems 1 and 2](https://ddm.org/DD17/homepage/www.ricam.oeaw.ac.at/dd17/proceedings/pdf/brenner_m05.pdf#page=4) distinguish spectral equivalence from a geometric condition-number estimate. The exact two-square formula uses a shared unit-coefficient Schur form.

[Dohrmann, Klawonn and Widlund, pp. 248–249](https://www.ricam.oeaw.ac.at/events/conferences/dd17/proceedings/pdf/dohrmann_m05.pdf#page=3) use energy-minimizing extension to construct coarse spaces for overlapping Schwarz. The present vertex solve uses duplicated interface values on nonoverlapping subdomains. The common operation is energy minimization with prescribed coarse data.

## Recovering an interface operator

The [reading notes](../Supplements/Probes/Sources.md) start from the greatest positive minorant annihilating a measured direction. They compare scalar spectral interpolation with general order bounds, distinguish information about a linear work functional from information about compliance, and relate the convergence factor to the best polynomial approximation of a reciprocal. The final section compares the measured column with data exchanged by FE and learned subdomains. The [derivation](../Supplements/Probes/README.md) states where a complete response, a fixed load or an unrestricted interval is essential.

## Nonlinear subdomain exchange and approximate field lifts

[Source notes and comparison](../Supplements/Atlas/NonlinearLift.md#relation-to-the-literature) distinguish the preconditioned monotone iteration of Engström and Hansen (Theorem 6.2 and discrete operators in Theorem 8.1), Engström's local splitting argument (Theorem 2.1) and displacement-based recovery in the non-overlapping FE–NO study of Wang et al. The present result uses an orthogonal reference lift and a measured interior residual. The scalar sector bound is established by direct algebra in [Lean](../Supplements/Atlas/NonlinearLift.lean#L14). No priority claim is made.

## Stored data and online reaction checks

[Three source passages and their mathematical roles](../Supplements/Atlas/HistoryGuard.md#related-work-and-scope) compare the offline evaluation of residuals (Patera and Rozza, §4.4.1), recovery from measurements (Binev et al., Theorem 2.8) and inverse Jacobian fitting (Delaissé et al., Eq. 69). Each uses different information. Here the solver stores exact input and output pairs of a fixed linear subdomain, combines both with the same coefficients and tests a predicted increment against a separate offline inequality. These comparisons supply context for the [formal results](../Supplements/Atlas/Paths.md). They do not establish priority.

[Stopping criteria](../Supplements/Stopping/Readings.md) follows the 1952 energy decrease identity into finite-precision error estimation, mixed residual norms, variable preconditioning, nested iteration and the two FE–NO transmission laws. The [ten-seed comparison](../Supplements/Stopping/README.md) evaluates four update policies at the same retrospective threshold. The direct dependencies in its proof diagram are extracted separately from the literature comparison.

[Field reconstruction](../Supplements/Atlas/TransferSources.md#estimating-a-reconstructed-field) connects the volume extension in substructured RAS to error estimates in overlapping and non-overlapping methods. It compares the displacement change in Wang et al., equation (27), with the residual used in [the discrete recovery proof](../Supplements/Atlas/Reconstruction.md).

[Comparing the journal and preprint proofs](../Supplements/Atlas/TransferSources.md) distinguishes the restricted basis from its span. The range identity suffices for the score minimization. The [four-node witness](../Supplements/Atlas/RestrictedBasis.lean) checks the missing normalization and rules out first-step Arnoldi breakdown. The study also compares weighted and sketched residuals, one-dimensional harmonic extension and low-rank GMRES. No priority claim is made.

[From Schwarz to learned solvers](../Supplements/Atlas/README.md)

## Permutation order and reduced residuals

[Hu, Xu and Zikatanov, Theorems 1 and 4](https://arxiv.org/pdf/1810.04504#page=11) use the XZ identity for random permutations. The [variable-sweep proof](../Supplements/Atlas/VariableSweep.md) uses a uniform deterministic bound. A probability average does not imply that bound.

[Chaouqui et al., equation (3.3)](https://arxiv.org/pdf/2103.16999#page=5) and [Theorem 3.3 with the subsequent discussion](https://arxiv.org/pdf/2103.16999#page=7) separate Krylov-space correspondence from equality of iterates. The [four-node proof](../Supplements/Atlas/KrylovTrace.md) constructs different first minimizers and gives a sufficient metric condition for agreement. This extends the reading of an existing source record.

[Home](../README.md) · [Reading records](../References/reading.json) · [Citation data](../References/history.json) · [Verified declarations](../Verification/TheoremInventory.json)

Start with the [classical reading guide](../References/Classical.md) and the [74 statement groups](../References/ClassicIndex.md). The guide follows the construction of [rectangular solutions, stopping bounds and layered transmission](../References/Classical.md). A [comparison with Lean-PF](Blueprint/ResearchAudit.md) examines how the quantifiers in an asymptotic statement affect its interpretation.

## Hypotheses for compositions of solvers

[Seventeen additional readings](../Supplements/SolverBridge/Sources.md) follow Schwarz preconditioning into GMRES, multilevel methods, Newton and operator learning. [The discrete counterexample](../Supplements/SolverBridge/README.md#a-period-two-orbit-on-two-overlapping-patches) checks the hypotheses of Huang et al., Theorem 1, arXiv v2. A bounded trajectory error does not by itself imply convergence. [The corrected criterion](../Supplements/SolverBridge/VanishingDefect.lean) compares the signed defect with its candidate limit. For single-direction search, Rao's endpoint formula gives the classical geometric interpretation of the [sharp cutoff](../Supplements/SolverBridge/LineFit.lean).

## From projection estimates to observation error

The [passage register](../Supplements/Recovery/Sources.md) links 52 works to 44 related Lean-DDM statements. It includes 48 PDF fingerprints and four web readings. The scope is selected passages. There is overlap with earlier readings. The [structured comparisons](../Supplements/Recovery/sources.json) and [proof-term references](../Supplements/Recovery/audit.json) have different meanings.

| Topic | Primary passages | Conditions for application |
| --- | --- | --- |
| Projection in a Schwarz sweep | [Lions I](../Supplements/Recovery/Sources.md#l1), [Xu](../Supplements/Recovery/Sources.md#xu), [Xu and Zikatanov](../Supplements/Recovery/Sources.md#xz) | The correction space, the order of application and the energy product. |
| Angles between subspaces | [Knyazev et al.](../Supplements/Recovery/Sources.md#kja), [Zhu and Knyazev](../Supplements/Recovery/Sources.md#zk) | Persistent error and worst data loss select different ends of the spectrum. |
| Mortar error estimates | [Lamichhane](../Supplements/Recovery/Sources.md#lam), [Arbogast et al.](../Supplements/Recovery/Sources.md#kl), [Wohlmuth](../Supplements/Recovery/Sources.md#w) | One projection, two complementary observations and a dual multiplier pairing have different inf-sup tests. |
| Transfer of interface data | [Unger et al.](../Supplements/Recovery/Sources.md#uh), [Kolev and Pazner](../Supplements/Recovery/Sources.md#kp) | Identify loads, densities and primal fields before comparing an adjoint with a left inverse. |
| Information available to a solver | [Foucart and Liao](../Supplements/Recovery/Sources.md#fl2), [Degroote et al.](../Supplements/Recovery/Sources.md#iqn), [Wang et al.](../Supplements/Recovery/Sources.md#p2) | A decoder seeing one noisy trace has no independent residuals, subdomain solves or history. |

The [specialization and proof](../Supplements/Recovery/README.md) include a singular observation and a zero budget. No priority claim follows. One open extension uses the two-sided trace assumption in Arbogast et al., equation (2.5), to determine when the stacked observations restore a positive lower bound across meshes.

## From boundary problems to interface solvers

| Date | Source and evidence | Role in Lean-DDM |
|---|---|---|
| 1869 / 1870 | [Gander’s historical account](https://etna.ricam.oeaw.ac.at/vol.31.2008/pp228-255.dir/pp228-255.pdf), [the printed Schwarz article](https://www.e-rara.ch/download/pdf/29398852.pdf) and [catalogue record](https://books.google.de/books?id=tMcxYAAACAAJ) | Preserve the historical date and the printed edition separately. The original disk and square motivate a different rectangular proof. |
| 1958 / 1962 | [Babuška, §1](https://doi.org/10.21136/CMJ.1958.100308) and [Halperin, Theorem 1](https://acta.bibl.u-szeged.hu/13958/1/math_023_fasc_001_002_096-099.pdf) | The two-space proof uses a distance inequality. The [finite cycle](../DDM/Cyclic.lean) uses the closure of a range. |
| 1964 | [Céa, Annales de l’Institut Fourier 14(2)](https://www.numdam.org/item/AIF_1964__14_2_345_0.pdf), pp. 345–444, [Theorem 3.2](https://numdam.org/item/AIF_1964__14_2_345_0.pdf#page=15) | The paper gives strong convergence under K0–K2. [The Lean estimate](../DDM/Projection.lean#L36) uses boundedness, coercivity and conforming Galerkin orthogonality on a fixed space. |
| 1986 | [Bjørstad and Widlund, SIAM J. Numer. Anal. 23, 1097–1120](https://doi.org/10.1137/0723075), bibliographic lead | Substructuring motivates the discrete Schur interface. |
| 1991 | [Farhat and Roux on FETI](https://doi.org/10.1002/nme.1620320604), bibliography | The [1998 formulation, Section 3](https://cs.nyu.edu/media/publications/TR1998-773.pdf#page=4) supports the [floating-subdomain reduction](Proofs.md?plain=1#L2088). Compatibility and projected constraints are covered. A projected CG rate depends on the spectrum on the constrained space. |
| 1992 | [Xu, SIAM Review 34, 581–613](https://doi.org/10.1137/1034116), [§4.1](https://numerik.mi.fu-berlin.de/wiki/SS_2020/NumericsIII_Dokumente/Xu92.pdf#page=12), Theorems 4.1 and 4.4 | Exact projection variants with explicit sufficient bounds for parallel and ordered corrections. |
| 1997 | [Bauschke, Borwein and Lewis, Theorem 5.7.16, pp. 31–32](https://people.orie.cornell.edu/aslewis/publications/97-method.ps) | Checked the Step 2 hypotheses and Step 3 decomposition together in [Threshold](../DDM/Threshold.lean). Example 5.7.18 is an earlier two-plane construction. |
| 2002 | [Xu and Zikatanov, JAMS 15, 573–597](https://doi.org/10.1090/S0894-0347-02-00398-3), bibliography and abstract, with [Zhang, Corollary 4.21](https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=130) for the precise formula | The [exact identity](../DDM/XZ.lean#L333) constructs the optimal splitting. The [inexact proof](Proofs.md?plain=1#L8045) requires the local validity conditions. Compare [Zhang, Theorem 4.17](https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=128) and the [2002 passage notes](../Supplements/Recovery/Sources.md). |
| 2003 | [Dohrmann on constrained energy minimization](https://doi.org/10.1137/S1064827502412887), bibliography | The [spectral comparison](Proofs.md?plain=1#L2206) treats complementary projections. A [dimension check](../References/ClaimAudit.md#floating-subdomains-and-the-unit-eigenvalue) limits what follows at eigenvalue one. This leaves general coarse-space and scaling estimates open. |
| 2005 | [Toselli and Widlund](https://doi.org/10.1007/b137868), [Chapter 2, p. 40](https://link.springer.com/chapter/10.1007/3-540-26662-3_2), Assumption 2.2 | Our constant C bounds the sum of squared norms in a common energy space. Inexact solves, strengthened Cauchy–Schwarz and uniform mesh constants are separate assumptions. |
| 2006 | [Gander on optimized Schwarz](https://doi.org/10.1137/S0036142903425409), Theorem 4.4 | [The zero-overlap branch](../References/RobinBand.md) covers a finite band. [Unequal error budgets](../References/ModeBudget.md) can change the optimal parameter. |
| 2007 | [Bauschke, Deutsch and Hundal, Theorem 1.4 and §4](https://arxiv.org/abs/0710.2387) | The publication distinguishes a correct rate conclusion from errors in an earlier proof. [Obstruction](../DDM/Obstruction.lean) formalizes the second obstruction. |
| 2008 | [Gander, ETNA 31, 228–255](https://etna.ricam.oeaw.ac.at/volumes/2001-2010/vol31/abstract.php?pages=228-255), [§3 and Fig. 3.1](https://etna.ricam.oeaw.ac.at/vol.31.2008/pp228-255.dir/pp228-255.pdf#page=8) | Compare boundary data, overlap, update schedules and the sequential Robin convention. |

## Acceleration and learned responses

| Date | Reading | What carries over |
|---|---|---|
| 2007 | [Bauschke, Deutsch and Hundal, Theorem 1.4 and §4](https://arxiv.org/abs/0710.2387) | The publication distinguishes a correct rate conclusion from errors in an earlier proof. [Obstruction](../DDM/Obstruction.lean) formalizes the second obstruction. |
| 2008 | [Küttler and Wall](https://doi.org/10.1007/s00466-008-0255-5) | Dynamic relaxation motivates the scalar example. Aitken’s scalar identity does not settle vector relaxation. |
| 2009–2010 | [Haelterman et al. on QN–LS](https://doi.org/10.1137/070710469), [IQN–ILS and GMRES](https://doi.org/10.1137/090750354), [Degroote et al., §4, (11a,b)](https://backoffice.biblio.ugent.be/download/940207/940246#page=10) | Track input, output and residual difference columns separately. One-column equivalence and the multicolumn balance identity use explicit assumptions. |
| 2016 / 2021 | [RASPEN, (2.6)](https://arxiv.org/pdf/1605.04419v1#page=3) and [SRASPEN, Theorem 4.2](https://arxiv.org/pdf/2103.16999v1#page=12) | The [forcing calculation](../Supplements/SolverBridge/HybridNewton.lean#L36) concerns a scaled fixed-point residual. Restricted Newton equivalence additionally requires (4.11), matched initial guesses and solvable Newton systems. |
| 2017 / 2019 / 2022 | Mota et al., [solid mechanics](https://doi.org/10.1016/j.cma.2017.02.006), [corrigendum](https://doi.org/10.1016/j.cma.2017.10.031) and [transient solid dynamics](https://doi.org/10.1002/nme.6982) | The [authors’ notice](https://www.sandia.gov/research/publications/details/corrigendum-to-the-schwarz-alternating-method-in-solid-mechanics-comput-met-2017-12-06/) reports a relaxation of strict convexity in Theorem 1. Consult the correction before comparing assumptions. The static tests here do not establish a transient theorem. |
| 2019 / 2020 | [DeepONet](https://arxiv.org/abs/1910.03193) and [Spenke et al. on multivector updates](https://doi.org/10.1016/j.cma.2019.112810) | The experiment uses a branch–trunk representation. History reuse and inverse Jacobian maintenance remain separate tasks. |
| 2024 | [Machine learning and domain decomposition methods](https://link.springer.com/article/10.1007/s44207-024-00003-y), §5.2 | Replacing a subdomain, learning transmission conditions and learning a preconditioner are distinct. The experiment addresses replacement. |
| 2025 | [Wang et al., overlapping FEM–NO](https://arxiv.org/html/2504.11383v1), Algorithm 1 | The one-dimensional model perturbs the first displacement transfer only. It omits time stepping, additional relaxation and interpolation. |
| 2025 | [Worst-case analysis of relatively inexact gradient descent](https://arxiv.org/html/2506.17145v1), introduction | The reference is the true gradient. We measure error relative to the received correction and supply a change of variables in MatrixEnergy.rescaling. |
| 2026 | [Nonoverlapping FEM–NO](https://arxiv.org/html/2606.08796v2#S2.SS3), §2.3, Algorithm 1, (26)–(27). The [publication DOI](https://doi.org/10.1016/j.cma.2026.119365) has issued year 2027 in the snapshot. | The finite element side receives a previous traction. The operator takes displacements, then interface stress is mixed and projected. The paper monitors displacement changes. Our model concerns assembled nodal reactions. |

For outward reactions, discrete balance reads $r_N(x)+r_D(x)=0$. Stress requires an oriented normal to give traction. Obtaining nodal forces further requires integration against boundary basis functions. Our discrete model begins with assembled reactions. The force-mixing identity in [Bar](../DDM/Bar.lean) assumes a scalar affine response and compatible history. It does not imply general equivalence of stress and displacement relaxation.

## Other proof libraries

- [MIT LAMM](https://github.com/lamm-mit/multiscale-fracture-lean) organizes conditional propagation results from potentials, chains and continuum models. Its [pinned renderer](https://github.com/lamm-mit/multiscale-fracture-lean/tree/6f32aaf17294dfb8ec21b880b705d37b4b0c9917/viz) supplies the layout with module branches and declaration leaves. The Apache 2.0 [license](../Verification/Scripts/ThirdParty/LAMM/LICENSE) and [notice](../Verification/Scripts/ThirdParty/LAMM/NOTICE) remain in the repository. We did not import its fracture model or replay its proofs.
- [Lean-PF](https://github.com/dazhizhao/Lean-PF) separates the [visualization](https://github.com/dazhizhao/Lean-PF/tree/main/visualization) from [declaration references](https://github.com/dazhizhao/Lean-PF/blob/main/verification/proof_graph.json). Its length-scale analysis helped motivate separate tests of agreement at a solution and contraction near it. Our comparison uses source and published records.
- [Meta ATLAS](https://github.com/facebookresearch/atlas-lean), [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint) and [ProofGraph](https://proofgraph.org/) inform indexing, readable arguments and graph analysis. This project currently uses Markdown, a Lean environment extractor and offline SVG.
- [PDEAtlas](https://lean-dojo.github.io/PDEAtlas/index.html), [OpenMath](https://github.com/uw-math-ai/OpenMath) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) are leads for PDE foundations and review practice. Public descriptions and directories were inspected. Versions, licenses and individual declarations need further review.
- [SciLean](https://github.com/lecopivo/SciLean) and [Lean Computational Mathematics](https://github.com/the-numerical-proving-ground/lean-computational-mathematics) are candidates for later reuse. Mathlib is the current direct external mathematics dependency.

## Editions and online access

The [DOI register](../References/doi_registry.csv) records bibliographic metadata. For a cited theorem, the relevant evidence is the statement in the cited edition, including its hypotheses and the iteration or norm it uses. The [classical index](../References/ClassicIndex.md) records page references and, where available, file digests. A publisher's version can have different pagination.

On 23 December 2026, all 550 identifiers in the register resolved through the [registry comparison](../References/lookup.py). Crossref supplied 549 records and DataCite supplied one. The canonical identifiers, titles, registry years and recorded update relations matched the stored fields after whitespace normalization and case normalization of identifiers. Some fields are blank in both records. The [publisher corrections](#publisher-corrections) below apply to the reading copies.

The [preprint index](../References/preprints.csv) covers the 172 arXiv records cited in the Markdown files. Each identifier resolved, and the submission histories contained all explicitly cited versions. The index gives the current metadata at the time of the check. The title on an earlier manuscript can differ. In the [passage comparisons for Wang et al.](../References/ClaimAudit.md), entries OV1 and OV4 refer to Algorithm 1 of 2504.11383. The algorithm appears on PDF page 10 in version 1 and page 11 in version 4.

The bibliographies for [recovery](../Supplements/Recovery/references.bib) and [coupled solvers](../Supplements/SolverBridge/references.bib) contain 23 distinct DOIs. Twenty-two also occur in the register. The remaining entry is [Dembo, Eisenstat and Steihaug (1982), *Inexact Newton Methods*](https://epubs.siam.org/doi/10.1137/0719025), *SIAM Journal on Numerical Analysis* 19, 400–408. Its Crossref metadata agrees with the BibTeX entry.

The [retrieval record](../References/retrieval.csv) combines seven inventories. The [classical reading list](../References/reading.json), [edition table](../References/editions.csv), [historical studies](../References/Archive/reading.csv), [passage comparisons](../References/passages.csv) and [Schur references](../References/schur_sources.csv) identify 75 distinct files. The [recovery study](../Supplements/Recovery/sources.json) and [solver comparisons](../Supplements/SolverBridge/sources.json) add 46. Of the 121 distinct files, 113 matched their original SHA-256 digests. The four matches obtained through alternative copies were [Brezzi (1974)](https://www.numdam.org/article/M2AN_1974__8_2_129_0.pdf), [the three-dimensional mortar study](https://www.numdam.org/article/M2AN_1997__31_2_289_0.pdf), [the comparison of dual multiplier spaces](https://numdam.org/item/10.1051/m2an:2003002.pdf) and [Saad and Schultz (1986)](https://math.berkeley.edu/~mgu/MA228A/saad-schultz.pdf).

Two retrieved PDFs had different digests. On PDF page 9 (printed p. 660) of the [Heriot-Watt copy of Gander, Loisel and Szyld (2012)](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9), the proof of Theorem 3.2 uses $T^2$ to obtain the product bound in (3.16). The [four-point calculation](../References/TwoPass.md) examines how to interpret that bound per iteration. In [Huang et al., 2504.00510v2](../Supplements/SolverBridge/Sources.md#v258), Theorem 1 is on p. 6 and the Cauchy estimate is on p. 16. We checked these passages and retained both digests for each work.

Run `python References/check_passages.py` to compare the records with the source inventories and check that each cited arXiv version occurs in the recorded history. For a fresh download of one edition, use its key, for example `python References/check_passages.py --retrieve schwarz`. The command compares the bytes against the original digest without overwriting the record. A different digest calls for a new comparison of the cited passage.

Four addresses returned web pages in place of the manuscripts and two connections failed. The following alternatives identify those six works. Page references in the proof notes follow the editions originally consulted.

| Work | Alternative access | Edition |
|---|---|---|
| Xu (1992), *Iterative Methods by Space Decomposition and Subspace Correction* | [Johns Hopkins copy](https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Xu1992.pdf) | *SIAM Review* 34, 581–613. The PDF includes a cover page. |
| Gander (2008), *Schwarz Methods over the Course of Time* | [ETNA article](https://etna.ricam.oeaw.ac.at/vol.31.2008/pp228-255.dir/pp228-255.pdf) | Volume 31, 228–255. Section 4.1 starts on p. 244. |
| Gander and Wanner (2014), *The Origins of the Alternating Schwarz Method* | [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-319-05789-7_46) | *Domain Decomposition Methods in Science and Engineering XXI*, 487–495. |
| Gander (2026), *Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition* | [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5) | Published online on 2 January 2026, pp. 99–144. |
| Gander (2006), *Optimized Schwarz Methods* | [SIAM article](https://epubs.siam.org/doi/10.1137/S0036142903425409) | *SIAM Journal on Numerical Analysis* 44, 699–731. Equations (2.7)–(2.8) count two parallel updates. |
| Gander and Dubois (2015), *Optimized Schwarz methods for a diffusion problem with discontinuous coefficient* | [Journal article](https://link.springer.com/article/10.1007/s11075-014-9884-2) | *Numerical Algorithms* 69, 109–144, online 25 July 2014. The [manuscript](https://unige.ch/~gander/Preprints/DuboisGander_OSMDiscontCoeff.pdf#page=26) lists Dubois first. Theorem 11 and pp. 26–27 refer to that manuscript. |

## Publisher corrections

The [DOI register](../References/doi_registry.csv) preserves the returned fields for [live comparison](../References/lookup.py). The reader's index, [screening table](../References/screen.csv) and offline graph use the following [corrections](../Verification/Scripts/bibliography.py) where applicable. They do not change the set of works, the screening rules or citation edges.

- The [1980 article on mixed finite elements](https://link.springer.com/article/10.1007/BF01396415) names the space ℝ³. The [1984 article on the capacitance method](https://link.springer.com/article/10.1007/BF01410102) uses a dash between “element” and “Capacitance”. Both registry titles contain a question mark at that position.
- The two missing chapter years in the original graph follow the publisher's recommended citations for [Vierendeels (2006)](https://link.springer.com/chapter/10.1007/3-540-34596-5_1) and [Schädle and Zschiedrich (2007)](https://link.springer.com/chapter/10.1007/978-3-540-34469-8_21). The separate DOI register already lists 2006 for the first chapter.
- The [AILU article](https://dblp.uni-trier.de/db/journals/nla/nla7.html) is indexed under Frédéric Nataf. Two accents were lost in the original author field.

## Evidence and search terms

The [Crossref snapshot](../References/crossref.json) contains 1,041 fields from 40 seeds, 646 DOI-bearing records, 644 distinct pairs and 395 fields without a DOI. The [five legacy identifiers](../References/Identifiers.md) account for four duplicate works and one additional record. The snapshot contains 512 titles. [Publisher corrections](#publisher-corrections) document the affected titles, chapter years and author name. The normalized graph has 513 DOI records. The [worklist](../References/Unlinked.md) groups fields without a DOI by citing paper. Follow the [primary index](../References/ClassicIndex.md) for editions, locators and fingerprints. These sets overlap. The graph runs from cited work to citing work.

The [historical guide](../References/Classical.md) now connects density, closed sums and stable splittings to Ciaramella–Gander III, Theorem 2.6. The [reading register](../References/reading.json) distinguishes direct comparisons from secondary citations such as [15] and [20]. Other search terms include relative inexact Richardson, defect correction, adaptive model switching, surrogate management, preconditioned trace error and non-intrusive global–local coupling. Proof acceptance, a first implementation and mathematical novelty require separate evidence.
