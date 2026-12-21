# Literature behind the reaction measurements

[Derivation](README.md) · [Proof paths](Paths.md) · [Nonmatching test](../../Experiments/ReactionBounds/README.md) · [Classical DDM chronology](../../References/Classical.md) · [Claim-to-source review](../../docs/ScientificReview.md)

## Scope of the review

Which parts of the calculation follow directly from known results? Which require an argument in this chapter? The entries below report the specific comparison. The links point to the version used or its publication record. The years of preprints refer to the first posting unless the version is specified. A locator means the cited section or statement was consulted. It does not imply independent verification of an entire paper. Metadata-only leads are separated below.

There are 73 comparison rows linked to 70 distinct URLs after removing page and section fragments. K04–K06 use three passages from the same lecture notes. K07 and K12 use different sections of one monograph. Different locators may refer to the same result. Bibliographic leads below are excluded. For the direct connection to the experiment, start with D05 for interface exchange, D13 for the residual equation, S06 for consistency of measured columns and S10 for the inverse calculation.

The main search paths were symmetric interpolation and operator extensions, shorted forms and SR1, recovery from linear information, minimax regret for uncertain operators, error bounds for inverse quadratic forms, and reaction transfer in domain decomposition. Searches used combinations of “matrix interval”, “Loewner order”, “uncertain stiffness”, “quadratic form”, “energy norm”, “Chebyshev center”, “optimal recovery”, “Gauss–Radau”, “Dirichlet-to-Neumann” and “non-overlapping”. Citation tracing followed the interpolation restatement back to its original theorem, the variational principle back to shorting and the rate back to reciprocal approximation. This is a targeted review with open priority questions. The [project DOI register](../../References/doi_registry.csv) tracks bibliographic identities separately.

## Shorting and reaction data

| ID | Source and locator | Mathematical use and limit |
|---|---|---|
| S01 | [Sebestyén, Tarcsay and Titkos (2014), Lemma 1.1](https://arxiv.org/pdf/1406.6635#page=3) | The short of a form to a subspace is the greatest positive minorant vanishing there. Minimizing along one direction gives the rank-one formula in [ReactionForms](ReactionForms.lean). |
| S02 | [Contino, Giribet and Maestripieri (2018), Theorem 2.1](https://arxiv.org/pdf/1802.01973#page=4) | Describes compatibility for a positive operator and a closed subspace. [Compression](Compression.lean) constructs a projection through a finite-dimensional map, avoiding a closed-range assumption on an infinite-dimensional operator. |
| S03 | [Tarcsay and Titkos (2020), Theorem 2.1](https://real.mtak.hu/112311/1/operators_on_antidual_pairs_selfadjoint_extensions_and_the_strong_parrott_theorem.pdf#page=4) | An interval describes bound-preserving self-adjoint extensions of a symmetric operator on an anti-dual pair. Our two endpoint recursions specify an order interval and whole measured columns. The bound conventions differ. |
| S04 | [Sebestyén and Tarcsay, Corollary 2.3](https://real.mtak.hu/149689/1/Krein_uniqueness_criterion-5.pdf#page=5) | Positive self-adjoint extension of a prescribed action. A single positivity requirement leaves out the second upper constraint in the reaction problem. |
| S05 | [Taylor, Hendrickx and Glineur (2016 manuscript), Theorem 1](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=7) | Convex function interpolation gives necessary and sufficient inequalities for a finite table. A subgradient table is a different object from the graph of one symmetric linear map. |
| S06 | [Bousselmi, Hendrickx and Glineur (2023, v3), Theorem 3.3, Eq. (3.3)](https://arxiv.org/pdf/2302.08781v3#page=7) | Closest scalar-bound matrix feasibility comparison. It supplies an [independent Gram test](../../Experiments/ReactionBounds/stress.py) for finite data. The recursion in [ReactionData](ReactionData.lean) also returns both endpoints and accepts singular, non-scalar gaps. |
| S07 | [Bousselmi et al. (2025), Theorem 1.2](https://arxiv.org/pdf/2511.16360#page=3) | Explicitly credits S06. This restatement is one line of evidence, not a second independent proof of the scalar spectral criterion. |
| S08 | [Rodomanov and Nesterov (2021), Eq. (2.3)](https://arxiv.org/pdf/2002.00657#page=4) | The correction of one upper approximation is the symmetric rank-one update. Reversing the signed defect gives the lower update. The entire feasible interval and the work error still need separate proofs. |
| S09 | [Chen, Epperly, Tropp and Webber (2022, v6 of 2024), §2.2, Algorithm 2](https://arxiv.org/pdf/2207.06503v6#page=4) | A column-pivoted Cholesky residual is a one-sided short along a coordinate. Their randomized low-rank approximation objective differs from the deterministic two-sided work radius. |
| S10 | [Hager (1989), p. 221, Eqs. (1) and (2)](https://people.clas.ufl.edu/hager/files/update-1.pdf#page=1) | Rank-one inverse updates for both signs. The [seven-trial calculation](../../docs/ReactionReuse.md) specializes this identity to two observed stiffness bounds with a common reference. |

For a matrix $X$ of inputs and $Y$ of outputs, S06 uses the following conditions with scalar spectral endpoints $\mu,\lambda$.

```math
X^\top Y=Y^\top X,\qquad (Y-\mu X)^\top(\lambda X-Y)\succeq0.
```

For $U-L\succ0$ whitening reduces the finite-dimensional interval to the unit interval. When the gap has a kernel, inversion of that gap is invalid. The column recursion proves compatibility without such a division. Its zero-pivot condition is essential. The general extension idea and the rank-one algebra have clear antecedents.

## Information and recovery

| ID | Source and locator | Mathematical use and limit |
|---|---|---|
| R01 | [Krieg, Novak and Ullrich (2024), §1](https://arxiv.org/pdf/2406.07108) | Places deterministic adaptive and fixed linear information in the convex symmetric setting. General comparisons can involve constants. [ProbePolicy](ProbePolicy.lean) proves equality for a specific simultaneous work test by following the midpoint branch. |
| R02 | [Krieg, Novak and Ullrich (2026), Theorem 1.1](https://arxiv.org/pdf/2610.33733#page=2) | Compares information on non-symmetric convex classes. It cautions against extending the midpoint argument after imposing asymmetric structural constraints. |
| R03 | [Ettehad and Foucart, Theorems 1 and 3](https://foucart.github.io/publi/OR_Uncertainty_v2.pdf#page=4) | Locally optimal recovery under explicit model and observation-error sets. A noisy column belongs to a set of possible responses. Conditioning on it as an exact equality would change that problem. |
| R04 | [Foucart and Liao (2021), abstract and introductory formulation](https://arxiv.org/pdf/2111.02601) | Recovery in Hilbert spaces with inaccurate observations motivates keeping prior and observation errors separate. No choice of regularization parameter is justified by our exact update. |
| R05 | [Foucart, §2.1 and Theorem 1](https://foucart.github.io/publi/OR_NonlinearQ_v3.pdf#page=3) | Nonlinear estimation on convex models. The compliance is nonlinear in stiffness even though a measured column is linear in that stiffness. |
| R06 | [Foucart, Theorem 1](https://foucart.github.io/publi/OR_QuadraticQ_v3.pdf#page=4) | Estimates a quadratic functional from linear observations via the midpoint of extremal values. Here mixed work is linear in the unknown form and the equilibrium energy also involves an inverse. |
| R07 | [Rashtchian, Woodruff and Zhu (2020), §1.2](https://arxiv.org/pdf/2006.14015#page=4) | A vector–matrix–vector query returns one scalar. The measured response in [ReactionData](ReactionData.lean) determines an entire linear functional. These budgets are different. |
| R08 | [Dereziński, Epperly and Meyer (2026), PMLR abstract](https://proceedings.mlr.press/v336/derezinski26a.html) | General matrix–vector lower bounds include a randomized setting and access to transposes. Our contraction assumes two ordered SPD bounds and access to their solves. No lower bound on all linear solvers follows. |
| R09 | [Zhang et al. (2026), §§1–2](https://arxiv.org/pdf/2609.35840) | Matrix–vector complexity for low-rank approximation provides a separate objective. Predicting finitely many works need not approximate the matrix in a global norm. |
| R10 | [Owhadi (2015), §§2.2–2.3](https://arxiv.org/pdf/1503.03467#page=8) | Conditional reconstruction and optimal recovery for rough-coefficient multigrid connect energy and information. The uncertainty here concerns the stiffness itself with a fixed right-hand side. |

**Why the two querying results coexist.** A collection of mixed works is linear in the unknown operator. At the midpoint branch the residual interval is largest in order, simultaneously for every test. The compliance and the choice of a minimax displacement depend on the inverse. A contraction for one adaptive policy for the latter objective does not prove a strict advantage over the best fixed policy.

## What a posterior interval means

| ID | Source and locator | Distinction |
|---|---|---|
| P01 | [Hennig (2014), §§2.2–2.2.1](https://arxiv.org/pdf/1402.2058#page=5) | Matrix–vector observations update Gaussian knowledge about a matrix. Our posterior is the set of all exactly compatible forms. |
| P02 | [Bartels, Cockayne, Ipsen and Hennig (2018), §2](https://arxiv.org/pdf/1810.03398#page=2) | Separates inference on matrices from inference on a solution. A correct reaction table alone does not give a bound on stress at every interior point. |
| P03 | [Wenger and Hennig (2020), §2](https://arxiv.org/pdf/2010.09691#page=2) | Probabilistic linear solvers motivate tracking information after each product. Our guarantees do not require a probability model. |
| P04 | [Reid et al. (2020), Theorem 2.1](https://arxiv.org/pdf/2008.03225#page=3) | BayesCG with a singular prior covariance highlights exact information along selected directions. A singular covariance and a singular Loewner gap have distinct meanings. |

## Energy loss and the order interval

| ID | Source and locator | Mathematical use and limit |
|---|---|---|
| E01 | [Beard, Stefan, Viator and Welters (2022), Theorems 5 and 11](https://arxiv.org/pdf/2210.05761#page=5) | Effective operator and Schur minimum principle for discrete networks. Order of the two condensed bounds follows by taking minima. Surjectivity onto the whole interval requires an extra lifting argument in [TraceInterval](TraceInterval.lean). |
| E02 | [Harrach and Ullrich, Lemma 3.1 and Corollary 3.2](https://arxiv.org/pdf/1812.05300#page=7) | Larger conductivity gives a smaller Neumann-to-Dirichlet operator. This is the inverse direction of the stiffness comparison. The continuum shape reconstruction results are outside our claim. |
| E03 | [Smetana (2018), §§2.2–2.3](https://arxiv.org/pdf/1808.02946#page=3) | Static condensation and a reduced interface. Our experiment keeps its chosen seven-dimensional interface fixed. It does not bound truncation of a port basis. |
| E04 | [Buhr and Smetana (2017), Theorem 2.2](https://arxiv.org/pdf/1706.09179#page=7) | Optimal local approximation spaces use the transfer operator and a width. Our minimal worst-case error is for one load and one displacement, with uncertainty in the operator. |
| E05 | [Mali and Repin (2014), §1, Theorem 2.1 and Corollary 2.1](https://arxiv.org/pdf/1407.7270#page=4) | Bounds on solution-set size for uncertain reaction–diffusion coefficients. Our variable energy is evaluated with each candidate operator, and the minimization is over the reported trace. |
| E06 | [Ben-Tal and Nemirovski (1997), §§2.1–2.3](https://www2.isye.gatech.edu/~nemirovs/SIOPT_RTTD_1997.pdf#page=2) | Robust truss design controls compliance under uncertain loads. Here the load is fixed and the full stiffness varies over a Loewner interval. This switch changes the feasible set. |
| E07 | [Eldar and Merhav, Theorem 3](https://ece.technion.ac.il/wp-content/uploads/2021/01/publication_422-1.pdf#page=12) | Minimax regret compares expected estimation risk with the best covariance-aware risk. Our excess potential is deterministic, relative to the exact equilibrium for each stiffness. |
| E08 | [Vanli, Donmez and Kozat (2013), Eq. (4) and Theorem 1](https://arxiv.org/pdf/1311.6402#page=7) | Robust least squares with uncertain data uses a first-order approximation in the regret calculation. [EnergyBalance](EnergyBalance.lean) instead gives an exact sum of quadratic remainders. |
| E09 | [Inuiguchi and Tanino, abstract and introductory formulation](https://ir.library.osaka-u.ac.jp/repo/ouka/all/67791/IJFS_3_4_548.pdf#page=2) | Outer approximation for minimax regret in a linear program. The comparison is the decision criterion, with different objectives and uncertainty sets. |
| E10 | [Pauly and Repin (2011), Theorems 1 and 3](https://arxiv.org/pdf/1105.4101#page=4) | Functional a posteriori energy estimates in exterior domains supply a comparison for testing arbitrary approximations. An interface loss at fixed discretization leaves continuum error open. |

For the full interval, E01 gives a route to order preservation. The reverse inclusion in this chapter uses inverse order and compression. An equivalent finite-dimensional idea is to extend a positive contraction from the range of the compressed square root, then compress back. This observation is a reason to treat the lifting result as an application of existing operator theory.

## Conjugate gradients and inverse quadratic forms

| ID | Source and locator | What is being compared |
|---|---|---|
| K01 | [Golub and Meurant, quadrature discussion and Gauss–Radau tables](https://www.gerard-meurant.fr/mmq_1993.pdf#page=48) | Spectral measures turn a quadratic matrix function into a scalar integration problem. Bounds for a fixed matrix can be computed from successively revealed information. |
| K02 | [Kraus, Vassilevski and Zikatanov (2010), Theorem 2.1 and Corollary 2.2, Eq. (2.8)](https://arxiv.org/pdf/1002.1859#page=3) | Best uniform approximation of the reciprocal. The decay factor in [CenterRun](CenterRun.lean) is consistent with degree $2n$ approximation in the scalar-bound case. |
| K03 | [Li, Sra and Jegelka (2016), Theorems 4, 6 and 8 and Corollary 7](https://proceedings.mlr.press/v48/lig16.pdf#page=4) | Orders several Gauss-type quadrature bounds and bounds relative error. The width of all consistent inverse works after an exact query is a different error quantity. |
| K04 | [Nemirovski, Lecture 13, Theorem 13.2.1](https://www2.isye.gatech.edu/~nemirovs/LecEMCO.pdf#page=197) | Optimality of CG is relative to an instance class and an accuracy measure. A sharp one-step width does not by itself imply optimal computational cost. |
| K05 | [Nemirovski, Lecture 12, Theorem 12.4.1 and proof](https://www2.isye.gatech.edu/~nemirovs/LecEMCO.pdf#page=187) | The complexity lower bound uses dimension and polynomial degree for an error in a solution vector. A scalar compliance width between indistinguishable operators needs its own lower bound. |
| K06 | [Nemirovski, Lecture 12, discussion preceding Proposition 12.3.1 and Proposition 12.3.2](https://www2.isye.gatech.edu/~nemirovs/LecEMCO.pdf#page=184) | Continues the same lecture source as K05. Orthogonal transformations can conceal directions from a first-order method. Our [subspace reduction](GameSpace.lean#L95) uses the kernel of two functionals, and carries a pair of operators with agreeing responses. |
| K07 | [d’Aspremont, Scieur and Taylor (2021), §2.2.1, Proposition 2.1](https://arxiv.org/pdf/2101.09545v3#page=10) | The span of previous gradients leads to a polynomial representation on quadratics. [Our plan](GameTree.lean#L12) permits displacements outside that span. |
| K08 | [Taylor and Drori (2021, v3 of 2022), Theorem 3](https://arxiv.org/pdf/2101.09741v3#page=4) | Their method bounds distance to the minimizer relative to initial distance over a smooth strongly convex class. The energy normalization here fixes the load and measures error using the actual stiffness. |
| K09 | [Amsel et al. (2023), Theorem 14 and proof](https://arxiv.org/pdf/2303.03358#page=20) | A worst choice of spectral data and vector realizes a polynomial approximation error in a Euclidean vector norm. The present lower bound concerns arbitrary adaptive columns and identical observations. |
| K10 | [Chen, Greenbaum, Musco and Musco (2021), Theorem 2.6 and discussion](https://arxiv.org/pdf/2106.09806#page=7) | The shifted linear system error enters a bound for Lanczos matrix-function approximation. The inverse compliance is a scalar output and the present guarantee concerns all systems consistent with the observations. |
| K11 | [Schweitzer (2025), §1, Eq. (1.5) and statement of the aim of Theorem 3.1](https://arxiv.org/pdf/2503.04427v1#page=3) | Compares Lanczos with approximation in the Krylov space for the given instance and a class of Stieltjes functions. Our minimax statement takes the worst system in a spectral interval. |
| K12 | [d’Aspremont, Scieur and Taylor (2021), §2.3.3](https://arxiv.org/pdf/2101.09545v3#page=15) | The stationary limit of the Chebyshev recurrence gives the Polyak coefficients. We use these coefficients with a symmetric starting pair and a fixed known load. |
| K13 | [Pasechnyuk-Vilensky and Takáč (2026), Eqs. (2)–(4)](https://arxiv.org/pdf/2610.09912v2#page=1) | The quadratic spectral rate and its distinction from nonlinear worst-case dynamics. A bound on the quadratic roots alone does not provide the exact finite-horizon constant for a prescribed start. |
| K14 | [Liu et al. (2026), Theorem 1 and Corollary 2](https://arxiv.org/pdf/2610.10369#page=3) | Their gradient-based startup enters a local invariant energy region in a nonlinear class with curvature regularity. [Our initialization](Momentum.md#algorithm) uses a known load and a fixed positive definite reference, with exact linear reactions throughout. |
| K15 | [Drori (2026), abstract and §1](https://arxiv.org/pdf/2609.33360v3) | Finite-horizon function-value suboptimality under weighted initial constraints includes an initial gradient norm criterion. For a quadratic started at zero that gradient is the negative load. The general smooth class, first-order oracle count and treatment of initial information differ here. We count the load as given and charge only subsequent unknown products. |
| K16 | [Bai and Golub, quadrature remainders and Gauss–Radau–Lanczos construction](https://web.cs.ucdavis.edu/~bai/publications/baigolub02.pdf#page=4) | The sign of the quadrature error gives inverse-work bounds. The [momentum scheme](Momentum.md) controls the reconstructed trace directly and does not maintain a compliance enclosure. |
| K17 | [Chen et al. (2026), Theorem 1.1 and discussion](https://math.mit.edu/~urschel/preprints/angle.pdf#page=2) | Their angle-dependent one-sided complexity concerns normal matrices and approximate linear solves. Our class is positive definite with a known reference metric and an energy objective. |

**Independent rate check.** For $I\preceq A\preceq q^2I$, $n$ consecutive Krylov products starting at $f$ give the moments through degree $2n$ via inner products. If two candidate operators share these products they integrate every such polynomial identically against their respective spectral measures at $f$. Subtract the same best polynomial from the reciprocal in both integrals. By K02 the resulting difference is at most

```math
2\lVert f\rVert^2 E_{2n}(1/x;[1,q^2])
=(1-q^{-2})\lVert f\rVert^2
\left(\frac{q-1}{q+1}\right)^{2n}.
```

This is a paper-and-pencil comparison for $q>1$. It explains why the factor itself is familiar. The Lean proof uses the actual width of a possibly noncommuting pair, a response at its weighted center and a residual identity. It neither assumes nor proves that every selected displacement is a Krylov vector. The cost of solving with the endpoints remains part of the algorithm.

## Domain decomposition and learned subdomains

| ID | Source and locator | Decision for this chapter |
|---|---|---|
| D01 | [Parret-Fréaud, Rey, Gosselet and Feyel (2012), §§4–6](https://arxiv.org/pdf/1208.6385#page=11) | Recovery of admissible fields for domain decomposition. The present trial test concerns the condensed trace and carries no claim about recovered local stresses. |
| D02 | [Rey, Rey and Gosselet (2013), Theorem 1 and §4.1](https://arxiv.org/pdf/1312.4505#page=10) | Separates discretization and iterative errors in a strict global estimate. We keep both meshes fixed and report the algebraic loss against a tied reference. |
| D03 | [Snyder, Tezaur and Wentland (2023), §3](https://arxiv.org/pdf/2311.00224#page=3) | Schwarz exchange for physics-informed local models. Our training labels are generated by FE solves. No PDE residual is used to train the network. |
| D04 | [Wang, Hakimzadeh, Ruan and Goswami (2025), §§2 and 2.4](https://arxiv.org/html/2504.11383) | Overlap and time marching motivate a separate treatment of displacement exchange. Their transient examples do not supply our static SPD assumptions. |
| D05 | [Wang, Gupta, Ruan and Goswami (2026, v2), §2.3, Eqs. (26)–(27)](https://arxiv.org/html/2606.08796v2#S2.SS3) | Interface traction and a successive-displacement stopping test motivate the candidate check. The [experiment](../../Experiments/ReactionBounds/README.md) is a scalar diffusion control with directly predicted reactions. It does not reproduce the paper's stress field, geometry or dynamic loading. |
| D06 | [Parish et al. (2023), §§4.1–4.2](https://arxiv.org/pdf/2307.05434#page=8) | An embedded positive semidefinite learned element illustrates structure by design. A trained reaction vector alone does not prove matrix order. |
| D07 | [Boutilier, Brenner and Miguez (2024), §2.2](https://arxiv.org/pdf/2405.04433#page=5) | Local discrete Dirichlet-to-Neumann maps and nonlinear elliptic coefficients. Our exact column must be the action of the same linear operator on every trial. |
| D08 | [Ling, Ying and Zhou (2026), §4.1 and Theorem 5.1](https://arxiv.org/pdf/2606.25952#page=6) | Splitting off a principal part changes what a learned map must approximate. A mapping property on smooth curves gives no numerical two-sided order bounds for our matrix. |
| D09 | [Mondal, Tezaur and Gruber (2026), §§2–3](https://arxiv.org/pdf/2609.17837) | Adaptive hybrid coupling uses operator inference and reinforcement learning. Our criterion concerns worst-case exact column acquisition with prescribed admissible directions. |
| D10 | [Chumbipuma et al. (2026), §§3–4](https://arxiv.org/pdf/2609.17841#page=6) | Overlapping Schwarz with numerics-informed networks. The present dual assembly is for a shared interface with two different trace grids. |
| D11 | [Huang et al. (2026), §§3.1–3.3](https://arxiv.org/pdf/2612.21304#page=5) | Boundary-exact local solution maps expose the distinction between exact imposed Dirichlet values and accurate reactions. |
| D12 | [Qiu, Dahmen and Chen (2025), §§1–2 and 6.5](https://arxiv.org/html/2512.21319v1) | Variational error estimation and operator learning. Here the network proposes a displacement. The guarantee uses the true ordered FE response, independently of the learning architecture. |
| D13 | [Patera and Rozza (2007), Eqs. (4.21)–(4.24)](https://personal.math.vt.edu/beattie/MoRTransDomPhen/materials/Rozza/AddnlBkgrMat/Patera_Rozza_bookPartI_BV1.pdf#page=133) | The error solves the residual equation. The [reference calculation](../../docs/ReactionReuse.md#reuse-of-the-reference-solve) uses this identity on the discrete interface. It does not require a Galerkin orthogonality claim for a learned trial. |
| D14 | [Isaacson (1986), abstract](https://pubmed.ncbi.nlm.nih.gov/18243992/) | Precision and current selection for discriminating a pair of conductivities motivate the [minimum separation test](../../docs/ReactionReuse.md#what-can-a-single-response-distinguish). Only the abstract is used here. |
| D15 | [Lionheart, Kaipio and McLeod (2000), v3, section 1](https://arxiv.org/pdf/physics/0003094v3#page=1) | Changing the admissible current norm can change the optimal test. Our design constrains Euclidean displacement and compares Euclidean nodal reactions across 120 pairs. |
| D16 | [Alberti and Santacesaria (2018), Corollary 1](https://arxiv.org/pdf/1803.04224v1#page=2) | Finite boundary data for smooth conductivities with a restricted transformed potential. Their probes may depend on the first coefficient. The discontinuous FE catalogue uses a common input. |
| D17 | [Alberti and Santacesaria (2020), v2, Theorem 2](https://arxiv.org/pdf/2001.10950v2#page=4) | Local estimates near a known potential in dimensions three and four separate prior information from measurement choice. We compare a finite global list in two dimensions. |
| D18 | [Alberti and Santacesaria (2020), v3, Theorem 1](https://arxiv.org/pdf/1906.10028v3#page=4) | Stability on a compact convex subset of a finite-dimensional space uses injectivity of the map and its derivative. Pairwise separation on a discrete list gives no derivative estimate. |
| D19 | [Harrach (2026), v1, Theorem 1](https://arxiv.org/pdf/2612.09272v1#page=3) | A residual set of currents identifies piecewise polynomial conductivities using the voltage trace in the stated continuum setting. A particular nodal displacement needs its own check. |
| D20 | [Alberti, Sanna and Santacesaria (2026), v1, abstract and Theorem 2.5](https://arxiv.org/pdf/2612.13517v1#page=7) | A rank criterion addresses uniqueness with a random input on model classes. Our [explicit input](../../docs/ReactionReuse.md#a-sharp-design-result-for-this-mesh) instead comes with a worst-pair certificate for the fixed discrete family. |
| D21 | [University of Maryland, Laplace equation in a rectangle](https://www.math.umd.edu/~petersd/464/html/LaplaceD.html) | Continuum sine separation suggests the strip calculation. The [discrete mode proof](../../docs/ReactionReuse.md#under-mesh-refinement) derives its own recurrence and boundary weights from the triangles. |
| D22 | [Purdue, Appendix B, Discrete Laplacian](https://www.math.purdue.edu/~zhan1966/teaching/598/Opt_notes.pdf#page=148) | The one-dimensional Dirichlet difference matrix supplies the transverse modes. Physical mesh scaling must be distinguished from assembled nodal force units. |

## Source status and priority

The [1971 Bakhvalov record](https://www.mathnet.ru/php/archive.phtml?jrnid=zvmmf&option_lang=eng&paperid=6826&wshow=paper) is a bibliographic lead on linear methods for convex classes. The [Anderson–Trapp record](https://epubs.siam.org/doi/abs/10.1137/0128007) is a historical lead for shorted operators. For the actual variational statement we used S01. The [archived research discussion, §3.8](https://iiif.library.cmu.edu/file/Traub_box00012_fld00014_bdl0024_doc0004/Traub_box00012_fld00014_bdl0024_doc0004.pdf#page=20) separates using given Krylov information from choosing optimal information. See also the quantified setting of [Dereziński et al., Theorems 1.1 and 1.2](https://arxiv.org/pdf/2602.04842#page=2). These references do not by themselves settle priority for the present loss.

The distinctions that a priority review still needs to resolve are the following.

1. A scalar-bound spectral interpolation test and an update formula with non-scalar, singular endpoint gaps can describe the same underlying extension theory.
2. The weighted center and the exact adverse completion concern squared loss measured by the **unknown** stiffness. A Chebyshev center measured in one fixed reference norm would answer a different question.
3. The [adaptive lower bounds](Adaptive.md) are restricted to proportional priors and full, exact columns. Classical moment and information-based complexity arguments may recover some of these statements.
4. The order interval can include dense responses that cannot arise from a prescribed family of local coefficients. Restricting to manufactured materials may lower the true worst-case error.

No assertion of publication priority is attached to any of the Lean declarations. The [theorem statements](claims.csv) and [dependencies](edges.csv) record a mathematical audit, not a novelty decision.
