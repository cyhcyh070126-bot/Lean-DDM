# Source passages and their mathematical scope

[Recovery theorem](README.md) · [Machine-readable records](sources.json) · [Earlier classical index](../../References/ClassicIndex.md) · [Proof dependencies](audit.json) · [40 direct citations](CitationPaths.md) · [BibTeX](references.bib)

This register compares 52 distinct works with Lean-DDM. Each entry gives the passage consulted, its hypotheses or construction, and the precise reason it matters here. The notes reflect selected passages. We retained SHA-256 fingerprints for 48 PDFs, including two scans. Four records use online passages. The year identifies the edition cited, which can differ from the first preprint date. No paper is counted twice for its journal and preprint versions.

The Lean links point to related declarations. An external theorem may be stronger, use a different operator or supply a counterexample to an extrapolation. These are reading links. The separate kernel graph records which declarations a proof actually uses. The register overlaps with the earlier reading index. Do not add the two counts.

**For the shortest route to the proof**, read [Kolev and Pazner](#kp), [Zhu and Knyazev](#zk), [Foucart and Liao on opposite inputs](#fl) and [their two-ellipsoid result](#fl2). For the physical interface see [Wang et al.](#p2).

- [From Schwarz iteration to products of projections](#part-1) (12)
- [Pairings, mortars and transfer between different meshes](#part-2) (15)
- [Iteration error, inexact solves and interface reaction](#part-3) (12)
- [Recovery from incomplete or noisy observations](#part-4) (6)
- [Neural operators and machine-checked finite elements](#part-5) (7)

<a id="part-1"></a>
## From Schwarz iteration to products of projections

<a id="schwarz"></a>
### H. A. Schwarz (1870)
[Ueber einen Grenzübergang durch alternirendes Verfahren](https://www.e-rara.ch/download/pdf/29398852.pdf#page=8) · [DOI](https://doi.org/10.3931/e-rara-119443)  
*Printed pp. 277–280, especially p. 279*

Each new harmonic solve takes boundary values from the preceding solution on the overlap. Odd and even subsequences are compared separately.

[`DDM.Maximum.compare_abs`](../../DDM/Maximum.lean#L120) — Historical model. A fixed mass projection contains no harmonic extension. The printed date is used here.

<a id="h"></a>
### I. Halperin (1962)
[The product of projection operators](https://acta.bibl.u-szeged.hu/13958/1/math_023_fasc_001_002_096-099.pdf#page=1)  
*Theorem 1, printed p. 96, and Theorem 2, p. 97*

Powers of a fixed finite product of orthogonal projections converge strongly to projection onto the common intersection.

[`DDM.Cyclic.halperin`](../../DDM/Cyclic.lean#L203) — An eventual limit for each vector gives no finite-step lower bound on the information in any one vector.

<a id="ce"></a>
### J. Céa (1964)
[Approximation variationnelle des problèmes aux limites](https://www.numdam.org/item/AIF_1964__14_2_345_0.pdf#page=9) · [DOI](https://doi.org/10.5802/aif.181)  
*Theorem 1.1, printed p. 352*

In the variational setting of problem 1.1, ellipticity on the trial space gives existence and uniqueness.

[`DDM.Projection.weak_solution`](../../DDM/Projection.lean#L20) — This supports the well-posedness step. A unique target solve can still send distinct source inputs to the same target.

<a id="l1"></a>
### P.-L. Lions (1988)
[On the Schwarz alternating method I](https://www.ddm.org/DD01/On_the_Schwarz_Alternating_Method._I.pdf#page=4)  
*Scanned pp. 4–5, (3)–(11)*

Zero extensions identify the two local correction spaces. In the Dirichlet energy product, the errors are projected onto their orthogonal complements.

[`DDM.VonNeumann.schwarz_limit`](../../DDM/VonNeumann.lean#L149) — The two operations in a trace cycle use mass products. Replacing these by Dirichlet energy changes the adjoints.

<a id="li3"></a>
### P.-L. Lions (1990)
[On the Schwarz alternating method III. A variant for nonoverlapping subdomains](https://www.ddm.org/DD03/On_the_Schwarz_Alternating_Method_III_A_Variant_for_Nonoverlapping_Subdomains_%28Lions%29.pdf#page=2)  
*Scanned pp. 203–204*

The parallel nonoverlapping construction transmits Robin data combining value and flux. Classical Dirichlet exchange uses an overlap.

[`DDM.Robin.parallel_error`](../../DDM/Robin.lean#L146) — A linear trace return by itself supplies neither the flux law nor the Robin weights.

<a id="xu"></a>
### J. Xu (1992)
[Iterative methods by space decomposition and subspace correction](https://numerik.mi.fu-berlin.de/wiki/SS_2020/NumericsIII_Dokumente/Xu92.pdf#page=8) · [DOI](https://doi.org/10.1137/1034116)  
*Algorithms 3.2–3.3, also Algorithm 4.1 on PDF p. 19*

Successive corrections use the current residual after each space update. Parallel preconditioning accumulates corrections differently.

[`DDM.Many.sequential_bound`](../../DDM/Many.lean#L140) — Iteration order matters. The repeated operator here has exactly one fixed forward map and its mass adjoint.

<a id="xz"></a>
### J. Xu and L. Zikatanov (2002)
[The method of alternating projections and the method of subspace corrections in Hilbert space](https://doi.org/10.1090/S0894-0347-02-00398-3)  
*Theorem 4.2, (4.9)–(4.11), printed pp. 582–583*

Under (A0)–(A2) the squared error-product norm equals a variational constant divided by one plus that constant. The proof telescopes energy losses.

[`DDM.XZ.identity`](../../DDM/XZ.lean#L333) — The largest error amplification and the smallest transmitted amplitude involve opposite spectral extremes. This correspondence is conceptual.

<a id="bmr"></a>
### H. H. Bauschke, E. Matoušková and S. Reich (2004)
[Projection and proximal point methods. Convergence results and counterexamples](https://www.math.toronto.edu/almut/MAT1000/P1P2-2004.pdf#page=7)  
*Theorem 3.1, (8), printed p. 721*

Alternating nearest-point projections onto two closed linear subspaces converge in norm for each initial point.

[`DDM.VonNeumann.convergence`](../../DDM/VonNeumann.lean#L127) — The intersection component survives. Our finite-dimensional sharp attenuation concerns a weakest direction.

<a id="bd"></a>
### H. H. Bauschke, F. Deutsch and H. Hundal (2007)
[Characterizing arbitrarily slow convergence in the method of alternating projections](https://arxiv.org/pdf/0710.2387v1#page=3)  
*Theorems 1.2 and 1.4, PDF pp. 3–4*

The classical rate bound uses the reduced angle. The paper distinguishes a closed sum from arbitrarily slow convergence.

[`DDM.ClosedSum.closed_iff`](../../DDM/ClosedSum.lean#L68) — For a fixed grid the sum is closed. Deterioration across different grids does not establish arbitrary slowness in one fixed pair. See the repository correction notes for the earlier proof gap.

<a id="ga"></a>
### M. J. Gander (2008)
[Schwarz methods over the course of time](https://www.unige.ch/~gander/Preprints/SchwarzHistorical.pdf#page=10)  
*Theorem 3.3, initial compatibility (3.13)*

The relation between alternating local solves and the multiplicative formulation requires Assumption 3.1 and compatible initialization.

[`DDM.Many.sequential_limit`](../../DDM/Many.lean#L160) — An analogous identification for a learned map would require its own compatibility proof.

<a id="gw"></a>
### M. J. Gander and G. Wanner (2014)
[The origins of the alternating Schwarz method](https://www.unige.ch/~gander/Preprints/gander_mini_11.pdf#page=7) · [DOI](https://doi.org/10.1007/978-3-319-05789-7_46)  
*Fig. 5 and bibliography entries 18–19*

The reproduced geometry and the original citation identify the two local regions and the printed edition.

[`DDM.Alternating.overlap_bound`](../../DDM/Alternating.lean#L99) — Use this provenance to distinguish the disk and square from a rectangular model. Neither geometry is a reversed trace grid.

<a id="chain"></a>
### G. Ciaramella and M. J. Gander (2018)
[Analysis of the parallel Schwarz method for growing chains of fixed-sized subdomains, Part III](https://etna.ricam.oeaw.ac.at/vol.49.2018/pp210-243.dir/pp210-243.pdf#page=13) · [DOI](https://doi.org/10.1553/etna_vol49s210)  
*Lemma 2.1 and Theorem 2.11(a), PDF pp. 3 and 13*

For closed subspace sum, the error relative to the intersection is bounded by a power of the inclination. The correction-space interpretation starts from the local PDE.

[`DDM.TraceReturn.repeated`](../Recovery/TraceReturn.lean#L90) — This rate uses the largest relevant cosine. A trace may lose one direction even if another survives exactly.


<a id="part-2"></a>
## Pairings, mortars and transfer between different meshes

<a id="b"></a>
### F. Brezzi (1974)
[On the existence, uniqueness and approximation of saddle-point problems arising from Lagrangian multipliers](https://www.numdam.org/item/M2AN_1974__8_2_129_0.pdf#page=7) · [DOI](https://doi.org/10.1051/m2an/197408R201291)  
*Theorem 1.1, (1.5)–(1.6), p. 134*

The block isomorphism requires an isomorphism on the constraint kernel and a lower bound on the adjoint constraint.

[`DDM.TraceRatio.pairing_iff`](../Localization/README.md?plain=1#L326) — The local inf-sup calculation handles one pairing. It cannot establish the missing kernel hypothesis for a full mixed system.

<a id="b3"></a>
### F. Ben Belgacem and Y. Maday (1997)
[The mortar element method for three dimensional finite elements](https://www.numdam.org/item/M2AN_1997__31_2_289_0.pdf#page=8) · [DOI](https://doi.org/10.1051/m2an/1997310202891)  
*Section 3, estimate (3.1), p. 295*

The error analysis separates the best approximation term from a consistency term involving interface jumps.

[`DDM.MortarBounds.mass_split`](../Interfaces/README.md?plain=1#L1682) — Controlling a mass pairing leaves the jump contribution to a PDE error estimate open.

<a id="em"></a>
### J. Gopalakrishnan and J. E. Pasciak (2000)
[Multigrid for the mortar finite element method](https://web.pdx.edu/~gjay/pub/mortarMG.pdf#page=8) · [DOI](https://doi.org/10.1137/S0036142998341040)  
*Algorithm 4.2 and Theorem 4.1, p. 1036*

A variational adjoint transfers coarse residuals. The variable V-cycle has a uniform bound assuming (A.1) and (A.2).

[`DDM.TraceReturn.work`](../Recovery/TraceReturn.lean#L16) — This supplies a model for adjoint transfer. Uniform multigrid bounds also require approximation and smoothing estimates.

<a id="w"></a>
### B. I. Wohlmuth (2002)
[A comparison of dual Lagrange multiplier spaces for mortar finite element discretizations](https://www.numdam.org/item/10.1051/m2an:2003002.pdf#page=9) · [DOI](https://doi.org/10.1051/m2an:2003002)  
*Lemmas 2.1–2.2 and (2.2), pp. 999 and 1003*

The construction modifies multiplier functions at the boundary and obtains a biorthogonal family against the slave basis.

[`DDM.TraceRatio.exact_threshold`](../Localization/README.md?plain=1#L355) — The two quadratic spaces in the reversal experiment are both primal. No dual-basis pairing is assumed.

<a id="jh"></a>
### X. Jiao and M. T. Heath (2004)
[Common-refinement-based data transfer between non-matching meshes in multiphysics simulations](https://www.ams.sunysb.edu/~jiao/papers/datatransfer_ijnme.pdf) · [DOI](https://doi.org/10.1002/nme.1147)  
*Repeated-transfer experiments, Figs. 3 and 5*

The authors compare transfer error over repeated exchanges and distinguish integration effects by changing the discretization of the projection.

[`DDM.TraceTables.cross_form`](../Localization/README.md?plain=1#L1396) — Our cell tables integrate the mixed polynomial products on a split square. A smallest singular vector provides an adversarial input beyond the plotted smooth examples.

<a id="lam"></a>
### B. P. Lamichhane (2006)
[Higher order mortar finite elements with dual Lagrange multiplier spaces and applications](https://maths-people.anu.edu.au/~lamichh/Thesis/lamichhane_thesis.pdf#page=22)  
*Lemma 1.7 and discussion on PDF p. 58*

A positive subspace inf-sup constant characterizes existence of a bounded moment-preserving projector. Separate discussion treats integration across multiplier discontinuities.

[`DDM.TraceRatio.exact_threshold`](../Localization/README.md?plain=1#L355) — The norm of a moment-preserving map and the stability of integration are separate. Our decoder acts on an equal-dimensional observation space.

<a id="uh"></a>
### R. Unger, M. C. Haupt and P. Horst (2006)
[Coupling techniques for computational nonlinear transient aeroelasticity](https://icas.org/icas_archive/ICAS2006/PAPERS/371.PDF#page=4)  
*Section 4, equations (7) and (12)*

The load operator is obtained by transposing the motion transfer. The derivation concerns assembled loads paired with displacements.

[`DDM.MortarWork.reverse_projection`](../Interfaces/README.md?plain=1#L874) — For densities each side first needs its mass pairing. An adjoint on densities need not undo the primal map.

<a id="kl"></a>
### T. Arbogast, G. Pencheva, M. F. Wheeler and I. Yotov (2007)
[A multiscale mortar mixed finite element method](https://www.mathematics.pitt.edu/sites/default/files/research-pdfs/0615.pdf#page=4) · [DOI](https://doi.org/10.1137/060662587)  
*Assumption 2.1, (2.5), and Lemma 2.1 on PDF p. 5*

Two neighboring normal-trace projections jointly control a mortar variable with a constant independent of both mesh scales. The assumption enters interface definiteness.

[`DDM.MortarBounds.mortar_cover`](../Interfaces/README.md?plain=1#L1728) — A small gain on one side does not rule out rescue by the second. A natural next test uses the stacked Gram matrix.

<a id="kd"></a>
### H. H. Kim, M. Dryja and O. B. Widlund (2009)
[A BDDC method for mortar discretizations using a transformation of basis](https://cs.nyu.edu/cs/faculty/widlund/070697859.pdf#page=15) · [DOI](https://doi.org/10.1137/070697859)  
*Assumptions 4.2–4.3 and Theorem 4.7, PDF pp. 11–15*

The polylogarithmic conditioning result relies on coefficient ordering and geometric restrictions on the mortar partition.

[`DDM.Schur.condensation`](../../DDM/Schur.lean#L101) — A local mass-matrix elimination cannot replace a proof for the BDDC coarse constraints.

<a id="kja"></a>
### A. Knyazev, A. Jujunashvili and M. Argentati (2010)
[Angles between infinite dimensional subspaces with applications to the Rayleigh–Ritz and alternating projectors methods](https://arxiv.org/pdf/0705.1023v2#page=19) · [DOI](https://doi.org/10.1016/j.jfa.2010.05.018)  
*Theorem 2.2 and Section 6, (6.1)*

The paper relates the two self-adjoint projection sandwiches. Its domain decomposition discussion iterates the product on the first subspace and separates any common part.

[`DDM.TraceReturn.minimum`](../Recovery/TraceReturn.lean#L42) — This supplies the geometric reading of our mass-adjoint product. For general positive masses and an arbitrary mixed matrix, a contraction is an additional condition.

<a id="zk"></a>
### P. Zhu and A. V. Knyazev (2013)
[Angles between subspaces and their tangents](https://arxiv.org/pdf/1209.0523v2#page=3)  
*Definition 2.1 and Theorem 2.1*

The singular values of the cross product of orthonormal bases are the principal cosines.

[`DDM.PatchSpectrum.gain_formula`](../Localization/README.md?plain=1#L794) — For two orthonormalized trace bases the smallest cosine gives the minimum gain. The arbitrary-matrix theorem also permits matrices that are not cross products.

<a id="dk"></a>
### T. Dickopf and R. Krause (2014)
[Evaluating local approximations of the L²-orthogonal projection between non-nested finite element spaces](https://doc.rero.ch/record/291516/files/S100489790000012X.pdf) · [DOI](https://doi.org/10.4208/nmtma.2014.1218nm)  
*Sections 2.4–2.5, in particular the pseudo-projection*

The pseudo-projection uses a Petrov–Galerkin test space. Its biorthogonal implementation changes the cost of solving the mass system.

[`DDM.MortarWork.mass_equation`](../Interfaces/README.md?plain=1#L824) — Switching the test basis can change the operator. The present experiment uses the original global mass projection.

<a id="gn"></a>
### J. Gallier (2019)
[The Schur complement and symmetric positive semidefinite (and definite) matrices](https://www.cis.upenn.edu/~jean/schur-comp.pdf#page=4)  
*Proposition 2.2, August 24 notes*

Block congruence relates definiteness of a symmetric matrix to a diagonal block and its Schur complement.

[`DDM.PatchSupport.reduction_exists`](../Localization/README.md?plain=1#L1079) — We use definiteness for the two mass matrices. The mixed matrix may be nonsymmetric, so the common shear argument must be checked separately.

<a id="ds"></a>
### L. Diening, J. Storn and T. Tscherpel (2021)
[On the Sobolev and Lp-stability of the L²-projection](https://arxiv.org/pdf/2008.01801v2#page=24) · [DOI](https://doi.org/10.1137/20M1358013)  
*Theorems 4.12–4.13, especially PDF p. 24*

The weighted gradient estimate imposes a grading inequality on the weight and triangulation.

[`DDM.TraceRatio.exact_threshold`](../Localization/README.md?plain=1#L355) — Upper boundedness of one projection on a Sobolev space gives no positive lower gain on an unrelated source subspace.

<a id="kp"></a>
### T. Kolev and W. Pazner (2021)
[Conservative and accurate solution transfer between high-order and low-order refined finite element spaces](https://arxiv.org/pdf/2103.05283v2#page=2) · [DOI](https://doi.org/10.1137/21M1403916)  
*Section 2.1, Theorem 1, Remark 5, Proposition 1 and Lemma 3, PDF pp. 2–7*

Trivial intersection with the orthogonal complement of the observation space gives injectivity. A mass-weighted left inverse recovers the original field. Remark 5 treats reverse projection separately.

[`DDM.NoisyTrace.invertible`](../Recovery/NoisyTrace.lean#L77) — The uniform lower estimate in Lemma 3 uses affine tensor elements and a specified refinement. It cannot be transplanted to the diagonal reversals. Our inverse branch uses equal dimensions.


<a id="part-3"></a>
## Iteration error, inexact solves and interface reaction

<a id="iqn"></a>
### J. Degroote et al. (2010)
[Performance of partitioned procedures in fluid–structure interaction](https://backoffice.biblio.ugent.be/download/940207/940246#page=10) · [DOI](https://doi.org/10.1016/j.compstruc.2009.12.006)  
*Section 4, (11a,b)–(15), PDF pp. 10–11, and algorithm on p. 13*

Residual differences and output differences form distinct histories. The implementation uses a thin QR factorization for the least-squares solve.

[`DDM.Multisecant.accounting`](../../DDM/Multisecant.lean#L25) — The columns depend on several observations. A decoder restricted to a single transferred vector does not model this access to history.

<a id="pr"></a>
### V. Rey, C. Rey and P. Gosselet (2013)
[A strict error bound with separated contributions of the discretization and of the iterative solver in non-overlapping domain decomposition methods](https://arxiv.org/pdf/1312.4505v1#page=10)  
*Theorem 1, (17), after Algorithms 1 and 2*

An admissible field construction bounds the error by a preconditioned residual contribution and a constitutive-error contribution.

[`DDM.ReactionGuard.reliable`](../Reactions/README.md?plain=1#L814) — This identifies two different error sources. The data uncertainty in our theorem is a separate observation budget.

<a id="x"></a>
### C. Negrello, P. Gosselet, C. Rey and J. Pebrel (2016)
[Substructured formulations of nonlinear structure problems. Influence of the interface condition](https://arxiv.org/pdf/1606.06310v1#page=4)  
*Equation (7) and the primal and dual descriptions on PDF pp. 4–5*

Under unique solvability of the interior displacement problem the nonlinear Schur map returns reactions. The dual problem reverses the physical roles.

[`DDM.NonlinearPorts.solve_interior`](../Interfaces/README.md?plain=1#L1178) — A reaction map involves a subdomain solve. Its derivative cannot be inferred from the adjoint of a mesh transfer.

<a id="ra"></a>
### V. Dolean, M. J. Gander, W. Kheriji, F. Kwok and R. Masson (2016)
[Nonlinear preconditioning. How to use a nonlinear Schwarz method to precondition Newton’s method](https://arxiv.org/pdf/1605.04419v1#page=5)  
*Equations (3.2)–(3.4), PDF pp. 5–6*

The nonlinear restricted additive correction defines a new equation via local solves and restricted prolongations.

[`DDM.CoupledGuard.certified_history`](../Interfaces/README.md?plain=1#L1599) — Newton applied to that equation requires the local solution maps. Two orthogonal projections have no such solves.

<a id="bg"></a>
### G. Gantner, A. Haberl, D. Praetorius and B. Stiftner (2017)
[Rate optimal adaptive FEM with inexact solver for nonlinear operators](https://arxiv.org/pdf/1611.05212v2#page=14)  
*Theorem 17, (28)–(29)*

Estimator contraction requires the operator and estimator axioms and a stopping threshold linked to the marking parameter.

[`DDM.FiniteExit.finite_local`](../Refinement/README.md?plain=1#L1738) — Our bound has no estimator reduction across meshes. Distinguish an inexact iteration test from an adaptive convergence proof.

<a id="ko"></a>
### W. Pazner and T. Kolev (2020)
[Uniform subspace correction preconditioners for discontinuous Galerkin methods with hp-refinement](https://arxiv.org/pdf/2009.01287v1#page=12)  
*Theorem 2 and the decomposition leading to it*

The conditioning estimate concerns a preconditioner built from boundary and conforming components in a discontinuous Galerkin space.

[`DDM.Many.lower`](../../DDM/Many.lean#L24) — This gives a concrete target for a stable splitting. The crossed continuous trace spaces and mass norm use different assumptions.

<a id="sr"></a>
### F. Chaouqui, M. J. Gander, P. M. Kumbhar and T. Vanzan (2021)
[Linear and nonlinear substructured restricted additive Schwarz iterations and preconditioning](https://arxiv.org/pdf/2103.16999v1#page=5)  
*Equation (3.3), Lemma 3.2 and Theorem 3.3, PDF pp. 5–7*

A compatibility identity allows restriction of powers and identifies the two affine Krylov spaces for corresponding initial guesses.

[`DDM.PatchSupport.complete_spectrum`](../Localization/README.md?plain=1#L1063) — A local Schur elimination that preserves a transfer spectrum alone gives no such intertwining for a preconditioned PDE system.

<a id="layers"></a>
### A. Viguerie, S. Bertoluzza, A. Veneziani and F. Auricchio (2021)
[A theoretical and numerical analysis of a Dirichlet–Neumann domain decomposition method for diffusion problems in heterogeneous media](https://arxiv.org/pdf/2111.11085v1#page=9)  
*Equations (42)–(43) and numerical discussion on PDF p. 13*

The discrete global–local iteration changes the global block and right-hand side under relaxation. Conductivity contrast enters the analysis.

[`DDM.Layers.optimal`](../../DDM/Layers.lean#L105) — Do not substitute a scalar two-rod optimal parameter into the global–local iteration without matching the blocks.

<a id="ca"></a>
### E. Engström (2024)
[Convergence of the Dirichlet–Neumann method for semilinear elliptic equations](https://arxiv.org/pdf/2410.14339v1#page=17)  
*Theorem 4.2, (5.2), Lemma 5.1 and Corollary 5.2*

With Assumptions 3.1–3.2, sufficiently small positive relaxation and an initially close trace give local linear convergence.

[`DDM.SecantLaw.law_solve`](../Interfaces/README.md?plain=1#L1058) — Our transfer estimate establishes neither the starting neighborhood nor the differentiability of the Steklov–Poincaré operators.

<a id="ingrad"></a>
### P. Vernimmen and F. Glineur (2025)
[Worst-case convergence analysis of relatively inexact gradient descent on smooth convex functions](https://arxiv.org/pdf/2506.17145v1#page=6)  
*Theorem 3.1*

A relative gradient error and a restricted step size yield a bound on the smallest squared gradient norm seen in the first iterations of a smooth convex problem.

[`DDM.GuardedSchwarz.certified_step`](../Inexact/README.md?plain=1#L876) — The additive observation ball used here would need a separate relative-error conversion before such a step bound could apply.

<a id="fourier"></a>
### A. Reusken (2025)
[Analysis of a Schwarz-Fourier domain decomposition method](https://arxiv.org/pdf/2511.01616v1#page=10)  
*Theorems 5.2–5.3, (5.2) and (5.7)–(5.9)*

The truncated Poisson kernel is nonnegative in a degree-dependent subdisk. Normalization then gives an interior maximum bound.

[`DDM.Maximum.compare_abs`](../../DDM/Maximum.lean#L120) — This controls amplification in the interior. Positivity there does not quantify the minimum transmitted boundary norm.

<a id="inexact26"></a>
### N. Ghosh (2026)
[Analysis of an inexact Schwarz domain decomposition method in 3D](https://arxiv.org/pdf/2610.13793v1#page=9)  
*Theorems 5.2–5.3, (5.8) and (5.13)–(5.14)*

The three-dimensional projected kernel bound uses odd truncation degree at least four and a restricted radius.

[`DDM.Maximum.compare_abs`](../../DDM/Maximum.lean#L120) — The dimension, degree restriction and evaluation set matter. It supplies no unrestricted lower bound on all boundary modes.


<a id="part-4"></a>
## Recovery from incomplete or noisy observations

<a id="ah"></a>
### B. Adcock and A. C. Hansen (2010)
[A generalized sampling theorem for stable reconstructions in arbitrary bases](https://arxiv.org/pdf/1007.1852v2#page=10)  
*Equations (4.2)–(4.3)*

The finite reconstruction solves a normal equation with independent sample and reconstruction dimensions. The square case reduces to their earlier consistency scheme.

[`DDM.NoisyTrace.invertible`](../Recovery/NoisyTrace.lean#L77) — Oversampling is a way to change the observation map. Our proof of an inverse uses a square matrix.

<a id="ahp"></a>
### B. Adcock, A. C. Hansen and C. Poon (2013)
[Beyond consistent reconstructions. Optimality and sharp bounds for generalized sampling, and application to the uniform resampling problem](https://arxiv.org/pdf/1301.2831v1#page=17)  
*Definition 2.2, Theorem 4.5 and (4.15), PDF pp. 5, 17–18*

Generalized sampling distinguishes the quasi-optimality constant determined by an angle from the absolute condition number defined through the sample norm.

[`DDM.NoisyTrace.stable`](../Recovery/NoisyTrace.lean#L72) — With mass-normalized orthonormal coordinates the inverse amplifies a weakest measurement by the reciprocal of the gain. A general frame need not be normalized this way.

<a id="flw"></a>
### S. Foucart, C. Liao, S. Shahrampour and Y. Wang (2020)
[Learning from non-random data in Hilbert spaces. An optimal recovery perspective](https://arxiv.org/pdf/2006.03706v2#page=3)  
*Section on local worst-case errors, (12) and Theorem 1*

The feasible set fixes the data and bounds the distance to an approximating subspace. Local worst-case error is optimized at that observation.

[`DDM.NoisyTrace.opposite`](../Recovery/NoisyTrace.lean#L22) — Our lower bound chooses the specific datum zero, then bounds a global guarantee required at every datum.

<a id="fl"></a>
### S. Foucart and C. Liao (2021)
[Optimal recovery from inaccurate data in Hilbert spaces. Regularize, but what of the parameter?](https://arxiv.org/pdf/2111.02601v1#page=19)  
*Theorem 10 and Lemma 11, PDF p. 19*

The proof of the lower bound pairs opposite feasible states with errors that cancel their observations. Theorem 10 treats a regularization choice for global worst-case error.

[`DDM.NoisyTrace.opposite`](../Recovery/NoisyTrace.lean#L22) — Take the approximation space to be zero and use mass coordinates. We rely on the antipodal argument, with a direct proof also for singular matrices.

<a id="fl2"></a>
### S. Foucart and C. Liao (2024)
[Radius of information for two intersected centered hyperellipsoids and implications in optimal recovery from inaccurate data](https://foucart.github.io/publi/OR_L1Noise_v2.pdf#page=12)  
*Author PDF v2, Theorem 8, (23)–(27), PDF pp. 11–12*

For hyperellipsoidal model and noise sets the squared information radius follows from a two-variable quadratic domination problem.

[`DDM.NoisyTrace.minimax`](../Recovery/NoisyTrace.lean#L104) — For identity output, Euclidean mass coordinates and a unit model ball, the constraint reduces to a half-plane. The closed form below is a specialization. The zero-noise endpoint has a direct proof.

<a id="fh"></a>
### S. Foucart and N. Hengartner (2024)
[Worst-case learning under a multi-fidelity model](https://arxiv.org/pdf/2406.14418v1#page=8)  
*Theorem 1, after (5)*

The theorem gives a linear optimum for a scalar linear functional under symmetric convex model sets across several fidelities.

[`DDM.NoisyTrace.lower`](../Recovery/NoisyTrace.lean#L64) — The whole trace is vector-valued. Additional independent observations change the feasible set in our lower bound.


<a id="part-5"></a>
## Neural operators and machine-checked finite elements

<a id="ii"></a>
### M. Guo and E. Haghighat (2022)
[Energy-based error bound of physics-informed neural network solutions in elasticity](https://arxiv.org/pdf/2010.09088#page=4) · [DOI](https://doi.org/10.1061/%28ASCE%29EM.1943-7889.0002121)  
*Proposition 3.3, (12)–(13)*

The constitutive error separates into two error terms using kinematic admissibility, static admissibility and integration by parts.

[`DDM.WeakReaction.split_error`](../Reactions/README.md?plain=1#L697) — A small recovered displacement error in a trace mass does not supply an admissible stress field.

<a id="g"></a>
### S. Lanthaler, S. Mishra and G. E. Karniadakis (2022)
[Error estimates for DeepONets. A deep learning framework in infinite dimensions](https://arxiv.org/pdf/2102.09618v3#page=11)  
*Theorem 3.3, (3.4)*

Under Hölder continuity and the stated embedding and architecture conditions, the estimate separates encoder, approximator and reconstructor contributions.

[`DDM.Sampling.invisible_pair`](../Refinement/README.md?plain=1#L2294) — The data distribution and error metric differ from the unit-ball minimax problem. Low mean prediction error is compatible with a worst-case blind direction.

<a id="n"></a>
### N. Kovachki et al. (2022)
[Neural operator. Learning maps between function spaces with applications to PDEs](https://arxiv.org/pdf/2108.08481v6#page=51)  
*Definition 4 and Theorem 8, PDF pp. 8 and 51*

The discretization-invariance theorem uses continuous embeddings of both spaces and continuous activations for the specified operator family.

[`DDM.NeuralTrace.certificate`](../Refinement/README.md?plain=1#L1287) — Approximation of a fixed operator under refinement and invertibility of an observation map are distinct properties.

<a id="la"></a>
### F. Clément and V. Martin (2024)
[Finite element method. Detailed proofs to be formalized in Coq](https://arxiv.org/pdf/2410.01538v1#page=24)  
*Discussion of simplex unisolvence, PDF p. 24*

The derivation treats general nondegenerate simplices before specializing to the reference simplex.

[`DDM.TraceTables.left_form`](../Localization/README.md?plain=1#L1382) — This is a mathematical construction plan. Our algebraic mass tables still need a mechanized geometric interpretation.

<a id="ov"></a>
### W. Wang, M. Hakimzadeh, H. Ruan and S. Goswami (2025)
[Accelerating multiscale modeling with hybrid solvers. Coupling FEM and neural operators with domain decomposition](https://arxiv.org/html/2504.11383v1)  
*arXiv 2504.11383v1, Algorithm 1, steps 9–14*

The FE and learned models exchange displacements on two different interfaces in an overlap. Relaxation acts on displacement.

[`DDM.TraceReturn.repeated`](../Recovery/TraceReturn.lean#L90) — A cycle across two different cuts includes subdomain solution operators. The adjoint cycle here uses one geometric interface.

<a id="cf"></a>
### S. Boldo, F. Clément, V. Martin, M. Mayero and H. Mouhcine (2026)
[A Rocq formalization of simplicial Lagrange finite elements](https://arxiv.org/pdf/2604.20345v1#page=55)  
*Section 9.6, face unisolvence, printed p. 53*

For the stated dimensions and degrees the face nodes determine a polynomial restriction. The geometric conditions precede the face argument.

[`DDM.TraceTables.cross_form`](../Localization/README.md?plain=1#L1396) — Equality at shared nodes on a common face does not fix interior polynomials when diagonals differ. The Rocq proof is external to the Lean kernel.

<a id="p2"></a>
### W. Wang, A. Gupta, H. Ruan and S. Goswami (2026)
[A non-overlapping Schwarz hybrid finite element–neural operator framework for solid mechanics on irregular domains](https://arxiv.org/pdf/2606.08796v1#page=8)  
*Section 2.3, (26)–(27), Algorithm 1 on PDF p. 9*

The FE solve exports displacement. The learned solve returns stress, followed by relaxation and traction evaluation. The test monitors successive displacement increments.

[`DDM.FieldStop.closed_loop`](../Reactions/README.md?plain=1#L1011) — An increment test alone does not measure observation noise or reaction imbalance. The bound here covers the displacement transfer step alone.
