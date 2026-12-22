# Residual transfer and restricted Schwarz in the literature

[Derivations](Transfer.md) · [Earlier Schwarz sources](../Recovery/Sources.md) · [Krylov methods](../SolverBridge/Sources.md)

These are comparisons at the passages indicated. The journal article and its preprint are two editions of one work. The earlier registers already discuss the SRAS paper, the original GMRES construction and restricted additive Schwarz.

## A proof step in two editions

F. Chaouqui, M. J. Gander, P. M. Kumbhar and T. Vanzan, *Linear and nonlinear substructured Restricted Additive Schwarz iterations and preconditioning*.

| Passage | Mathematical role | Check |
| --- | --- | --- |
| [Preprint, p. 5, (3.3)–(3.5)](https://arxiv.org/pdf/2103.16999v1#page=5) | Restriction preserves the action required by the reduced iteration. | `KrylovTrace.intertwines` and `OverlapMap.intertwine` check this equation. |
| [Preprint, p. 7, Theorem 3.3](https://arxiv.org/pdf/2103.16999v1#page=7) | The restricted search space coincides with the smaller one. | `KrylovTrace.restriction` treats the underlying linear spaces and their generators. |
| [Preprint, p. 8, proof of Theorem 3.4](https://arxiv.org/pdf/2103.16999v1#page=8) and [journal, proof of Theorem 3 between (23) and (24)](https://link.springer.com/article/10.1007/s11075-022-01255-5) | The proof attributes orthonormality to the restricted columns, then changes minimization variables using equality of their images. | [The first column loses norm](RestrictedBasis.lean#L43). The equivalence in `parametric_iff` requires only a covering parametrization. It assumes the full residual representation. |
| [Journal, discussion after (24)](https://link.springer.com/article/10.1007/s11075-022-01255-5) | The authors explain the reduced dimension bound and an extra possible volume iteration using a rank argument. | `TraceRank.sharp` supplies one instance attaining both bounds. `OverlapMap.reach` gives explicit polynomial trial corrections for every admissible cut in the two-patch model. |

The discrepancy is with an intermediate assertion. The argument using the image of the restricted basis goes through. The result does not establish that the published numerical implementation is defective. No claim about priority or an erratum is made.

## Comparisons with related analyses

1. **Classical GMRES and RAS.** [Saad and Schultz, 1986](../SolverBridge/Sources.md#gm58) and [Cai and Sarkis, 1999](../SolverBridge/Sources.md#ca58) distinguish the minimized residual from the local injection rule. The examples use a left-preconditioned Euclidean objective, exact local inverse actions and disjoint ownership of the retained rows.
2. **Weighted minimization.** M. Embree, R. B. Morgan and H. V. Nguyen, [Weighted Inner Products for GMRES and GMRES-DR, 2017 revision, PDF p. 4](https://arxiv.org/pdf/1607.00255v2#page=4). Their change of norm uses an invertible factor of a positive definite matrix. A coordinate restriction can have a kernel. `TraceMetric.omitted` remains meaningful on a direction with zero retained image. `TraceMetric.all_errors` tests the corresponding normal operator on a fixed residual subspace.
3. **One-dimensional geometry.** G. Ciaramella, M. Hassan and B. Stamm, [On the Scalability of the Parallel Schwarz Method in One-Dimension, 2019, PDF pp. 2–3 and Theorem 1](https://arxiv.org/pdf/1912.10971#page=2). Affine harmonic errors convey endpoint data. Their parallel Schwarz result addresses iteration powers as a function of the subdomain count. Here the count is two, and the grid and overlap vary in a left-preconditioned GMRES comparison.
4. **Low rank.** A. K. Carr, E. de Sturler and M. Embree, [Analysis of GMRES for Low-Rank and Small-Norm Perturbations of the Identity Matrix, 2022, Theorem 1.2](https://arxiv.org/pdf/2210.12053#page=1). The bound for the identity plus a matrix of rank $p$ explains why three steps are plausible. `TraceRank.two_traces` assumes a specific squared trace action and constructs a witness even without a finite-dimensional ambient space. No result for a small additional perturbation is inferred here.
5. **Sketching.** L. Burke, S. Güttel and K. M. Soodhalter, [GMRES with randomized sketching and deflated restarting, 2024 revision, (4.5), PDF p. 14](https://arxiv.org/pdf/2311.14206v2#page=14). Their least-squares functional concerns a sketched problem. The omitted-row criterion here applies to a deterministic orthogonal split. It makes no probabilistic embedding assumption and does not imply a near-isometry for the full space.

The sharp step ratios and the uniform first-step limit are derived for the discrete model in [OverlapFit](OverlapFit.lean) and [OverlapBounds](OverlapBounds.lean). These passage checks are insufficient to establish novelty. They provide no experimental evidence for a particular neural network.

## Estimating a reconstructed field

The [reconstruction proof](Reconstruction.md) addresses the error in discrete nodal values for given input data. The following results measure different quantities.

| Source and passage | What the passage establishes or uses | Relation to the check here |
| --- | --- | --- |
| V. Rey, P. Gosselet and C. Rey, [*Strict bounding of quantities of interest in computations based on domain decomposition*, 2015 preprint, Properties 1–2, pp. 9–10](https://arxiv.org/pdf/1502.02887#page=9) | The output bounds use forward and adjoint information. The discussion separates the iterative contribution. | `estimate` uses two modal residuals for the entire nodal vector. A bound for a functional of elastic stress would require other stability information. |
| V. Rey, P. Gosselet and C. Rey, [*Strict lower bounds with separation of sources of error in non-overlapping domain decomposition methods*, 2016 preprint, §3.2, Theorem 2, p. 7](https://arxiv.org/pdf/1606.06662#page=7) | The lower estimate separates algebraic and discretization effects in a non-overlapping calculation. | `enclosure` bounds the discrete error from both sides. It omits the continuum-to-grid term. |
| J. Chaudhry, D. Estep and S. Tavener, [*A posteriori error analysis for Schwarz overlapping domain decomposition methods*, 2019 preprint, Theorems 1–4, pp. 4–6](https://arxiv.org/pdf/1907.01139#page=4) | An adjoint representation separates the iteration contribution to an output from spatial contributions in multiplicative and additive Schwarz. | `exact_split` separates the interface mismatch and the effect of reconstructing the field on a fixed grid. No adjoint PDE is solved. |
| F. Chaouqui et al., [preprint, p. 9](https://arxiv.org/pdf/2103.16999v1#page=9) and [journal discussion following (24)](https://link.springer.com/article/10.1007/s11075-022-01255-5) | Exact interface data can be extended into each subdomain to recover the volume solution. | `residual_norm` and `exact_error` specialize to the two-patch stencil and quantify the consequence of **inexact** data. |
| W. Wang et al., [*A Non-Overlapping Schwarz Hybrid Finite Element-Neural Operator Framework for Solid Mechanics on Irregular Domains*, 2026 preprint, §2.3, Algorithm 1, steps 12–16 and (27)](https://arxiv.org/html/2606.08796v2#S2.SS3) | The learned side receives displacement. Relaxed stress gives a traction through the normal. The test monitors the change in displacements on the two domains. | A successive increment and a true interface residual are different observables. `field_bound` uses the true preconditioned operator on the discrete grid. A mechanical analogue needs a residual-to-error estimate in compatible displacement and traction norms and a bound on the local model defect. |

These are comparisons with the indicated passages. They do not imply that the cited estimators or the FE–NO algorithm fail. No claim of priority follows from this selection of papers.
