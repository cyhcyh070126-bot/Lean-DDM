# How subdomain solves enter larger algorithms

[Solver proofs](README.md) · [17 records](sources.json) · [BibTeX](references.bib) · [Earlier 52 readings](../Recovery/Sources.md) · [Classical statements](../../References/ClassicIndex.md)

This list separates the residual being minimized, the map being approximated and the quantity checked after a step. We compared the specified passages with the linked Lean declarations. A mathematical comparison does not imply that the whole paper has been formalized. Page links count from the first PDF page. The hashes identify the files used, including journal scans and preprints.

**Reading routes**

1. For a subdomain solver used as a preconditioner, start at [Schwarz, 1870](../Recovery/Sources.md#schwarz), [Lions I](../Recovery/Sources.md#l1), [Xu](../Recovery/Sources.md#xu), [Xu and Zikatanov](../Recovery/Sources.md#xz), then compare [Cai and Sarkis](#ca58) and [Saad, Chapter 14](#saad58). Restricted injection can destroy symmetry. For the coarse problem, read [Mandel et al.](#bddc58) and [Sousedík](#feti58).
2. For nonlinear nonoverlapping problems, compare [Lions III](../Recovery/Sources.md#li3), [substructured nonlinear formulations](../Recovery/Sources.md#x), [RASPEN](../Recovery/Sources.md#ra), [SRASPEN](../Recovery/Sources.md#sr), [DNPEN](#dn58) and [relative forcing](#dem2_58). The inner linear solve and outer nonlinear update have separate residuals.
3. For acceleration, read [GMRES](#gm58), [flexible GMRES](#saad58), [variable preconditioning](#kl58), [IQN–ILS](../Recovery/Sources.md#iqn) and [learned directions](#geo58). The proof checks residual minimization over a space containing a suitable direction. A particular history update needs to meet this test.
4. For learning, compare [training by subdomain](#pinn58), [preconditioning the training system](#net58), [a preconditioned loss](#nntrain58), [overlapping inference](#v258), [nonoverlapping stress prediction](../Recovery/Sources.md#p2) and [inference inside FGMRES](#helm58). A learned local solve and a learned preconditioner serve different roles.

## Direct references checked in the bibliographies

Each link below opens the bibliography of the citing work. These are historical links, separate from the Lean environment export.

- [Saad, entry 251](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf#page=549) cites [Saad and Schultz](#gm58).
- [Rao, entry 14](https://files.ele-math.com/articles/mia-10-45.pdf#page=18) cites Gustafson (1968). [Entry 20](https://files.ele-math.com/articles/mia-10-45.pdf#page=19) gives the 1952 translation of Kantorovich (1948). These two earlier works are leads only.
- [Birken, entry 9](https://arxiv.org/pdf/1309.7766v2#page=20) traces the perturbation results to Ortega and Rheinboldt. This is a secondary pointer.
- [Chaouqui et al., entries 3](https://arxiv.org/pdf/2103.12203v3#page=8) and [6](https://arxiv.org/pdf/2103.12203v3#page=9) lead to [SRASPEN](../Recovery/Sources.md#sr) and [RASPEN](../Recovery/Sources.md#ra).
- [Sousedík, entries 30 and 35](https://arxiv.org/pdf/2206.03425v1#page=17) point to [multispace BDDC](#bddc58) and [Saad's textbook](#saad58).
- [Basir and Senocak, entry 30](https://arxiv.org/pdf/2307.12435v1#page=17) cite [Lions III](../Recovery/Sources.md#li3).
- [Shang et al., entry 4](https://arxiv.org/pdf/2412.19207v1#page=21) cite [restricted additive Schwarz](#ca58).
- [Dimola et al., entry 20](https://arxiv.org/pdf/2507.15452v1#page=23) and [Giraud et al., entry 22](https://arxiv.org/pdf/2610.16542v1#page=16) cite [Saad's original flexible algorithm](https://doi.org/10.1137/0914028). For the actual minimization property we used Proposition 9.2 of the book. [Giraud et al., entry 23](https://arxiv.org/pdf/2610.16542v1#page=17) also cite the [1986 paper](#gm58).
- [Huang et al., Mathew (2008)](https://arxiv.org/pdf/2504.00510v2#page=12) give the domain decomposition reference used in the statement of Theorem 1. The analysis below addresses the explicit discrete assumptions of that paper.

## Passage checks

<a id="dem2_58"></a>
### Dembo et al. (1982)

[Inexact Newton Methods](https://wiki.math.ntnu.no/_media/tma4180/2018v/inexactnewton.pdf#page=3)  
*Equation (1.3), journal p. 401* · [`HybridNewton.relative`](HybridNewton.lean#L36)

The inner solve controls the linearized residual relative to the current nonlinear residual. Both sides acquire the same scale. Our correction is subtracted, so its sign is opposite to the additive step here.

<a id="gm58"></a>
### Saad and Schultz (1986)

[GMRES: A generalized minimal residual algorithm for solving nonsymmetric linear systems](https://www.stat.uchicago.edu/~lekheng/courses/324/saad-schultz.pdf#page=4)  
*Equations (4)–(8)* · [`SearchSpace.attained`](SearchSpace.lean#L66)

The Krylov basis reduces a residual minimization problem to least squares. Here the norm is weighted and the correction subspace is arbitrary. The argument gives existence without constructing Arnoldi vectors.

<a id="ca58"></a>
### Cai and Sarkis (1999)

[A restricted additive Schwarz preconditioner for general sparse linear systems](https://users.wpi.edu/~msarkis/papers/CS99.pdf#page=2)  
*Algorithm 1 and Remark 2.1* · [`SchurLine.symmetric`](SchurLine.lean#L23)

The local solves use overlap and only the interior contributes to the returned correction. The resulting action can be nonsymmetric even for a symmetric system. The symmetry used in our line threshold requires a separate argument for RAS.

<a id="saad58"></a>
### Saad (2003)

[Iterative Methods for Sparse Linear Systems](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf#page=307)  
*Algorithm 9.6, Proposition 9.2 on PDF p. 309 and Algorithms 14.4–14.5 on pp. 510–511* · [`WindowDN.converges`](WindowDN.lean#L41)

A flexible Krylov method stores the actual preconditioned directions. Multiplicative Schwarz builds a preconditioner by successive corrections. Our proof uses the minimizing property on a changing space and inserts a checked direction at each outer step. The algorithm need not generate an Arnoldi sequence.

<a id="kan58"></a>
### Rao (2007)

[Antieigenvalues and antisingularvalues of a matrix and applications to problems in statistics](https://files.ele-math.com/articles/mia-10-45.pdf#page=2)  
*Equations (1.5)–(1.6), printed p. 472* · [`LineBarrier.obstruction`](LineBarrier.lean#L68)

The least cosine for a positive definite matrix is attained on an endpoint eigenvector pair. In our energy coordinates its square gives the maximal admissible squared relative error as a strict cutoff. The local search can stall exactly at that boundary.

<a id="kl58"></a>
### Knyazev and Lashuk (2007)

[Steepest descent and conjugate gradient methods with variable preconditioning](https://arxiv.org/pdf/math/0605767v3#page=4)  
*Theorem 2.1 on p. 4, Lemma 4.1 and Theorem 5.1 on pp. 7–8* · [`LineFit.sharp`](LineFit.lean#L33)

The cone of possible preconditioned directions controls reduction. Their adverse PCG construction concerns changing SPD preconditioners. Here arbitrary proposals face a relative test and the search minimizes a preconditioned residual.

<a id="bddc58"></a>
### Mandel et al. (2008)

[Multispace and Multilevel BDDC](https://arxiv.org/pdf/0712.3977v2#page=5)  
*Corollary 4 and equations (14)–(15)* · [`SchurLine.comparison`](SchurLine.lean#L28)

Energy orthogonality, projections and the reconstruction condition yield a condition-number estimate. To use such a bound here one needs a comparison in the same inner product. The current proof does not derive a BDDC coarse-space inequality.

<a id="bi58"></a>
### Birken (2014)

[Termination criteria for inexact fixed point schemes](https://arxiv.org/pdf/1309.7766v2#page=4)  
*Theorems 1 and 2, equations (4)–(5)* · [`VanishingDefect.at_point`](VanishingDefect.lean#L41)

A constant additive perturbation has a shifted fixed point. A varying perturbation must vanish for convergence to the original fixed point. The Lean proof allows any proposed limit and derives the required defect there.

<a id="dn58"></a>
### Chaouqui et al. (2022)

[On the nonlinear Dirichlet-Neumann method and preconditioner for Newton's method](https://arxiv.org/pdf/2103.12203v3#page=6)  
*Equation (10) and Theorem 2, pp. 6–7* · [`HybridNewton.dn_inner`](HybridNewton.lean#L41)

DNPEN applies Newton to a scaled return-map residual. A constant nonzero relaxation cancels in the exact tangent equation. We also test the admissible set of relative inner solves, without identifying a particular implementation or its rounding decisions.

<a id="feti58"></a>
### Sousedík (2022)

[Inexact and primal multilevel FETI-DP methods: a multilevel extension and interplay with BDDC](https://arxiv.org/pdf/2206.03425v1#page=10)  
*Theorem 1 on p. 8, Assumption 3, Lemma 1 and Theorem 4 on p. 10* · [`SearchSpace.enriched`](SearchSpace.lean#L82)

The eigenvalue comparison allows exceptions at zero and one. The discussion after Theorem 4 explains why matching spectra alone need not control individual GMRES steps. Here each update is compared in the residual norm itself.

<a id="pinn58"></a>
### Basir and Senocak (2023)

[A generalized Schwarz-type non-overlapping domain decomposition method using physics-constrained neural networks](https://arxiv.org/pdf/2307.12435v1#page=6)  
*Algorithm 2 and the Robin discussion on pp. 3–6* · [`HybridNewton.residual`](HybridNewton.lean#L18)

The training loop alternates local model training and interface communication with subdomain Robin parameters. A change of the transmission operator changes the return map. The scalar cancellation for a fixed map cannot justify that change.

<a id="net58"></a>
### Shang et al. (2024)

[Overlapping Schwarz preconditioners for randomized neural networks with domain decomposition](https://arxiv.org/pdf/2412.19207v1#page=8)  
*Section 3, equation (3.21)* · [`SearchSpace.minimum_exists`](SearchSpace.lean#L32)

Schwarz preconditions the least-squares system of a randomized network. Here the minimization is performed over interface corrections. A diagonal partition of unity in the first construction does not establish our direction test.

<a id="nn58"></a>
### Li et al. (2025)

[Neural Preconditioning Operator for Efficient PDE Solves](https://arxiv.org/pdf/2502.01337v2#page=6)  
*Theorem 4.1, Property 4.2 and Theorem 4.3* · [`VaryingTrace.all_schedules`](VaryingTrace.lean#L111)

The paper formulates its two-grid claims in terms of coarse approximation and smoothing. The minimum gain considered here instead controls recovery from one observation. Neither condition supplies the other without extra estimates.

<a id="geo58"></a>
### Dimola et al. (2025)

[Neural Preconditioning via Krylov Subspace Geometry](https://arxiv.org/pdf/2507.15452v1#page=8)  
*Flexible Arnoldi relation and the dynamic loss on p. 8* · [`SearchSpace.contains_line`](SearchSpace.lean#L77)

A neural operator acts on basis vectors and training uses geometric information from residual minimization. One checked direction inside the span suffices in our argument. We do not infer this property from a training loss.

<a id="v258"></a>
### Huang et al. (2026)

[Operator Learning with Domain Decomposition for Geometry Generalization in PDE Solving](https://arxiv.org/pdf/2504.00510v2#page=16)  
*Equation (2) on p. 3, Algorithm 1 on p. 5, Theorem 1 on p. 6 and Appendix C on pp. 15–16* · [`LearnedCycle.witness`](LearnedCycle.lean#L100)

The comparison bound in step 2 can hold while the learned orbit has period two. Step 3 leaves a fixed positive term in the proposed Cauchy estimate. We test the discrete iteration (7) with a shared continuous patch map on the reflected patches. Corollary 1 has another hypothesis on spectral radius.

<a id="nntrain58"></a>
### Wen et al. (2026)

[Preconditioned Physics-Informed Neural Operator Training](https://arxiv.org/pdf/2609.36216v1#page=4)  
*Equation (6), preconditioned least-squares loss* · [`CoupledSearch.residual_error`](CoupledSearch.lean#L17)

The expected training loss uses an invertible transform and a positive definite weight. For a stopping certificate one needs a pointwise bound for the current input, with the specific energy and residual norms related by the Schur operator.

<a id="helm58"></a>
### Giraud et al. (2026)

[Neural network preconditioning: a case study for the solution of the parametric Helmholtz equation](https://arxiv.org/pdf/2610.16542v1#page=4)  
*Algorithm 1, steps 3 and 14–15* · [`WindowDN.admissible`](WindowDN.lean#L24)

The preconditioner generates individual columns for a complex Helmholtz solve and the outer iteration recombines them. Our guarantee uses real positive definite interface forms. A Helmholtz application would need an independent stability argument.
