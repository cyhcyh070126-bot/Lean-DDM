# Research roadmap

## From constrained reconstruction to mesh estimates

The [coverage review](Coverage.md) links the proof obligations to the current Lean statements. The [movement criterion](../References/Columns/Corridor.md) settles the minimax choice for prescribed site losses. Two questions remain.

1. Assemble the two [grounded patch networks](Coverage.md#grounding-a-discrete-patch) from the concrete rectangular grid, including padded rows. Supply the hypotheses of [the finite-horizon theorem](../References/Columns/ColumnCut.lean#L1364) for the cubic stencil.
2. The abstract [left-inverse estimate](../References/Interfaces/DualPrimal.lean#L154) and [multiplicity comparison](../References/Interfaces/README.md) address the algebra in [Mandel and Sousedík, Lemmas 4.1–4.2](https://arxiv.org/pdf/0708.4031v1#page=6). Next construct the averaging and jump maps from a partition and coarse constraints. Establish when the spaces have the dimension ordering required at one.
3. Derive a bound on the averaging projection for a mesh family with fixed shape regularity. Isolate every dependence on the subdomain diameter, element size and coefficient contrast.

## After the single query result

1. Determine whether the [auxiliary equation](../Supplements/Probes/README.md#one-auxiliary-solve) attains its bound for every fixed trial and every strictly ordered pair of finite matrices, including a singular pencil at a spectral endpoint.
2. The [adaptive lower bound](../Supplements/Probes/Adaptive.md) settles the proportional case under dimension conditions. Determine the low-dimensional transition before the system becomes identifiable. Investigate the best first query for an anisotropic gap.
3. Replace an exact reaction by a dual norm ball derived from the interior residual. An approximate secant imposed as an equality can exclude the true system. Preserve the true system through rounding and test against a fully solved field.
4. Impose a shared material parametrization across subdomains. Check whether the dense adverse completions in the [condensation argument](../Supplements/Probes/README.md#what-survives-static-condensation) remain realizable. Measure the cost of the endpoint solves before making performance comparisons.

## After the nonlinear field tests

The [nonlinear chapter](../Supplements/Atlas/NonlinearLift.md) proves convergence with a measurable relative interior residual and bounds the small-load correction. The 105-unknown experiment treats scalar, componentwise hardening with an exact reference preconditioner.

1. Separate the choice of predictor from its safety check. Test a load-dependent switch between two untrained Picard steps and a trained correction on new samples. The present data motivated this question and cannot serve as its independent validation.
2. Derive the projected residual test when the reference metric itself is applied approximately. Account for the two solver errors separately.
3. Track the scaled-gradient constants through refinement and nonmatching work transfer. The small-load coefficient contains the inverse square of a minimum component scale.
4. Extend to coupled strain components through a matrix sector bound. The current scalar proof gives no general guarantee for hyperelastic materials, loss of ellipticity or irreversible history variables.

## After the cached reaction tests

The [matched comparison](../Supplements/Atlas/HistoryGuard.md) now varies load, stiffness ratio and history length. The stopping scale uses the applied load. The scalar [counterexample](../Supplements/Atlas/IncrementTest.lean#L190) rules out a trajectory cost comparison based only on inclusion of one-step acceptance sets.

1. Bound the extra defect when stored reactions have certified errors. Negative least-squares coefficients can amplify those errors. Track the sum of absolute coefficients weighted by the individual error bounds.
2. On nonmatching grids, transport reactions by the adjoint of the trace map in the virtual work pairing. Quantify the part of the residual invisible to the receiving space before using it as a stopping test.
3. Separate setup, network evaluation, projection and full subdomain solve times on a family of meshes. Compare a tangent learned from data with a comparator constructed independently of the network. For changing nonlinear tangents, old columns need a new consistency bound.

The [earlier stopping study](../Supplements/Stopping/README.md) and [transmission hypotheses](../Supplements/Stopping/Readings.md#error-estimates-with-a-learned-interface-response) give the starting point.

[From Schwarz to learned solvers](../Supplements/Atlas/README.md) · [90 Lean proof paths](../Supplements/Atlas/Paths.md)

## From two transfer values to a volume solution

[Recovered fields](../Supplements/Atlas/Reconstruction.md) now covers distributed loads for a fixed trial trace, including the case of an arbitrary field returned separately. The first-step coefficient limit still uses a restricted load family.

## Residual transfer after the joint replay

The [omitted-row condition](../Supplements/Atlas/Transfer.md#2-an-exact-test-for-agreement) resolves the previous minimizer question for an orthogonal split. Fixed-subspace invariance is proved with an adjoint. The two-trace geometry now includes arbitrary cuts and arbitrary pairs of preconditioned load amplitudes. See [scope and literature](../Supplements/Atlas/TransferSources.md).

## Current questions after the joint replay

1. Derive the common ordered-splitting cost from actual adaptive covers and coefficient assumptions. Test failure as overlap shrinks.
2. For an inexact local response, majorize the transported defect by an observable local residual without discarding all directional information.
3. Extend the reconstruction estimate to nonorthogonal transfer and variable stiffness. Compare the two-by-two modal formula with the matrix of the extension in the correct energy norm. Test first-step limits for distributed loads, restart and roundoff separately.
4. For nonmatching learned transmission, track the lower gain, material tangent and true reaction residual together. Treat general BDDC and FETI estimates as open until their coarse-space assumptions have been verified.

The project follows mathematical dependencies. Independent questions can proceed in parallel. The classical track has priority. The [verified inventory](../Verification/TheoremInventory.json) records which individual results are available.

## Long-term scope

### A. Prior work and infrastructure

Survey Mathlib, Meta ATLAS, Lean Blueprint, ProofGraph, Tau Ceti and projects in formal linear algebra, PDEs, finite elements and domain decomposition. Verify versions, licenses, theorem coverage and completion status against source repositories. Record unsuccessful searches without inferring that a result is absent. Maintain the Lean 4 project, CI, bibliography, inventory, dependency extractor and explorer.

### B. Foundations

Reuse existing results on vector spaces, linear maps, matrix blocks, inverses, rank, kernels, positive definiteness, semidefiniteness, principal submatrices, the spectral theorem, spectral radius, induced norms, conditioning and perturbations. Fill gaps as needed.

Develop Banach and Hilbert space arguments around projections, bounded and coercive bilinear forms, Riesz representation, the contraction mapping theorem and Lax–Milgram. For elliptic PDEs and elasticity, track Sobolev spaces, weak derivatives, traces, Poincaré and Korn inequalities, Dirichlet, Neumann and Robin data, and interface balance.

### C. Finite elements and Schur complements

Separate continuous and discrete models. Derive Galerkin orthogonality, Céa estimates and discrete well-posedness. Follow stiffness assembly and the interior/interface split through block LU, symmetry and positivity of the Schur complement, minimum energy, static condensation and interior recovery. Relate discrete harmonic extension and the Dirichlet-to-Neumann map to the Schur complement, then assemble several interface contributions.

### D. Overlapping methods

Trace alternating Schwarz from maximum principles and harmonic extension to estimates in the overlap width. Develop stable decompositions, energy projections, strengthened Cauchy–Schwarz estimates and exact and inexact subspace corrections. Study Xu's framework, multiplicative error propagation and the Xu–Zikatanov identity. For additive Schwarz, derive spectral and condition number estimates, relaxation and preconditioned conjugate gradient bounds. Cover restricted additive Schwarz, coarse spaces and scalable two-level and multilevel methods. Distinguish iteration estimates from preconditioner bounds and spell out the geometry behind each $H,h,\delta$ estimate.

### E. Nonoverlapping methods

Start with trace spaces, continuity, flux balance, Steklov–Poincaré and the DtN and NtD maps. Connect primal and dual Schur systems to D–N, N–N, Robin–Robin, FETI, FETI-DP, BDD and BDDC. Track constraints, multipliers, saddle points, coarse spaces, spectra and condition numbers. Treat floating subdomains, rigid motions, pure Neumann compatibility and nullspaces explicitly before assuming local invertibility.

### F. Optimized Schwarz

Derive Fourier factors for Robin transmission with and without overlap. Optimize parameters for specified equations, boundary data and geometries. Compare continuous and discrete symbols, then extend to several subdomains.

### G. Inexact algorithms

Analyze approximate inverses, local solves, perturbed interface operators and subspace corrections. Derive residual bounds, error neighborhoods under fixed and varying errors, existence and uniqueness of approximate fixed points, solution bias, Lipschitz and Jacobian perturbation estimates and adaptive accuracy requirements.

### H. Scientific machine learning

Model learned responses from DeepONet, FNO and Transolver through approximation, stability, derivatives and consistency of boundary values, energy and traction. Study overlapping and nonoverlapping coupling with finite elements, multiple subdomains, relaxation, changes of mesh, sensitivities, Jacobian regularization and differentiable coupling. Derive training objectives from sufficient convergence conditions. Track mathematical hypotheses, computable certificates and experimental observations separately.

### I. Dependency graphs and discovery

Extract actual Lean references and maintain separate historical, conceptual and proof graphs. Provide node details, source, formulas, references, paths, filtering, search and export. Use checked results to formulate conjectures, seek counterexamples and construct proofs. Search for prior work and audit verified results before adding them to the graph.

## Acceptance criteria

The first milestone requires a reproducible build, a complete derivation from Schur elimination to an interface equation, a domain decomposition result, an extracted graph, an interactive site and CI. Long-term acceptance requires sources and status for every branch, complete proofs of the main claims and reproducible mathematical audits. There is no fixed completion date.

## Initial milestones and follow-up work · 2026-12-15

Each entry describes a specific case. Later classical results appear below.

| Track | Available at the initial milestone | Next test |
|---|---|---|
| Foundations and FEM | Uniqueness for bounded coercive weak problems, Galerkin orthogonality, Céa estimate and a P1 experiment | Prove well-posedness of the restricted form on closed spaces, then derive constrained positivity from element matrices. |
| Schur complement | Positive definite elimination, harmonic extension, minimum energy, reaction and balance | Introduce restriction and extension matrices, prove that assembly preserves semidefiniteness and characterize compatibility without a common definite block. |
| Overlap | One-dimensional affine transmission and corrections on two or finitely many spaces | Construct a stable decomposition on a one-dimensional mesh with explicit overlap dependence. Treat the XZ identity separately. |
| Nonoverlap | Fixed weights, matrix energy estimates, a threshold counterexample and assembly in shared coordinates | Resolve floating modes and nullspace constraints before general N–N, FETI, BDD and BDDC. |
| Optimized transmission | Minimax reflection on a scalar interval | Derive a Fourier symbol from an elliptic equation and distinguish a single reflection from a two-sided sweep. |
| Inexact and learned maps | Error bounds, local derivatives, cross-mode perturbations, true residuals, cached acceptance and a block positivity certificate | Verify the rational factorization in Lean, account for rounding and reduce exact diagnostic solves. |
| Acceleration | Scalar Aitken, one-column IQN and a multicolumn affine residual decomposition | Model discarded columns, column errors, QR roundoff and minimum singular values individually. |
| Sources and graphs | Separate bibliography, concepts, kernel references and module imports, with a testable offline site | Compare more primary sources, locate results at declaration level and audit edge directions. |
| Experiments | Fixed-grid two-dimensional scalar P1 problem, independent refit and four coupled runs | Vary loads, seeds and meshes. Measure true solve counts and wall time, then test on an authorized engineering case. |

## Classical priorities · 2026-12-15

Use the [historical guide](../References/Classical.md) and the [classical proof outlines](../Blueprint/Classic.md) to check scope. The applications and discrete branches remain on the roadmap.

| Order | Starting point | Next acceptance criterion |
|---|---|---|
| 1 | [Closed sums and cyclic projection limits](../Blueprint/ClassicalExtensions.md) and [the exact norm identity](../Blueprint/XZ.md) | The [concrete slow pair](../Blueprint/Slow.md) and [Step 3 correction](../Blueprint/Obstruction.md) now cover the dense proper case. Next pass to the orthogonal complement of a nonzero intersection and prove the sharp two-space angle factor for powers. Check the stronger inner-product version of slow convergence separately. |
| 2 | [Rectangular harmonic limits and sampled stopping](../Blueprint/ClassicalExtensions.md) | Construct the disk Poisson extension with positivity, normalization and boundary control. Reconstruct the disk-and-square example using the original geometry. |
| 3 | [Stable decompositions](../Blueprint/Many.md) and exact orthogonal corrections | Give a mesh-scale estimate with explicit overlap dependence. Prove an additive spectral bound and track coarse-space constants through a two-level example. |
| 4 | [Matrix transmission](../Blueprint/SharpDN.md) and optimal material weights | Formulate Steklov–Poincaré pairing and compatibility on a quotient in the presence of floating subdomains. Apply this to constrained N–N, FETI and BDDC. |
| 5 | [Exact tail costs](../Blueprint/XZ.md) | Compare the original inexact XZ identity with the exact version. Derive each local positivity assumption before changing the loss functional. |
| 6 | Recent estimates for truncated projection kernels | State disk kernel positivity and normalization precisely. Separate the entire disk from interior regions that depend on truncation order. Check published results first. |

Keep new FE–FE and FE–neural solver experiments deferred while filling the classical proof and source gaps. The existing fixed-grid experiment stays in the regression suite.
