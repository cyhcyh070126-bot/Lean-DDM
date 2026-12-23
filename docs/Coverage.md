# Scope of the Lean proofs

The [module index](ModuleIndex.csv) lists 217 units, including 141 Lean files and 76 Lean blocks extracted from Markdown. The table below identifies representative conclusions and the hypotheses that still need a proof in concrete problems. An open entry describes a gap in this repository. It makes no claim about priority or the state of the literature.

## From the differential equation to the iteration

| Problem | Result in Lean | Remaining step |
| --- | --- | --- |
| Harmonic extension | [Existence and uniqueness on a rectangle](../DDM/Dirichlet.lean#L85) with compatible edge data | Construct trace and extension operators on a specified class of Lipschitz subdomains with bounds in the norms used for transmission. |
| Variational formulation | [Weak solution, Galerkin approximation and Céa estimate](../DDM/Projection.lean#L20) under the Hilbert space hypotheses | Derive coercivity and approximation constants for an actual mesh family. For elasticity, specify rigid modes and the boundary conditions needed for Korn's inequality. |
| Static condensation | [Energy minimization](../DDM/Schur.lean#L52) and [equivalence of block and condensed equations](../DDM/Schur.lean#L101) in the positive definite setting | Treat a floating subdomain with a nontrivial null space. Prove compatibility of the load, uniqueness modulo the kernel and invariance of the assembled correction. |
| Alternating Schwarz | [Trace estimate](../DDM/Schwarz.lean#L51) and [uniform convergence](../DDM/Schwarz.lean#L116) in the interval model. A [thin overlap example](../DDM/Thin.lean#L89) tests stopping on a family of rectangles. | Derive a bound across changing overlaps and meshes from the geometry. Convergence for each fixed geometry alone gives no common contraction factor. |
| Additive and multiplicative corrections | [Parallel](../DDM/Many.lean#L61) and [sequential](../DDM/Many.lean#L160) estimates use a stable splitting. The [Xu–Zikatanov identity](../DDM/XZ.lean#L333) treats a list of exact orthogonal projections with total range. | Construct a coarse interpolant and bound the splitting energy and local interaction count independently of refinement. For inexact corrections derive a new loss identity under stated local positivity assumptions. |
| Variable sweeps | [Common bound](../Supplements/Atlas/VariableSweep.lean#L34) for a family of projection products | Estimate the cost uniformly over an admissible family of actual subdomain schedules. |
| Parallel Schwarz reconstruction | [Optimal cut](../References/Columns/ColumnCut.lean#L921), [attainment for ordered responses](../References/Columns/ColumnCut.lean#L1099) and [inexact losses](../References/Columns/ColumnCut.lean#L1148) with an integer movement budget | Prove the response assumptions directly from an assembled two-dimensional discretization. The [rational checks](../References/Columns/Corridor.md) cover particular grids and radii. The cut selects the reported field after the updates. It does not move the exchange boundaries. |

## Interface solvers

| Problem | Result in Lean | Remaining step |
| --- | --- | --- |
| Dirichlet–Neumann | [Optimal scalar relaxation](../DDM/SharpDN.lean#L160) for a positive definite Neumann block, a positive semidefinite Dirichlet block and specified spectral endpoints | Bound those endpoints uniformly for a family of coefficient jumps and partitions. |
| Neumann–Neumann and dual corrections | [Equality of two scalar error updates](../DDM/Dual.lean#L82) at a cut in an interval | Identify the constrained spaces and prove the matrix spectral correspondence for BDDC and FETI-DP with multiple interfaces. |
| Optimized Schwarz | [Minimax factor](../References/RobinBand.lean#L78) and [robust band](../References/RobinBand.lean#L172) for the specified Robin response | Derive the admissible spectral band from a given mesh, geometry and transmission operator. |
| Nonmatching traces | [Preservation of virtual work](../Supplements/Interfaces/README.md?plain=1#L799) characterizes the adjoint transfer | Prove a mesh-independent lower stability bound for a specified mortar space and mesh pairing. Work preservation permits a rank-deficient transfer. |
| Stopping and field error | [Reconstructed energy error](../Supplements/SolverBridge/FieldsDN.lean#L49) and [affine element mass calculation](../References/FieldStop.lean#L44) | Bound the discretization error relative to the continuous solution separately from algebraic error. |
| Nonlinear response | [Nonlinear solve](../Supplements/Atlas/NonlinearLift.lean#L261) with control on the material response and the maps into and out of the strain variables | Derive a region of validity for a chosen finite-strain law and prove that the iterates stay there. Loss of coercivity requires a separate analysis. |
| Learned predictions and acceleration | [Windowed search](../Supplements/SolverBridge/WindowDN.lean#L41) with admissibility checks and [fixed-mesh reaction tests](../README.md#learned-and-exact-reactions-on-the-same-mesh) | Prove error or derivative bounds on a specified input set for a trained operator. A successful test on one mesh gives no generalization guarantee and does not establish convergence of an unsafeguarded quasi-Newton iteration. |

## A route to the dual and primal interface estimates

1. Start with the finite-dimensional left-inverse estimate in Mandel and Sousedík, [Lemma 4.1 and Theorems 4.1–4.2](https://arxiv.org/pdf/0708.4031v1#page=6). Derive the lower eigenvalue bound and the upper energy norm bound. Under their assumptions (3)–(7), compare the non-unit eigenvalues with multiplicities. Track the eigenspace at one separately.
2. Distinguish the implementations in Mandel, Sousedík and Dohrmann, [Theorems 14–15](https://arxiv.org/pdf/0712.3977v2#page=11). Matching spectra across implementations and bounding the averaging operator over a mesh family are separate problems.
3. For a geometric application, check the subobject constraints and averaging hypotheses of [BDDC-SO, Theorem 3](https://arxiv.org/pdf/2001.07289v1#page=4) before transferring any condition number bound to a new partition.

These are proof targets. The scalar identity in the table establishes none of the three spectral comparisons.

## Reading the counts

Run `python Scripts/check_scope.py` to compare the index against the joint graph, source locations and exported axiom lists. Each row assigns direct references to the module containing the user of the prerequisite. Internal references stay within that module. Incoming references come from other modules. The sum counts distinct ordered declaration pairs, excluding self references.

The graph contains 5,787 declarations and 23,899 direct references. Of 2,576 records with proof locations, 2,562 are explicit theorems, 13 are projections and one is an instance. The graph includes definitions and generated declarations. Counts measure coverage of the source inventory, not the fraction of domain decomposition theory established.

The scope check reads the stored exports. For independent checking use the [replay instructions](../README.md#reproduce-the-results) and the [column proofs](../References/Columns/Proofs.md). A successful replay checks the statements with their hypotheses. The two tables explain where an application still has to supply those hypotheses.
