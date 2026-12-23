# Scope of the Lean proofs

The [module index](ModuleIndex.csv) lists 218 units, including 142 Lean files and 76 Lean blocks extracted from Markdown. The table below identifies representative conclusions and the hypotheses that still need a proof in concrete problems. An open entry describes a gap in this repository. It makes no claim about priority or the state of the literature.

## From the differential equation to the iteration

| Problem | Result in Lean | Remaining step |
| --- | --- | --- |
| Harmonic extension | [Existence and uniqueness on a rectangle](../DDM/Dirichlet.lean#L85) with compatible edge data | Construct trace and extension operators on a specified class of Lipschitz subdomains with bounds in the norms used for transmission. |
| Variational formulation | [Weak solution, Galerkin approximation and Céa estimate](../DDM/Projection.lean#L20) under the Hilbert space hypotheses | Derive coercivity and approximation constants for an actual mesh family. For elasticity, specify rigid modes and the boundary conditions needed for Korn's inequality. |
| Static condensation | [Energy minimization](../DDM/Schur.lean#L52) and [equivalence of block and condensed equations](../DDM/Schur.lean#L101) in the positive definite setting | Treat a floating subdomain with a nontrivial null space. Prove compatibility of the load, uniqueness modulo the kernel and invariance of the assembled correction. |
| Alternating Schwarz | [Trace estimate](../DDM/Schwarz.lean#L51) and [uniform convergence](../DDM/Schwarz.lean#L116) in the interval model. A [thin overlap example](../DDM/Thin.lean#L89) tests stopping on a family of rectangles. | Derive a bound across changing overlaps and meshes from the geometry. Convergence for each fixed geometry alone gives no common contraction factor. |
| Additive and multiplicative corrections | [Parallel](../DDM/Many.lean#L61) and [sequential](../DDM/Many.lean#L160) estimates use a stable splitting. The [Xu–Zikatanov identity](../DDM/XZ.lean#L333) treats a list of exact orthogonal projections with total range. | Construct a coarse interpolant and bound the splitting energy and local interaction count independently of refinement. For inexact corrections derive a new loss identity under stated local positivity assumptions. |
| Variable sweeps | [Common bound](../Supplements/Atlas/VariableSweep.lean#L34) for a family of projection products | Estimate the cost uniformly over an admissible family of actual subdomain schedules. |
| Parallel Schwarz reconstruction | [Optimal cut](../References/Columns/ColumnCut.lean#L921), [attainment for ordered responses](../References/Columns/ColumnCut.lean#L1099) and [inexact losses](../References/Columns/ColumnCut.lean#L1148) with an integer movement budget | The [path-based solve](../References/Columns/ColumnCut.lean#L1364) now supplies monotonicity and trace support. Instantiate its stencil hypotheses from a concrete two-dimensional assembly. The [rational checks](../References/Columns/Corridor.md) cover particular grids and radii. The cut selects the reported field after the updates. It does not move the exchange boundaries. |

## Grounding a discrete patch

[Comparison](../References/Columns/ColumnCut.lean#L238) already holds for a [network](../References/Columns/ColumnCut.lean#L225) with a rank certificate. [Solvability](../References/Columns/ColumnCut.lean#L386) also uses the continuity, zero reaction at zero and load bounds in its statement. The following argument explains how to construct the certificate from a stencil. The [path and rank equivalence](../References/Columns/ColumnCut.lean#L1248), [comparison criterion](../References/Columns/ColumnCut.lean#L1325) and [bijectivity criterion](../References/Columns/ColumnCut.lean#L1315) are proved in Lean. The concrete stencil data below are checked separately.

Consider a finite directed graph with $w_{ij}\ge 0$ and $d_i\ge 0$. For the linear operator

```math
(Au)_i=d_i u_i+\sum_j w_{ij}(u_i-u_j),
```

the following conditions are equivalent.

1. Each vertex can reach a vertex with $d_i>0$ along directed edges of positive weight. A path of length zero is allowed.
2. Every vertex admits a natural number rank such that a vertex with $d_i=0$ has a positive outgoing edge to a vertex of strictly smaller rank.
3. For all fields $u,v$, the inequality $Au\le Av$ implies $u\le v$ componentwise.

For the first implication, use the shortest path length to the set of pinned vertices. Any first edge of a shortest nonempty path decreases this length by one. For the second, suppose $Au\le Av$ but $u-v$ has a positive maximum. Choose a maximizer of smallest rank. Either its diagonal term is positive or a positive outgoing edge has strictly positive difference. The other terms are nonnegative. This contradicts $Au\le Av$.

Conversely, let $U$ be the set of vertices that cannot reach a pin. No positive edge leaves $U$. The indicator of $U$ has zero residual on $U$ and nonpositive residual outside it. Comparison with zero forces $U$ to be empty. For the converse from bijectivity, solve $Ax=1$. At a vertex minimizing $x$ over a nonempty unreachable set, every difference in the row is nonpositive and the diagonal leak is zero. The row cannot equal one. The Lean proof uses this last argument and finite-dimensional injectivity to connect all three conditions to bijectivity. This last implication concerns the linear operator. A strictly increasing local reaction can restore comparison even without a pin.

**Grid check.** For each of the two [patch stencils](../References/Columns/verify.py#L26), 38 of 108 active vertices have positive pin weight. The largest distance to this set is four. The remaining 27 sites of the common grid have independent unit diagonal equations in the padded representation. The following code reproduces the active counts and verifies the exchange mass bound with rational weights. Run it from the repository root.

```python
from References.Columns.verify import sites, stencil, a, b

for left, wall in [(True, a), (False, b)]:
    nodes = set(sites(left))
    edges = {i: dict(stencil(*i)) for i in nodes}
    rank = {}
    for i, row in edges.items():
        assert all(w > 0 for w in row.values())
        pin = sum(w for j, w in row.items() if j not in nodes)
        load = sum(w for j, w in row.items() if j[0] == wall)
        assert 0 <= load <= pin
        if pin > 0:
            rank[i] = 0
    while len(rank) < len(nodes):
        step = {i: 1 + min(rank[j] for j in edges[i] if j in rank)
                for i in nodes - rank.keys() if rank.keys() & edges[i].keys()}
        assert step
        rank.update(step)
    print(wall, len(rank), list(rank.values()).count(0), max(rank.values()))
```

This check does not certify the floating-point solver. To obtain an end-to-end Lean proof, construct the two networks from the stencils, including padding, and supply the [Dirichlet data](../References/Columns/ColumnCut.lean#L435). The resulting [order](../References/Columns/ColumnCut.lean#L275) and [trace support](../References/Columns/ColumnCut.lean#L282) properties are inputs to the [finite-horizon theorem](../References/Columns/ColumnCut.lean#L1099).

## Interface solvers

| Problem | Result in Lean | Remaining step |
| --- | --- | --- |
| Dirichlet–Neumann | [Optimal scalar relaxation](../DDM/SharpDN.lean#L160) for a positive definite Neumann block, a positive semidefinite Dirichlet block and specified spectral endpoints | Bound those endpoints uniformly for a family of coefficient jumps and partitions. |
| Neumann–Neumann and dual corrections | [Equality of two scalar error updates](../DDM/Dual.lean#L82) at a cut in an interval | Construct quotient spaces for floating Neumann problems and check the projection hypotheses in a multi-interface assembly. |
| BDDC and FETI-DP | [Eigenvalue bounds](../References/Interfaces/DualPrimal.lean#L154), [common norm](../References/Interfaces/DualPrimal.lean#L390), [nonunit root multiplicities](../References/Interfaces/DualPrimal.lean#L311) and [unit balance](../References/Interfaces/DualPrimal.lean#L318) for complementary maps | Derive the averaging bound for a mesh family. Treat redundant multipliers and the quotient by the null space separately. |
| Optimized Schwarz | [Minimax factor](../References/RobinBand.lean#L78) and [robust band](../References/RobinBand.lean#L172) for the specified Robin response | Derive the admissible spectral band from a given mesh, geometry and transmission operator. |
| Nonmatching traces | [Preservation of virtual work](../Supplements/Interfaces/README.md?plain=1#L799) characterizes the adjoint transfer | Prove a mesh-independent lower stability bound for a specified mortar space and mesh pairing. Work preservation permits a rank-deficient transfer. |
| Stopping and field error | [Reconstructed energy error](../Supplements/SolverBridge/FieldsDN.lean#L49) and [affine element mass calculation](../References/FieldStop.lean#L44) | Bound the discretization error relative to the continuous solution separately from algebraic error. |
| Nonlinear response | [Nonlinear solve](../Supplements/Atlas/NonlinearLift.lean#L261) with control on the material response and the maps into and out of the strain variables | Derive a region of validity for a chosen finite-strain law and prove that the iterates stay there. Loss of coercivity requires a separate analysis. |
| Learned predictions and acceleration | [Windowed search](../Supplements/SolverBridge/WindowDN.lean#L41) with admissibility checks and [fixed-mesh reaction tests](../README.md#learned-and-exact-reactions-on-the-same-mesh) | Prove error or derivative bounds on a specified input set for a trained operator. A successful test on one mesh gives no generalization guarantee and does not establish convergence of an unsafeguarded quasi-Newton iteration. |

## A route to the dual and primal interface estimates

1. The [energy-space proof](../References/Interfaces/README.md) starts with the finite-dimensional left-inverse estimate in Mandel and Sousedík, [Lemma 4.1 and Theorems 4.1–4.2](https://arxiv.org/pdf/0708.4031v1#page=6). At the unit root the signed multiplicity difference equals the signed dimension difference. The example with three copies explains the need to check the ordering of dimensions.
2. Distinguish the implementations in Mandel, Sousedík and Dohrmann, [Theorems 14–15](https://arxiv.org/pdf/0712.3977v2#page=11). Matching spectra across implementations and bounding the averaging operator over a mesh family are separate problems.
3. For a geometric application, check the subobject constraints and averaging hypotheses of [BDDC-SO, Theorem 3](https://arxiv.org/pdf/2001.07289v1#page=4) before transferring any condition number bound to a new partition.

The first step is proved for the abstract energy formulation. The implementation and mesh estimates in steps two and three remain open in this repository.

## Reading the counts

Run `python Scripts/check_scope.py` to compare the index against the joint graph, source locations and exported axiom lists. Each row assigns direct references to the module containing the user of the prerequisite. Internal references stay within that module. Incoming references come from other modules. The sum counts distinct ordered declaration pairs, excluding self references.

The graph contains 5,920 declarations and 24,390 direct references. Of 2,619 records with proof locations, 2,605 are explicit theorems, 13 are projections and one is an instance. The graph includes definitions and generated declarations. Counts measure coverage of the source inventory, not the fraction of domain decomposition theory established.

The scope check reads the stored exports. For independent checking use the [replay instructions](../README.md#reproduce-the-results) and the [column proofs](../References/Columns/Proofs.md). A successful replay checks the statements with their hypotheses. The two tables explain where an application still has to supply those hypotheses.
