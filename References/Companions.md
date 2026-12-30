# Proofs behind the interface and sampling tests

[Home](../README.md) · [Source passages](EditionNotes.md) · [Theorem index](ProofIndex.md) · [Theorems with locations](companion_theorems.csv) · [Direct project references](companion_edges.csv) · [Figures and data](Figures/README.md)

## Two different uses of a learned interface map

A solver designer can ask which Robin parameter works under a specified error budget. A reviewer can ask whether a collection of test inputs establishes that budget. These questions require different hypotheses.

- **Design.** In the [finite-band model](RobinBand.md) an exact return consists of two scalar reflections. With [unequal defects](ModeBudget.md), a common parameter exists if and only if the admissible intervals have a common point. Linear defects attain the worst factor.
- **Estimation.** The [probability theorem](PowerTests.md) concerns a fixed linear map. Large powers measure the long-run rate. The proof permits transient growth and dependence between observations of different powers.
- **Certification.** The [directional criterion](ProbeCoverage.md) characterizes when one finite probe set controls the norm of every bounded linear map on a real Hilbert space. This permits a linear map to be selected after sampling. The price is a geometric coverage hypothesis.
- **Stopping.** The [field test](FieldStop.md) asks how an increment controls the trace. The [spring-chain test](SchurAudit.md) asks how the residual controls an energy error for a specified stiffness. Neither calculation treats a trained map as exact.

## From a local equation to a full sweep

<p align="center"><a href="Figures/weighted_proof.svg"><picture><source media="(max-width: 680px)" srcset="../docs/figures/weighted-proof-mobile.svg"><img src="Figures/weighted_proof.svg" width="1080" alt="Selected dependencies for exact Schwarz convergence and failure at the endpoint of the tolerable residual range."></picture></a></p>

**Fig. 1.** The blue arrows follow the linear systems, the green arrows follow the two updates and the orange arrows lead to a stationary error. Each of the 21 arrows points from a theorem to a proof that uses it directly. The diagram selects 19 of the 25 [weighted Schwarz](WeightedSchwarz.md) theorems. The [index](ProofIndex.md#weightedrows) includes the other proofs and omitted references.

## What the proof terms use

The table groups 287 explicit theorems by file. The field and Schur modules contain 14, transmission and sampling 67, the nonlinear comparison 20, the parallel RAS analysis 41 and weighted Schwarz 25. The [mechanics chapters](../docs/Mechanics.md) add 120 theorems on shear equilibrium, assembly, static condensation and the choice of receiver. The graph on the landing page includes these declarations. There is no assumption that the proofs form a single chain.

| File | Theorems | Key statement and boundary |
|---|---:|---|
| [FieldStop](FieldStop.lean) | 6 | `total` combines a trace estimate, a reconstruction bound and Céa's inequality. The mass polynomial is an input. |
| [SchurCeiling](SchurCeiling.lean) | 8 | `feasible_iff` gives the strict penalty ceiling for an eight-spring chain. |
| [RobinBand](RobinBand.lean) | 17 | `return_max` and `minimizer_unique` start at the symbol of a screened Laplacian. `robust_possible` uses a common Lipschitz budget. |
| [ModeBudget](ModeBudget.lean) | 10 | `shared` allows a nonempty family of modes. `expansion` realizes the failure of the nominal choice. |
| [PowerMean](PowerMean.lean) | 7 | `softmax` combines the Gelfand limit with a ratio of Cesàro means. `complex` uses Mathlib's complex spectral-radius identity. |
| [DenseDraws](DenseDraws.lean) | 2 | `dense` uses independent draws with a uniform-in-time positive mass bound for each fixed open set. |
| [PowerProbe](PowerProbe.lean) | 7 | `exact_limit` uses density, while `net_bound` needs a known covering radius. |
| [PowerTest](PowerTest.lean) | 5 | `confidence` gives one joint event for terminal and weighted power estimates. The sample threshold may depend on the horizon. |
| [ProbeCaps](ProbeCaps.lean) | 8 | `exact_iff` combines the adjoint argument with a rank-one converse. `noisy` includes a uniform bound on measurement error. |
| [ProbeSets](ProbeSets.lean) | 4 | `simultaneous` constructs a measurable event supporting the bound for every bounded linear endomorphism. |
| [RestrictedNewton](RestrictedNewton.lean) | 7 | [Restricted iterates](RestrictedNewton.md) agree when the residual commutes with restriction, corrections exist and the reduced derivative is injective. |
| [NewtonDefect](NewtonDefect.lean) | 7 | `matching_iff` needs matching signed residuals. Point agreement alone fails. |
| [NewtonBudget](NewtonBudget.lean) | 6 | `sharp` gives a factor of two for equal tolerances. `invariant` propagates an error allowance. |
| [TwoPass](TwoPass.lean) | 8 | [One and two parallel updates](TwoPass.md) have different spectral bounds in finite dimensions. |
| [OptimalCut](OptimalCut.lean) | 23 | [Exact peak gain and all minimizing cuts](TwoPass.md#where-to-join-the-reconstructed-fields) for the first two parallel updates with exact local solves on a uniform grid. |
| [PoissonFour](PoissonFour.lean) | 10 | The four-site example attains both bounds. The product in the two-update estimate fails as a one-update bound. |
| [WeightedRows](WeightedRows.lean) | 4 | `scaling` obtains a positive weight from the comparison matrix. |
| [SchwarzPatch](SchwarzPatch.lean) | 5 | `unique` proves that a patch equation with prescribed exterior data is bijective. |
| [WeightedSweep](WeightedSweep.lean) | 3 | Row bounds yield both additive and successive sweep estimates. |
| [SchwarzRate](SchwarzRate.lean) | 4 | `parallel_limit` and `successive_limit` use a uniform residual allowance. |
| [HSchwarz](HSchwarz.lean) | 4 | [Both exact methods](WeightedSchwarz.md) converge in error coordinates for a real H-matrix. |
| [SchwarzEndpoint](SchwarzEndpoint.lean) | 5 | `sharp` shows that a non-strict residual threshold can permit stagnation. |
| [UnpairedRobin](UnpairedRobin.lean) | 7 | [Unmatched spectra](UnpairedRobin.md) can invalidate the default. `optimal` proves the minimax choice for a rectangular uncertainty set. |

For example, [`reliability`](PowerTest.lean) directly uses `DenseDraws.dense`, `PowerTest.open_good` and `PowerTest.horizon`. The last of these uses `PowerMean.power`, `PowerMean.softmax`, `PowerProbe.observed` and `PowerProbe.weighted`. In contrast, [`simultaneous`](ProbeSets.lean) directly uses `ProbeSets.all_hit` and `ProbeCaps.exact_iff`. One cannot substitute the first path for the second after choosing the map on the validation data.
| [Elasticity](Elasticity.lean) | 16 | The transpose preserves virtual work. Positive definiteness has a kernel test. |
| [Antiplane](Antiplane.lean) | 5 | Smooth shear fields on a rectangle give boundary and volume work. |
| [ConsistentLoad](ConsistentLoad.lean) | 5 | A linear edge load has two nodal moments. Density transfer includes both mass matrices. |
| [Triangle](Triangle.lean) | 7 | A free right triangle has a constant mode. |
| [LegMesh](LegMesh.lean) | 7 | Every difference component must reach a prescribed vertex. |
| [RigidPatch](RigidPatch.lean) | 7 | Two fixed points remove planar rigid motions on a connected affine patch. |
| [Triangulation](Triangulation.lean) | 4 | Sum the element contributions and test grounding. |
| [Strip](Strip.lean) | 9 | Assemble the four triangles and recover the interior pair. |
| [StripModes](StripModes.lean) | 9 | Evaluate both eigenmodes of the physical Schur matrix. |
| [ModeRange](ModeRange.lean) | 7 | Use the attained modal endpoints for both subdomains. |
| [StripTest](StripTest.lean) | 10 | Check the load, optimal step, endpoint and unstable mode. |
| [AxialShear](AxialShear.lean) | 7 | Verify the three-dimensional shear contraction. |
| [ReducedWork](ReducedWork.lean) | 5 | The work of the reaction differentiates the reduced potential. |
| [Receiver](Receiver.lean) | 8 | Exchange positive definite Dirichlet and Neumann operators. |
| [LayerOrder](LayerOrder.lean) | 9 | Reverse two layers, with arbitrary aspect ratio and contrast at least one. |
| [GlobalStrip](GlobalStrip.lean) | 5 | Determine the six free displacements from the sum of eight element works. |

## How to check the counts

The [field](field_graph.csv), [chain](schur_graph.csv), [model](model_graph.csv), [Newton](newton_graph.csv), [parallel RAS](parallel_graph.csv), [optimal cut](cut_graph.csv), [weighted Schwarz](weighted_graph.csv) and [finite element mechanics](elasticity_graph.csv) exports contain 629 namespace declarations, including definitions and generated helpers. Each records constants in the type and body separately. The [edge file](companion_edges.csv) takes the union of those two sets for each dependent declaration, exposing both flags. It contains 1,964 internal references, 221 references to atlas declarations and five uses of generated equations (four of `DDM.Modes.reflect.eq_1` and one of `DDM.SharpDN.update.eq_1`). The atlas has no row for these equations. Removing them and one recursive self-reference leaves 2,184 links in the [combined graph](../Visualization/README.md#reading-the-graph). Mathlib and Lean inputs remain in the eight raw exports. No citation is inferred from a Lean edge.

Run from the project root after [installing the pinned dependencies](../Verification/README.md). The first script checks source locations against the committed exports. The next seven compile and replay the companions. The final two check the rational shear assembly and the spring calculation.

```sh
python References/check_review.py
lake env python References/check_field.py
lake env python References/check_schur.py
lake env python References/check_models.py
lake env python References/check_newton.py
lake env python References/check_parallel.py
lake env python References/check_weighted.py
lake env python References/check_elasticity.py
python References/strip_test.py
python References/check_chain.py
```

`check_review.py --pdf-map FILE` optionally accepts a JSON object mapping each [edition key](editions.csv) to a local file. The articles are not redistributed. Passing the checks says nothing about priority, the completeness of the literature search or whether a particular data set meets a theorem's assumptions.
