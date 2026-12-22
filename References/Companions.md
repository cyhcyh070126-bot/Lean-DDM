# Proofs behind the interface and sampling tests

[Home](../README.md) · [Source passages](EditionNotes.md) · [Theorems with locations](companion_theorems.csv) · [Direct project references](companion_edges.csv) · [Figures and data](Figures/README.md)

## Two different uses of a learned interface map

A solver designer can ask which Robin parameter works under a specified error budget. A reviewer can ask whether a collection of test inputs establishes that budget. These questions require different hypotheses.

- **Design.** In the [finite-band model](RobinBand.md) an exact return consists of two scalar reflections. With [unequal defects](ModeBudget.md), a common parameter exists if and only if the admissible intervals have a common point. Linear defects attain the worst factor.
- **Estimation.** The [probability theorem](PowerTests.md) concerns a fixed linear map. Large powers measure the long-run rate. The proof permits transient growth and dependence between observations of different powers.
- **Certification.** The [directional criterion](ProbeCoverage.md) characterizes when one finite probe set controls the norm of every bounded linear map on a real Hilbert space. This permits a linear map to be selected after sampling. The price is a geometric coverage hypothesis.
- **Stopping.** The [field test](FieldStop.md) asks how an increment controls the trace. The [spring-chain test](SchurAudit.md) asks how the residual controls an energy error for a specified stiffness. Neither calculation treats a trained map as exact.

## What the proof terms use

The following table groups 74 explicit theorems by file. The two earlier companions account for 14 of them. The remaining eight modules add 60. Counts are separate from the release graph on the landing page. There is no assumption that the proofs form a single chain.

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

For example, [`reliability`](PowerTest.lean) directly uses `DenseDraws.dense`, `PowerTest.open_good` and `PowerTest.horizon`. The last of these uses `PowerMean.power`, `PowerMean.softmax`, `PowerProbe.observed` and `PowerProbe.weighted`. In contrast, [`simultaneous`](ProbeSets.lean) directly uses `ProbeSets.all_hit` and `ProbeCaps.exact_iff`. One cannot substitute the first path for the second after choosing the map on the validation data.

## How to check the counts

The [field](field_graph.csv), [chain](schur_graph.csv) and [model](model_graph.csv) exports contain 128 namespace declarations, including definitions and generated helpers. Each records constants in the type and body separately. The [edge file](companion_edges.csv) takes the union of those two sets for each dependent declaration, exposing both flags. It contains 341 internal references, 79 references to atlas declarations and four uses of the generated equation `DDM.Modes.reflect.eq_1`. That equation is recorded separately because it lacks a standalone row in the atlas. Mathlib and core Lean constants are retained in the three raw exports. No citation is inferred from a Lean edge.

Run from the project root after [installing the pinned dependencies](../Verification/README.md). The first script checks source locations against the committed exports. The next three compile and replay the companions. The last checks the stiffness calculation.

```sh
python References/check_review.py
lake env python References/check_field.py
lake env python References/check_schur.py
lake env python References/check_models.py
python References/check_chain.py
```

`check_review.py --pdf-map FILE` optionally accepts a JSON object mapping each [edition key](editions.csv) to a local file. The articles are not redistributed. Passing the checks says nothing about priority, the completeness of the literature search or whether a particular data set meets a theorem's assumptions.
