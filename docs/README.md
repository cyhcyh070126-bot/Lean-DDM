# Guide to Lean-DDM

[Project overview](../README.md) · [Results](Results.md#what-is-proved) · [Experimental protocols](Results.md#numerical-experiments) · [Reproduction commands](Results.md#reproduce-the-results)

[Scalar BDDC weights](../References/Interfaces/Contrast.md) · [Bounded weights and peak displacement](../References/Interfaces/Bounded.md) · [Data and assembly](../References/Interfaces/scaling.py) · [Source comparison](../References/Interfaces/ScalingSources.md) · [Proof routes](Foundations.md)

| Directory | Contents | Starting point |
| --- | --- | --- |
| [DDM](../DDM/) | Core Lean modules | [Library imports](../DDM.lean) and [proof routes](Foundations.md) |
| [docs](./) | Mathematical arguments, figures and results | [Proof companion](Proofs.md), [derivations](Blueprint/) and [figure index](FIGURES.md) |
| [References](../References/) | Source passages and their formal counterparts | [Classical theory](../References/Classical.md) and [claim comparisons](../References/ClaimAudit.md) |
| [Supplements](../Supplements/) | Extended proofs and examples | [Proof paths](../Supplements/Atlas/Paths.md) |
| [Experiments](../Experiments/) | Numerical tests and data | [Protocols](../Experiments/README.md) and [tube equilibrium](TubeBalance.md) |
| [Verification](../Verification/) | Replay scripts, theorem statements and dependency records | [Checks](../Verification/README.md), [scripts](../Verification/Scripts/) and [statement table](../Verification/Proofs.csv) |
| [Visualization](../Visualization/) | Proof graphs, animations and print editions | [Interactive graph](../Visualization/README.md) and [figure checks](FigureAudit.md) |

The [scientific review](ScientificReview.md) describes the scope of the results. The [historical notes](Blueprint/Origins.md) trace the arguments to their sources. The [figure files](figures/) include the illustrations and data used on the front page.

## Learned reactions and physical equilibrium

[Accuracy of a learned solve](../References/Interfaces/Coupling/README.md) follows the interface balance from weak assembly to a stopping test. [Order along a force path](../References/Interfaces/Coupling/Path.md) determines when a single critical fraction exists. [One physical step](../References/Interfaces/Coupling/Correction.md) and [refreshing the reaction](../References/Interfaces/Coupling/Restart.md) give two ways to control the recovered displacement. The [nonlinear bar](../References/Interfaces/Coupling/Bar.md) illustrates the effects of acceleration and history.

[Measurement weights](../References/Interfaces/Coupling/Weights.md) concern a separate linear family in which the discrepancy can change at each exchange. [Figures and data](../References/Interfaces/Coupling/Data.md) · [Proof references](../References/Interfaces/ForceProofs.md) · [Source comparison](../References/Interfaces/Coupling/Reading.md)

## Measured reactions

[One reference solve after measuring a trace](ReactionReuse.md) · [Material catalogue](ReactionReuse.md#finite-catalogue-check) · [Optimal measurement](ReactionReuse.md#a-sharp-design-result-for-this-mesh) · [Refinement limit](ReactionReuse.md#under-mesh-refinement) · [Fixed reference iteration](../Supplements/Probes/Momentum.md)

[Proofs and counterexample](../Supplements/Probes/README.md) · [Source comparisons](../Supplements/Probes/Sources.md) · [Adaptive measurements](../Supplements/Probes/Adaptive.md) · [Single-query minimax theorem](../Supplements/Probes/OneQuery.lean) · [Nonmatching material change](../Experiments/ReactionBounds/README.md)

## Interface formulations

In the [interval problem](Foundations.md#1-interval--poisson-to-schwarz), overlapping subdomains exchange Dirichlet traces. In the [two-material problem](Foundations.md#5-two-materials--dirichletneumann), the interface carries a displacement and a reaction. The [first sweep](FIGURES.md#the-first-exchange) illustrates both iterations.

[Weighted interface products](../References/Interfaces/Switching.md) include a two-step return with stable fixed matrices. The companion studies treat [relaxation with feedback](../References/Interfaces/Vary.md) and [partially lost measurements in a tight frame](../References/Interfaces/Frame.md). The [reading paths](Foundations.md) trace each argument to the Lean declarations.

The [probe design study](../References/Interfaces/ProbeDesign.md) asks which displacement tests to run. Its [corner formula](../References/Interfaces/Corners.md) quantifies changes in the optimal tradeoff. The [six-probe example](../References/Interfaces/LinearStep.md) follows the resulting error through a linear iteration. See [stiffness constraints](../References/Interfaces/LinearStep.md#positive-semidefinite-reactions) for the minimax calculation and [signed errors](../References/Interfaces/NestedErrors.md) for the distinction between cancellation and separate decay.

| Topic | Reference |
| --- | --- |
| Theorem hypotheses | [Theorem guide](THEOREMS.md), [mathematical derivations](Blueprint/) and [Lean modules](../DDM/) |
| Field error from a trace update | [Stopping criteria](../README.md#when-can-schwarz-iteration-stop) and [numerical comparisons](FIGURES.md#convergence-and-stopping) |
| Inexact subdomain solves | [Experiments](../README.md#numerical-experiments), [learned fields and reactions](FIGURES.md#learned-fields-and-reactions) and [supplementary studies](../Supplements/) |
| Proof dependencies | [Root modules](Foundations.md#root-modules), [proof paths](../Supplements/Atlas/Paths.md) and [declaration dependencies](../Supplements/Atlas/dependencies.csv) |

## Evidence and provenance

- **Literature.** The [survey](LiteratureSurvey.md), [reference notes](REFERENCES.md) and [classical source index](../References/ClassicIndex.md) connect mathematical claims to published work.
- **Proofs.** The [core inventory](../Verification/TheoremInventory.json) and [core graph](../Verification/dependency_graph.json) cover the original modules. The [Atlas](../Supplements/Atlas/README.md#how-to-audit-a-claim) and [reaction chapter](../Supplements/Probes/README.md) together cover the supplementary proofs. The [graph specification](GRAPH_SPEC.md) distinguishes citations from Lean dependencies.
- **Figures.** The [figure index](FIGURES.md) links to data and plots. The [numerical scripts](../Experiments/Figures/README.md) and [visualization guide](../Visualization/README.md#reproduce-the-animations) explain how to rebuild them.
- **Verification.** Use the [reproduction instructions](../README.md#reproduce-the-results) and [verification records](../Verification/) to check an export.

## Project history

[Research log](PROGRESS.md) · [Roadmap](ROADMAP.md) · [Discovery notes](DISCOVERY.md)
