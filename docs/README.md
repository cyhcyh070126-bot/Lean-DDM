# Reading Lean-DDM

[Detailed mathematical results](Results.md#what-is-proved) · [Experimental protocols](Results.md#numerical-experiments) · [Reproduction commands](Results.md#reproduce-the-results)

[Home](../README.md) · [Scientific review](ScientificReview.md) · [Derivations and sources](../Blueprint/Origins.md) · [Tube equilibrium check](TubeBalance.md) · [Theorem statements](../Verification/Proofs.csv) · [Proof companion](../Proofs.md) · [Figures and data](FIGURES.md) · [Figure checks](FigureAudit.md) · [Interactive graph](../Visualization/README.md)

## Measured reactions

[One reference solve after measuring a trace](ReactionReuse.md) · [Material catalogue](ReactionReuse.md#finite-catalogue-check) · [Optimal measurement](ReactionReuse.md#a-sharp-design-result-for-this-mesh) · [Refinement limit](ReactionReuse.md#under-mesh-refinement) · [Fixed reference iteration](../Supplements/Probes/Momentum.md)

[Proofs and counterexample](../Supplements/Probes/README.md) · [Source comparisons](../Supplements/Probes/Sources.md) · [Adaptive measurements](../Supplements/Probes/Adaptive.md) · [Single-query minimax theorem](../Supplements/Probes/OneQuery.lean) · [Nonmatching material change](../Experiments/ReactionBounds/README.md)

## From a boundary value problem to an iteration

Start with the [interval problem](Foundations.md#1-interval--poisson-to-schwarz). Two overlapping subdomains exchange Dirichlet data. Follow the [two-material example](Foundations.md#5-two-materials--dirichletneumann) to see how exchanging a displacement and a reaction changes the iteration. The [first exchange](FIGURES.md#the-first-exchange) shows both constructions.

| Question | Where to look |
| --- | --- |
| Which assumptions does a result need? | [Theorem guide](THEOREMS.md), [mathematical derivations](../Blueprint/) and [Lean modules](../DDM/) |
| What does a small update tell us about the field? | [Stopping criteria](../README.md#when-can-schwarz-iteration-stop) and [numerical comparisons](FIGURES.md#convergence-and-stopping) |
| What changes with an approximate local solve? | [Experiments](../README.md#numerical-experiments), [learned fields and reactions](FIGURES.md#learned-fields-and-reactions) and [supplementary studies](../Supplements/) |
| Which proof uses this result? | [Root modules](Foundations.md#root-modules), [proof paths](../Supplements/Atlas/Paths.md) and [declaration dependencies](../Supplements/Atlas/dependencies.csv) |

## Evidence and provenance

- **Literature.** The [survey](LiteratureSurvey.md), [reference notes](REFERENCES.md) and [classical source index](../References/ClassicIndex.md) connect mathematical claims to published work.
- **Proofs.** The [core inventory](../Verification/TheoremInventory.json) and [core graph](../Verification/dependency_graph.json) cover the original modules. The [Atlas](../Supplements/Atlas/README.md#how-to-audit-a-claim) and [reaction chapter](../Supplements/Probes/README.md) together cover the supplementary proofs. The [graph specification](GRAPH_SPEC.md) distinguishes citations from Lean dependencies.
- **Figures.** The [figure index](FIGURES.md) links to data and plots. The [numerical scripts](../Experiments/Figures/README.md) and [visualization guide](../Visualization/README.md#reproduce-the-animations) explain how to rebuild them.
- **Verification.** Use the [reproduction instructions](../README.md#reproduce-the-results) and [verification records](../Verification/) to check an export.

## Project history

[Research log](PROGRESS.md) · [Roadmap](ROADMAP.md) · [Discovery notes](DISCOVERY.md) · [Project instructions](../AGENTS.md)
