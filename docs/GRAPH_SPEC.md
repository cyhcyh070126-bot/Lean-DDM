# Graph and evidence conventions

The explorer separates four kinds of evidence. Only the third layer encodes formal prerequisites.

| File | Edge direction | Evidence |
|---|---|---|
| [Citation history](../References/history.json) | Cited work → citing work | Crossref reference position |
| [Conceptual route](Blueprint/concepts.json) | Suggested topic → next topic | Editorial reading notes |
| [Proof graph](../Verification/dependency_graph.json) | Required declaration → dependent declaration | Direct constants in Lean types and bodies |
| [Atlas](../Visualization/Website/atlas.svg) | Module imports and member leaves | Source imports and named kernel entries |

## Extraction and status

The [audit](../Verification/Scripts/Audit.lean) records direct references separately as `typeRefs` and `bodyRefs`. [Index construction](../Verification/Scripts/index.py) labels project edges `formal_type` or `formal_proof`. Recursive self-references are stored separately and omitted from topological sorting. The [GraphML export](../Visualization/Website/dependencies.graphml) includes them. Historical references need not be acyclic.

`kernel_checked` records successful compilation and an allowed axiom closure. Each [inventory record](../Verification/TheoremInventory.json) includes an identifier, title, module, kind, statement, hypotheses, formula where available, proof summary, source file, line, declaration, commit, verification log, axioms and immediate neighbors. A summary with `summary_scope = declaration` is specific to the named item. Other entries carry module-level context. A direct library use is checked against body constants. Unconfirmed theorem labels and dates stay null.

[Classical groups](Blueprint/classic.json) use local IDs separate from original theorem numbers and Lean names. Every named entry in a classical module must belong to exactly one group with an individual explanation, source correspondence and code link. The generated [mapping](../Verification/formalization.json) distinguishes definitions from theorems. Some entries are auxiliary steps derived locally. Their source identifies the context. The [bibliography generator](../Verification/Scripts/bibliography.py) builds the [index](../References/ClassicIndex.md) from the same records.

The historical layer uses a [reviewed lookup table](../References/aliases.json) for five identifiers. Each affected edge preserves the deposited string as `original_doi`. The [audit](../References/Identifiers.md) distinguishes the raw data from the normalized paper index. A [worklist](../References/Unlinked.md) collects the reference fields without DOIs.

## Counting edges

| Induced graph | Nodes | Distinct directed pairs |
|---|---:|---:|
| Full library | 1,051 | 2,945 |
| Named declarations | 643 | 2,132 |
| 32 classical modules, including helpers | 621 | 1,831 |
| Named classical declarations | 407 | 1,409 |

The full graph contains 2,793 body and 1,218 type references. Two references on the same endpoints count once in the pairs column. Twelve recursive references are excluded. The counts omit external constants, citations and transitive closure. Classical rows exclude edges to other modules.

[Regression checks](../Verification/Scripts/check_classical.py) reconstruct the full edge set including recursion, enforce group coverage and test 43 paths by traversing body references alone. The path expectations never add edges.

## Presentation and quality controls

The [offline explorer](../Visualization/Website/index.html) uses native JavaScript and SVG. It supports search, branch and edge filters, source and statement inspection, references, evidence levels, year selection and SVG export. Hiding helpers filters endpoints without manufacturing shortcuts. Highlighting uses reachability in the full graph.

Planned declarations, conjectures and open proof obligations stay in the [research inventory](THEOREMS.md). Document source locators, assumptions, review state and blockers before moving a claim into the verified set. Future schema work may distinguish further kinds of statements. [CI](../.github/workflows/check.yml) checks the pinned build, project axioms, replay, declaration inventory, fingerprints and offline outputs.
