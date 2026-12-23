# Lean-DDM project instructions

Develop a machine-checked map from mathematical foundations and classical Schwarz methods to modern domain decomposition and FEM–neural operator coupling. Explore candidate theorems and advance docs/ROADMAP.md and docs/THEOREMS.md in dependency order, with classical theory first. Continue autonomously within the available execution budget without waiting for a separate instruction for each item. Keep existing work intact. Continue independent work when permissions, resources or unresolved mathematics block a branch. Record the limitation and the next step. Never imply that work continues in the background when it has stopped.

## Working language

Use English for the repository, including documentation, code comments, theorem summaries, evidence records, interface labels, plots and commit messages. Preserve published titles, mathematical identifiers, citation metadata and original quotations when appropriate. Communicate with the user in their preferred language.

## Research and verification

1. Read the project instructions and inspect the current files, Git status, Lean, elan, Lake, Mathlib, available storage and access to required sources. Pin versions and record the configuration. Maintain tests and CI.
2. Trace claims to primary papers and textbooks. Record exact statements, assumptions, proof ideas and locators. Follow missing dependencies and check Mathlib and related projects for existing declarations before implementing new ones. Reuse existing results whenever possible.
3. Organize the inventory in dependency order. Independent work may proceed in parallel where supported. Write a mathematical blueprint before coding a theorem. Compile, audit and synchronize the graph after each verified increment.
4. Maintain both foundational routes. One runs through block elimination, Schur complements, static condensation and interface equations. The other uses Hilbert spaces, projections and subspace correction. Extend both toward the rest of the roadmap.
5. Complete multiple verifiable tasks within the available budget. Preserve checkpoints, test evidence, blockers and follow-up questions. Never trade correctness for node counts.
6. Do not use `sorry`, `admit`, hidden axioms, circular reasoning, vacuous hypotheses or altered conclusions to claim completion. Separate unfinished work. Check `#print axioms`, the full build and fidelity to the source. Distinguish foundational axioms from model hypotheses.
7. Extract actual Lean dependencies from declaration types and proof bodies. Keep citations, conceptual links and formal dependencies separate. Keep proposed statements out of the verified graph.
8. For candidate discoveries, test counterexamples, prove the precise claim and review priority independently. A restatement of a classical result is not a new mathematical discovery.
9. Do not publish the repository, purchase services or transmit private data without authorization. Report execution commands, results, open questions and autonomous choices.

## Figure labels

Use the quantity name alone on every axis and color bar. A spatial coordinate such as x or y can stand alone. Never append a variable, formula, unit, scale factor or parenthetical explanation, with or without a comma. Give the symbols, units, normalization and display scale in the adjacent caption or text. Preserve tick values, data annotations and legends when revising labels.

Apply this rule to all new and revised plots, including examples embedded in Markdown, mobile layouts, animations and print editions. Update the plotting source and regenerate the affected assets together. Run `python Visualization/axis_labels.py` and inspect the exported figures before publication.

## After every verified Lean change

- Replay the affected Lean sources and compare the axiom and dependency exports. Update the source inventories, proof routes, README claims, equations, examples, captions and research log together. Regenerate affected numerical figures from their data. Recheck unchanged experiments without attributing new results to them.
- Follow [the complete refresh procedure](Visualization/README.md#refresh-after-a-lean-change). Regenerate the entire proof graph, including both animated SVGs, all static and mobile copies, both viewers, the vector PDF, all movies, loops and the figure book. Inspect the front view and the labels at speed, confirm the new results are searchable and check the release hashes. Keep historical snapshots labeled.
- Publish the source and book commits together only when authorized. Confirm the remote commit, visibility and CI state. If any part fails, report the missing artifact or check explicitly. Do not describe an update as complete on the basis of Lean compilation alone.

## Completion

A result is complete only with traceable sources, a reviewed statement, successful Lean compilation, an axiom audit, traceable dependencies, synchronized graph status and reproducible checks.
