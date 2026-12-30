# Build, audit, replay and regenerate

[Verification scripts](Scripts/) · [Theorem statements](Proofs.csv) · [Proof paths](ProofPaths.md) · [Repository guide](../docs/README.md)

## Reproduce the shear problem

Start with the [mixed boundary conditions](../docs/Mechanics.md). After `lake build`, run the following commands from the repository root.

```sh
lake env python References/check_elasticity.py
python References/strip_test.py
```

The first command compiles and replays the sixteen mechanics modules, including the test against the six unconstrained displacement equations. The second evaluates the [layer and load data](../References/Elasticity.md) using rational arithmetic. The three [strip figures](../Visualization/strip_figures.py) use those data.

## Compare two response operators

The [comparison checks](../References/Interfaces/check_force.py) require direct proof references from the finite-stop theorem to both extremizers. Run `python References/Interfaces/Coupling/comparison.py` to check the example independently.

## Reproduce the interface accuracy tests

From the root of a checkout with the pinned Lean toolchain and Mathlib, run

```sh
lake env python References/Interfaces/replay.py
lake env python References/Interfaces/check_force.py
python -m pip install -r References/Interfaces/Coupling/requirements.txt
python References/Interfaces/Coupling/reproduce.py
```

The Lean checks compare the [weighted-product](../References/Interfaces/Proofs.md) and [nonlinear solver](../References/Interfaces/ForceProofs.md) exports with the declarations, axiom sets and direct dependencies. The numerical check requires Python 3.12 or 3.13. It reassembles the small test problems, compares the stored histories and uses ball arithmetic on the frozen maps. See [Computations and evidence](../References/Interfaces/Coupling/Data.md) for the division between real-number implications in Lean, numerical enclosures and timing measurements.

## Check the transmission and sampling arguments

The [companion register](../References/Companions.md) explains the direct references, including generated names. Run `python References/check_review.py` to check all 23 source files against the seven exports. Run `lake env python References/check_models.py` after the pinned cache and build to compile and replay the nine transmission and sampling modules. Run `lake env python References/check_newton.py` for the three nonlinear modules and `lake env python References/check_parallel.py` for the RAS analysis, including the [integer cut theorem](../References/OptimalCut.lean#L212). Run `lake env python References/check_weighted.py` to replay the [weighted Schwarz proof](../References/WeightedSchwarz.md). Use `python References/Archive/check.py` to compare both versions of the historical bibliography. Run `python References/check_paths.py` for the [proof index](../References/ProofIndex.md). The [edition table](../References/editions.csv) is checked independently of the Lean graph. For the [eighteen analytical panels](../References/Figures/README.md) use `python References/Figures/check.py` with pdfplumber 0.11.9.

[Home](../README.md) · [Source snapshot](snapshot.json) · [Build log](build.txt) · [Replay log](replay.txt) · [Workflow](../.github/workflows/check.yml)

## Check the literature and stopping calculation

The [source audit](../References/ClaimAudit.md) matches both exports to their actual source lines. Run `python References/check_passages.py` from the root. With the pinned core built, run `lake env python References/check_field.py` to elaborate [the stopping calculation](../References/FieldStop.lean) and check its [separate direct dependencies](../References/field_graph.csv). For the [Schur extension](../References/SchurAudit.md), use `python References/check_schur_notes.py` and `lake env python References/check_schur.py`. Both exports feed the joint graph. The parallel replay also checks [the grid extension](../References/Columns/replay.py). Follow the [graph and figure refresh](../Visualization/README.md#refresh-after-a-lean-change) after each verified change.

## Rebuild the 193 Atlas and reaction modules

These two layers account for 193 of the 219 modules in the graph. The other 26 come from 23 companion files and the chapters on [column cuts](../References/Columns/Proofs.md), [interface spectra](../References/Interfaces/Proofs.md) and [nonlinear force corrections](../References/Interfaces/ForceProofs.md). Run the [complete sequence](../README.md#lean-and-the-proof-graph) to cover all six groups. In a full Git checkout, `python Visualization/source_revision.py` checks the two offline viewers against the actual files at the linked commit.

[Scientific review](../docs/ScientificReview.md) · [Statement register](Proofs.csv) · [Check the 76 derivation records](../docs/Blueprint/Origins.md#check-the-tables) · [Direct dependencies](../Supplements/Atlas/dependencies.csv)

From the repository root, use the pinned Lean toolchain and Python with assertions enabled.

```sh
python Verification/Scripts/verify.py --cache
lake env python Verification/Scripts/recheck_atlas.py
python Verification/check_results.py
python Verification/check_evidence.py
```

The first command replays the core. The second creates a fresh directory, prints its path, verifies the chapter code hashes, compiles each supplementary module in import order and runs `leanchecker -v` on it. It loads all modules into one environment and compares the original 154 modules to the two atlas CSVs and [Proofs.csv](Proofs.csv). It checks 39 further modules against the [reaction register](../Supplements/Probes/claims.csv), [source hashes](../Supplements/Probes/sources.csv) and [type and proof references](../Supplements/Probes/edges.csv). The joint `locations.csv`, `declarations.csv` and `dependencies.csv` are written to the printed audit directory. A focused `lake env python Verification/Scripts/recheck_atlas.py --probes` rebuilds only the reaction layer against the core and uses the saved tables for earlier supplements. Use the full command for the joint replay. The historical `GridPatches` chapter uses a namespace translation to avoid a collision. [The extraction code](Scripts/recheck_atlas.py) checks the original hash and the exact number of replacements.

In the original register each statement row gives the fully qualified declaration, original file and one-based line, transitive axioms and the pretty-printed Lean type with whitespace folded. Counts of project prerequisites in the type and body omit self-references. The same prerequisite may occur in both columns. Displayed text is for inspection. The kernel checks terms. After reviewing a deliberate change, use `python Verification/Scripts/statement_register.py path/to/all.json --write` to regenerate the register from the combined environment.

The two final commands use saved records. For fresh solves and fits use the [numerical commands](../README.md#numerical-checks). The tube comparison requires external inputs.

## Source coverage and editions

The default `python Verification/check_evidence.py` reads the frozen records and follows internal Markdown links. It checks the source relationships against the core proof bodies, compares the historical titles and issued years where available, checks update links and accounts for each DOI resolver link outside fenced code. The test does not contact publishers.

- After Lake has fetched dependencies, add `--mathlib .lake/packages/mathlib` to compare all [Mathlib locators](../References/mathlib.csv) to the pinned source files. File hashes use LF endings.
- For the 24 fingerprinted sources, install PyMuPDF and add `--originals /path/to/copies`. Name the files by [reading ID](../References/reading.json), for example `xu.pdf` and `bbl97.ps`. Alternatively, `--file-map path/to/map.json` accepts a private JSON object with an absolute filename for each reading ID. The check reads the files in place. Copyrighted texts and local paths stay outside the repository.
- Use `python References/lookup.py 10.1016/j.cma.2017.02.006` for an optional live metadata comparison on a specific DOI. The register stores Crossref dates as returned. The [review](../docs/ScientificReview.md#bibliographic-records) discusses the missing PML date and the addendum. Inspect changes before revising the snapshot.

## Reproduce the checked snapshot

Clone the repository with its history. Install [elan](https://github.com/leanprover/elan) and Python 3.12 or 3.13. The first run downloads the pinned toolchain, dependencies and required Mathlib cache. From the repository root run

```sh
python Verification/Scripts/verify.py --cache
```

Later runs can omit `--cache`. For the optional network experiment use a separate Python environment.

```sh
python -m pip install -r Experiments/requirements.txt
python Verification/Scripts/verify.py --train
```

Use `--lean-bin` to select an existing Lean 4.36.0 binary directory without changing the system PATH. For example, the original Windows checkout used

```powershell
python Verification/Scripts/verify.py --lean-bin ../work/toolchain/lean-4.36.0-windows/bin --train
```

The Windows release archive had SHA-256 `5af5f955df6cfe37082d71c56c7d47fe620faa9f59e14b917b43976c08dc676b` and Lean reported commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The portable toolchain is external to this repository. Linux CI installs elan via a pinned action. A source archive can check the existing snapshot. Creating a fresh revision fingerprint needs Git history.

## Individual checks

```sh
lean --version
python Verification/Scripts/cache.py
lake build
lake env lean Verification/Scripts/Audit.lean
python Verification/Scripts/replay.py
python Verification/Scripts/site.py --check
python Verification/Scripts/check_classical.py
python Experiments/check.py --check
python Experiments/trace_operator.py --check
```

The last command needs NumPy. Keep Python assertions enabled. The initial setup ran `lake update`. The lockfile now fixes dependencies. The cache script requests only direct Mathlib imports and their transitive closure.

- The project disables automatic implicit variables and treats warnings as errors. Build jobs include dependencies and generated artifacts.
- `Lean.collectAxioms` checks every library declaration against the subset of `propext`, `Classical.choice` and `Quot.sound`. A further axiom, including a placeholder, fails the audit. Representative declarations also use `#print axioms`. The source check rejects placeholders and unsupported evaluation shortcuts.
- The replay script runs `lake env leanchecker -v DDM.ModuleName` separately for each mathematical module and records each exit code. This is another pass of Lean’s kernel. It does not independently verify the kernel implementation.
- `Expr.getUsedConstants` supplies type and body references in [the raw export](kernel.json). Project constants form the proof graph. External Lean and Mathlib constants stay in the raw data. Auxiliary declarations and recursive self-references are recorded explicitly.
- The snapshot records the most recent Git change to the mathematical sources and LF-normalized SHA-256 fingerprints. Documentation and graph commits may be newer. CI regenerates the audit and snapshot to detect drift.
- The site, inventory, history and GraphML share inputs. Check mode compares the generated content without overwriting those outputs. Running the audit itself rewrites kernel.json.

## Add a theorem

1. Write a mathematical outline with assumptions, notation and source locators. Import new modules in DDM.lean.
2. Compile, audit and replay. Retain updated build and replay logs. Commit the checked mathematical sources before refreshing the snapshot.
3. Update [modules](../docs/Blueprint/modules.json), [proof notes](../docs/Blueprint/review.json), [source correspondence](../docs/Blueprint/sources.json), [groups](../docs/Blueprint/classic.json) and [concepts](../docs/Blueprint/concepts.json). Place any new modules in [the layout script](Scripts/atlas.py), [the graph](../Visualization/Website/graph.js) and [the views](../Visualization/Website/views.js).
4. Run the commands below. Regenerating the atlas requires NumPy, Pillow and Arial or Liberation Sans. The checked-in SVG suffices for normal verification.

```sh
python Verification/Scripts/snapshot.py
python Verification/Scripts/atlas.py
python Verification/Scripts/site.py
python Verification/Scripts/site.py --check
python Verification/Scripts/check_classical.py
```

5. Run `node Verification/Scripts/ui.cjs` with Node.js, Playwright and Chromium. Set `DDM_CHROME` to select an executable. The test uses a temporary browser context and checks eight views at two sizes, including three stopping-test states. It also checks concept boxes and arrow endpoints, samples routes for occlusion, and exercises each of the five legacy DOI queries. Add `--export` to refresh the experiment chart.
6. Keep the bibliography offline during ordinary checks. For an intentional refresh use `python Verification/Scripts/references.py <cache-directory> --refresh` with a separate cache. Recheck DOI correspondence after changes. Fingerprints identify editions. CI does not download or interpret the papers.
7. Update the [progress log](../docs/PROGRESS.md) with commands, evidence, limitations and the Linux run.

The [classical regression test](Scripts/check_classical.py) compares all typed edges with the audit export, checks statements and source records for each grouped entry, and tests reachability through proof bodies. For example, the exact identity must use the weak solution theorem, and the matrix convergence result must use the interface solution and an attained mode.

## Interpreting results

The [eight-proof walkthrough](ProofPaths.md) includes a reproducible body-only count for each example.

Check `DDM.Rectangle.end_to_end`, `DDM.Stopping.accept`, `DDM.Thin.false_stop`, `DDM.Budget.uniform_iff`, `DDM.Layers.solution` and `DDM.Layers.uniform_iff` against the [raw export](kernel.json). [The statement audit](../docs/Blueprint/ResearchAudit.md) distinguishes the two uniform convergence questions.

For the extended results inspect `DDM.Cyclic.halperin`, `DDM.XZ.identity`, `DDM.Samples.blind_grid`, `DDM.SharpDN.dirichlet_neumann` and `DDM.MetricExample.transient`. Also inspect `DDM.Planes.example_slow` for a fixed pair, `DDM.Obstruction.step_three` for the published counterexample and `DDM.Threshold.step_two_insufficient` for the quantified test of Step 2. The [source guide](../References/Classical.md) records which version of each theorem is covered.

A kernel check establishes the formal statement under its assumptions. The mathematical model, correspondence to a paper, mesh generation, floating-point rounding, trained operator behavior and research priority need separate evidence.

## Check the publication files

Check the [guided paths](../docs/Foundations.md) with `python Verification/Scripts/foundations.py`. From the root, run `python Verification/Scripts/check_readme.py` and `python Supplements/Atlas/paths.py` with assertions enabled. Both use the standard library. The first checks local targets on the seven main reading pages, the figure index, the graph totals and the file hashes in [the media manifest](../Visualization/SHA256SUMS). The second checks source hashes, theorem positions and 90 paths through Lean terms. See [the animation audit](../Visualization/README.md#reproduce-the-animations) to decode the films and test the camera and browser controls.

The evidence check flags Markdown line links that do not open the source view and unprotected inline formulas containing asterisks or Markdown escapes. Use [GitHub's backtick syntax](https://docs.github.com/en/get-started/writing-on-github/working-with-advanced-formatting/writing-mathematical-expressions) for such formulas. Use `\lVert` and `\rVert` for norms in tables. Inspect the rendered page after changing tables, aligned equations or collapsible sections.
