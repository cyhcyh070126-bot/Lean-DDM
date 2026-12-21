# Build, audit, replay and regenerate

[Home](../README.md) · [Source snapshot](snapshot.json) · [Build log](build.txt) · [Replay log](replay.txt) · [Workflow](../.github/workflows/check.yml)

## Reproduce the checked snapshot

Clone the repository with its history. Install [elan](https://github.com/leanprover/elan) and Python 3.12 or 3.13. The first run downloads the pinned toolchain, dependencies and required Mathlib cache. From the repository root run

```sh
python Scripts/verify.py --cache
```

Later runs can omit `--cache`. For the optional network experiment use a separate Python environment.

```sh
python -m pip install -r Experiments/requirements.txt
python Scripts/verify.py --train
```

Use `--lean-bin` to select an existing Lean 4.36.0 binary directory without changing the system PATH. For example, the original Windows checkout used

```powershell
python Scripts/verify.py --lean-bin ../work/toolchain/lean-4.36.0-windows/bin --train
```

The Windows release archive had SHA-256 `5af5f955df6cfe37082d71c56c7d47fe620faa9f59e14b917b43976c08dc676b` and Lean reported commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The portable toolchain is external to this repository. Linux CI installs elan via a pinned action. A source archive can check the existing snapshot. Creating a fresh revision fingerprint needs Git history.

## Individual checks

```sh
lean --version
python Scripts/cache.py
lake build
lake env lean Scripts/Audit.lean
python Scripts/replay.py
python Scripts/site.py --check
python Scripts/check_classical.py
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
3. Update [modules](../Blueprint/modules.json), [proof notes](../Blueprint/review.json), [source correspondence](../Blueprint/sources.json), [groups](../Blueprint/classic.json) and [concepts](../Blueprint/concepts.json). Place any new modules in Scripts/atlas.py, Website/graph.js and Website/views.js.
4. Run the commands below. Regenerating the atlas requires NumPy, Pillow and Arial or Liberation Sans. The checked-in SVG suffices for normal verification.

```sh
python Scripts/snapshot.py
python Scripts/atlas.py
python Scripts/site.py
python Scripts/site.py --check
python Scripts/check_classical.py
```

5. Run `node Scripts/ui.cjs` with Node.js, Playwright and Chromium. Set `DDM_CHROME` to select an executable. The test uses a temporary browser context and checks eight views at two sizes, including three stopping-test states. It also checks concept boxes and arrow endpoints, samples routes for occlusion, and exercises each of the five legacy DOI queries. Add `--export` to refresh the experiment chart.
6. Keep the bibliography offline during ordinary checks. For an intentional refresh use `python Scripts/references.py <cache-directory> --refresh` with a separate cache. Recheck DOI correspondence after changes. Fingerprints identify editions. CI does not download or interpret the papers.
7. Update the [progress log](../docs/PROGRESS.md) with commands, evidence, limitations and the Linux run.

The [classical regression test](../Scripts/check_classical.py) compares all typed edges with the audit export, checks statements and source records for each grouped entry, and tests reachability through proof bodies. For example, the exact identity must use the weak solution theorem, and the matrix convergence result must use the interface solution and an attained mode.

## Interpreting results

The [eight-proof walkthrough](ProofPaths.md) includes a reproducible body-only count for each example.

Check `DDM.Rectangle.end_to_end`, `DDM.Stopping.accept`, `DDM.Thin.false_stop`, `DDM.Budget.uniform_iff`, `DDM.Layers.solution` and `DDM.Layers.uniform_iff` against the [raw export](kernel.json). [The statement audit](../Blueprint/ResearchAudit.md) distinguishes the two uniform convergence questions.

For the extended results inspect `DDM.Cyclic.halperin`, `DDM.XZ.identity`, `DDM.Samples.blind_grid`, `DDM.SharpDN.dirichlet_neumann` and `DDM.MetricExample.transient`. Also inspect `DDM.Planes.example_slow` for a fixed pair, `DDM.Obstruction.step_three` for the published counterexample and `DDM.Threshold.step_two_insufficient` for the quantified test of Step 2. The [source guide](../References/Classical.md) records which version of each theorem is covered.

A kernel check establishes the formal statement under its assumptions. The mathematical model, correspondence to a paper, mesh generation, floating-point rounding, trained operator behavior and research priority need separate evidence.

## Check the publication files

Check the [guided paths](../docs/Foundations.md) with `python Scripts/foundations.py`. From the root, run `python Scripts/check_readme.py` and `python Supplements/Atlas/paths.py` with assertions enabled. Both use the standard library. The first checks local targets on the six main reading pages, the figure index, the graph totals and the file hashes in [the media manifest](../Visualization/SHA256SUMS). The second checks source hashes, theorem positions and 90 paths through Lean terms. See [the animation audit](../Visualization/README.md#reproduce-the-animations) to decode the films and test the camera and browser controls.
