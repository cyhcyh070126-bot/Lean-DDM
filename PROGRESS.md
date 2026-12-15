# Lean-DDM research log

The entries below document successive snapshots on 2026-12-15. Counts refer to the indicated revision. See [the current inventory](TheoremInventory.json) for the present formal results.

## Starting point

The project adopted the name Lean-DDM after reviewing eight initial specifications. The [blueprint](Blueprint/README.md) set out the Schur complement, projection and error arguments before graph generation. Older scalar drafts required separate checks. The target was Lean 4.36.0 and Mathlib `fc4f59e` to facilitate comparison with Lean-PF. At this point there was no successful build to report.

## 1. Initial build

- Used Lean 4.36.0 with Mathlib v4.36.0. The cache supplied 2,509 precompiled files for the import closure. Ran `lake update`, `lake exe cache get` with the relevant imports, `lake build` and `lake env lean Scripts/Audit.lean`. The build and audit returned zero. See [the initial log](Verification/first-build.txt).
- Ten modules yielded 252 kernel declarations, including 83 named theorems and 45 definitions with source locations. Results covered real matrix condensation, projections, a Céa estimate, one-dimensional overlap and D–N, sharp slope perturbation bounds, residual acceptance, scalar Aitken and one-column IQN. The hypotheses were not tested on a real network.
- The historical route began with Schwarz. Mathematical prerequisites determined the build order. Thirteen Crossref seeds yielded 442 citation records and 238 titled DOI entries. Four identifiers remained unmatched. Independent builds, more subdomains and explicit spectral estimates were still pending.

## 2. Stable splittings and acceleration

- Added `Stable`, `Multisecant`, `Modes` and `Vector`. The 14 modules contained 104 named theorems, 57 definitions and 140 other declarations. The audit found only subsets of `propext`, `Classical.choice` and `Quot.sound`.
- The build and audit succeeded. An early Windows run of `leanchecker -v DDM` exited abnormally. Switching to individual replays with `Scripts/replay.py` gave 14 zero exit codes. The build and replay logs are in `Verification/`.
- Derived additive and multiplicative convergence from a stable splitting of two spaces. Proved a true residual decomposition and bound for multicolumn IQN, robust relaxation on a real modal interval and a minimax parameter for one Robin reflection. A radial perturbation along a prescribed direction established necessity in the vector model.
- Adapted MIT LAMM's public drawing code with license, attribution and modification notes. Module positions were chosen manually. Imports and members came from the project. Proof edges needed a separate extraction. Priority remained unassessed.

## 3. First graph and reproducible examples

- `Scripts/snapshot.py` recorded mathematical revision `bf790ba`. `Scripts/site.py --check` checked 301 declarations. The 894 typed references gave 607 distinct directed pairs. Three recursive helper references were stored separately. The named subgraph had 161 nodes with 30 individual explanations at this stage.
- `Scripts/atlas.py` generated a layout with 15 labels, 19 module imports and 161 members and checked the label bounds. The offline explorer separated the proof graph, modules, derivations, literature and coupled example.
- `python Experiments/check.py --check` passed 22,947 synthetic rational cases comprising 16,800 nonoverlap, 1,539 overlap and 4,608 spectral parameter tests. Additional checks covered P1 elimination on both sides, fallback with two degrees of freedom and IQN with redundant columns.
- `node Scripts/ui.cjs` passed in offline headless Chrome at 1450 × 940 and 390 × 844 with no external requests. The curves used floating-point arithmetic. Real touch devices and other browsers remained untested. The next checks targeted clean Linux builds and discrete operators.

## 4. Matrix bounds and several subspaces

- [Linux CI](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49485622402) reproduced the build, audit, replay, graph and examples for `c7f6df3`. Revision `61bd743` added a matrix iteration with relative acceptance and exact fallback, a threshold counterexample, error conversion, assembly in common coordinates and convergence for any finite number of spaces. See [matrix energy](Blueprint/MatrixEnergy.md) and [several spaces](Blueprint/Many.md).
- The build, axiom audit and replay passed for 17 modules. The 384 declarations included 139 named theorems and 69 definitions. The graph recorded 807 distinct nonrecursive pairs and five separate recursive references. Thirty-eight individual explanations were checked.
- Among 1,875 additional noncommuting matrix tests, 973 proposals were accepted and 902 used fallback. All satisfied the corresponding energy bound. The threshold case alternated between $(1,-2)$ and $(-1,2)$. Relative inexact gradient literature was reviewed without claiming priority.
- Acceptance required the exact reaction or a certified bias bound. Assembly required shared coordinates and a positive definite reference block on the entire interface.

## 5. Sensitivity and a learned response

[Linux CI](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49487692825) passed for the 17-module revision `27bbf26`. Revision `f85b9e5` added a local Jacobian criterion on a closed ball and a counterexample with arbitrarily small output amplitude but no local contraction. All 18 modules built, passed audit and replayed, with 148 named theorems, 71 definitions and 399 kernel declarations. Source locators included Section 4.1 of Xu (1992) and the stable splitting in Toselli and Widlund. The original constants differ from the simplified bounds here.

A branch–trunk model trained from scratch with NumPy 2.3.5 on a fixed seven-component trace. On the two-dimensional scalar P1 problem, the held-out error was 1.656%. Direct coupling ended with a nearly zero update and a 1.441% true residual. Relative acceptance converged in 15 steps with 13 fallbacks, motivating cached reactions. No external mesh or model was used.

## 6. Cached exact reactions

- Derived an incremental reaction bound relative to a linear reference. The candidate uses the stored reaction, current displacement and increment. Lean verified the estimate, cache invariant and closed-loop limit under an offline linear error bound.
- Revision `ac05d85` had 19 modules, 153 named theorems and 81 definitions. Its 428 declarations gave 1,371 classified references, 962 distinct pairs and six separate recursive references. Forty-five entries had individual explanations. The remaining entries linked to code and module notes.
- The build, audit and all 19 replays passed. On the same synthetic load the cached variant took 16 steps and eight refreshes. The refit and a directional finite difference of the final Jacobian were checked separately. All trajectories retained true residual diagnostics. No speedup was measured. See [the experiment](Experiments/README.md).
- The offline explorer gained four trajectories, selectable metrics and SVG export. `node Scripts/ui.cjs --export` passed six views at two viewport sizes.

## 7. Certifying the offline bound

- Revision `52168d0` added [block_certified and gram_certified](DDM/Refresh.lean). For positive definite $N$, evaluating a positive semidefinite block form with blocks $N$, $P-D$ and $\beta^2 N$ at a particular vector gives the error bound. A Gram representation gives another sufficient condition. See [the related literature](LiteratureSurvey.md). Priority remains open.
- The 19 modules contained 155 named theorems, 81 definitions and 430 declarations including helpers. The 1,377 classified references gave 968 pairs plus six separately tracked recursive references. Forty-seven entries had individual notes and 15 had direct paper or library correspondence. Earlier entries still needed source work.
- Python used rational elimination on four stored matrices. All $7+7+7+14$ pivots were positive. Refitting reproduced [the four trajectories](Experiments/trace_results.json). The check did not certify assembly roundoff, real materials or neural arithmetic.
- Regenerated the snapshot, atlas and site with `Scripts/snapshot.py`, `Scripts/atlas.py` and `Scripts/site.py`. The six-view browser and export tests passed at two sizes. [The preceding run](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49490311329) and [Linux CI for 7814598](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49491475986) passed. Windows also passed `python Scripts/verify.py --lean-bin ../work/toolchain/lean-4.36.0-windows/bin --train` with 19 successful replays and the same three allowed axioms. See [verification](Verification/README.md).
- Next questions included verifying a rational $LDL^\top$ factorization in Lean and separating diagnostic calls from refreshes across loads and grids. Compare reference solves, stress and time. Other targets included discrete existence, overlap-dependent stable decompositions, floating subdomain compatibility and the XZ identity. See the [roadmap](ROADMAP.md) and [counterexamples](DISCOVERY.md).

## 8. Classical Schwarz, primary sources and projections

- Classical theory took priority over additional neural and finite element work. [Revision 0c2b582](https://github.com/cyhcyh070126-bot/Lean-DDM/commit/0c2b582) added ten modules covering one-dimensional local problems with continuous sources, uniqueness, sequential and parallel transmission, a zero-overlap counterexample, D–N, N–N, dual and Robin iterations, and maximum estimates and gluing for two rectangles of equal height. [Linux CI](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49501880949) passed for the first corresponding graph, `a515e05`.
- Located Theorems 1 and 2 and the corollary on pages 330–332 of the 1958 Babuška scan. [Revision bbbb575](https://github.com/cyhcyh070126-bot/Lean-DDM/commit/bbbb575) added `VonNeumann`. In a real Hilbert space the strong limit is the projection onto the intersection. The error of exact alternating minimization tends to zero for every initial value exactly when the sum of the correction spaces is dense. This uses no quantitative stable splitting. The proof adapts the distance estimate of Bauschke and coauthors (2004) by induction on complete sweeps.
- The classical increment added 126 theorems and 42 definitions, all with individual explanations and sources. The full library reached 30 modules, 281 named theorems, 123 definitions, 229 helpers, 1,625 distinct dependency pairs and six separate recursive references. At this point 215 entries had individual explanations and 183 had source correspondence.
- Maintained [edition fingerprints and page numbers](References/reading.json), a [reading guide](References/Classical.md), a [generated index](References/ClassicIndex.md) and a [formalization map](Verification/formalization.json). Forty seeds yielded 512 titled records and 1,041 citation fields, including 646 with DOIs. Five identifiers or aliases were unmatched. Checked selected pages and SHA-256 fingerprints of 14 primary documents. The repository stores references and hashes without redistributing the PDFs. Reviewed the public organization of Lean-PF and MIT LAMM without rebuilding either project.
- Wrote the [classical outline](Blueprint/Classic.md) first. Used the pinned Mathlib with the following cache request, then tested each module with `lake env lean DDM/<module>.lean`.

```sh
lake exe cache get Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.SpecificLimits.Normed Mathlib.Tactic.FieldSimp
```

- `lake build` completed 5,720 jobs. `lake env lean Scripts/Audit.lean` checked 633 declarations against the same allowed axiom set. Each of the 30 module replays returned zero.
- Ran `python Scripts/references.py ../work --refresh` and regenerated the snapshot, atlas and site. Verified local PDF hashes, Lean line numbers and Markdown links separately. Revision `978363f` included the graph and inventory. The browser tests covered seven views at two sizes, search, navigation between sources and declarations, SVG export and absence of external requests.
- One development check rejected a stale index with 29 modules. After importing, verifying and regenerating the new module, the Windows verification command with `--train` returned zero, including the earlier numerical regression tests. [Linux CI for 978363f](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49504604797) passed the refit, build, audit, replay and graph checks.
- At this stage the rectangle proof assumed a sequence of harmonic solutions. The next tasks were harmonicity of uniform limits, closedness and bounded splitting, and the connection between boundary value problems and abstract projections. The original disk-and-square construction remained open in the project. See the [classical roadmap](ROADMAP.md) and [theorem register](THEOREMS.md).

## 9. From boundary data to convergence, stopping and material contrast

**Choice of problems.** The project focused on the Laplace equation in two overlapping rectangles and a one-dimensional equation in two materials. The [research audit](Blueprint/ResearchAudit.md) compares the public statement of `joint_slope_iff` in Lean-PF. No external build was performed. The earlier H2 result assumed the local solutions and therefore could not construct them from the data.

**Overlap.** Revision `1c51d82` added limits of real parts of entire functions, one-sided extensions, corner interpolation, maximum comparison, a solution on the closed rectangle and an alternating iteration. The new `end_to_end` result starts from geometry, compatible continuous boundary values and a compatible initial trace. Further results cover a stopping criterion, a premature stopping example and the necessary and sufficient condition for uniform convergence on varying geometries. See [the derivation](Blueprint/Rectangle.md) and [Linux CI for f86943a](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49512228047).

**Nonoverlap.** Revision `b3fff22` starts from independent continuous normalized sources and matched weighted flux. It establishes existence and uniqueness of the transmission pair, the exact interval for uniform convergence of both fields from every initial value, an optimal one-step update and a counterexample to half relaxation on equal lengths. See [the derivation and rational example](Blueprint/Layers.md).

**Sources and graph.** The [historical guide](References/Classical.md) gained sources on separation of variables, a posteriori stopping, heterogeneous diffusion and complex analysis. The classical track reached 20 modules, 49 groups, 190 theorems and 67 definitions, all with formulas, hypotheses, proof notes and source correspondence. The full library contained 39 mathematical modules, 345 named theorems, 148 named definitions and 266 helpers. The graph recorded 2,824 type and body references between 2,070 distinct pairs, with six recursive references stored separately. Reachability was checked. Existence and error estimates retain their actual dependencies.

**Windows checks.** Tested individual files with `lake env lean`, then ran `lake build`, `lake env lean Scripts/Audit.lean` and `python Scripts/replay.py`. All 39 modules replayed successfully. Repeating the batch reproduced the checked-in replay log line by line. The axiom closure of each declaration was a subset of `propext`, `Classical.choice` and `Quot.sound`. No placeholders or additional axioms were accepted. Regenerated the snapshot, atlas and site and ran `python Scripts/site.py --check`. The atlas had 493 leaves and 61 imports. The inventory had 304 individual explanations. `node Scripts/ui.cjs` passed eight views at two viewport sizes offline, including the stopping example. `python Experiments/check.py --check` passed rational D–N, overlap and modal tests. Reran the Python examples in both mathematical notes.

**Linux checks.** Both jobs passed for [revision ae27be9](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49513452712), including the pinned build, audit, module replay, inventory and refit.

**Limits.** The results require the specified geometry, data and exact local solves. Certifying a whole-edge bound from discrete samples remains a separate interpolation question. Other priorities include the worst-case weight under unknown contrast and locally uniform harmonic limits. The original disk-and-square geometry, general decompositions and the other roadmap branches remain separate tasks. There is no claim to priority or exhaustive coverage.

## 10. English edition

The mathematical sources remain at `b3fff22`. Revision `db4cac9` updated the explorer, declaration titles, source notes and generated indexes in English. [Linux verification](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49517283443) passed both jobs. Revision `9500529` updated the introduction, derivations, experiment guide and literature notes. The [verification run for those guides](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49519255151) passed both jobs on the same mathematical sources, including all 39 module replays. The remaining changes cover the project instructions, roadmap, research log, graph conventions, bibliography, theorem register, conjectures and verification guide.

Compared the English edition with `2fe2795`. All 493 named declarations retained their identifiers, Lean statements and source, axiom closures, source associations and formal neighbors. The graph retained all classified edges, recursive references, topological order and source revision. The offline tests exercised all eight views at desktop and phone widths. Checked 540 local Markdown links across 24 documents, reran the two embedded Python examples and checked all 117 tracked files for language consistency. The earlier Git history is preserved. The [working language](AGENTS.md) now applies to future documentation, graph labels and commit messages.
