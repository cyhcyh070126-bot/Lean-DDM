# Proof dependencies in Lean-DDM

[Home](../README.md) · [All figures](../docs/FIGURES.md) · [Graph data](manifest.json) · [Media files](media/) · [Core atlas](Website/index.html?raw=1) · [Reproduction](#reproduce-the-animations)

## The same proofs in three dimensions

The current graph combines the [Atlas export](../Supplements/Atlas/declarations.csv) with the [measured reaction chapter](../Supplements/Probes/claims.csv), [39 companion modules](../References/ProofIndex.md) and the chapters on [column cuts](../References/Columns/Proofs.md), [interface spectra](../References/Interfaces/Proofs.md) and [nonlinear force corrections](../References/Interfaces/ForceProofs.md). Both HTML viewers, the 31-label SVGs, stills, PDF, single-graph film and matching WebP previews use all **235 modules**. [How to interpret the marks](#reading-the-graph) · [Sources for the 31 labels](#theory-labels)

<p align="center">
  <a href="../docs/figures/proof-graph.svg?raw=1" title="Open the rotating graph">
    <picture>
      <source media="(prefers-reduced-motion: reduce) and (max-width: 680px)" srcset="../docs/figures/proof-graph-mobile.png">
      <source media="(prefers-reduced-motion: reduce)" srcset="../docs/figures/proof-graph.png">
      <source media="(update: fast) and (prefers-reduced-transparency: no-preference) and (max-width: 680px)" type="image/svg+xml" srcset="../docs/figures/proof-graph-motion-mobile.svg">
      <source media="(update: fast) and (prefers-reduced-transparency: no-preference)" type="image/svg+xml" srcset="../docs/figures/proof-graph-motion.svg">
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../docs/figures/proof-graph-mobile.svg">
      <img src="../docs/figures/proof-graph.svg" width="1080" alt="A single Lean dependency graph with 31 labels. The graph rotates from a front view with the Poisson equation and Schur complement at the base, Schwarz methods in the middle and hybrid solvers at the top.">
    </picture>
  </a>
</p><p><strong>Fig. 1.</strong> One full rotation of the dependency graph. The dark path follows Schur elimination through to acceleration using previous iterates.</p>

[**Watch one turn**](media/proof-graph.mp4?raw=1) · [**Download the interactive graph**](proof-graph.html?raw=1) · [Vector PDF](../docs/figures/proof-graph.pdf) · [Theory labels](#theory-labels)

The [desktop](../docs/figures/proof-graph-motion.svg) and [phone](../docs/figures/proof-graph-motion-mobile.svg) animations use SVG curves and text. Each turn takes 20 seconds. The phone layout wraps the 31 labels onto two lines. A second pair of SVGs for [desktop](../docs/figures/proof-graph.svg) and [phone](../docs/figures/proof-graph-mobile.svg) uses standard SVG animation elements for compatibility. The [still images](../docs/FIGURES.md#proof-graphs) take precedence when the reader requests reduced motion.

The [desktop AVIF](../docs/figures/proof-graph.avif) and [phone AVIF](../docs/figures/proof-graph-mobile.avif) are separate downloads. Each samples the camera at 1,400 positions over the same turn. The [desktop WebP](media/proof-graph.webp) and [phone WebP](media/proof-graph-mobile.webp) give a shorter, 10-second turn at 20 fps. Playback depends on the browser and display.

The film starts from the same view as the PDF and turns once in 20 seconds at 60 fps. The 31 labels move up and down with their modules. They stay horizontal and keep their order on either side. When two labels approach each other, both shift to leave room for the text. All 6,263 theorem points remain in the scene throughout the turn. Depth helps separate branches on screen and has no mathematical meaning.

Open the downloaded HTML file in a browser. Drag the graph or move the slider to change the viewing angle. Select a topic for a representative theorem, a small point for a specific theorem or a module for its theorem list. **Find a theorem** searches the names. Choose **Browse companion theorems** to restrict the list to 3,914 proofs. Search `ColumnCut.` for the 71 grid results or `DualPrimal.` for the 1,735 results on projections, mesh refinement and scalar and matrix averaging, probe design and linear iteration. Search `ForceLoop.` for 1,821 theorems on force errors, nonlinear iteration and residual correction. Search `CompareModels.finite_iff` for the strict comparison at a finite stop. The label **Error threshold** opens the criterion for monotone displacement error along a path of mixed reactions. In a detail panel, follow direct proof inputs or the later proofs that use the result. These links cover source points only. The full explorer also exposes types, definitions and helper declarations. The excerpts work offline. Every explicit theorem includes the conclusion through the proof delimiter. A projection shows just its own structure field. **Open source on GitHub** requires repository access. **Front view** restores the camera position of the PDF.

### Other layouts

Both layouts, the paired loops, the growth films and the close-ups use the same 235-module graph as the front page. The [154-module edition](https://github.com/cyhcyh070126-bot/Lean-DDM/tree/2139b364042078676d3ed0d1433414b7498a4c54/Visualization) remains in the repository history.

[**Both layouts at 60 fps**](media/orbit.mp4) · [Desktop](media/orbit.webp) · [Phone](media/orbit-mobile.webp) · [Theory labels](#theory-labels) · [GIF](media/orbit.gif) · [**Dendrite 3D**](media/dendrite-3d.mp4) · [**Fibers 3D**](media/fibers-3d.mp4) · [Download the explorer](explorer.html?raw=1)

The 10-second loop shows the 235-module graph at 25 fps in WebP (1120 × 560 side by side, 800 × 1120 stacked) or 20 fps in GIF (960 × 480). All four rotating films use 60 fps. Each frame projects the 3D control points at its own camera angle. The side-by-side film takes 18 seconds per revolution. In the Dendrite 3D and Fibers 3D films each layout turns once over 36 seconds. The first 30 seconds reveal the graph in dependency order. The final six seconds show all the connections. The [companion index](../References/ProofIndex.md) covers the added proofs of weighted convergence, the parallel rate test and the other interface calculations.

The two layouts follow the presentation of the [MIT LAMM 3D atlas](https://github.com/lamm-mit/multiscale-fracture-lean/blob/6f32aaf17294dfb8ec21b880b705d37b4b0c9917/viz/3d/README.md). The tree adds depth to the paper figure. The second view distributes modules across eight folds. At each level the layout balances the folds, preferring the fold of the predecessor with the most references outside the highlighted path when possible. The colors, depth and folds are drawing choices. They carry no information about error, material properties or proof difficulty. The tree and the folds use exactly the same references between modules.

**Try it offline.** Save [explorer.html](explorer.html?raw=1) and open the file in a browser. Choose **Replay** or drag the timeline. Select **Dendrite 3D**, **Fibers 3D** or **Paper** to switch layouts while retaining your selection and progress. Drag to rotate, pinch or scroll to zoom, and use **Fit** to restore the front view. On wider screens, **Labels** toggles the concept names at the fitted scale. Search for `DDM.NonlinearLift.nonlinear_solve` for the projected update or `DDM.IncrementTest.Example.more_calls` to see the one-dimensional counterexample, then follow its dependencies to the pointwise comparison. The file includes theorem excerpts and references. Opening a full source on GitHub requires repository access.

## Counting the theorem points

The first two exports tag 4,006 records as `theorem` and give 2,349 of them a source location. The companion export adds 287 explicit theorems with verified line numbers. The other 342 companion declarations are definitions or generated helpers. The [column-cut export](../References/Columns/column_graph.csv) contributes 71 explicit theorems and 177 other declarations. The [projection export](../References/Interfaces/spectral_graph.csv) adds 1,735 explicit theorems and 1,881 other declarations. The [nonlinear export](../References/Interfaces/force_graph.csv) adds 1,821 explicit theorems and 2,098 other declarations. The graph draws 6,263 source points in total. Unlocated declarations remain searchable in the full explorer.

| Source form | Points | Where to check |
|---|---:|---|
| `theorem` | 6,248 | [Interface spectra](../References/Interfaces/spectral_graph.csv), [Column cuts](../References/Columns/column_graph.csv), [Companions](../References/companion_theorems.csv), [Atlas register](../Supplements/Atlas/declarations.csv) and [reaction register](../Supplements/Probes/claims.csv) |
| `private theorem` | 1 | [TraceMetric.scalar_bound](../Supplements/Atlas/TraceMetric.lean#L17) |
| `instance` with a propositional target | 1 | [Planes.projectable](../DDM/Planes.lean#L23) |
| Projections of proof fields in `TraceAssembly.Model` | 4 | [Model fields](../Supplements/Interfaces/README.md?plain=1#L1219) |
| Projections of proof fields in `Game.Split` | 9 | [Split fields](../Supplements/Probes/GameSpace.lean#L41-L50) |

The 6,249 explicit declarations include the private theorem. A projection retrieves a hypothesis from a structure. It does not supply a new proof of that hypothesis. The number of points measures source coverage. It gives no count of independent mathematical results.

From the repository root, run `python Visualization/check_sources.py` to [check the classification](check_sources.py). The script adds the recorded offsets for Lean blocks embedded in Markdown, checks each source line, and resolves all 31 label targets against the resulting index.

## Theory labels

At widths up to 680 pixels the graph uses a taller 1080 × 1980 canvas. The 31 labels occupy two columns. At a displayed width of 324 pixels the type is 12.9 pixels high and the minimum distance between adjacent label centers is 34.8 pixels. The static view uses the same layout.

The [static graph](../docs/figures/proof-graph.png) and [vector PDF](../docs/figures/proof-graph.pdf) show all 31 labels on one drawing. Each column below follows one side of the graph from top to bottom. Select a label to open a theorem in that module. Straight lines connect labels to modules. Curves between modules show dependencies. The two-layout comparison film uses 18 labels across the two views.

| Left labels | Right labels |
|---|---|
| [Hybrid solvers](../Supplements/Refinement/README.md?plain=1#L1889) | [History search](../Supplements/SolverBridge/WindowDN.lean#L41) |
| [Error threshold](../References/Interfaces/ForceLoop.lean#L28571) | [Heavy ball](../Supplements/Probes/MomentumPlan.lean#L49) |
| [Adaptive probes](../Supplements/Probes/GameOptimal.lean#L59) | [Energy recovery](../Supplements/Probes/GameEnergy.lean#L99) |
| [Weighted Schwarz](../References/HSchwarz.lean#L42) | [Neural traces](../Supplements/Refinement/README.md?plain=1#L1287) |
| [Robin transmission](../DDM/Robin.lean#L105) | [Parallel RAS](../References/PoissonFour.lean#L88) |
| [Probe coverage](../References/ProbeCaps.lean#L84) | [Stopping criterion](../DDM/Stopping.lean#L34) |
| [Thin overlap](../DDM/Thin.lean#L89) | [Inexact sweeps](../Supplements/Atlas/VariableSweep.lean#L54) |
| [Optimal cut](../References/OptimalCut.lean#L212) | [Dirichlet problem](../DDM/Dirichlet.lean#L85) |
| [Robin mismatch](../References/UnpairedRobin.lean#L73) | [Nonlinear cuts](../References/Columns/ColumnCut.lean#L443) |
| [Xu–Zikatanov identity](../DDM/XZ.lean#L333) | [Mortar transfer](../Supplements/Interfaces/README.md?plain=1#L799) |
| [Dirichlet–Neumann](../DDM/SharpDN.lean#L269) | [Alternating Schwarz](../DDM/Alternating.lean#L117) |
| [Reaction data](../Supplements/Probes/ReactionData.lean#L101) | [BDDC weights](../References/Interfaces/DualPrimal.lean#L2934) |
| [Additive Schwarz](../DDM/Stable.lean#L46) | [Nonlinear residual](../Supplements/Atlas/NonlinearLift.lean#L261) |
| [Maximum principle](../DDM/Maximum.lean#L120) | [Newton step](../References/RestrictedNewton.lean#L82) |
| [Poisson equation](../DDM/Poisson.lean#L52) | [Galerkin method](../DDM/Projection.lean#L30) |
|  | [Schur complement](../DDM/Schur.lean#L101) |

## Follow a proof

The [135 reading paths](../docs/Foundations.md) begin with analysis, Schwarz methods, interface updates and cuts (1–19). Paths 20–51 cover complementary projections, vertex BDDC and averaging weights. Paths 52–55 compare pointwise and simultaneous matrix fits. Paths 56–64 follow attenuation, probe design and the sharp count of interior corners. Path 65 converts a directional test into a sharp bound for a linear interface step. Paths 66–69 cover reciprocal reactions, optimal trace scores, corners and a nonsymmetric shear. Paths 70–71 track cancellation in nested solves and the paired criterion. Paths 72–73 give a sharp threshold for a planar reaction without symmetry. Paths 74–76 compare one-step gain with spectral stability as relaxation varies. Paths 77–78 derive the minimum norm of a reaction with a prescribed first column. Paths 79–81 treat two-step returns, worst products and the choice of a constant relaxation. Paths 82–84 reduce weighted measurements and changing reactions to two dimensions. Paths 85–88 derive the optimal allocation of energy under partial loss, its rigidity and strict curvature. Paths 89–91 derive a common energy for weighted products. Paths 92–94 treat finite schedules and feedback. Paths 95–96 cover redundant probes. Paths 97–99 give a two-step obstruction, the cost of changing axes and the sharp quadratic penalty for a disclosed discrepancy. Select the numbered buttons to follow a path. Each successive proof uses the preceding declaration directly. **Uses** and **Used by** list the other dependencies.

Paths 100–104 give switching thresholds, a finite-product estimate and scalar observation design. Paths 105–115 connect perturbation budgets, convergence of accelerated steps and the critical fraction of a learned reaction. Paths 116–125 develop force reconstruction, repeated corrections, a nonlinear bar and the reuse of interior data. Paths 126–129 treat feasible amplitudes, a filtered least-squares step, physical safeguards and the value of adaptive measurements. Paths 130–135 connect shear work, condensation, force transfer, the global displacement field and the choice of Neumann subdomain. Search `GlobalStrip.exact_field` or `LayerOrder.role_effect` for the two-layer test.

Choose **Film tour** to visit the original eight scenes across branches. **Replay** animates the entire module graph in dependency order. The camera motion and the order of a mathematical proof serve different purposes.

## Labeled views

The same source data drive all eleven films. The camera and the selection of labels vary by view.

<p align="center"><a href="media/dendrite.mp4"><img src="media/schwarz.gif" width="1080" alt="The graph grows from Schur condensation to a history search."></a></p><p><strong>Fig. 2.</strong> Growth of the Schwarz proof graph. The large nodes mark modules.</p>

[**Graph growth**](media/dendrite.mp4) · [**Vector figure**](schwarz.svg) · [Eight results](#eight-results-in-the-close-ups) · [Two overlap widths](#two-overlap-widths)

| Film | Resolution | Duration |
|---|---|---|
| [Single labeled graph](media/proof-graph.mp4) | 2160 × 1728 | 20 s |
| [Two 3D layouts together](media/orbit.mp4) | 2560 × 1280 | 18 s |
| [Dendrite 3D](media/dendrite-3d.mp4) | 1440 × 1800 | 36 s |
| [Fibers 3D](media/fibers-3d.mp4) | 2560 × 1440 | 36 s |
| [Labeled graph](media/dendrite.mp4) | 1960 × 1710 | 30 s |
| [Portrait](media/vertical.mp4) | 1080 × 1350 | 30 s |
| [Landscape](media/horizontal.mp4) | 1600 × 900 | 30 s |
| [Overview and detail](media/detail.mp4) | 1920 × 1080 | 36 s |
| [Full-screen close-ups](media/travel.mp4) | 1920 × 1080 | 36 s |
| [Dark background with formulas](media/cinema.mp4) | 1920 × 1080 | 40 s |
| [Dark portrait](media/portrait.mp4) | 1120 × 1440 | 18 s |

The white [24-second loop](media/schwarz.gif) shows the whole chain first, then draws it in dependency order. A [dark preview](media/proof.gif) includes the eight formulas.

## Reading the graph

The [Atlas](../Supplements/Atlas/), [reaction](../Supplements/Probes/) and [companion](../References/Companions.md) exports, including [column cuts](../References/Columns/ColumnCut.md) and [interface spectra](../References/Interfaces/README.md), together contain **13,676 declarations** and **56,686 distinct direct references** between different declarations. A reference may occur in the type, the body or both. The explorer retains those distinctions.

The [39 companion modules](../References/ProofIndex.md) contribute 629 declarations, 1,963 distinct internal links after removing a recursive self-reference, and 221 links from the earlier atlas. Four uses of `DDM.Modes.reflect.eq_1` and one of `DDM.SharpDN.update.eq_1` remain in the [raw table](../References/companion_edges.csv). The atlas records no separate declaration for either generated equation. The graph contains 55 module pairs within the companions and 26 from the atlas to the companions. Module keys beginning with `Ref.` distinguish files such as `Ref.FieldStop` from the older `FieldStop`. The Lean names are unchanged. Root modules have no incoming project reference. Sharing a topic alone does not connect them.

**Nonlinear cuts**, **BDDC weights** and **Error threshold** mark three roots. The [patch module](../References/Columns/Proofs.md) contains 248 declarations with 928 internal references. The [interface module](../References/Interfaces/Proofs.md) contains 3,616 declarations with 16,156 internal references. The [force module](../References/Interfaces/ForceProofs.md) contains 3,919 declarations with 15,241 internal references. The three chapters add 6,341 direct uses of named theorems by other named theorems. A use through a definition or a generated field proof remains a path through that declaration.

- **235 large points** represent source modules. **803 directed connections** group references across modules, from prerequisite to user. The deep purple path on white paper follows 17 of these connections across 18 modules. It is one longest path at this resolution.
- **6,263 small tips** mark theorem records with a source position. The [source count](#counting-the-theorem-points) separates explicit declarations from generated projections and an instance. A stem associates a theorem with its module. In the two largest chapters, consecutive groups of 22 source statements share a region of the drawing. Larger tips in these groups mark declarations used by more proof bodies. Intra-module dependencies remain accessible through the declaration panel.
- Growth follows a topological ordering of modules. Color and spatial depth help separate nearby branches. The eight close-ups visit several branches. Consecutive scenes need not depend on one another.

The progressive views, borderless close-ups and full-screen camera moves follow the formats described in [MIT LAMM’s multiscale fracture visualization](https://github.com/lamm-mit/multiscale-fracture-lean/blob/6f32aaf17294dfb8ec21b880b705d37b4b0c9917/viz/animation/README.md). The layout, drawing code, camera motion and data here are specific to Lean-DDM.

## Eight results in the close-ups

The white films show the concept headings. The explorer and the dark film include abbreviated formulas. Follow each source link for the hypotheses and proof.

| Scene | Topic | Lean declaration |
|---|---|---|
| 1 | Equivalence of the block and condensed systems | [Schur.condensation](../DDM/Schur.lean#L101) |
| 2 | Trace error per sweep on a Poisson interval | [Schwarz.geometric](../DDM/Schwarz.lean#L51) |
| 3 | Optimal fixed relaxation for attained spectral endpoints | [SharpDN.optimal](../DDM/SharpDN.lean#L160) |
| 4 | Subspace decomposition and the norm of a sweep | [XZ.identity](../DDM/XZ.lean#L333) |
| 5 | Squared field error from two trace discrepancies | [TraceRecovery.exact_error](../Supplements/Atlas/TraceRecovery.lean#L113) |
| 6 | Stopping criterion for a checked prediction | [FieldStop.closed_loop](../Supplements/Reactions/README.md?plain=1#L1011) |
| 7 | Energy bound for both reconstructed fields | [FieldsDN.full_error](../Supplements/SolverBridge/FieldsDN.lean#L49) |
| 8 | Convergence with a variable search space | [WindowDN.converges](../Supplements/SolverBridge/WindowDN.lean#L41) |

## Two overlap widths

<p align="center"><a href="media/sweeps.gif"><picture><source media="(prefers-reduced-motion: reduce) and (max-width: 680px)" srcset="media/sweeps-mobile-still.webp"><source media="(prefers-reduced-motion: reduce)" srcset="media/sweeps-still.webp"><source media="(max-width: 680px)" srcset="media/sweeps-mobile.gif"><img src="media/sweeps.gif" width="1080" alt="Two pairs of overlapping finite element solves share a log scale. The wider overlap reaches the error tolerance first."></picture></a></p>

**Fig. 3.** On $[0,2]\times[0,1]$, use continuous piecewise linear elements on the same triangular grid with $h=1/64$. The harmonic solution $u(x,y)=xy$ supplies the reference nodal values. The lower plot gives the maximum nodal error $E_n$ after sweep $n$. Each column shows two separate local fields. A white dashed line marks the trace sampled by the other subdomain. The common color scale clips absolute errors below $10^{-9}$.

The left solve takes the current trace, the right solve takes its return value, then the next sweep starts. Index $n=0$ denotes the first computed pair. The first index with maximum nodal error $E_n\le 10^{-8}$ is **24** at width $1/8$ and **12** at width $1/4$. The faster case holds its last frame. These are measured results for this grid and loading. The one-dimensional formula in scene 2 has different hypotheses.

[Finite element assembly](../Experiments/Figures/overlap.py) · [Stored trajectories](../Experiments/Figures/overlap.csv) · [Animation code](sweeps.py)

## Refresh after a Lean change

First run the [Lean build and replay checks](../Verification/README.md) for the affected exports. Regenerate the declaration and reference tables, check every new source anchor and update the result statements, formulas, counts and figure captions. Recompute any experiment whose assumptions, inputs or outputs changed. Treat a missing module or an outdated count as a failed release check.

Commit the verified Lean sources and embedded chapters before rendering. In a Git checkout the renderer checks each file against the committed tree and records a shared [source revision](source-revision.json) for the two viewers. A source archive reuses its stored revision.

Use the rendering dependencies below, including Sharp, ReportLab and Playwright, plus PyMuPDF 1.27.2.3 and pdfplumber 0.11.9. From the repository root run

```sh
python Visualization/scene_math.py --write
python Visualization/check_diagrams.py
python Visualization/refresh.py render
```

This rebuilds both offline viewers, the proof routes, desktop and phone SVGs, AVIFs and PNGs, the vector PDF, the Schwarz diagram, eleven MP4s, four animated WebPs, two stationary WebPs and five GIFs. It runs browser and decoding checks before recording the [render inputs and poster hashes](render-lock.json). Review the images and commit the source figures locally. The book needs that commit ID for its links. Before pushing, run

```sh
python Visualization/refresh.py book "$(git rev-parse HEAD)"
python Visualization/refresh.py check
```

Commit the rebuilt book and its revision pin, then push the two commits together. The [Git check](source_revision.py) verifies the source pin in the full-history Lean job. The figure job compares the table of contents, plate titles, captions and links against the [book inventory](plates.txt). The [documentation check](../Verification/Scripts/check_readme.py) rebuilds the graph in memory and compares the Lean inputs, render records, poster and media digests and the figure book's plate fingerprint. It runs on changes to Lean files. These checks detect stale tracked files. They do not establish the correctness of a proof or rerender video on CI.

Chapter exports under `References/` use `*_graph.csv` and a Lean file named for the root namespace in the same folder. The reader resolves each explicit theorem using its enclosing Lean namespaces. Local names may recur in different namespaces. Every fully qualified name must occur once in the export and match its source line. Changes to topic labels, reviewed totals or root modules also require updating the corresponding tests and text.

## Chapter diagrams

The [chapter diagrams](../docs/FIGURES.md#chapter-diagrams) have separate wide and narrow layouts. Each chapter retains the directed graph in the **Diagram source** disclosure. A repeated node across rows of a narrow diagram keeps its original identity. [The checker](check_diagrams.py) compares the source labels and the multiset of directed edges against both SVGs.

To regenerate the diagrams, use the same Times New Roman installation as for the numerical plots, Matplotlib, fontTools, Node and `@viz-js/viz` 3.32.0. Graphviz lays out the branches. The [renderer](chapter_diagrams.py) sets the glyphs, arranges disconnected components and checks the spacing. Run the following from the repository root.

```sh
npm install --no-save --no-package-lock @viz-js/viz@3.32.0
python Visualization/chapter_diagrams.py --write
python Visualization/check_diagrams.py
```

## Reproduce the animations

To rebuild the animated SVGs and the static graph, run these commands in `Visualization` with Node.js 24 and Python 3.12. The [renderer](poster.cjs) uses the same module and theorem coordinates for both PNGs and the [vector PDF](../docs/figures/proof-graph.pdf). The phone layout adjusts the scale and wraps the labels.

```sh
npm install --no-save --no-package-lock playwright-core@1.62.1 sharp@0.35.5
npx playwright-core install chromium
python build.py
python single.py
node rotation.cjs
node poster.cjs
python -m pip install reportlab==4.4.9 pypdf==6.21.4
python poster_pdf.py
```

The [PDF exporter](poster_pdf.py) reads the Bézier curves, node positions and labels directly from `node poster.cjs --paths`. It embeds Times New Roman (set `TIMES_TTF` to the regular TTF path outside Windows) and checks that the single page contains no raster images and that all 31 labels can be extracted in order.

For the films, run in this directory with Python 3.13, Node.js 24, Chromium and FFmpeg with libx264, libwebp_anim and libsvtav1. The renderer uses Playwright Core. Set `FFMPEG` to the executable if it is outside your search path.

```sh
python -m pip install -r ../Experiments/Figures/requirements.txt Pillow==12.0.0
npm install --no-save --no-package-lock playwright-core@1.62.1
npx playwright-core install chromium
python ../Verification/Scripts/foundations.py
python ../Supplements/Atlas/paths.py
python ../Experiments/Figures/overlap.py --check
python verify.py
node test.cjs
node audit-3d.cjs
node audit-single.cjs
node check_export.cjs
node test-single.cjs
```

The [manifest](manifest.json) lists the input digests, path and scene locators. The verifier rebuilds the graph in memory, checks the HTML, compares all 38 displayed field pairs with the stored maximum errors, trace changes and bounds, decodes all eleven movies and four GIFs plus four animated WebP files and checks the [release hashes](SHA256SUMS). The browser test covers navigation, layout switching, touch input and the camera reset. The [3D audit](audit-3d.cjs) checks the identities and activation times of all 803 connections and 6,263 theorem tips in each layout. It tests 17 labels and 2,160 camera positions in each current 3D layout. File decoding and digests are separate checks on the recordings. For all four [paired exports](pair.js), it tests the position of every label and its projected endpoint at every camera angle.

The [SVG renderer](rotation.cjs) projects every curve, theorem point and label at 28 evenly spaced angles. The browser interpolates the coordinates between successive views, including the transition back to the first view. Text remains horizontal throughout. The [keyframe exporter](svg_motion.py) encodes the same motion in CSS, sharing identical trajectories across strokes. It checks every control point, time, pen width and label position against the standard SVG. Both encodings are self-contained and contain no scripts or embedded raster images.

The first figure uses the narrow layout up to and including 680 CSS pixels. Screens reporting fast updates and no preference for reduced transparency receive the CSS version. Other displays receive the standard SVG. A request for reduced motion takes precedence over either animation.

The [WebP renderer](hero.cjs) samples every sixth frame of the 60 fps film for the desktop loop. It renders the same 200 angles separately for the phone layout. Both previews loop without a duplicate final frame. The same renderer samples the two AVIF sequences independently at 70 frames per second. Each frame uses a new camera pose.

The [SVG export test](check_export.cjs) compares both exported animations against projections in the offline viewer. At all 28 keyframes it checks the full multiset of module marks, cubic curves, theorem points and leader endpoints, then checks the text and baseline of each label. The browser interpolates between these keyframes.

The [single-graph audit](audit-single.cjs) checks the 1,200 film angles and the 1,400 angles in the image sequences on both desktop and phone, including the leader endpoints, label positions and return to the initial projection. The [camera](single.js) rotates the 3D Bézier controls around the vertical axis. The renderer adds the projected vertical displacement of each module to its label’s starting height. To keep neighboring labels apart, it subtracts the required spacing times each row index, applies isotonic regression to the resulting heights and adds the offsets back. This gives the closest feasible label positions in squared distance. The clickable regions follow the labels. At zero rotation it uses the poster projection.

To render the current graph, run the following commands after the checks.

```sh
python build.py
python single.py
node render.cjs single export 2160 20
node hero.cjs
```

The remaining commands render the other views and the finite element sweeps. To reproduce the archived recordings, use the [earlier edition](https://github.com/cyhcyh070126-bot/Lean-DDM/tree/2139b364042078676d3ed0d1433414b7498a4c54/Visualization).

```sh
node vector.cjs
node render.cjs dendrite export 1440 36
node render.cjs fibers export 2560 36
node render.cjs pair webp 1120
node render.cjs stacked webp 800
node render.cjs pair gif 960
node render.cjs pair export 2560 18
node render.cjs loop gif 980
node render.cjs paper export 1960 30
node render.cjs portrait export 1080 30
node render.cjs landscape export 1600 30
node render.cjs detail export 1920 36
node render.cjs travel export 1920 36
node render.cjs dark-cinema export 1920 40
node render.cjs dark-portrait export 1120 18
node render.cjs dark-cinema gif 832
python sweeps.py
```

The [static Schwarz diagram](schwarz.svg) uses the same drawing commands as the last frame of the full graph. Its exporter checks the path count and reserves clear space for all 17 labels. The layout uses a fixed seed. Platform fonts, rasterization and video encoders can change the output bytes. The published hashes identify these exports. When updating the Lean snapshot, review source links, captions, module levels and the camera path before replacing the media and hashes.
