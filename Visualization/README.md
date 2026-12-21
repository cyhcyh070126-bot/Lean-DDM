# The Lean-DDM proof graph

[Home](../README.md) · [All figures](../docs/FIGURES.md) · [Graph data](manifest.json) · [Media files](media/) · [Core atlas](Website/index.html?raw=1) · [Reproduction](#reproduce-the-animations)

## The same proofs in three dimensions

<p align="center">
  <a href="../assets/readme/proof-graph.svg?raw=1" title="Open the rotating graph">
    <picture>
      <source media="(prefers-reduced-motion: reduce) and (max-width: 680px)" srcset="../assets/readme/proof-graph-mobile.png">
      <source media="(prefers-reduced-motion: reduce)" srcset="../assets/readme/proof-graph.png">
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../assets/readme/proof-graph-mobile.svg">
      <img src="../assets/readme/proof-graph.svg" width="1080" alt="A single Lean dependency graph with 18 labels. The graph rotates from a front view with the Poisson equation and Schur complement at the base, Schwarz methods in the middle and hybrid solvers at the top.">
    </picture>
  </a>
</p>

[**Watch one turn**](media/proof-graph.mp4?raw=1) · [**Download the interactive graph**](proof-graph.html?raw=1) · [Vector PDF](../assets/readme/proof-graph.pdf) · [Theory labels](#theory-labels)

The [desktop SVG](../assets/readme/proof-graph.svg) and [phone SVG](../assets/readme/proof-graph-mobile.svg) rotate once every 16 seconds. Zoom in to inspect individual branches. The [desktop WebP](media/proof-graph.webp) and [phone WebP](media/proof-graph-mobile.webp) retain the shorter 10-second turn at 20 fps. The phone layout wraps each label onto two lines. Browsers that request reduced motion get the [static figure](../docs/FIGURES.md#proof-graphs).

The film starts from the same view as the PDF and turns once in 20 seconds at 60 fps. The 18 labels move up and down with their modules. They stay horizontal and keep their order on either side. When two labels approach each other, both shift to leave room for the text. All 2,104 theorem points remain in the scene throughout the turn. Depth helps separate branches on screen and has no mathematical meaning.

Open the downloaded HTML file in a browser. Drag the graph or move the slider to change the viewing angle. Select a topic for a representative theorem, a small point for a specific theorem or a module for its theorem list. **Find a theorem** searches the names. The excerpts work offline. **Open source on GitHub** requires repository access. **Front view** restores the camera position of the PDF.

### Other layouts

[**Both layouts at 60 fps**](media/orbit.mp4) · [Desktop](media/orbit.webp) · [Phone](media/orbit-mobile.webp) · [Theory labels](#theory-labels) · [GIF](media/orbit.gif) · [**Dendrite 3D**](media/dendrite-3d.mp4) · [**Fibers 3D**](media/fibers-3d.mp4) · [Download the explorer](explorer.html?raw=1)

The 10-second loop shows the complete graph at 25 fps in WebP (1120 × 560 side by side, 800 × 1120 stacked) or 20 fps in GIF (960 × 480). All four rotating films use 60 fps. Each frame projects the 3D control points at its own camera angle. The side-by-side film takes 18 seconds per revolution. In the Dendrite 3D and Fibers 3D films each layout turns once over 36 seconds. The first 30 seconds reveal the graph in dependency order. The final six seconds show all the connections. Every graph here uses the same [combined export](../Supplements/Atlas/README.md#how-to-audit-a-claim), including the [nonlinear field results](../Supplements/Atlas/NonlinearLift.md).

The two layouts follow the presentation of the [MIT LAMM 3D atlas](https://github.com/lamm-mit/multiscale-fracture-lean/blob/6f32aaf17294dfb8ec21b880b705d37b4b0c9917/viz/3d/README.md). The tree adds depth to the paper figure. The second view distributes modules across eight folds. At each level the layout balances the folds, preferring the fold of the predecessor with the most references outside the highlighted path when possible. The colors, depth and folds are drawing choices. They carry no information about error, material properties or proof difficulty. The tree and the folds use exactly the same references between modules.

**Try it offline.** Save [explorer.html](explorer.html?raw=1) and open the file in a browser. Choose **Replay** or drag the timeline. Select **Dendrite 3D**, **Fibers 3D** or **Paper** to switch layouts while retaining your selection and progress. Drag to rotate, pinch or scroll to zoom, and use **Fit** to restore the front view. On wider screens, **Labels** toggles the concept names at the fitted scale. Search for `DDM.NonlinearLift.nonlinear_solve` for the projected update or `DDM.IncrementTest.Example.more_calls` to see the one-dimensional counterexample, then follow its dependencies to the pointwise comparison. The file includes theorem excerpts and references. Opening a full source on GitHub requires repository access.

## Theory labels

The [static graph](../README.md) and [vector PDF](../assets/readme/proof-graph.pdf) show all 18 labels on one drawing. Each column below follows one side of the graph from top to bottom. Select a label to open a theorem in that module. Straight lines connect labels to modules. Curves between modules show dependencies. The comparison film splits the same labels across two views.

| Left labels | Right labels |
|---|---|
| [Hybrid solvers](../Supplements/Refinement/README.md?plain=1#L1889) | [History search](../Supplements/SolverBridge/WindowDN.lean#L41) |
| [Stopping criterion](../DDM/Stopping.lean#L34) | [Neural traces](../Supplements/Refinement/README.md?plain=1#L1287) |
| [Robin transmission](../DDM/Robin.lean#L105) | [Thin overlap](../DDM/Thin.lean#L89) |
| [Inexact sweeps](../Supplements/Atlas/VariableSweep.lean#L54) | [Dirichlet problem](../DDM/Dirichlet.lean#L85) |
| [Nonlinear residual](../Supplements/Atlas/NonlinearLift.lean#L261) | [Alternating Schwarz](../DDM/Alternating.lean#L117) |
| [Maximum principle](../DDM/Maximum.lean#L120) | [Xu–Zikatanov identity](../DDM/XZ.lean#L333) |
| [Additive Schwarz](../DDM/Stable.lean#L46) | [Mortar transfer](../Supplements/Interfaces/README.md?plain=1#L799) |
| [Galerkin method](../DDM/Projection.lean#L30) | [Dirichlet–Neumann](../DDM/SharpDN.lean#L269) |
| [Poisson equation](../DDM/Poisson.lean#L52) | [Schur complement](../DDM/Schur.lean#L101) |

## Follow a proof

The [eight reading paths](../docs/Foundations.md) start from local equations, boundary comparison, orthogonality, energy, transmission or block elimination. The initial path begins with the derivative of a definite integral. Use the numbered buttons to follow the calculation up to the exact geometric decay law. Every successive declaration uses the previous one in its body. The guide lists selected dependencies. **Uses** and **Used by** expose the others.

Choose **Film tour** to visit the original eight scenes across branches. **Replay** animates the entire module graph in dependency order. The camera motion and the order of a mathematical proof serve different purposes.

## Labeled views

[![The graph grows from Schur condensation to a history search.](media/schwarz.gif)](media/dendrite.mp4)

[**Full graph**](media/dendrite.mp4) · [**Vector figure**](schwarz.svg) · [Eight results](#eight-results-in-the-close-ups) · [Two overlap widths](#two-overlap-widths)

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

The current [export](../Supplements/Atlas/) contains **4,606 declarations** and **18,654 distinct direct references** between different declarations. A reference may occur in the type, the body or both. The explorer retains those distinctions.

- **154 large points** represent source modules. **530 directed connections** group references across modules, from prerequisite to user. The deep purple path on white paper follows 17 of these connections across 18 modules. It is one longest path at this resolution.
- **2,104 small tips** mark theorem records with a source position. A short stem associates a theorem with its module. Intra-module dependencies remain accessible through the declaration panel.
- Growth follows a topological ordering of modules. Color and spatial depth help separate nearby branches. The eight close-ups visit several branches. Consecutive scenes need not depend on one another.

The progressive views, borderless close-ups and full-screen camera moves follow the formats described in [MIT LAMM’s multiscale fracture visualization](https://github.com/lamm-mit/multiscale-fracture-lean/blob/6f32aaf17294dfb8ec21b880b705d37b4b0c9917/viz/animation/README.md). The layout, drawing code, camera motion and data here are specific to Lean-DDM.

## Eight results in the close-ups

The white films show the concept headings. The explorer and the dark film include abbreviated formulas. Follow each source link for the hypotheses and proof.

| Scene | Question | Lean declaration |
|---|---|---|
| 1 | When does solving the Schur system and recovering the interior solve the original block system? | [Schur.condensation](../DDM/Schur.lean#L101) |
| 2 | How does a complete exchange change the trace error for a one-dimensional Poisson problem? | [Schwarz.geometric](../DDM/Schwarz.lean#L51) |
| 3 | Which fixed relaxation minimizes the worst-case bound when the spectral endpoints are attained? | [SharpDN.optimal](../DDM/SharpDN.lean#L160) |
| 4 | How does the cost of a subspace splitting determine the norm of a sweep? | [XZ.identity](../DDM/XZ.lean#L333) |
| 5 | How can two trace gaps give the exact squared error on a one-dimensional grid? | [TraceRecovery.exact_error](../Supplements/Atlas/TraceRecovery.lean#L113) |
| 6 | When does a guarded prediction meet the stopping tolerance for the field? | [FieldStop.closed_loop](../Supplements/Reactions/README.md?plain=1#L1011) |
| 7 | How does the reference residual control the energy error of both recovered fields? | [FieldsDN.full_error](../Supplements/SolverBridge/FieldsDN.lean#L49) |
| 8 | When does a changing search space containing a checked direction preserve convergence? | [WindowDN.converges](../Supplements/SolverBridge/WindowDN.lean#L41) |

## Two overlap widths

![Two pairs of overlapping finite element solves share a log scale. The wider overlap reaches the error tolerance first.](media/sweeps.gif)

On $[0,2]\times[0,1]$, use continuous piecewise linear elements on the same triangular grid with $h=1/64$. The harmonic solution $u(x,y)=xy$ supplies the reference nodal values. Each column shows two separate local fields. A white dashed line marks the trace sampled by the other subdomain. The common color scale clips absolute errors below $10^{-9}$.

The left solve takes the current trace, the right solve takes its return value, then the next sweep starts. Index $n=0$ denotes the first computed pair. The first index with maximum nodal error $E_n\le 10^{-8}$ is **24** at width $1/8$ and **12** at width $1/4$. The faster case holds its last frame. These are measured results for this grid and loading. The one-dimensional formula in scene 2 has different hypotheses.

[Finite element assembly](../Experiments/Figures/overlap.py) · [Stored trajectories](../Experiments/Figures/overlap.csv) · [Animation code](sweeps.py)

## Reproduce the animations

To rebuild the animated SVGs and the static graph, run these commands in `Visualization` with Node.js 24 and Python 3.12. The [renderer](poster.cjs) uses the same module and theorem coordinates for both PNGs and the [vector PDF](../assets/readme/proof-graph.pdf). The phone layout adjusts the scale and wraps the labels.

```sh
npm install --no-save --no-package-lock playwright-core@1.62.1 sharp@0.35.5
npx playwright-core install chromium
node rotation.cjs
node poster.cjs
python -m pip install reportlab==4.4.9 pypdf==6.21.4
python poster_pdf.py
```

The [PDF exporter](poster_pdf.py) reads the Bézier curves, node positions and labels directly from `node poster.cjs --paths`. It embeds Bitstream Vera Sans and checks that the single page contains no raster images and that all 18 labels can be extracted in order.

For the films, run in this directory with Python 3.13, Node.js 24, Chromium and FFmpeg 7.1 with libx264 and libwebp_anim. The renderer uses Playwright Core. Set `FFMPEG` to the executable if it is outside your search path.

```sh
python -m pip install -r ../Experiments/Figures/requirements.txt Pillow==12.0.0
npm install --no-save --no-package-lock playwright-core@1.62.1
npx playwright-core install chromium
python ../Scripts/foundations.py
python ../Supplements/Atlas/paths.py
python ../Experiments/Figures/overlap.py --check
python verify.py
node test.cjs
node audit-3d.cjs
node audit-single.cjs
node test-single.cjs
```

The [manifest](manifest.json) lists the input digests, path and scene locators. The verifier rebuilds the graph in memory, checks the HTML, compares all 38 displayed field pairs with the stored maximum errors, trace changes and bounds, decodes all eleven movies and four GIFs plus four animated WebP files and checks the [release hashes](SHA256SUMS). The browser test covers navigation, layout switching, touch input and the camera reset. The [3D audit](audit-3d.cjs) checks the identities and activation times of all 530 connections and 2,104 theorem tips in each layout. It checks the 17 labels and 2,160 camera positions in each of the two 36-second films. For all four [paired exports](pair.js), it tests the position of every label and its projected endpoint at every camera angle.

The [SVG renderer](rotation.cjs) projects every curve, theorem point and label at 40 evenly spaced angles. The browser interpolates the coordinates between successive views, including the transition back to the first view. Text remains horizontal throughout. The SVGs contain no scripts or embedded raster images.

The [WebP renderer](hero.cjs) samples every sixth frame of the 60 fps film for the desktop loop. It renders the same 200 angles separately for the phone layout. Both previews loop without a duplicate final frame.

The [single-graph audit](audit-single.cjs) checks each of the 1,200 angles on desktop and phone, including the leader endpoints, label positions and return to the initial projection. The [camera](single.js) rotates the 3D Bézier controls around the vertical axis. The renderer adds the projected vertical displacement of each module to its label’s starting height. To keep neighboring labels apart, it subtracts the required spacing times each row index, applies isotonic regression to the resulting heights and adds the offsets back. This gives the closest feasible label positions in squared distance. The clickable regions follow the labels. At zero rotation it uses the poster projection.

To render the current graph, run the following commands after the checks.

```sh
python build.py
python single.py
node render.cjs single export 2160 20
node hero.cjs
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
