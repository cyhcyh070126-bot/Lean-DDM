# From Schur elimination to accelerated interface solves

[![The Lean-DDM graph grows from Schur condensation at the bottom to a guarded history search at the top.](schwarz.gif)](dendrite.mp4)

[**Watch the full graph**](dendrite.mp4) · [Two 3D views](#the-same-proofs-in-three-dimensions) · [Vector figure](schwarz.svg) · [Download the interactive graph](explorer.html?raw=1) · [Compare two overlaps](#two-overlap-widths)

The [live graph](explorer.html?raw=1) and [SVG](schwarz.svg) include the [nonlinear field results](../Supplements/Atlas/NonlinearLift.md). The films and GIF previews retain the [150-module snapshot](https://github.com/cyhcyh070126-bot/Lean-DDM/tree/369b2a253409238a407c851df8d43082b43cc98c/Animations). Use that revision to reproduce the archived films.

| White background | View | Duration |
|---|---|---|
| [Full graph](dendrite.mp4) | 1960 × 1710, with 17 labeled concepts | 30 s |
| [Portrait](vertical.mp4) | 1080 × 1350, with labels along both margins | 30 s |
| [Landscape](horizontal.mp4) | 1600 × 900, from left to right | 30 s |
| [Overview and detail](detail.mp4) | 1920 × 1080, with one concept heading under each close-up | 36 s |
| [Full-screen close-ups](travel.mp4) | 1920 × 1080, with a continuous camera move through eight results | 36 s |

The GIF previews the complete figure, then replays the growth in 24 seconds. The dark edition includes [a film with formulas](cinema.mp4), [a portrait view](portrait.mp4) and [a looping preview](proof.gif).

## The same proofs in three dimensions

[![A tree and folded fibers turn together, showing the same 150 modules and 2,067 source-located theorem records.](orbit.gif)](dendrite-3d.mp4)

[**Dendrite 3D** · 1080 × 1350](dendrite-3d.mp4) · [**Fibers 3D** · 1600 × 900](fibers-3d.mp4) · [Offline explorer](explorer.html?raw=1)

Both films make one revolution in 36 seconds. The first 30 seconds reveal the graph in dependency order. The complete graph turns for another six seconds. The short loop above shows only the assembled graph.

The two layouts follow the presentation of the [MIT LAMM 3D atlas](https://github.com/lamm-mit/multiscale-fracture-lean/blob/6f32aaf17294dfb8ec21b880b705d37b4b0c9917/viz/3d/README.md). The tree adds depth to the paper figure. The second view distributes modules across eight folds. At each level the layout balances the folds, preferring the fold of the predecessor with the most references outside the highlighted path when possible. The colors, depth and folds are drawing choices. They carry no information about error, material properties or proof difficulty. The tree and the folds use exactly the same references between modules.

**Try it offline.** Save [explorer.html](explorer.html?raw=1) and open the file in a browser. Choose **Replay** or drag the timeline. Select **Dendrite 3D**, **Fibers 3D** or **Paper** to switch layouts while retaining your selection and progress. Drag to rotate, pinch or scroll to zoom, and use **Fit** to restore the front view. On wider screens, **Labels** toggles the concept names at the fitted scale. Search for `DDM.NonlinearLift.nonlinear_solve` for the projected update or `DDM.IncrementTest.Example.more_calls` to see the one-dimensional counterexample, then follow its dependencies to the pointwise comparison. The file includes theorem excerpts and references. Opening a full source on GitHub requires repository access.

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
| 6 | When does a guarded prediction meet the stopping tolerance for the field? | [FieldStop.closed_loop](../Supplements/Reactions/README.md#L1011) |
| 7 | How does the reference residual control the energy error of both recovered fields? | [FieldsDN.full_error](../Supplements/SolverBridge/FieldsDN.lean#L49) |
| 8 | When does a changing search space containing a checked direction preserve convergence? | [WindowDN.converges](../Supplements/SolverBridge/WindowDN.lean#L41) |

## Two overlap widths

![Two pairs of overlapping finite element solves share a log scale. The wider overlap reaches the error tolerance first.](sweeps.gif)

On $[0,2]\times[0,1]$, use continuous piecewise linear elements on the same triangular grid with $h=1/64$. The harmonic solution $u(x,y)=xy$ supplies the reference nodal values. Each column shows two separate local fields. A white dashed line marks the trace sampled by the other subdomain. The common color scale clips absolute errors below $10^{-9}$.

The left solve takes the current trace, the right solve takes its return value, then the next sweep starts. Index $n=0$ denotes the first computed pair. The first index with maximum nodal error $E_n\le 10^{-8}$ is **24** at width $1/8$ and **12** at width $1/4$. The faster case holds its last frame. These are measured results for this grid and loading. The one-dimensional formula in scene 2 has different hypotheses.

[Finite element assembly](../Figures/overlap.py) · [Stored trajectories](../Figures/overlap.csv) · [Animation code](sweeps.py)

## Reproduce the animations

Run in this directory with Python 3.13, Node.js 24, Chromium and FFmpeg 7.1 with libx264. The renderer uses Playwright Core. Set `FFMPEG` to the executable if it is outside your search path.

```sh
python -m pip install -r ../Figures/requirements.txt Pillow==12.0.0
npm install --no-save --no-package-lock playwright-core@1.62.1
npx playwright-core install chromium
python ../Supplements/Atlas/paths.py
python ../Figures/overlap.py --check
python verify.py
node test.cjs
node audit-3d.cjs
```

The [manifest](manifest.json) lists the input digests, path and scene locators. The verifier rebuilds the graph in memory, checks the HTML, compares all 38 displayed field pairs with the stored maximum errors, trace changes and bounds, decodes all nine movies and four GIFs and checks the [release hashes](SHA256SUMS). The browser test covers navigation, layout switching, touch input and the camera reset. The [3D audit](audit-3d.cjs) checks the identities and activation times of all 530 connections and 2,104 theorem tips in each layout. It also checks the framing at all 864 camera positions per film and measures the 17 label boxes.

To render the current graph, run the following commands after the checks.

```sh
python build.py
node vector.cjs
node render.cjs dendrite export 1080 36
node render.cjs fibers export 1600 36
node render.cjs pair gif 760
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

The SVG uses the same drawing commands as the last frame of the full graph. Its exporter checks the path count and reserves clear space for all 17 labels. The layout uses a fixed seed. Platform fonts, rasterization and video encoders can change the output bytes. The published hashes identify these exports. When updating the Lean snapshot, review source links, captions, module levels and the camera path before replacing the media and hashes.
