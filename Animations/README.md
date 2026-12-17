# From Schur elimination to accelerated interface solves

[**Watch the 40 s film**](cinema.mp4) · [Portrait cut, 18 s](portrait.mp4) · [Download the interactive graph](explorer.html?raw=1) · [Compare two overlaps](#two-overlap-widths)

[![A branching Lean dependency graph grows beside close-ups of eight results on domain decomposition.](proof.gif)](cinema.mp4)

**Try it offline.** Save [explorer.html](explorer.html?raw=1) and open the file in a browser. Choose **Replay** or drag the timeline. Rotate the graph by dragging it. Search for `DDM.TraceRecovery.exact_error`, then follow its users to see which proofs need the reconstruction identity. The file includes theorem excerpts and references. Opening a full source on GitHub requires repository access.

## Reading the graph

The [export](../Supplements/Atlas/) at [49f7fd49](https://github.com/cyhcyh070126-bot/Lean-DDM/tree/49f7fd49eaf0df412fad3979f1ab87f070ef29b5) contains **4,516 declarations** and **18,289 distinct direct references** between different declarations. A reference may occur in the type, the body or both. The explorer retains those distinctions.

- **150 large points** represent source modules. **519 directed connections** group references across modules, from prerequisite to user. The white path follows 17 of these connections across 18 modules. It is one longest path at this resolution.
- **2,067 small tips** mark theorem records with a source position. A short stem associates a theorem with its module. Intra-module dependencies remain accessible through the declaration panel.
- Growth follows a topological ordering of modules. Color and spatial depth help separate nearby branches. The eight close-ups visit several branches. Consecutive scenes need not depend on one another.

The split screen, progressive growth and portrait view take inspiration from [MIT LAMM’s multiscale fracture visualization](https://github.com/lamm-mit/multiscale-fracture-lean/blob/6f32aaf17294dfb8ec21b880b705d37b4b0c9917/viz/animation/README.md). The layout, drawing code, camera motion and data here are specific to Lean-DDM.

## Eight results in the film

The displayed formulas abbreviate the results. Follow each source link for the hypotheses and proof.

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
```

The [manifest](manifest.json) lists the input digests, path and scene locators. The verifier rebuilds the graph in memory, checks the HTML, compares all 38 displayed field pairs with the stored maximum errors, trace changes and bounds, decodes both movies and GIFs and checks the [release hashes](SHA256SUMS). The browser test exercises navigation and layout at desktop and phone widths.

To render fresh copies, run the following commands after the checks.

```sh
python build.py
node render.cjs cinema export 1920 40
node render.cjs portrait export 1120 18
node render.cjs cinema gif 832
python sweeps.py
```

The layout uses a fixed seed. Platform fonts, rasterization and video encoders can change the output bytes. The published hashes identify these exports. When updating the Lean snapshot, review source links, captions, module levels and the camera path before replacing the media and hashes.
