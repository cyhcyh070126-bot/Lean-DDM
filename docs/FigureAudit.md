# How to check the figures


[Plates 143–145](FIGURES.md#antiplane-shear-and-interface-balance) use [rational interpolation](../References/strip_test.py). A six-row global solve and the two four-row subdomain solves agree on the reference field. The comparison checks all four interior residual entries, both modal errors and the two remaining reaction entries at each of 52 states. The aspect-ratio sweep checks 273 pairs against the closed form. Both displacement fields share one scale. Their pointwise difference has its own scale.

[Home](../README.md) · [Figure index](FIGURES.md) · [Methods and numerical results](Results.md) · [Proof coverage](ScientificReview.md)

The [44 plates on BDDC, matrix tests and interface reactions](../References/Interfaces/scaling.pdf?raw=1) use 21 grid pairs, two exact inclusion calculations, 81 conductances, nine pairs of networks, 81 coupling shares and 1,681 pairs of independent couplings. Plate 9 checks two diagonal weights on 1,681 pairs and 181 jump angles, including both axis directions. Run `python References/Interfaces/check_scaling.py --plates` to check the file digests, 48,945 SVG samples, cell assignments, numeric records, embedded Times and STIX fonts and panel alignment. The [matrix experiment](../References/Interfaces/scaling.py) independently checks peak and unit eigenvalues.

Plates 10–13 compare [1,089 pairs of optimal values](../References/Interfaces/bounded.csv), [546 samples of each excess curve](../References/Interfaces/excess.csv), [601 rescaled coordinates](../References/Interfaces/layer.csv) and [513 finite-width peaks](../References/Interfaces/finite.csv). The checks distinguish the value on an axis from the limit through positive ratios. For the last plate, the data extend to 256 and the drawing stops at 32. The stationary equation is tested independently of the displayed rounding. The formulas and the plotted quantities are defined in the [bounded-weight study](../References/Interfaces/Bounded.md).

Plate 20 in the [interface volume](../References/Interfaces/scaling.pdf?raw=1) and plate 91 in the full book compare a rationalized eigenvalue calculation with the sharp quadratic coefficient at positive tilt. The [436 records](../References/Interfaces/tilt.csv) include the one-sided limit. Plate 21, also plate 92 in the full book, uses [401 planar directions and 36 block tests](../References/Interfaces/blocktest.csv). The check recovers each displayed zero and one. It also tests noncoordinate spans and repeated vectors. The diagonal records a worst fitted loss at full dimension. Dependent vectors can still give zero loss.

Plates 22–31 use [rational data and one quadratic field](../References/Interfaces/scaling.py). Local pages 22–25 correspond to plates 93–96 of the book and compare designs for partial losses. Pages 26–27 are plates 97–98 and distinguish smooth changes of active constraints from corners. Page 28 is plate 99 and traces a rank-one discrepancy through twelve updates. Pages 29–31 (plates 100–102) check two endpoint stiffnesses, the trace score under a gain constraint and signed cancellation between two inexact solves. Run `python References/Interfaces/check_critical.py` for independent comparisons of the finite test, multiplier intervals and matrix inequalities.

Pages 32–36 correspond to plates 103–107. The [one-step bound](../References/Interfaces/Oblique.md) uses rational brackets for the critical cost. The [spectral comparison](../References/Interfaces/Spectral.md) checks the two crossings of the unit circle, the relaxation limits and 402 pairs of thresholds. The [completion example](../References/Interfaces/Completion.md) has 501 points on a parabola and 330 on a circular arc. Run `python References/Interfaces/check_planar.py` for the separate check on 90,413 admissible matrices. The grid calculation uses the trace, determinant and principal minors directly.

Pages 37–41 correspond to plates 108–112. The [fixed and alternating trajectories](../References/Interfaces/cycle.csv) start from the same normalized vector. The [finite-horizon data](../References/Interfaces/exchange-envelope.csv) compare a matrix norm with a closed expression and propagate the maximizing pair for twelve exchanges. The [relaxation study](../References/Interfaces/optimal-exchange.csv) checks 603 budgets against direct minimization. The [probe calculation](../References/Interfaces/balance.py) encloses the two branches and their crossing by rational arithmetic. The [chord calculation](../References/Interfaces/probe-chord.csv) encloses the optimal contraction margin at 101 equally spaced spectral margins. The gap is positive at all 99 interior points.

Pages 42–44 correspond to plates 113–115. The [weight comparison](../References/Interfaces/weighted-switch.csv) samples the shift at 201 points and follows six states of a rational recurrence. A separate check forms 272 reflected pairs with rational entries and applies both steps to the initial vector. Each pair returns exactly below the sign-reversal cost. The [varying-budget experiment](../References/Interfaces/varied-exchanges.csv) checks three trajectories against exact products and varies the response to one fixed matrix at 101 weights. The [redundant measurements](../References/Interfaces/redundant-frame.csv) test 262 allocations and losses, including the two changes of spectral branch. Each contraction threshold lies in a rational interval of width at most $10^{-14}$.

Plates 14–19 in the BDDC volume correspond to plates 85–90 in the [figure book](FIGURES.md). These six [primal stiffness tables](../References/Interfaces/Phases.md) precede the positive-tilt calculation.

| Quantity | Samples | Independent comparison |
|---|---:|---|
| [Coupling and thresholds](../References/Interfaces/phase.csv) | 438 | Eigenvalues of the assembled operator and fitted tests on the axis and the equal jump |
| [Fitted quotients](../References/Interfaces/primal.csv) | 401 ratios | Four box-constrained fits per ratio, each divided by the fitted value on the axis |
| [Paths to the tie](../References/Interfaces/fan.csv) | 141 widths | 700 interior eigenvectors and the limiting set at the common endpoint |
| [Mixtures](../References/Interfaces/mixed.csv) | 401 rows | Fits over both offsets and evaluation at the prescribed common offset |
| [Weight sensitivity](../References/Interfaces/sharp.csv) | 401 rows | The four edges of the unit square in the maximum norm at 399 interior couplings and a separate displacement calculation |
| [Quadratic contact](../References/Interfaces/contact.csv) | 481 displacements | Spectral comparison and the characteristic equation near both zeros of the slack |

The 2,263 rows include endpoint limits in the direction and slope tables. The number of table rows differs from the number of coordinates read from the plots. The vector checks count paths and markers, including points delimiting the filled regions.

## Nonlinear force exchange and measurement weights

[Plates 116–142](FIGURES.md) cover the displacement fields, the paths to equilibrium, the response of the accelerators, reaction estimates, weight thresholds and the effect of signed feedback. The [data guide](../References/Interfaces/Coupling/Data.md) specifies how to regenerate the illustrations. Run `python References/Interfaces/Coupling/audit_figures.py --pdf` to check the 86 file digests, match the titles and letters of the 57 panels across two layouts and inspect the 27 vector pages and their embedded fonts.

The [interpolation study](../References/Interfaces/Coupling/Path.md) holds the network fixed while varying the fraction of the force discrepancy. The [iteration study](../References/Interfaces/Coupling/Shear.md) uses the full learned force. The [weight bounds](../References/Interfaces/Coupling/Weights.md) concern a family of linear exchanges. The horizontal coordinates of these studies therefore have different meanings.

## Interface and iteration examples

The [nine paired plates](../References/Figures/README.md) use fourteen CSV tables. The [checker](../References/Figures/check.py) compares the mathematical values, axes, highlighted points, font families and coordinates in the SVGs and the PDF. The [proof diagram checker](../References/Figures/branch.py) verifies 21 direct references in the weighted Schwarz diagram and another 21 in the [optimal cut diagram](../References/Figures/cut_proof.svg). The numerical checker also verifies the real crossing in both panels against the exported SVG and PDF coordinates. It excludes inferred and transitive links unless a proof uses the input directly.

## What each figure measures

| Figure | Source of the plotted quantities | How to check the interpretation |
|---|---|---|
| [Proof graph](figures/proof-graph.pdf) | The [Atlas](../Supplements/Atlas/declarations.csv), [Probes](../Supplements/Probes/claims.csv) and [companion](../References/companion_theorems.csv) exports | Follow an edge from a prerequisite to its user. A short stem attaches a theorem to its module. Only the directed module connections represent dependencies. [Graph conventions](../Visualization/README.md#reading-the-graph) |
| [Displacement and force](figures/reaction-check.svg) | [Seed 617, direct and guarded iterations](figures/matched.csv) | Compare the force imbalances at update 27. The coordinate check maps all 110 line vertices to the iteration indices and log-scaled values in the CSV. The field bound first meets the tolerance at update 29 in the guarded run, beyond the plotted interval. |
| [First exchange](../Experiments/Figures/first_exchange.svg) | [Two scalar problems](Results.md#the-model) | On the overlapping intervals multiply the two trace ratios. On the split rod apply the negative left reaction to the right half before mixing the new displacement with the old one. |
| [Seven-node histories](../Experiments/traces.svg) | [Individual updates](../Experiments/trace_results.json) and the [assembled matrix](../Experiments/trace_operator.py) | Each of the 82 samples uses the FE residual at that iterate. A hollow marker identifies a fallback or refresh for the next update. |
| [Reaction bounds](figures/reaction-bounds.svg) | [Five fitted traces](../Experiments/ReactionBounds/results.json) on [nonmatching meshes](../Experiments/ReactionBounds/README.md) | The original error interval and the upper bound after correction refer to different displacements. The compliance experiment in panel (d) has its own sequence of measurements. |
| [Material catalogue](figures/material-catalogue.pdf) | [112 trials](../Visualization/catalogue.csv) and [the correction formulas](ReactionReuse.md#finite-catalogue-check) | Each number is an upper bound rounded upward in millionths. The independent solution supplies the actual error. An inconclusive upper bound can occur even when the error meets tolerance. |
| [Tube section](figures/tube-section.svg) | [144 iterates](figures/tube_p2.csv) and the [section protocol](../Supplements/Refinement/README.md#reproduce-this-study) | Compare the unaccelerated map defect and the error against the tied FE solution. The [force check](TubeBalance.md) requires two additional FE solves at each sampled trace and uses a different normalization. |
| [Seven solver figures](figures/solver-figures.pdf) | [Page-by-page inputs and reproduction steps](FIGURES.md#reproduce-the-numerical-figures) | Each caption identifies its mesh or loading protocol. A count of local Newton calls omits costs such as training and residual evaluation. |

## Reproduction checks

Run these commands from the repository root in a Python 3.13 virtual environment. Keep Python assertions enabled.

```sh
python -m pip install -r Experiments/Figures/requirements.txt
python -m pip install sympy==1.14.0 mpmath==1.3.0 pdfplumber==0.11.9
python Verification/check_evidence.py
python Verification/check_results.py
python Verification/Scripts/check_readme.py
python Visualization/catalogue.py
python Visualization/reaction_check.py
python Visualization/check_points.py
python Visualization/check_pdf.py
python Visualization/axis_labels.py
python Visualization/check_typography.py
python Visualization/check_sources.py
python Visualization/poisson_figures.py
```

The [rational calculation](../Visualization/catalogue.py) tests the error bounds before rounding and compares the CSV. The SVG byte comparison also requires Times New Roman in the reference rendering environment. To repeat the training of the five nominal predictors first run [the reaction study](../Experiments/ReactionBounds/study.py) with the procedure in its [guide](../Experiments/ReactionBounds/README.md).

The [independent check](../Visualization/check_points.py) assembles element gradients from coordinates. It imposes the trace interpolation directly in a 156-variable system and solves for all 16 material patterns. It compares seven quantities for each trial against the CSV with absolute tolerance `2e-13`. This calculation uses floating point. The rational calculation determines which cases pass.

The reaction plot check compares the exported SVG coordinates with the input data transformed to the display scale. It checks 185 cell polygons and colors, 17 offset interface markers, three traces including both endpoints, the tolerance line, five error intervals, measured trial errors and corrected upper bounds. It also checks the seven widths and the dashed upper bound in the separate center experiment. The coordinate tolerance is `2e-6` print points. These checks verify the mapping from archived numbers to the graphic.

The same script checks the positions, fills and printed integers in all 224 SVG cells. It checks the four line paths, sample coordinates, marker types and tooltips of the seven-node histories. The [PDF check](../Visualization/check_pdf.py) checks the reaction panel headings and legend text, reads the printed integers at their expected row and column positions, checks all 31 proof graph labels, and checks the seven solver page titles and page numbers. It also checks all eight titles, captions and source lines in the [Poisson print edition](figures/poisson-figures.pdf). The PDF text check does not recover contour values from rendered images.

For the animated graph, follow the [browser setup](../Visualization/README.md#reproduce-the-animations) and run these commands in `Visualization`.

```sh
node check_export.cjs
node audit-single.cjs
```

The first test compares both exported animations with the 3D projection at 28 keyframes each. Each cubic stores integer offsets from its start. The checker reconstructs all three absolute points before comparing them with the projected controls and endpoint. The second samples the camera path. These tests cover geometry in the reference browser. Player settings, reduced motion and display scaling can change the presentation.

## Numerical figure typography

The palette check reads the published files. Across 34 Matplotlib figures it checks label fills, tick strokes and axis spines. Ticks, axis labels, panel letters and headings stay black. Series annotations and material cell values have separate identifiers. The check verifies their colors and counts so that an export that loses those distinctions also fails. White lettering is reserved for dark material cells, load bars and subdomain labels. The separately drawn [iteration history](../Experiments/traces.svg) has its own checks for black text and axes. These checks leave the data colors and light gridlines independent of the lettering. The PDF check also reads the fill color of each character in the five numerical volumes.

The [axis label check](../Visualization/axis_labels.py) reads axis and color bar titles from the SVGs. It distinguishes the titles from the tick labels, legend entries and panel headings. It also checks literal axis titles in Python and tests the original trace and penalty labels as regression cases. The shared plotting style checks the labels of each live axis before export, including the raster Poisson comparisons.

[The export check](../Visualization/check_typography.py) reads the glyph references in 16 SVGs, verifies the lettering and relative size of 57 panel labels, and samples the heading, axis, tick and legend sizes on the reaction and material figures. It checks the font names in the text layers of 18 pages across five numerical PDFs. In the solver volume the plotted text consists of paths. The PDF check there covers the surrounding text.

The numerical lettering uses Times New Roman. The gradient, transpose and star symbols use STIX where needed. The proof graph, the website and the host platform's Markdown styling are outside this numerical figure check.

## Formula rendering

Run the [MathJax check](../Visualization/check_math.cjs) from a Git checkout with Node.js installed. These commands use a POSIX shell.

```sh
npm install --prefix build/math --no-save --no-package-lock --ignore-scripts mathjax-full@3.2.2
NODE_PATH="$PWD/build/math/node_modules" node Visualization/check_math.cjs
```

The front page, the [projection](../References/Interfaces/README.md), [mesh](../References/Interfaces/Mesh.md), [weight comparison](../References/Interfaces/Contrast.md) and [bounded-weight](../References/Interfaces/Bounded.md) chapters, the studies of [weighted products](../References/Interfaces/Switching.md), [feedback](../References/Interfaces/Vary.md) and [redundant probes](../References/Interfaces/Frame.md), the [source notes](../References/Interfaces/ScalingSources.md) and the [algebraic derivation](Blueprint/Contrast.md) use a display width limit of 37 ex in the MathJax SVG check. This limit leaves room for surrounding margins at the reference phone size. Browser font settings can change the available width. The [typography test](../Visualization/check_typography.py) inspects the outlined glyphs of the theory panels, including the separate bold letters and centered bold headings.

The [formula check](../Visualization/check_math.cjs) typesets the mathematics in tracked Markdown files as SVG with MathJax. It skips fenced source code and checks for unmatched delimiters, missing glyphs and formulas in link text. The [page check](../Verification/Scripts/check_readme.py) flags display equations inside collapsible sections and checks that single-line Lean citations on the front page start at declarations. A reader must still compare the hypotheses in each statement with those in the text.

GitHub can recognize a formula in the Markdown and still reject a command when the browser renders it. In the integer and graded cut criteria, Chrome displayed raw TeX with an error naming `operatorname`. The check now rejects both forms of this command. The [cut formulas](../README.md#optimal-reconstruction-after-two-parallel-updates) use a named set of minimizers. For a release review, inspect the rendered page as well as the local SVG output. The two cases of the integer formula and both inequalities in the resistance criterion should be visible.

The release review additionally compared the TeX source with the formula elements returned by GitHub. This separate comparison can catch a formula that disappears during Markdown processing. For example, placing the link on the name of a quantity leaves its formula available for typesetting. For inline math, Markdown can also strip the backslash from a literal brace, a thin space or a norm delimiter. The checker requires a protected code span or a named delimiter in these cases. The local script cannot check future changes in GitHub’s renderer.

## Coverage of the figure review

The first set of numerical plots covered 15 files in [Experiments/Figures](../Experiments/Figures/), 19 supplementary SVGs and five plots in [the figure directory](figures/) (`reaction-bounds`, `trace-fields`, `trace-loads`, `tube-balance` and `tube-section`). Reproducing a plot from archived fields or training records checks the rendering step. Repeating a fit or solving a new volume problem requires the corresponding experiment and its inputs.

The [common-mesh comparisons](FIGURES.md#common-mesh-comparisons) have a dedicated generator. The current eight PNGs replaced earlier renders. All eight matched a second export pixel for pixel in the review environment. The counts refer to individual files, including multiple formats of the same plot.

The [films and loops](FIGURES.md#proof-graphs), the stills and both HTML viewers use 235 modules. The finite element sweep animation shows solution fields on the original grid. The original [core atlas](../Visualization/Website/index.html) has a separate scope.

Lean checks formal statements under their hypotheses. Plot reproduction, formula rendering and agreement with recorded runs are separate checks. None of these checks establishes research priority.

## Reflected triangular meshes

The [five pairs of panels](../References/Interfaces/mesh.pdf?raw=1) use the [assembled mesh data](../References/Interfaces/mesh.py). The grid and nodal comparison use 4 and 16 intervals, respectively. The two coarse functions use 12 intervals and one common scale. The [weight plot](../References/Interfaces/refinement.svg) distinguishes the analytical line from the matrix eigenvalues. For the trace comparison the reference and weighted values coincide to plotting precision. Hollow markers preserve the underlying reference line. The [detail](../References/Interfaces/weight_detail.svg) enlarges the interval from 0.032 to 0.087. The two sample markers are entries from the original sweep. Signed errors are computed from the two response columns minus the reference column. The check uses the full 17-node sine profile, including both extrema.

```sh
python References/Interfaces/mesh.py
python References/Interfaces/draw_mesh.py
```
