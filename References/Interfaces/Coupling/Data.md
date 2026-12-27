# Computations and evidence

This directory accompanies [the study of learned reactions](README.md). The [Lean declarations](../ForceProofs.md) state mathematical implications for real numbers, operators and sequences. Their proof terms and the computational tests have separate checks.

## Reproduction

From the repository root, with the pinned Lean and Mathlib environment and Python 3.12 or 3.13, run

```sh
lake env python References/Interfaces/check_force.py
lake env python References/Interfaces/replay.py
python -m pip install -r References/Interfaces/Coupling/requirements.txt
python References/Interfaces/Coupling/reproduce.py
```

Use a standard interpreter with assertions enabled. The [driver](reproduce.py) assigns one thread to the numerical libraries and runs each check in a new process. The six ball-arithmetic scripts use 896 bits. The checks compare to the stored data without replacing them. The SVG and checksum audit requires no font installation. PDF inspection and regeneration have [additional requirements](#figures).

### Checking the reading list

The driver compares the [source index](Sources.md) with its [records](sources.json). For a separate passage check, place the indicated PDF editions in a directory using `<id>.pdf` for each record. Run the following command with PyMuPDF 1.27.2.3.

```sh
python References/Interfaces/Coupling/sources.py --pdf-dir ./editions
```

The optional check compares SHA-256 digests, sheet counts and short text markers. A different file can have the same title and numbering. If a publisher has replaced a file, verify the edition before comparing the text. The check uses only local files.

### What is checked

| Evidence | Procedure |
|---|---|
| [Lean force theorems](../ForceLoop.lean) and [switching theorems](../DualPrimal.lean) | The two checkers rebuild, inspect axioms and compare proof dependencies. |
| [Bar](Bar.md) | [Independent residual and fit checks](check_bar.py), [trajectory reconstruction](fitted_bar.py), [dyadic perturbation](sensitivity.py) |
| [Local reads](Bounds.md) | [Analytic thresholds](read_cost.py) and [independent finite disk tests](check_cost.py) |
| [Shear fields](Shear.md) | [Regenerate the supervised fits](freeze.py), [assemble the elements independently](check_shear.py) and compare the saved paths with [the numerical solver](study.py) |
| [Local enclosures](data/confirmed.csv) | [Independent real assembly, reaction checks and finite accelerated trajectories](enclose.py) |
| [Continuation](Path.md) | [Approximate branch and trial vectors](force_path.py), [ball enclosures of the discrete witnesses and uniform constants](verify_path.py) |
| [Stability](data/stability.csv) | [Enclose spectra and guard events](stability.py), extending the seven initial budget limits |
| [Correction](Correction.md) | [Harmonic test](harmonic.py), [tangent transfer](tangent.py) and [common step](line.py) |
| [Charts](figures/coupling.pdf) | [Profiles](profiles.py), [figure generator](figures.py) and [asset checks](audit_figures.py) |

The interval computations are separate from the Lean kernel. They treat the coefficients and trial vectors stored in [the model file](data/shear_weights.json) as exact dyadic inputs. Grid geometry and applied loads are assembled independently. The calculations use Arb real and complex balls through python-flint. Certificates depend on these arithmetic routines, the implementation and the association between the problem data and the theorem hypotheses. Neither BLAS roundoff during training nor the behavior of other floating-point solvers is enclosed by these certificates.

### Numerical records

The zero-based model index selects one of 12 combinations, ordered first by grid pair, then contrast and then cubic coefficient. The five [load cases](Shear.md#fit-and-loads) repeat for every model.

| Table | Contents |
|---|---|
| [Cases](data/shear_cases.csv) | 60 problems. Unprefixed measurements are made at the FE trace, `at_proxy_` measurements at the proxy center. |
| [Solves](data/shear_solvers.csv) | 25 methods on the same 60 problems. The final state and work counts are given separately. |
| [Histories](data/shear_histories.csv) | 2,223 states for model and load pairs (1, 3), (9, 4), (8, 2). Trace moves, free corrections and restart visits retain their distinct actions. |
| [Force path](data/shear_path.csv) | 2,460 sample values at 41 mixing fractions per load. The [additional vectors](data/path_trials.json) bracket the crossings. |
| [Batch times](data/timing.csv) | Observed minimum, median and maximum in seconds for each of the 25 methods. |

The column `same_field` is the **absolute** norm of the prediction error evaluated against the FE extension at the same trace. For the first [prediction plot](README.md#equilibrium-and-accuracy) it is divided by `whole_norm` at the physical solution. The nodal and harmonic force errors and both residuals use the nonzero load norm. The displacement response error uses $\lVert C f\rVert$ as denominator. The relative tangent error uses the spectral norm of the physical tangent. Full and trace errors are relative to their respective solution norms. A guess that violates the guard is counted in `iterations`. The error reported at `last_evaluation` belongs to the last evaluated state. Neither a guard nor a step limit is classified as convergence.

### Reading the integer bounds

Divide the stored integer by the listed scale. Lower endpoints are rounded down and upper endpoints up. The values below describe decimal **serialization**, separate from the ball precision. Model, load, iteration counts, branch flags and ranks are literal.

| File | Fields | Scale |
|---|---|---:|
| [confirmed](data/confirmed.csv) | Relative and root error bounds with suffix `ppb`, `radius_ceiling` and `restart_radius` | $10^9$ |
| | `equilibrium_bound` and `defect_bound` | $10^{15}$ |
| | `location_bound` | $10^{12}$ |
| | `spread_bound_1e4` | $10^4$ |
| | `relative_radius` | $10^6$ |
| | `corrected_bound` | $10^9$ |
| | `derivative_bound`, `linear_gap`, `nonlinear_gap`, `inverse_bound` and `schur_remainder` | $10^5$ |
| [path bounds](data/path_bounds.csv) | `lo`, `hi`, `safe`, `excluded`, `critical_lo` and `critical_hi` | $10^{10}$ |
| | `bias_lo` and `bias_hi` | $10^{12}$ |
| | `radius_ppb`, then `tangent_ppm` and `ceiling_ppm` | $10^9$, $10^6$ |
| [stability](data/stability.csv) | `closest_lower`, step endpoints and spectral radii | $10^9$ |
| | `ball_upper` | $10^6$ |
| [harmonic](data/harmonic.csv) | Trace and field intervals, `free_gap` and `radius` | $10^9$ |
| | `defect` | $10^{15}$ |
| [tangent](data/tangent.csv) | All normalized residual, error and bound columns | $10^{18}$ |
| [line bounds](data/line_bounds.csv) | `curvature_floor` and `bound_center` | $10^4$, $10^9$ |
| | `bound_75`, `bound_8285` and the three measurement prices | $10^6$ |

The `path_bounds` radius is relative to the load norm. The force bias is measured at the physical root. In a crossing row, `critical_lo` and `critical_hi` bound the product of the root bias and the critical fraction. Blank entries in a `within` row indicate that the path remains below the target up to and including one. A missing entry time in the stability table is encoded by $-1$.

### Other tables

* The [bar coefficients](data/bar-fit.csv), [ten solver paths per load](data/bar-history.csv), [stability sweep](data/bar-stability.csv), [critical rates](data/bar-rates.csv) and [perturbed coefficients](data/sensitivity.csv) separate changes in the equation from changes in the update.
* The [stored anchors](data/bar-memory.csv) and [horizon family](data/bar-horizons.csv) use piecewise linear laws. The [training grid](data/bar-force.csv) and [central cell](data/bar-hidden.csv) use the ReLU perturbation. The pullback column is left blank where the displayed construction does not evaluate a derivative.
* [Scalar tests](data/sampling.csv), [nonmonotone continuation](data/hinged_path.csv), [restart factors](data/restarts.csv), [directional thresholds](data/margins.csv) and [switching prices](data/weights.csv) evaluate the formulas on the corresponding study pages. They are illustrations of mathematical results.
* [Exact reaction reads](data/observations.csv) and [block selection](data/blocks.csv) use independent uncertainty sets. The former reports the square roots of the squared prices from the proof.

## Resource accounting

In [the shear driver](study.py) one assembly evaluates the joint physical residual, with or without its derivative. A tangent built in the same pass counts once in each respective column. Further evaluations for acceptance tests and line searches count as new assemblies. A full equilibration at fixed trace may use several assemblies. The tally of complete subdomain equilibrations excludes individual free Newton updates and evaluation of harmonic reactions. The initial fit, mesh assembly, static reference factors and diagnostic comparisons are excluded from solver work.

The [recorded timings](data/timing.csv) were measured on an Intel Core i9-13900H with one numerical thread. The driver forms the 60 inputs in advance, runs one warm-up batch per method, then runs eleven batches with order permuted by a generator seeded at 179. It measures wall time with `perf_counter`. To make a new measurement, set the BLAS and OpenMP thread counts to one before starting Python, then run

```sh
python References/Interfaces/Coupling/study.py --time 11
```

This prints a new CSV to standard output. Timing values depend on the machine, numerical libraries and concurrent load. They are excluded from equality checks across installations. The historical timing table is included in the figure checksum.

## Figures

The [generator](figures.py) needs Times New Roman regular and bold, Matplotlib and the shared [plot settings](../../Figures/plots.py). Install PyMuPDF to inspect fonts and vector content. From the repository root, render a preview and check the stored files with

```sh
python References/Interfaces/Coupling/figures.py --preview preview-coupling
python References/Interfaces/Coupling/audit_figures.py --pdf
python Visualization/axis_labels.py
```

A preview can be restricted with `--select fields history path`. Without `--preview` the generator rebuilds [the PDF](figures/coupling.pdf), the desktop and mobile SVGs and [the checksum manifest](figures.sha256). Run the audit again after generation. The 83 entries cover the generator, the PDF, 52 SVGs and 29 data files.

The checks in `reproduce.py` leave the stored coefficients unchanged. Regenerating with `freeze.py --write` may select slightly different dyadic values on another LAPACK installation. Such a run defines a different experiment. Regenerate the downstream histories, continuation witnesses, enclosures, timings and plots together before drawing conclusions for a new fit. In particular, matching the training error is insufficient to reuse the existing root certificates.

[Study overview](README.md) · [Sources](Reading.md) · [Lean proof index](../ForceProofs.md) · [All plates](figures/coupling.pdf)

## Displacement map comparison

[Plate 27](figures/comparison.svg) uses [eleven rows of rational data](data/comparison.csv). Each row contains a trial coordinate for the two response curves and the two iterates after the indicated number of updates. These are independent axes. Run `python References/Interfaces/Coupling/comparison.py` to verify the decimal round trip, fixed points, closed-form iterates and boundary values in the [comparison](Comparison.md). Add `--write` to regenerate the CSV.
