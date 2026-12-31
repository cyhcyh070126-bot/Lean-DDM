# Numerical evidence for Schwarz iteration

[Research overview](../../README.md) · [All figures](../../docs/FIGURES.md) · [Figure generator](render.py) · [Overlapping solver](overlap.py) · [Sweep data](overlap.csv)

Each row below separates the computation used to draw a figure from its mathematical source. The Lean kernel checks the linked declarations. Python evaluates examples and checks numerical records.

| Figure | Data or construction | Formal statements |
|---|---|---|
| 1. [Overlapping elements](overlap.svg) | [279 pairs of solves](overlap.csv) on 12 configurations | [Rectangle](../../DDM/Rectangle.lean) gives the continuum setting |
| 2. [Stopping and sampling](stopping.svg) | Harmonic functions evaluated analytically | [Stopping](../../DDM/Stopping.lean) · [Thin](../../DDM/Thin.lean) · [Budget](../../DDM/Budget.lean) · [Samples](../../DDM/Samples.lean) |
| 3. [Relaxation and norms](relaxation.svg) | [Condensed rods](../results.json), endpoint envelope and a two-coordinate recurrence | [Layers](../../DDM/Layers.lean) · [Contrast](../../DDM/Contrast.lean) · [SharpDN](../../DDM/SharpDN.lean) · [MetricExample](../../DDM/MetricExample.lean) |
| 4. [Projection rates](projections.svg) | Two-dimensional projections and orthogonal finite sums | [Planes](../../DDM/Planes.lean) · [Slow](../../DDM/Slow.lean) |
| 5. [Learned reactions](learned.svg) | [Fixed-mesh training](../trace_operator.py) and [reference histories](../trace_results.json) | [Conditional energy bounds](../../DDM/MatrixEnergy.lean) · [Refresh](../../DDM/Refresh.lean) |
| 6. [First GMRES step](transfer.svg) | [775 rational comparisons](../../Supplements/Atlas/overlap.csv) on 155 geometries | [Minimizers](../../Supplements/Atlas/OverlapFit.lean) · [Sharp endpoints and refinement](../../Supplements/Atlas/OverlapBounds.lean) |
| 7. [Recovered fields](fields.svg) | [1,860 reconstructions](../../Supplements/Atlas/reconstruction.csv) and internal perturbations | [Exact error](../../Supplements/Atlas/TraceRecovery.lean#L113) · [Perturbed fields](../../Supplements/Atlas/TraceRecovery.lean#L152) |

## Two interval problems

The [opening diagram](first_exchange.svg) uses the two exact affine error profiles in [the model](../../README.md#the-model). Run `python Experiments/Figures/first_exchange.py` to check the signed transfer, force balance and relaxation in rational arithmetic. Add `--write` to render the SVG. See the [guided Lean proofs](../../docs/Foundations.md).

## Reproduction from the repository root

Use Python 3.13 in a virtual environment. No external dataset is needed.

```sh
python -m pip install -r Experiments/Figures/requirements.txt
python Experiments/check.py --check
python Experiments/trace_operator.py --check
python Experiments/Figures/render.py --test
python Supplements/Atlas/overlap.py
python Experiments/Figures/transfer.py
python Supplements/Atlas/reconstruction.py
python Experiments/Figures/fields.py
```

* `python Experiments/Figures/overlap.py --check` runs the finite element study alone. CSV comparisons use relative tolerance $10^{-9}$ and absolute tolerance $3\times10^{-12}$.
* `python Experiments/Figures/render.py --test` checks the CSV, tests the formulas, retrains the network, compares the histories, renders all panels in memory and checks the header positions. It leaves tracked files untouched.
* `python Experiments/Figures/render.py` regenerates the CSV and the five pairs of PNG and SVG files.
* `python Experiments/Figures/render.py --check` additionally requires byte-identical PNG and SVG output. The reference environment uses Windows, Python 3.13.9 and the [pinned packages](requirements.txt). Fonts, rendering libraries and linear algebra backends can change the output bytes across platforms. CI uses the portable numerical tests.

The [page layout](../../Visualization/study_plates.py) places the panel letter at the left and centers each title above its plotting area. Bold labels distinguish the axes from the regular scale values. Exports require Times New Roman. A small number of mathematical symbols use STIX. In-memory tests can use Liberation Serif or STIX General on systems without Times New Roman. The PNG files use 600 dpi on white. The SVGs preserve glyph outlines.

The [Lean-PF plotting conventions](https://github.com/dazhizhao/Lean-PF/blob/main/experiments/release_atlas/plots.py) informed the typography. We reserve separate columns for quantitative scales. Figure 1 uses one color scale for both local errors. The two lower panels of Figures 1 and 4 share one centered key per figure. The code checks matching colors and symbols and a clear gap to the axis labels. The reference field uses the original 2:1 geometry and all 256 triangular cells.

## 1. A discrete solution independent of the sparse solver

On $[0,2]\times[0,1]$ use a uniform grid of spacing $h=1/M$, where $M=32,64,128$. Split each square along its southwest to northeast diagonal. In the order right angle, leg, leg, each triangle contributes

```math
K_T=\frac12
\begin{pmatrix}
2&-1&-1\\[0pt]
-1&1&0\\[0pt]
-1&0&1
\end{pmatrix}.
```

Set $d=1/s$ with $s=32,16,8,4$. The vertical cuts have grid indices $A=M+M/s$ and $B=M-M/s$. The two local matrices coincide after translation. We factor the interior stiffness once per configuration and solve with new boundary data on both subdomains each sweep. Exterior data are $xy$. This function satisfies the assembled interior equations at the nodes. The piecewise linear interpolant can differ between nodes.

The assembled interior stencil has central coefficient four and neighbor coefficients minus one. Subtract $xy$ and insert the vertical mode $\sin(m\pi j/M)$. The horizontal recurrence for its amplitude is

```math
\begin{gathered} v_{i+1}-2\cosh(\gamma_m)v_i+v_{i-1}=0,\\[7pt]
\gamma_m=2\mathrm{arsinh}\!\left(\sin\frac{m\pi}{2M}\right). \end{gathered}
```

Zero error at the exterior end gives the solution proportional to $\sinh(i\gamma_m)$. A full sweep multiplies the mode by

```math
\begin{gathered} \rho_{m,h}=\left[\frac{\sinh(B\gamma_m)}{\sinh(A\gamma_m)}\right]^2,\\[7pt]
\rho_m=\left[\frac{\sinh(m\pi(1-d))}{\sinh(m\pi(1+d))}\right]^2\\[7pt]
\text{in the continuum}. \end{gathered}
```

For every returned trace, the program checks its difference from $ay$ against

```math
\rho_{1,h}^{n+1}\sin(\pi y)+0.2\rho_{3,h}^{n+1}\sin(3\pi y)
```

to absolute tolerance $3\times10^{-12}$. The maximum error over both **nodal** fields must agree with the maximum incoming error to the same tolerance. Each run stops at the first pair with nodal error at most $10^{-8}$. The dashed line in panel (d) has slope two on log axes. The script checks that the observed factor-error ratios are within 1.5% of four on these meshes. This is a refinement diagnostic for one mode.

| CSV column | Interpretation |
|---|---|
| `mesh`, `denominator` | $M$ and $s$ |
| `n` | Zero-based sweep index, so the completed count is $n+1$ |
| `error` | Maximum absolute deviation from $xy$ at all local nodes |
| `change` | Maximum absolute difference between incoming and returned nodal traces |
| `bound` | Observed change divided by $1-(B/A)^2$ |
| `mode1_factor` | Exact discrete first-mode expression evaluated in binary64 |

## 2. Explicit harmonic trajectories

Here the height is $\pi$. For mode $m$ we evaluate $\log r_m=-2\mathrm{artanh}(s)$ with $s=\tanh(md)/\tanh(m)$ and use `expm1` for $1-r_m^2$. Panel (a) takes $m=1$ and $n=5$. Panel (b) uses $j=2,\ldots,11$ and $d_j=4^{-j}$. The products $n_jd_j$ tend to zero, stay at $1/4$, or diverge. In the middle case the first-mode error tends to $\exp(-\coth 1)$ because $(\log r_1)'(0)=-2\coth 1$. Panels (c) and (d) use $m=6$ and $d=10^{-5}$. The horizontal coordinate in (c) and (d) is $y/\pi$. The vertical coordinate in (c) is $x/a$. Panel (d) shows the incoming trace $U_5(a,y)$.

## 3. Two kinds of relaxation

Panel (a) plots the signed ratio $e_n/e_0$ after $n$ updates. For stiffness ratio 3 the signed error factor is $1-4\omega$. The script checks the half and quarter weights against the rational rod records. The eighth-weight curve follows the recurrence. The gray envelope in (b) is the maximum of $|1-2\omega|$ and $|1-4\omega|$. In (c) and (d) the matrix iteration starts at $e_0=(1,0)$ and applies $I-N^{-1}(N+D)/3$ eight times. The two contours are $e^\top Ne=2$ and $e^\top e=1$.

## 4. Exact planar projections and finite truncations

The horizontal and vertical axes in (a) follow $e_2$ and $f_2$, respectively. Panel (c) measures the loss $1-\lVert Tf_k\rVert^2$ at plane index $k$. Set $T=(I-P_W)(I-P_U)$ and $t_k=k/\sqrt{1+k^2}$. Projecting directly gives $`\|T^n f_k\|=t_k^{2n-1}`$ for $n\ge1$. The renderer checks powers of the two-by-two matrices. For $x_K$ proportional to $\sum_{k=1}^K f_k/k$ and normalized to unit length, orthogonality gives

```math
\|T^n x_K\|^2=\frac{\sum_{k=1}^K k^{-2} t_k^{4n-2}}{\sum_{k=1}^K k^{-2}},\qquad n\ge1.
```

Every finite truncation has a geometric bound. The quantifier over arbitrary null sequences belongs to the infinite-dimensional theorem.

## 5. A fixed-grid learned reaction

The renderer reuses the [experiment code](../trace_operator.py) to assemble the two stiffness matrices and reconstruct the reference field. It refits the same seed and checks the four iteration histories. Panel (b) plots each signed component of $\widehat r(z)-Dz$ as a percentage of $`\|Dz\|_2`$. Panels (c) and (d) use the stored trajectories. See the [training protocol](../README.md) for residual normalization, fallback decisions, model limitations and tolerances.

## 6. First step of restricted Schwarz GMRES

<p align="center"><a href="transfer.png"><picture><source media="(max-width: 680px)" srcset="transfer-mobile.svg"><img src="transfer.svg" width="1080" alt="Ratio of the full first step to the interface step under two overlap schedules"></picture></a></p><p><strong>Fig. 1.</strong> The horizontal axis counts interior nodes. The vertical axis gives the full step divided by the restricted step over 155 geometries.</p>

[Derivation](../../Supplements/Atlas/Transfer.md#3-an-arbitrary-overlap-on-a-one-dimensional-grid) · [Vector figure](transfer.svg) · [600 dpi](transfer.png) · [Renderer](transfer.py) · [Exact arithmetic](../../Supplements/Atlas/overlap.py)

The plots use $2m$ interior nodes as the abscissa and the step ratio $a_F/a_R$ as the ordinate. Each schematic uses 16 interior nodes. Each row shows one patch. The shaded nodes belong to both patch interiors. Each open diamond on one patch supplies a Dirichlet value to the other patch, marked by the vertically aligned diamond. The plotted input pair gives the two entries of the preconditioned residual. All other entries vanish.

Panel (a) uses $k=m-1$, so the overlap contains two nodes for every mesh. Panel (b) uses $k=m/2$, so half the interior nodes are shared. The panels have different logarithmic vertical ranges. In (a), the symmetric curve drops fastest because $L-k=3$ stays fixed under refinement. In (b), $L-k=m+1$ grows with the grid. The antisymmetric numerator $(L+k)^2$ is the same for both schedules.

Run `python Experiments/Figures/transfer.py --write` to regenerate this pair of files. Without flags, the script checks all 775 rational ratios and the shared node counts, renders the two panels in memory and checks their labels and SVG dimensions. The 48 markers use exact tabulated values at powers of two. The curves evaluate the derived formula at even half-sizes. Markers shrink where two curves nearly coincide. The two panels share a legend.

## 7. Reconstructing the global field

<p align="center"><a href="fields.png"><picture><source media="(max-width: 680px)" srcset="fields-mobile.svg"><img src="fields.svg" width="1080" alt="Global nodal solution and two local reconstructions for the ramp load"></picture></a></p><p><strong>Fig. 2.</strong> Compare the local reconstruction with its perturbation within each panel. At the interface both give the same value.</p>

[Derivation](../../Supplements/Atlas/Reconstruction.md) · [SVG](fields.svg) · [600 dpi PNG](fields.png) · [Renderer](fields.py) · [Comparison](../../Supplements/Atlas/reconstruction.py)

Both panels use the same ramp load, nodes 3 and 6 as transfer locations, and two common interior nodes in gray. The orange diamond replaces the reconstructed value at node 1. Every other coefficient stays fixed. On the right, all unperturbed patch values coincide with the global solution. Both fields in this panel pass the restricted residual check.

Run `python Experiments/Figures/fields.py --write` to regenerate the artwork. The renderer solves the tridiagonal systems and checks the plotted values against the exact error records. With no flags it runs these checks without rewriting the files.
