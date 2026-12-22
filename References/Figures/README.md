# How to read the six panels

[Vector PDF](examples.pdf?raw=1) · [Proofs and hypotheses](../Companions.md) · [Source comparisons](../EditionNotes.md) · [Rendering code](plots.py) · [Independent checks](check.py)

The panels use prescribed mathematical examples. They contain no fitted network, measured speedup or estimate from an industrial mesh.

## Changes in scale

![The trace error stays at one as field increments shrink. The residual coefficient approaches a ceiling as the curvature penalty grows.](increments.svg)

**(a)** The interface moves from 2 to 1 with target zero. On each side the increment decays linearly to zero over a length $h$. The sum of the two volume norms is $2\sqrt{h/3}$, while the new trace error is one. [Trace data](trace.csv) · [Mass polynomial and proof](../FieldStop.md)

**(b)** The seven free displacements of the fixed-end chain give a stiffness matrix $K_k=2A^\top A+kvv^\top$ with the incidence matrix $A$ and $v=(0,1,0,-2,0,1,0)^\top$. The lowest eigenvalue is the largest $s$ for which $s u^\top K_k u\le\lVert K_k u\rVert^2$ for all displacements. At $k=1$ it rounds to 0.3337. It remains strictly below $4-\sqrt{40/3}$ for any finite nonnegative $k$. The difference becomes smaller than a line width. [Eigenvalues](penalty.csv) · [Proof and normalization](../SchurAudit.md)

## A common parameter for two reflections

![With exact reflections the two curves meet at the minimum at four. With a defect budget on the first mode the minimum moves to two, and four can amplify an error.](transmission.svg)

The blue and orange curves give the individual worst return factors. The **larger** ordinate is the guarantee at a given $p$. The green marker minimizes that larger value.

```math
Q_i(p)=\left(\left|\frac{p-t_i}{p+t_i}\right|+\varepsilon_i\right)^2,\qquad (t_1,t_2)=(1,16).
```

**(a)** Both budgets vanish. The minimizing parameter is 4 and the factor is $9/25$. **(b)** With budgets $4/9$ and 0 the best common parameter is 2 and the factor is $49/81$. The square marks the factor $(47/45)^2$ at the old parameter. [Values](transmission.csv) · [Parameter intervals and explicit perturbation](../ModeBudget.md)

## Long-run growth and a finite test

![Power estimates approach 0.6 despite transient growth. Two coordinate probes can report less than one for a rank-one operator whose true norm is 1.2.](sampling.svg)

**(a)** For the fixed upper triangular matrix below, the first power root exceeds one. Both sequences tend to 0.6. We use the exact matrix norms numerically, before any random sampling.

```math
T=0.6\begin{pmatrix}1&2\\0&1\end{pmatrix},\qquad
a_K=\lVert T^K\rVert_2^{1/K}
   =0.6\left(\sqrt{1+K^2}+K\right)^{1/K}.
```

The series labeled *Weighted mean* uses weights proportional to $\exp(a_k)$ for $1\le k\le K$. The checker uses the closed form independently of the plotter's matrix powers. [Power data](powers.csv) · [Limit argument](../PowerTests.md)

**(b)** Vary $u=(\cos\theta,\sin\theta)$ in $A=1.2uu^\top$ and probe the two coordinate vectors. The measured maximum is $`M=1.2\max(|\cos\theta|,|\sin\theta|)`$. At 45 degrees it is about 0.849, even though $\lVert A\rVert=1.2$. Since the largest coordinate of a unit vector has magnitude at least $1/\sqrt{2}$, the certified upper bound is $\sqrt{2}M$. The example uses no probabilistic assumptions. [Directions](directions.csv) · [Coverage theorem](../ProbeCoverage.md)

## Reproduction

Run the following from the project root. Rendering uses NumPy 2.3.5, Matplotlib 3.10.6 and a local installation of Times New Roman. The check uses pdfplumber 0.11.9 and does not need a system font. SVG uses outlines and PDF embeds the fonts. Every pair shares the same 12-inch width, 17-point bold headings and panel letters, 13.5-point axis labels and 12.5-point ticks. Data curves differ in markers or line patterns as well as color. The common legend for the two transmission panels appears below both axes.

```sh
python References/Figures/plots.py
python References/Figures/check.py
```

The checker reads all rows of the five CSV files and reconstructs 2,029 plotted vertices in SVG coordinates. It verifies the penalty eigenvalue by a quartic factor of the [independent characteristic polynomial](../check_chain.py), tests the extrema on the plotted grid and inspects black axes, ticks, panel labels and embedded font families. The symbolic and sampled checks support the figure. The universal bounds require the linked Lean proofs.
