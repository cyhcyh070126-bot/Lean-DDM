# Error bounds and correction of a learned trace from one exact reaction

[Proofs](../../Supplements/Probes/README.md) · [Data](results.json) · [Experiment](study.py) · [Training code](../trace_operator.py) · [Plot](plot.py) · [Vector PDF](../../docs/figures/reaction-bounds.pdf?raw=1)

All five neural iterations ended with a displacement increment below $10^{-11}$. After the material change, all five traces exceeded the squared energy error tolerance of $10^{-3}$. One reaction evaluation per trial established this failure and supplied a column for updating both stiffness bounds. The resulting corrections had squared energy error bounds below $7.2\times10^{-4}$ in every case.

<p align="center"><a href="../../docs/figures/reaction-bounds.svg"><picture><source media="(max-width: 680px)" srcset="../../docs/figures/reaction-bounds-mobile.svg"><img src="../../docs/figures/reaction-bounds.svg" width="1080" alt="Two nonmatching meshes, target and predicted traces, loss intervals for five independent fits, and decay of the compliance interval under center probes"></picture></a></p>

**Fig. 1. Reading the panels.** In (a) the circles and squares are offset horizontally for legibility. Both sets are on the same interface. Panel (b) shows seed 617 on the seven coarse degrees of freedom with the prescribed zero endpoints. In (c) the orange intervals bound the original trials, the dots use a reference solve and the triangles give upper bounds for replacements. Panel (d) starts a separate experiment with the same material and load. It queries the weighted center at every step, including the first. It does not start with a neural prediction. $t$ is the displacement trace at height $y$. The index $k$ counts additional reaction queries.

## Problem and assembly

Consider a dimensionless scalar diffusion problem on two unit squares with homogeneous exterior Dirichlet data, zero body load and a nonzero discrete interface load. Each cell has a rising diagonal. The left and right grids have 8 and 11 cells per side, respectively. There are 128 and 242 linear triangles, 49 and 100 interior unknowns, and 7 and 10 free edge nodes. The assembled problem has 156 free unknowns. A rectangular matrix $R$ evaluates the left piecewise linear trace at the right edge nodes. The right reaction returns by $R^\top$, preserving discrete virtual work. Equality at the sampled nodes does not imply that the two piecewise linear traces agree between nodes.

In zero-based left-cell coordinates $(i,j)$ the coefficient is 2 on the two patches described below. Elsewhere it is $1/2$ if $i\ge4$ or $j\le1$ and $3/2$ otherwise. The right and nominal left coefficients are both 1.

```math
\begin{gathered} (i\ge5\ \text{and}\ j\le3)\\[7pt]
\text{or}\quad (1\le i\le3\ \text{and}\ j\ge4). \end{gathered}
```

Let $D_0,D,E$ denote the nominal left, target left and right Schur matrices. With $N=R^\top E R$ and $j=1,\ldots,7$, set

```math
\begin{aligned} L&=N+D_0/2,\quad A=N+D,\\[7pt] U&=N+2D_0,\\[7pt]
f_j&=\frac{j(8-j)+3(j\bmod 2)}{128}. \end{aligned}
```

Element energy comparison and Schur monotonicity give $L\preceq A\preceq U\preceq4L$. The script also checks strict positive pivots of the three gaps and $L$, and verifies $LU\ne UL$ in rational arithmetic. It compares both constant-coefficient Schur matrices against an independent triangle assembly. A monolithic binary64 solve with the same interpolation constraint agrees with the two reconstructed fields to absolute tolerance $3\times10^{-13}$.

## Controlled material shift

Each fit trains a fixed-grid branch and trunk map from seven displacements to the seven homogeneous nominal left reactions. It uses 1,536 Gaussian training traces, 512 held-out traces, 3,000 Adam updates and a directional gradient check. The data are supervised. The target stiffness and its reactions are absent from training. The same five trials are tested on both materials. The experiment uses neither a continuum generalization hypothesis nor a distribution over deployment materials.

Start at zero, apply the following update until its Euclidean length falls below $10^{-11}$, and freeze each entry on a decimal grid of spacing $10^{-8}$ before the rational test. Each fit reached the update threshold at iteration 34. The error of the frozen trial is the quantity reported.

```math
x_{k+1}=x_k+\tfrac14 N^{-1}
\left(f-Nx_k-\widehat D_0(x_k)\right).
```

The table reports squared energy losses. The held-out column gives the relative Frobenius error on nominal reactions. The target interval uses only the prior, the load and the one target response. Actual losses use $A^{-1}f$ for retrospective evaluation. Values are rounded for display.

| Seed | Held out | Nominal upper | Target interval | Target loss | Repaired loss | Repaired upper |
|---:|---:|---:|---:|---:|---:|---:|
| 617 | 1.476% | 0.00003188 | [0.003674, 0.005716] | 0.005022 | 0.0003768 | 0.0006802 |
| 618 | 1.403% | 0.00003558 | [0.003630, 0.005651] | 0.004939 | 0.0003679 | 0.0006733 |
| 619 | 1.528% | 0.00003878 | [0.003700, 0.005751] | 0.004979 | 0.0003688 | 0.0006834 |
| 620 | 1.419% | 0.00002469 | [0.003739, 0.005785] | 0.005009 | 0.0003675 | 0.0006818 |
| 621 | 1.398% | 0.00003341 | [0.003894, 0.006053] | 0.005244 | 0.0003931 | 0.0007194 |

**Control.** Replacing the learned map by the exact nominal Schur matrix gives a trial with target loss 0.005336. The material shift alone suffices for failure. Differences between this control and the learned outputs cannot establish an advantage for learning. These are five fits of one problem and the tolerance is an illustrative decision threshold. The intervals describe admissible operators, with no statistical confidence interpretation.

## What the measurement buys

For the trial $x$, use one left target response $Dx$ and the known right contribution $Nx$. Update the endpoints to $L',U'$ using $Ax$. The exact loss interval is

```math
\begin{gathered} \left[U'[x-b'],\ L'[x-a']\right],\\[7pt]
a'=(L')^{-1}f,\\[7pt] b'=(U')^{-1}f. \end{gathered}
```

Here $K[w]=w^\top K w$. Its lower endpoint above tolerance proves failure. When the upper endpoint meets tolerance the trial is safe. A straddling interval leaves the actual outcome undecided. For the same two endpoint solves, the replacement $(a'+2b')/3$ has certified squared loss at most $f^\top(a'-b')/3$. This follows from the inherited cap $U'\preceq4L'$. No additional target column is used for this correction. The cost includes both endpoint solves, the original surrogate fit and the target query. There is no speed comparison.

## Probing the center directly

Set $q=2$ and repeatedly query $(a_k+2b_k)/3$ with no learned trial. The compliance width $\Delta_k=f^\top(a_k-b_k)$ satisfies $\Delta_{k+1}\le\Delta_k/9$. This is a uniform bound. The measured ratio varies substantially.

| Queries already used | Width | Center loss | Upper bound | Arithmetic used for the row |
|---:|---:|---:|---:|---|
| 0 | 7.2234e−2 | 4.5465e−3 | 2.4079e−2 | Rational |
| 1 | 2.0704e−3 | 3.7630e−4 | 6.9013e−4 | Rational |
| 2 | 6.9618e−5 | 2.9132e−6 | 2.3206e−5 | Rational |
| 3 | 6.9234e−7 | 1.2076e−7 | 2.3078e−7 | Rational |
| 4 | 9.3226e−10 | 1.3936e−10 | 3.1076e−10 | 90 decimal digits |
| 5 | 2.2831e−11 | 3.5075e−12 | 7.6104e−12 | 90 decimal digits |
| 6 | 9.0828e−15 | 1.3295e−17 | 3.0276e−15 | 90 decimal digits |

The code checks the original and updated reaction equations exactly through three queries. It repeats the trajectory at 90 decimal digits, checking every prior column after every step. After query seven, both endpoint matrices and the center agree with their target counterparts within $10^{-58}$ in the high-precision run. A third binary64 calculation cross-checks the reported trajectory within the stated numerical tolerances. Relative agreement degrades as the width approaches roundoff. Only the rational comparisons are exact, and only the abstract inequalities were checked in Lean. The Python assembly and training program have no formal correctness proof.

## Independent checks

[The interpolation test](stress.py) compares the sequential update with the finite Gram conditions of [Bousselmi, Hendrickx and Glineur, Theorem 3.3](https://arxiv.org/pdf/2302.08781v3#page=7). For the scalar bounds $I,4I$ they require $X^\top Y=Y^\top X$ and $(Y-X)^\top(4X-Y)\succeq0$. The columns of $X$ and $Y$ are displacements and reactions. The script tests all principal minors exactly on 180 rational data sets, each in both orders. Both methods accept 90. Five additional controls include repeated inconsistent data, a zero pivot with a nonzero column and incompatible updates with positive pivots.

A separate binary64 test constructs both signs of the adverse completion for 360 stiffness intervals in dimensions 1 to 18. It checks order, equilibrium and equality with the predicted loss for all 720 cases. The threshold is $10^{-9}$ after the scaling in the script. It includes rank-deficient gaps. No probabilistic guarantee follows from these finite tests.

[Six exact tridiagonal examples](../../Supplements/Probes/Adaptive.md#an-exact-example) attain both adaptive bounds. These use proportional bounds and a unit load. They test a separate family from the finite element experiment.

The [fixed reference comparison](../../Supplements/Probes/Momentum.md) uses nine rational systems and checks ten steps of each run. Both extreme proportional systems reach the energy bound. A scalar test with equal starting iterates violates it.

## Reproduction

Run from the repository root in a Python environment with the [figure dependencies](../Figures/requirements.txt), SymPy 1.14.0 and mpmath 1.3.0.

```sh
python Experiments/ReactionBounds/study.py
python Experiments/ReactionBounds/stress.py
python Experiments/ReactionBounds/plot.py --output reaction-bounds.svg --preview reaction-bounds.pdf
```

The first command regenerates all controls, compares against [the recorded numbers](results.json) and raises on any failed invariant. The `--write` flag refreshes those numbers after review. The plotting script reads the recorded data. Install Times New Roman locally for the SVG and PDF exports. [Related literature and distinctions](../../Supplements/Probes/Sources.md) · [Stopping test](../../Supplements/Probes/StoppingBand.lean)
