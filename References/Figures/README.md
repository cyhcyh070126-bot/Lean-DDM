# How to read the eighteen panels

[Vector PDF](examples.pdf?raw=1) · [Proofs and hypotheses](../Companions.md) · [Source comparisons](../EditionNotes.md) · [Rendering code](plots.py) · [Independent checks](check.py)

The panels use prescribed mathematical examples. They contain no fitted network, measured speedup or estimate from an industrial mesh.

## Changes in scale

<p align="center">
  <a href="increments.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/increments-mobile.svg">
      <img src="increments.svg" width="1080" alt="The trace error stays at one as field increments shrink. The residual coefficient approaches a ceiling as the curvature penalty grows.">
    </picture>
  </a>
</p>

**Fig. 1.** **(a)** The horizontal axis gives the reciprocal element length $1/h$. The interface moves from 2 to 1 with target zero. On each side the increment decays linearly to zero over a length $h$. The sum of the two volume norms is $2\sqrt{h/3}$, while the new trace error is one. [Trace data](trace.csv) · [Mass polynomial and proof](../FieldStop.md)

**(b)** The horizontal axis gives the curvature penalty $k$. The seven free displacements of the fixed-end chain give a stiffness matrix $K_k=2A^\top A+kvv^\top$ with the incidence matrix $A$ and $v=(0,1,0,-2,0,1,0)^\top$. The lowest eigenvalue is the largest $s$ for which $s u^\top K_k u\le\lVert K_k u\rVert^2$ for all displacements. At $k=1$ it rounds to 0.3337. It remains strictly below $4-\sqrt{40/3}$ for any finite nonnegative $k$. The difference becomes smaller than a line width. [Eigenvalues](penalty.csv) · [Proof and normalization](../SchurAudit.md)

## A common parameter for two reflections

<p align="center">
  <a href="transmission.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/transmission-mobile.svg">
      <img src="transmission.svg" width="1080" alt="With exact reflections the two curves meet at the minimum at four. With a defect budget on the first mode the minimum moves to two, and four can amplify an error.">
    </picture>
  </a>
</p>

**Fig. 2.** The blue and orange curves give the individual worst return factors. The **larger** ordinate is the guarantee at a given $p$. The green marker minimizes that larger value.

```math
\begin{aligned} Q_i(p)&=\left(\left|\frac{p-t_i}{p+t_i}\right|+\varepsilon_i\right)^2,\\[7pt] (t_1,t_2)&=(1,16). \end{aligned}
```

**(a)** Both budgets vanish. The minimizing parameter is 4 and the factor is $9/25$. **(b)** With budgets $4/9$ and 0 the best common parameter is 2 and the factor is $49/81$. The square marks the factor $(47/45)^2$ at the old parameter. [Values](transmission.csv) · [Parameter intervals and explicit perturbation](../ModeBudget.md)

## Long-run growth and a finite test

<p align="center">
  <a href="sampling.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/sampling-mobile.svg">
      <img src="sampling.svg" width="1080" alt="Power estimates approach 0.6 despite transient growth. Two coordinate probes can report less than one for a rank-one operator whose true norm is 1.2.">
    </picture>
  </a>
</p>

**Fig. 3.** **(a)** For the fixed upper triangular matrix below, the first power root exceeds one. Both sequences tend to 0.6. We use the exact matrix norms numerically, before any random sampling. $K$ is the largest power tested and $\theta$ is the projection angle in degrees.

```math
\begin{gathered} T=0.6\begin{pmatrix}1&2\\0&1\end{pmatrix},\\[7pt]
a_K=\lVert T^K\rVert_2^{1/K}\\[7pt]
=0.6\left(\sqrt{1+K^2}+K\right)^{1/K}. \end{gathered}
```

The series labeled *Weighted mean* uses weights proportional to $\exp(a_k)$ for $1\le k\le K$. The checker uses the closed form independently of the plotter's matrix powers. [Power data](powers.csv) · [Limit argument](../PowerTests.md)

**(b)** Vary $u=(\cos\theta,\sin\theta)$ in $A=1.2uu^\top$ and probe the two coordinate vectors. The horizontal axis gives $\theta$ in degrees. The measured maximum is $`M=1.2\max(|\cos\theta|,|\sin\theta|)`$. At 45 degrees it is about 0.849, even though $\lVert A\rVert=1.2$. Since the largest coordinate of a unit vector has magnitude at least $1/\sqrt{2}$, the certified upper bound is $\sqrt{2}M$. The example uses no probabilistic assumptions. [Directions](directions.csv) · [Coverage theorem](../ProbeCoverage.md)

## A full step and a pair

<p align="center">
  <a href="parallel.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/parallel-mobile.svg">
      <img src="parallel.svg" width="1080" alt="Starting from a symmetric mode, each parallel update halves the error twice. Counting a pair as a single update would predict four halvings.">
    </picture>
  </a>
</p>

**Fig. 4.** **(a)** The endpoints at sites 0 and 5 are fixed. The four interior unknowns solve a unit tridiagonal Poisson stencil with diagonal 2 and adjacent entries $-1$. Two three-site solves use the same old residual. They retain sites 1–2 and 3–4 respectively. The initial error is the eigenvector $(1,2,2,1)$ divided by two. After each update the peak is a quarter of its previous value. Lines connect the nodes for readability. The indices $i$ and $k$ count grid sites and parallel updates, respectively. [Site errors](sites.csv)

**(b)** The blue points plot the base-two logarithm of the ratio of initial to current peak. Five parallel steps reduce the error by a factor of 1,024. Applying the two-step rate five times would predict a factor of 1,048,576. The orange line displays this counting error. [Halvings](halvings.csv) · [Spectral argument](../TwoPass.md)

## Local inaccuracy on overlapping patches

<p align="center">
  <a href="weighted.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/weighted-mobile.svg">
      <img src="weighted.svg" width="1080" alt="Both computed norms reach one at a residual allowance of 0.4. The row estimates bound the computed curves below that endpoint.">
    </picture>
  </a>
</p>

**Fig. 5.** This numerical example uses **three sites**, to allow two distinct proper overlapping patches. The separate two-site Lean witness establishes the limiting case analytically. In this example the diagonal of $A$ is one, all other entries are $-0.3$, the weights are one and the ratio $\mu$ is 0.6. The two row selectors pick sites 1–2 and 2–3. The patch update with selector $J$ is

```math
L_J(\epsilon)=I-J^\top(JAJ^\top)^{-1}J(A-\epsilon I).
```

The updated rows satisfy $(Ay)_i=\epsilon x_i$ for $y=L_J x$. Each computed factor is the induced maximum norm, the largest absolute row sum. **(a)** With damping 1/2 the additive matrix is $(L_1+L_2)/2$. **(b)** The successive matrix is $L_2L_1$. In both panels the dashed row estimate ends at $\epsilon=0.4$. There each patch preserves the all-ones vector, so this error never decreases. A norm above one to the right of that point concerns one sweep and by itself does not prove divergence.

[Computed factors](three_sites.csv) · [Row estimates](row_bound.csv) · [Exact theorem and scope](../WeightedSchwarz.md)

## Starting at the same trace

<p align="center">
  <a href="newton.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/newton-mobile.svg">
      <img src="newton.svg" width="1080" alt="Two linear residuals cross at zero state and have different roots. Oppositely signed linear residuals separate the next states even with equal derivatives.">
    </picture>
  </a>
</p>

**Fig. 6.** **(a)** At the starting state zero, $F(x)=1+x$ and $G(x)=1+2x$ both have value one. Their exact corrections are 1 and 1/2. The intersection of the residual curves marks the starting value. The two roots mark the new states. $x$ denotes the current state and $\eta$ the relative tolerance of the linear solve. [Residuals](slopes.csv)

**(b)** Start both solves at zero with $F(x)=1+x$ and $G(x)=1+bx$. Use corrections $s=1+\eta$ and $t=(1-\eta)/b$. The signed solve residuals are $+\eta$ and $-\eta$. The gap is $2\eta$ when $b=1$ and $(1+3\eta)/2$ when $b=2$. The teal control uses $b=1$ with identical signed solve residuals, so the gap is zero. The sharp factor of two pertains to the blue case. [Update gaps](gaps.csv) · [Restriction and the derivative discrepancy](../RestrictedNewton.md)

## Unequal spectra in one exchange

<p align="center">
  <a href="unpaired.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/unpaired-mobile.svg">
      <img src="unpaired.svg" width="1080" alt="The best common impedance for the two aligned modes is four. Substituting the pair one and sixteen moves the optimum to 8.5 and gives a factor of 2.4 at four.">
    </picture>
  </a>
</p>

**Fig. 7.** The pair $(f,g)$ denotes the two eigenvalues **on the same mode**. Each curve shows $`|p-g|/(p+f)`$ for one unrelaxed Robin–Neumann update. The upper of the two curves gives the worst rate. The vertical scales differ so that the increase above one remains visible.

**(a)** Modes $(1,1)$ and $(16,16)$ balance at $p=4$ with rate $3/5$. Squaring this gives the two-reflection value in the earlier panel. **(b)** With modes $(1,1)$ and $(1,16)$, the best common parameter is $17/2$ and the worst factor there is $15/19$. At $p=4$ the second factor reaches $12/5$. The plotted interval is $3\le p\le16$. The minimax proof covers all positive parameters. [Parameter sweep](pairing.csv) · [Unpaired range proof](../UnpairedRobin.md)

## From the exchanged traces to the whole field

<p align="center">
  <a href="retained.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/retained-mobile.svg">
      <img src="retained.svg" width="1080" alt="The first pair of updates agrees with the trace factor only at selected sites. After one reconstruction the scaled and unscaled profiles coincide.">
    </picture>
  </a>
</p>

**Fig. 8.** Take the unit-spaced grid from 0 to 12 with zero endpoint error. The left patch ends at 8, the right starts at 2, and the left patch keeps sites through 5. Start with error one on all interior sites. The [transfer calculation](../TwoPass.md#a-check-using-the-discrete-residual) gives

```math
\begin{aligned} \alpha&=\frac{12-8}{12-2}=\frac25,\\[7pt]
\beta&=\frac{2}{8}=\frac14,\\[7pt]
q&=\alpha\beta=\frac1{10}. \end{aligned}
```

The vertical guides mark the exchanged sites. **(a)** compares the initial error with ten times the error after two updates. At site 5 the actual error after the pair is $(5/8)(2/5)=1/4$. The scaled value 2.5 is the ordinate in the plot. **(b)** compares the first field with ten times the third. Both profiles agree since $T^3=qT$.

[Data](retained.csv) · [Plot](plots.py) · [Independent check](check.py). The renderer evaluates the affine transfer directly. The checker forms the global residual and solves both local problems using the discrete Green function $\min(i,j)(n-\max(i,j))/n$ on a patch with $n$ intervals. This is a rational check of the plotted example. The [four-site Lean proof](../PoissonFour.lean#L48) concerns a different grid.

## Moving the cut inside the overlap

<p align="center">
  <a href="cuts.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/cuts-mobile.svg">
      <img src="cuts.svg" width="1080" alt="Left peaks rise and right peaks fall. Rings mark cuts 3 and 4 in the first example and 1 and 2 in the second.">
    </picture>
  </a>
</p>

**Fig. 9.** The grid has 12 intervals in each panel. The horizontal coordinate is the last site retained from the left solve. For each integer cut, take the **higher** of the two colored markers. The vertical dashed line marks the crossing $x$. The rings mark the minimum over integer cuts, and the horizontal dotted line gives the trace factor. Lines between integer sites guide the eye.

**(a)** With exchange sites 2 and 8, cuts 3 and 4 give a peak gain of $1/5$. The previous figure used cut 5 and reached $1/4$. All three cuts have trace factor $1/10$.

**(b)** Move both sites one interval to the left. The overlap still spans six intervals. Cuts 1 and 2 give $10/77$, while the better of the two central cuts gives $15/77$. The trace factor is $5/77$.

[Minimization and proof](../TwoPass.md#where-to-join-the-reconstructed-fields) · [All 715 cuts](cuts.csv) · [Row sums from exact solves](../check_stencil.py)

The [proof diagram](cut_proof.svg) shows the norm calculation and the integer minimization side by side. Its 21 arrows are direct uses in the proofs of 16 selected theorems. The [full module](../OptimalCut.lean) includes the local residual equations and their reconstruction. [Vector map](cut_proof.pdf) · [Proof index](../ProofIndex.md#optimalcut)

## A route through the proofs

The [weighted Schwarz map](weighted_proof.svg) draws 21 direct proof references between 19 named theorems. See the [theorem index](../ProofIndex.md) for the other dependencies and the [vector PDF](weighted_proof.pdf?raw=1) for print. Each arrow starts at the prerequisite. The layout is editorial. The edge test uses the names extracted from the compiled proof terms.

## Reproduction

Run the following from the project root. Rendering uses NumPy 2.3.5, Matplotlib 3.10.6 and a local installation of Times New Roman. The check uses pdfplumber 0.11.9 and does not need a system font. SVG uses outlines and PDF embeds the fonts. Every pair shares the same 12-inch width, 17-point regular headings and bold panel letters, 16-point axis labels and 14.5-point tick labels and legends. Axis lines are 1.2 points wide and major ticks are 1.1 points wide. Data curves differ in markers or line patterns as well as color. Shared legends for the transmission, weighted Schwarz, reconstruction and cut comparisons appear below both axes.

```sh
python References/check_paths.py
python References/Figures/branch.py --render
python References/Figures/plots.py
python References/Figures/branch.py
python References/Figures/check.py
```

The checker reads all rows of the fourteen CSV files and reconstructs 4,210 plotted vertices in SVG coordinates. It matches those vertices to the PDF paths and checks the positions of the 17 highlighted data markers in the SVGs. It verifies the penalty eigenvalue by a quartic factor of the [independent characteristic polynomial](../check_chain.py), tests the extrema on the plotted grid and inspects black axes, ticks, panel labels and embedded font families. The symbolic and sampled checks support the figure. The linked derivations distinguish Lean proofs from written results and finite tests.
