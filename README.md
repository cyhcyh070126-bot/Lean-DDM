<h1 align="center">Lean-DDM</h1>

<p align="center"><strong>Domain decomposition in Lean 4</strong><br>Schwarz iteration, interface preconditioning and learned subdomain solvers</p>

A learned subdomain solver can balance its own interface forces while the finite element (FE) model still predicts a force imbalance. Lean-DDM uses Lean 4 and Mathlib to bound the resulting displacement error and tests the bounds against full FE solutions.

The relaxed iteration converged in all [60 nonlinear shear cases](#nonlinear-interface-equilibrium). In six, **no displacement met both the learned force tolerance and the 1% FE trace target**. [One physical correction](#a-physical-correction) brought all 180 tested returns within 1% of the FE trace and field. These counts describe the tested meshes, fits and loads. The [proofs](docs/Proofs.md) state the assumptions on the discrete operators.

[Contents](#contents) · [Model comparison](#comparing-two-interface-models) · [Experiments](#numerical-experiments) · [Reproduction](#reproduce-the-results)

<p align="center">
  <a href="docs/figures/proof-graph.svg?raw=1" title="Open the rotating graph">
    <picture>
      <source media="(prefers-reduced-motion: reduce) and (max-width: 680px)" srcset="docs/figures/proof-graph-mobile.png">
      <source media="(prefers-reduced-motion: reduce)" srcset="docs/figures/proof-graph.png">
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/proof-graph-mobile.svg">
      <img src="docs/figures/proof-graph.svg" width="1080" alt="A single Lean dependency graph with 31 labels. The graph rotates from a front view with the Poisson equation and Schur complement at the base, Schwarz methods in the middle and hybrid solvers at the top.">
    </picture>
  </a>
</p>
<p align="center"><em>Proof dependencies across 219 Lean modules and 6,143 source locations. The dark path runs from Schur elimination to acceleration using past interface updates.</em></p>

<p align="center">
  <a href="Visualization/proof-graph.html?raw=1"><strong>Interactive graph</strong></a> &nbsp;·&nbsp;
  <a href="docs/figures/proof-graph.pdf?raw=1">Vector PDF</a> &nbsp;·&nbsp;
  <a href="Visualization/media/proof-graph.mp4?raw=1">Film · 60 fps</a> &nbsp;·&nbsp;
  <a href="Visualization/README.md#theory-labels">31&nbsp;theory&nbsp;labels</a> &nbsp;·&nbsp;
  <a href="docs/FIGURES.md">All figures</a>
</p>

The [figure book](docs/FigureBook.pdf?raw=1) contains 142 plates linked to their calculations.

## Contents

**Coupling** · [Interface equilibrium](#nonlinear-interface-equilibrium) · [Model comparison](#comparing-two-interface-models) · [Physical correction](#a-physical-correction) · [Inexact solves](#inexact-interface-solves-and-learned-reactions)

**Domain decomposition** · [Main estimates](#classical-methods-and-interface-estimates) · [Schwarz](#schwarz-iteration-and-interface-error-estimates) · [BDDC](#vertex-bddc-under-mesh-refinement) · [Dual spectra](#spectra-of-bddc-and-feti-dp) · [Reconstruction](#optimal-reconstruction-after-two-parallel-updates)

**Interface design** · [Optimal weights](#optimal-bddc-weights) · [Weight limits](#bounded-diagonal-weights) · [Axial directions](#directions-near-a-coordinate-axis) · [Primal stiffness](#primal-stiffness-and-diagonal-averaging) · [Test vectors](#minimum-number-of-test-vectors) · [Partial loss](#displacement-tests-under-partial-loss)

**Evidence** · [Experiments](#numerical-experiments) · [Proofs and sources](#proofs-and-sources) · [Reproduction](#reproduce-the-results)

## Nonlinear interface equilibrium

Two unit squares carry a line load on their common edge. A fitted map predicts the displacement field in the nonlinear left patch. Its nodal reaction drives the linear FE solve on the right. The [antiplane shear experiment](References/Interfaces/Coupling/Shear.md) uses 12 fits at five loads each. The meshes differ across the interface in 40 of the 60 cases.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=1" title="Open vector plate 1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/fields-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/fields.svg" width="1080" alt="Antiplane shear on two meshes. Displacement and absolute nodal error on the two FE meshes. Only the first two panels share a scale.">
    </picture>
  </a>
</p>

**A coupled field.** Model 9, load 4. The left material has a cubic stress contribution. The first two panels have a common displacement scale. Panel (c) shows interpolated absolute nodal error relative to the FE solution. [Data and fit](References/Interfaces/Coupling/Shear.md#fit-and-loads)

Let $P$ interpolate the right trace $v$ onto the left mesh. Virtual work transfers nodal forces by $P^\top$. With outward reactions $t_L,t_R$ and nodal load $b$, the two balances in nodal coordinates are

```math
\begin{aligned}
R_h(v)&=P^\top t_L(Pv)+t_R(v)-b,\\[8pt]
M_h(v)&=P^\top \widehat t_L(Pv)+t_R(v)-b .\\[0pt]{}
\end{aligned}
```

Only the reaction from the predicted field carries a hat. In [reference energy coordinates](References/Interfaces/Coupling/Shear.md#traces-work-and-norms), write $x$ for the trace, $R,M$ for the two residuals and $C$ for the exterior compliance. The full Dirichlet–Neumann update is $x-CM(x)$. Reducing the step length can hide a force imbalance, so the stopping test uses the learned force residual directly.

### Convergence and physical error

With a quarter step from zero all 60 learned iterations enter a verified neighborhood and converge to a root of the learned equation. The residual tolerance is $10^{-8}$ times the load norm. Aitken and IQN-ILS reach this tolerance in fewer steps. All three methods miss the 1% trace target in the **same six cases**.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=2" title="Open vector plate 2">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/history-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/history.svg" width="1080" alt="Stopping on the learned residual. Increments, residuals and trace errors in one run. Meeting the proxy tolerance leaves a physical defect.">
    </picture>
  </a>
</p>

**Model 1, load 3.** The increment and displacement error are relative to the FE trace norm. Both force residuals are relative to the applied load. The physical residual remains near 1.946% and the trace error near 1.855%. [Iteration histories](References/Interfaces/Coupling/Shear.md#iteration-and-stopping)

Let $R(z)=0$ be the FE balance, $M$ the learned balance and $\eta=\lVert M(z)\rVert$. If the following growth bounds hold on the region of interest,

```math
\begin{aligned}
m\lVert x-z\rVert
&\le \lVert M(x)-M(z)\rVert\\[8pt]
&\le L\lVert x-z\rVert,\\[0pt]{}
\end{aligned}
```

then every return there with $\lVert M(x)\rVert\le\tau$ satisfies, for $0<m\le L$,

```math
\begin{gathered}
\frac{\max(\eta-\tau,0)}{L}
\le\lVert x-z\rVert\le\frac{\eta+\tau}{m}.\\[0pt]{}
\end{gathered}
```

If $\eta>L\varepsilon+\tau$ and the target ball of radius $\varepsilon$ is covered, **no trace meets both tolerances**. Further acceleration of the same equation cannot change this conclusion. If $\eta+\tau\le m\varepsilon$, every qualifying return in the region meets the trace tolerance. The [interval checks](References/Interfaces/Coupling/data/confirmed.csv) give six exclusions and 54 local guarantees.

[Proofs and sharp examples](References/Interfaces/Coupling/Bounds.md) · [Failure modes and safeguards](References/Interfaces/Coupling/Diagnostics.md) · [Comparison with earlier estimates](References/Interfaces/Coupling/Reading.md)

<details>
<summary>Prediction error, relaxation and entry into the local convergence region</summary>

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=3" title="Open vector plate 3">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/prediction-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/prediction.svg" width="1080" alt="Field and interface errors. The force error at the FE solution and the shift of the learned trace have different denominators.">
    </picture>
  </a>
</p>

**[Field and interface errors](References/Interfaces/Coupling/README.md).** The force error at the FE solution and the shift of the learned trace have different denominators.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=5" title="Open vector plate 5">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/rates-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/rates.svg" width="1080" alt="Cost of reaching a proxy root. Iterations to the learned tolerance and the spectral radius of the undamped map at its root.">
    </picture>
  </a>
</p>

**[Cost of reaching a proxy root](References/Interfaces/Coupling/Shear.md).** Iterations to the learned tolerance and the spectral radius of the undamped map at its root.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=6" title="Open vector plate 6">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/relaxation-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/relaxation.svg" width="1080" alt="Effect of the relaxation factor. Local stability ends where a multiplier reaches the unit circle. Load cases are ordered as in the study.">
    </picture>
  </a>
</p>

**[Effect of the relaxation factor](References/Interfaces/Coupling/Shear.md).** Local stability ends where a multiplier reaches the unit circle. Load cases are ordered as in the study.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=7" title="Open vector plate 7">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/basin-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/basin.svg" width="1080" alt="Local stability and entry from zero. Only the first trajectory enters the certified ball. The second hits the guard after 51 updates.">
    </picture>
  </a>
</p>

**[Local stability and entry from zero](References/Interfaces/Coupling/Shear.md).** Only the first trajectory enters the certified ball. The second hits the guard after 51 updates.

The raw iteration reaches the guard in 53 cases and the 120-step limit in seven. Increasing the budget to 2,500 for those seven yields six stops and one further guard event. Two trajectories reach the guard despite local attraction of the learned root. [Enclosed events](References/Interfaces/Coupling/Shear.md#local-stability-and-entry)

</details>

### Comparing two interface models

Measure displacement from the common FE solution. The two maps below predict one complete exchange. Both have slope magnitude 0.5.

```math
\begin{aligned}
T_A(x)&=0.030-0.5x,\\[8pt]
T_B(x)&=0.015+0.5x .\\[0pt]{}
\end{aligned}
```

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=27" title="Open vector plate 27">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/comparison-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/comparison.svg" width="1080" alt="Model B halves the intercept but moves the intersection with the identity from 0.02 to 0.03. Iterates from zero converge to these two distinct fixed points.">
    </picture>
  </a>
</p>

**A smaller offset can give a larger equilibrium error.** In this [scalar example](References/Interfaces/ForceLoop.lean#L29789), B halves the response at zero. Its positive feedback increases the final error from 0.020 to 0.030. The intersections in (a) are the limits in (b). [Exact iterates](References/Interfaces/Coupling/data/comparison.csv) · [Calculation](References/Interfaces/Coupling/comparison.py)

For two independent displacement maps let $A,B$ be their offset norms and $p,q<1$ their Lipschitz bounds on a common ball of radius $r$. Assume $A\le(1-p)r$ and $B\le(1-q)r$. Let $u,v\ge0$ bound the unrelaxed displacement residuals. In a nontrivial real Hilbert space, **every** accepted B return has smaller error than **every** accepted A return across the admissible maps in the ball exactly when

```math
\begin{gathered}
(1+p)(B+v)<(1-q)(A-u).\\[0pt]{}
\end{gathered}
```

Equality permits a tie. Setting $u=v=0$ compares exact equilibria. For a displacement target $\varepsilon<r$, model B can spend at most $(1-q)\varepsilon-B$ on its stopping residual for a uniform guarantee. A negative budget rules out that guarantee. [Sharp bounds and assumptions](References/Interfaces/Coupling/Comparison.md) · [Lean comparison](References/Interfaces/ForceLoop.lean#L29709) · [Lean budget](References/Interfaces/ForceLoop.lean#L29762)

### Critical fraction of a learned reaction

Scale the discrepancy between the two reactions while fixing both laws. For $0\le a\le1$, solve

```math
\begin{gathered}
(1-a)R(x_a)+aM(x_a)=0.\\[0pt]{}
\end{gathered}
```

For a fixed injective linear response $B$, suppose the endpoint iterations $I-BR$ and $I-BM$ have Lipschitz bounds $k,g<1$. In a real Hilbert space of dimension at least two the distance from $x_0$ is nondecreasing for **every** such pair of global contractions exactly when

```math
\begin{gathered}
k^2+\max(k,g)^2\le1.\\[0pt]{}
\end{gathered}
```

For an affine first map the exact criterion becomes $k^2+g^2\le1$. The sufficient estimates also hold on invariant closed convex regions. The [proof](References/Interfaces/Coupling/Path.md) uses two increments of the equilibrium path. Outside these uniform conditions individual paths may still be ordered.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=4" title="Open vector plate 4">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/path-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/path.svg" width="1080" alt="Six crossings of a displacement target. The target is 1%. Force errors at the reference trace and displacement errors are in percent.">
    </picture>
  </a>
</p>

**Crossings of the 1% target.** Each curve follows one fixed reaction discrepancy. In model 1, load 3 the critical fraction lies between 0.5417390381 and 0.5417390384. The corresponding assembled force error at the physical trace is about 1.04223% of the load. The fitted map stays fixed as its reaction replaces the FE reaction. [All six intervals and the effect of finite tolerance](References/Interfaces/Coupling/Path.md#continuous-paths-for-the-fitted-shear-models)

<details>
<summary>Direction, nonmonotone paths and optimal tests from limited information</summary>

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=23" title="Open vector plate 23">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/limits-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/limits.svg" width="1080" alt="Directional and uniform force limits. A soft mode and a stiff mode set distinct exact thresholds. Feedback separates three uniform tolerances.">
    </picture>
  </a>
</p>

**[Directional and uniform force limits](References/Interfaces/Coupling/Bounds.md).** A soft mode and a stiff mode set distinct exact thresholds. Feedback separates three uniform tolerances.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=22" title="Open vector plate 22">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/ordering-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/ordering.svg" width="1080" alt="Order of roots under a force perturbation. For a piecewise affine contraction the trace can meet the target again after a first crossing.">
    </picture>
  </a>
</p>

**[Order of roots under a force perturbation](References/Interfaces/Coupling/Path.md).** For a piecewise affine contraction the trace can meet the target again after a first crossing.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=21" title="Open vector plate 21">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/observations-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/observations.svg" width="1080" alt="Choosing the second reaction to measure. The first reading can change which reaction to request next. The relative reduction is in percent.">
    </picture>
  </a>
</p>

**[Choosing the second reaction to measure](References/Interfaces/Coupling/Bounds.md).** The first reading can change which reaction to request next. The relative reduction is in percent.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=25" title="Open vector plate 25">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/grid-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/grid.svg" width="1080" alt="Optimal scalar test locations. Four tests on each interval and the largest excess allowance for up to 32 tests. Both ordinates are in percent.">
    </picture>
  </a>
</p>

**[Optimal scalar test locations](References/Interfaces/Coupling/Bounds.md).** Four tests on each interval and the largest excess allowance for up to 32 tests. Both ordinates are in percent.

</details>

[Back to contents](#contents)

### A physical correction

For the shear benchmark, assemble the full FE residual $H$ on the predicted field $u$ in reference energy coordinates. One linear reference solve updates both the trace and the interior. Reassemble the residual on the corrected field to check the result.

```math
\begin{gathered}
\text{Predicted field } u\\[8pt]
\downarrow\ \text{FE residual and reference solve}\\[8pt]
u(t)=u-tH(u)\\[8pt]
\downarrow\ \text{Residual check at trace }x(t)\\[8pt]
\lVert H(u(t))\rVert\le\frac{e}{1+e}\lVert x(t)\rVert\\[0pt]{}
\end{gathered}
```

For a nonzero reference trace the [last inequality](References/Interfaces/Coupling/Correction.md#a-single-full-field-correction) bounds the relative errors of both trace and field by $e$. A common step gives a 1% bound for all 180 checked returns. The optimum for the **common bound at the stored root estimates** lies between 0.828518075 and 0.828518076.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=11" title="Open vector plate 11">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/correction-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/correction.svg" width="1080" alt="Accuracy after one physical update. Both steps pass the 1% test. A smaller worst bound need not minimize the measured trace error.">
    </picture>
  </a>
</p>

**One update from the IQN-ILS returns.** At step 0.8285 the largest observed field error is 0.37689%, compared with 0.56456% at step 1. The unit step gives the smaller maximum trace error. [Bound, optimizer and measured errors](References/Interfaces/Coupling/Correction.md)

<details>
<summary>Reactions from predicted fields and the two loads that fix the common step</summary>

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=8" title="Open vector plate 8">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/transfer-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/transfer.svg" width="1080" alt="Harmonic tests and field accuracy. Changing the test space brings 60 traces within 1%. Only 51 reconstructed fields meet the same target.">
    </picture>
  </a>
</p>

**[Harmonic tests and field accuracy](References/Interfaces/Coupling/Correction.md).** Changing the test space brings 60 traces within 1%. Only 51 reconstructed fields meet the same target.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=9" title="Open vector plate 9">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/tangent-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/tangent.svg" width="1080" alt="Eliminating the interior residual. Tangent elimination and reassembly are compared at fixed trace, load, material and network weights.">
    </picture>
  </a>
</p>

**[Eliminating the interior residual](References/Interfaces/Coupling/Correction.md).** Tangent elimination and reassembly are compared at fixed trace, load, material and network weights.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=10" title="Open vector plate 10">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/common-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/common.svg" width="1080" alt="A common correction for sixty cases. Two loads determine the minimum of the largest residual bound. Vertical scales are in percent.">
    </picture>
  </a>
</p>

**[A common correction for sixty cases](References/Interfaces/Coupling/Correction.md).** Two loads determine the minimum of the largest residual bound. Vertical scales are in percent.

</details>

For repeated updates, measure $v$ at a fresh trace $y$ with $\lVert v-BR(y)\rVert\le\delta\lVert v\rVert$. Set $G=I-BM$ and use

```math
\begin{aligned}
x_1&=y-v,\\[8pt]
x_{j+1}&=x_1+G(x_j)-G(y).\\[0pt]{}
\end{aligned}
```

Let $k$ bound the radial contraction of the physical update about its root and $g$ the Lipschitz constant of $G$. With $0\le k,g,\delta<1$, convergence for **every restart schedule**, uniformly over the [stated class](References/Interfaces/Coupling/Restart.md), holds exactly when

```math
\begin{gathered}
\frac{k+\delta}{1-\delta}+2g<1.\\[0pt]{}
\end{gathered}
```

The criterion concerns variable numbers of learned updates between measurements. A fixed restart length has its own sharp bound.

<details>
<summary>Accuracy budgets, FE evaluations and elapsed time</summary>

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=24" title="Open vector plate 24">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/policy-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/policy.svg" width="1080" alt="Refresh length and the error budget. The two growth bounds leave an undecided interval. The safe and exclusion tests use different constants.">
    </picture>
  </a>
</p>

**[Refresh length and the error budget](References/Interfaces/Coupling/Restart.md).** The two growth bounds leave an undecided interval. The safe and exclusion tests use different constants.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=12" title="Open vector plate 12">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/refresh-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/refresh.svg" width="1080" alt="Restarts from measured reactions. The residual includes all free coordinates. One and four steps use the same relative reaction test.">
    </picture>
  </a>
</p>

**[Restarts from measured reactions](References/Interfaces/Coupling/Restart.md).** The residual includes all free coordinates. One and four steps use the same relative reaction test.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=13" title="Open vector plate 13">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/work-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/work.svg" width="1080" alt="Assembly counts for sixty cases. Each integer counts all residual assemblies. Hatching identifies updates of the interior field.">
    </picture>
  </a>
</p>

**[Assembly counts for sixty cases](References/Interfaces/Coupling/Restart.md).** Each integer counts all residual assemblies. Hatching identifies updates of the interior field.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=14" title="Open vector plate 14">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/timing-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/timing.svg" width="1080" alt="Batch times for corrected solvers. Seconds per batch of 60 cases. The markers give medians and the bars the range of eleven runs.">
    </picture>
  </a>
</p>

**[Batch times for corrected solvers](References/Interfaces/Coupling/Restart.md).** Seconds per batch of 60 cases. The markers give medians and the bars the range of eleven runs.

</details>

<details>
<summary>A fitted nonlinear bar, stability of the learned root and secant histories</summary>

For three elements in series the [bar model](References/Interfaces/Coupling/Bar.md) admits exact formulas for the fitted root, derivative and limiting states. In 17 of 40 tests the half step, Aitken and IQN-ILS meet the learned stopping tolerance and miss the physical target. A separate construction fits every training sample while allowing a prescribed error in a force obtained by differentiating through the learned extension.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=15" title="Open vector plate 15">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/calibration-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/calibration.svg" width="1080" alt="Bias in a fitted interior displacement. The two fits interpolate different training pairs. Force and displacement errors are in percent.">
    </picture>
  </a>
</p>

**[Bias in a fitted interior displacement](References/Interfaces/Coupling/Bar.md).** The two fits interpolate different training pairs. Force and displacement errors are in percent.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=16" title="Open vector plate 16">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/barcost-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/barcost.svg" width="1080" alt="Iterations and reaction evaluations. Crosses indicate the 80-step limit. Physical reaction counts exclude evaluations of the fitted map.">
    </picture>
  </a>
</p>

**[Iterations and reaction evaluations](References/Interfaces/Coupling/Bar.md).** Crosses indicate the 80-step limit. Physical reaction counts exclude evaluations of the fitted map.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=17" title="Open vector plate 17">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/cycle-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/cycle.svg" width="1080" alt="A two-cycle and its onset. The two branches separate when the scaled tangent passes two. At equality the decay is algebraic.">
    </picture>
  </a>
</p>

**[A two-cycle and its onset](References/Interfaces/Coupling/Bar.md).** The two branches separate when the scaled tangent passes two. At equality the decay is algebraic.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=18" title="Open vector plate 18">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/sensitivity-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/sensitivity.svg" width="1080" alt="Sensitivity to a fitted coefficient. The two input coefficients differ by three binary64 spacings. The separation refers to exact real iteration.">
    </picture>
  </a>
</p>

**[Sensitivity to a fitted coefficient](References/Interfaces/Coupling/Bar.md).** The two input coefficients differ by three binary64 spacings. The separation refers to exact real iteration.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=19" title="Open vector plate 19">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/memory-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/memory.svg" width="1080" alt="Effect of the secant history. A retained anchor can produce a two-cycle. The right panel varies the law with the iteration budget.">
    </picture>
  </a>
</p>

**[Effect of the secant history](References/Interfaces/Coupling/Bar.md).** A retained anchor can produce a two-cycle. The right panel varies the law with the iteration budget.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=20" title="Open vector plate 20">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/training-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/training.svg" width="1080" alt="Value error and derivative error. The two force evaluations use the same interpolant with a localized perturbation between training points.">
    </picture>
  </a>
</p>

**[Value error and derivative error](References/Interfaces/Coupling/Bar.md).** The two force evaluations use the same interpolant with a localized perturbation between training points.

</details>

[Study and proof guide](References/Interfaces/Coupling/README.md) · [Source passages](References/Interfaces/Coupling/Sources.md) · [Vector plates](References/Interfaces/Coupling/figures/coupling.pdf) · [Reproduction and checks](References/Interfaces/Coupling/Data.md)

[Back to contents](#contents)

## Classical methods and interface estimates

| Problem | Result |
|---|---|
| [Variable reactions](#changing-the-reaction-between-exchanges) | In the planar example, twelve identical updates reduce the error norm to **1/64** of its initial value. Alternating the update with its transpose restores the initial error every two steps. [Optimal relaxation](#optimal-relaxation-for-changing-reactions) limits the worst twelve-step ratio to **0.401** or less. |
| [Interface averaging](#what-determines-the-best-bddc-weight) | At contrast 64, two systems share the same diagonal blocks. Any scalar rule based on these blocks incurs at least **16.50** times the optimal condition number on one system. A single matrix weight is optimal for both. |
| [Vertex BDDC](#vertex-bddc-under-mesh-refinement) | On reflected meshes with coefficient ratio 16 and at least two intervals per edge, coefficient weighting reduces the condition number from **4.515625** to **1**. |
| [Field reconstruction](#optimal-reconstruction-after-two-parallel-updates) | On the heterogeneous grid, row-dependent cuts reduce the maximum normalized error by **15.17%** compared with the best straight cut. |

<details>
<summary>Weight constraints, probe counts and stability thresholds</summary>

For [two diagonal weights](#two-diagonal-weights) with [interval constraints](#bounded-diagonal-weights), the fixed and fitted optima agree through half-width **1/8**. Their gap reaches **7/68** at **4/17**. A [near-axis expansion](#directions-near-a-coordinate-axis) locates the peak residual.

Varying the [primal stiffness](#primal-stiffness-and-diagonal-averaging) gives a maximum ratio of $8-4\sqrt3$ between the fixed and fitted optima. The [maximizing direction](#direction-selection-near-a-tie) can change discontinuously. [Two jumps](#two-tests-for-a-fixed-operator) recover the fixed optimum, and the [excess condition number](#sensitivity-of-the-condition-number) bounds the weight error.

A [symmetric matrix of trace zero](#how-many-test-vectors-are-necessary) can match the identity on any set of fewer than $n$ test vectors in dimension $n$. The best uniform error is **1**, yielding [two counterexamples](References/Interfaces/BlockTests.md).

With partial probe loss, the optimal trace score has at most $n-1$ [interior corners](#how-many-corners-can-the-optimal-score-have) in dimension $n$. This bound is sharp for every probe count $r\ge n$.

For a fixed planar reaction with nonnegative work and budget $c=4$, raising the second weight from 1 to 25 shifts the [spectral threshold](#one-step-and-spectral-stability) from $1/4$ to $1/3$. In the [one-column example](#completing-a-dissipative-matrix), the minimum squared norm is 12. The published formula gives 19.

[BDDC and FETI-DP spectra](#spectra-of-bddc-and-feti-dp) · [Linear iteration bounds](#a-sharp-bound-for-a-linear-interface-step) · [Positive semidefinite reactions](#positive-semidefinite-reactions) · [Nonsymmetric reactions](#a-sharp-threshold-without-symmetry) · [Cancellation in nested iterations](#cancellation-in-nested-iterations)

</details>

In the [Poisson experiment](#learned-and-exact-reactions-on-the-same-mesh), both relative displacement increments fell below $10^{-8}$ at step 27. The relative force imbalance was **5.45%** with direct neural predictions and $1.40\times10^{-8}$ with FE fallback.

[Back to contents](#contents)

<a id="the-model"></a>
<a id="what-is-proved"></a>
<a id="when-can-schwarz-iteration-stop"></a>

## Schwarz iteration and interface error estimates

Overlapping Schwarz iteration exchanges Dirichlet data. On nonoverlapping subdomains, Dirichlet–Neumann iteration exchanges displacements and reaction forces.

<p align="center">
  <a href="docs/Results.md#the-model">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/first-exchange-mobile.svg">
      <img src="Experiments/Figures/first_exchange.svg" alt="A unit trace error falls to four ninths after two overlapping solves. On a split rod the raw update reverses the sign and doubles the error.">
    </picture>
  </a>
</p>

**Overlapping intervals (a).** On a domain of length 2 with overlap $[4/5,6/5]$, the affine Poisson error contracts at the interface by $2/3$ per transfer and $4/9$ per sweep.

**Coupled rods (b).** For stiffnesses 2 and 1, a unit junction error produces a reaction of 2 and a displacement of $-2$. A relaxation weight of $1/3$ cancels the error.

Let $U_n$ and $V_n$ be exact alternating Dirichlet iterates for Laplace’s equation on $[0,a]\times[0,H]$ and $[b,L]\times[0,H]$, with $0<b<a<L$, $H>0$ and compatible boundary data and initial trace. For the global solution $u$, let $E_n$ denote the larger of the two local uniform errors relative to $u$.

The trace change at $x=a$ is

```math
\begin{gathered}
D_n=\sup_{0\le y\le H}
\bigl|U_{n+1}(a,y)-U_n(a,y)\bigr|.\\[0pt]{}
\end{gathered}
```

With contraction factor $\rho=b(L-a)/[a(L-b)]$, the [a posteriori estimate](DDM/Stopping.lean#L34) for integers $k\ge 0$ is

```math
\begin{gathered}
E_{n+k}\le \frac{\rho^k}{1-\rho}\,D_n.\\[0pt]{}
\end{gathered}
```

For $k=0$, $D_n\le(1-\rho)\tau$ implies $E_n\le\tau$. This test uses the full trace at sweep $n+1$. Point measurements require a bound on variation between sensors.

As the overlap shrinks to an interior point, $\rho$ approaches one. For any fixed $n$ and $\varepsilon>0$, a [thin positive overlap](DDM/Thin.lean#L89) can give $D_n<\varepsilon$ while the midpoint error on the exchange boundary exceeds $1-\varepsilon$.

For nonoverlapping subdomains, [Schur elimination](DDM/Schur.lean#L101) reduces the FE system to an equation for the trace. Assume a finite, nonempty interface with stiffness matrices $N\succ 0$ and $D\succeq 0$.

If $\beta$ is the largest generalized eigenvalue of $(N+D,N)$, [relaxed Dirichlet–Neumann](DDM/SharpDN.lean#L269) converges from every initial trace exactly when

```math
\begin{gathered}
0<\omega<\frac{2}{\beta}.\\[0pt]{}
\end{gathered}
```

[Assembly](DDM/Interface.lean#L60) recovers the block equations from the interface fixed point.

For orthogonal [subspace corrections](https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Xu1992.pdf#page=7), the [Xu–Zikatanov identity](docs/Blueprint/XZ.md) relates the error operator norm to the cost of decomposing a vector.

For a real H-matrix, choose positive weights $w_i$ with maximum weighted off-diagonal row ratio $\mu<1$. Let $R$ bound the incoming error in the weighted maximum norm. On each selected row, the output error $y$ of an [inexact solve](References/WeightedSchwarz.md) must satisfy

```math
\begin{gathered}
\lvert (Ay)_i\rvert\le\varepsilon\,\lvert a_{ii}\rvert w_i R.\\[0pt]{}
\end{gathered}
```

Assume each row belongs to at least one and at most $q$ patches. For $0<\theta q\le1$ and $\mu+\varepsilon<1$, additive and successive sweep errors relative to $R$ satisfy

```math
\begin{aligned}
q_{\mathrm{add}} &\le 1-\theta(1-\mu-\varepsilon),\\[0.75em]
q_{\mathrm{succ}} &\le \mu+\varepsilon.\\[0pt]{}
\end{aligned}
```

At $\mu+\varepsilon=1$, a [two-site example](References/SchwarzEndpoint.lean#L74) passes every local test yet leaves a nonzero error unchanged.

<details>
<summary>Three-site example, proof dependencies and mesh refinement</summary>

<p align="center">
  <a href="References/Figures/weighted.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/weighted-mobile.svg">
      <img src="References/Figures/weighted.svg" alt="Both the additive and multiplicative three-site examples preserve a constant error when the relative row allowance reaches 0.4.">
    </picture>
  </a>
</p>

**Three sites.** Two patches share the middle site. At $\mu=0.6$ both bounds reach one for $\varepsilon=0.4$.

<p align="center">
  <a href="References/Figures/weighted_proof.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/weighted-proof-mobile.svg">
      <img src="References/Figures/weighted_proof.svg" alt="The row and patch bounds lead to convergence for both sweep orders. The right branch shows a stationary error at the limiting residual.">
    </picture>
  </a>
</p>

**Proof dependencies.** The [19 weighted Schwarz theorems](References/ProofIndex.md#weightedrows) have 21 direct dependencies. The right branch proves sharpness.

<p align="center">
  <a href="References/Figures/increments.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/increments-mobile.svg">
      <img src="References/Figures/increments.svg" alt="A shrinking element hides a fixed trace error. A penalty on a fixed spring chain improves the residual bound only up to a strict ceiling.">
    </picture>
  </a>
</p>

**Mesh refinement (a).** As the reciprocal element length $1/h$ increases, the trace error stays at one while the $L^2$ norms of the two displacement increments sum to $2\sqrt{h/3}$. A [fixed volume tolerance](References/FieldStop.md) therefore loses control of the trace error.

</details>

**Interface stiffness (b).** Increasing the curvature penalty $k$ in a [four-piece spring chain](References/SchurAudit.md) raises the sharp coefficient $s$ in $sE^2\le\lVert r\rVert_2^2$. The coefficient remains below $4-\sqrt{40/3}$.

<a id="when-does-a-patch-have-a-unique-solution"></a>

### Uniqueness on a finite patch

Let $w_{ij}\ge0$ be the weight of the directed edge from $i$ to $j$. The diagonal term $d_i\ge0$ measures coupling to prescribed data. A site is pinned if $d_i>0$.

```math
\begin{gathered}
(Au)_i=d_i u_i+\sum_j w_{ij}(u_i-u_j).\\[0pt]{}
\end{gathered}
```

On finite patches, [invertibility](References/Columns/ColumnCut.lean#L1315) and [comparison](References/Columns/ColumnCut.lean#L1325) each hold exactly when every site reaches a pin along positive edges. The shortest distance to a pin gives the [least decreasing rank](References/Columns/ColumnCut.lean#L1255).

<p align="center">
  <a href="References/Interfaces/grounding.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/grounding-mobile.svg">
      <img src="References/Interfaces/grounding.svg" alt="Paths to the boundary on a grounded patch and a twelve-site component with no path to a pin">
    </picture>
  </a>
</p>

**Connectivity.** Squares mark unknowns. In (a), four edges connect the marked site to the boundary. In (b), the indicator of the isolated 12-site block has [zero residual](References/Interfaces/README.md#grounding-on-a-patch). For continuous nondecreasing local reactions vanishing at zero, [reachability suffices](References/Columns/ColumnCut.lean#L1364) for nonnegative trace-supported loads bounded by the pinned weights.

[Back to contents](#contents)

## Vertex BDDC under mesh refinement

Two reflected squares separate the effects of mesh refinement and averaging.

Take constant positive diffusivities $a$ (left) and $b$ (right), zero Dirichlet data on the outer vertical sides and zero flux on the horizontal sides. The reflected meshes of linear triangles have $n$ intervals per side. Balancing domain decomposition by constraints (BDDC) shares trace endpoints but keeps interior trace nodes local during the auxiliary solve.

<p align="center">
  <a href="References/Interfaces/assembly.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/assembly-mobile.svg">
      <img src="References/Interfaces/assembly.svg" alt="Reflected grids and the two shared corners of a partially assembled interface">
    </picture>
  </a>
</p>

**Four intervals.** Identifying the corners of two five-node traces reduces ten unknowns to eight. Eliminating the interior nodes gives the [assembled Schur form](References/Interfaces/DualPrimal.lean#L814)

```math
\begin{gathered}
S_\Gamma=aS+bS=(a+b)S,\\[0pt]{}
\end{gathered}
```

where reflection gives both squares the same unit-coefficient form $S$.

<details>
<summary>The two vertex basis functions</summary>

<p align="center">
  <a href="References/Interfaces/coarse.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/coarse-mobile.svg">
      <img src="References/Interfaces/coarse.svg" alt="Lower and upper minimum-energy vertex functions">
    </picture>
  </a>
</p>

**Vertex functions.** Prescribing one at the marked corner and zero at the other gives a unique [minimum-energy extension](References/Interfaces/DualPrimal.lean#L838). The [coarse space](References/Interfaces/DualPrimal.lean#L564) has dimension two and its [corner-free complement](References/Interfaces/DualPrimal.lean#L567) has dimension $n-1$.

</details>

Write $u=c+d$ with coarse component $c$ and corner-free component $d$. For left and right weights $t$ and $1-t$, the [constrained solve](References/Interfaces/Mesh.md#the-constrained-solve) determines the preconditioned operator $K_t$.

```math
\begin{gathered}
K_tu=c+\gamma d.\\[0pt]{}
\end{gathered}
```

The fine component scales by

```math
\begin{gathered}
\gamma=(a+b)\left(\frac{t^2}{a}+\frac{(1-t)^2}{b}\right).\\[0pt]{}
\end{gathered}
```

For $n\ge 2$, both eigenvalues occur, giving the [spectral condition number](References/Interfaces/DualPrimal.lean#L862)

```math
\begin{gathered}
\kappa(K_t)=1+\frac{((a+b)t-a)^2}{ab}.\\[0pt]{}
\end{gathered}
```

<p align="center">
  <a href="References/Interfaces/refinement.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/refinement-mobile.svg">
      <img src="References/Interfaces/refinement.svg" alt="Spectral conditioning for six mesh sizes and a sweep of averaging weights">
    </picture>
  </a>
</p>

**Refinement and contrast.** (a) Six meshes (2 to 64 intervals per side) illustrate the [refinement theorem](References/Interfaces/DualPrimal.lean#L868). Conditioning is independent of $n$ at fixed weight and coefficients. (b) Circles mark 41 equally spaced weights at $n=16$ and $b/a=16$. Across [101 comparisons](References/Interfaces/refinement.csv) the maximum absolute eigenvalue discrepancy was $3.70\times10^{-13}$.

<details>
<summary>Trace corrections and the minimum at weight 1/17</summary>

<p align="center">
  <a href="References/Interfaces/correction.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/correction-mobile.svg">
      <img src="References/Interfaces/correction.svg" alt="Separate coarse and fine trace components and the result of applying two averaging rules">
    </picture>
  </a>
</p>

**Action on the trace.** For $a=1$ and $b=16$, equal weights preserve $c$ and scale $d$ by $289/64=4.515625$. With proportional Schur forms, the [coefficient weight](References/Interfaces/DualPrimal.lean#L644) $t=1/17$ gives $K_tu=u$ at all 17 nodes (green). General estimates use the energy norm of the averaging projection.

<p align="center">
  <a href="References/Interfaces/weight_detail.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/weight-detail-mobile.svg">
      <img src="References/Interfaces/weight_detail.svg" alt="The two sampled weights nearest the minimum and the signed error along the interface">
    </picture>
  </a>
</p>

**Weight resolution (a).** The exact minimizer lies between the best of the 41 sampled weights, $t=0.05$, and the next larger sample.

</details>

| Left weight | Spectral condition number |
|---|---:|
| Equal, $1/2$ | 4.515625 |
| Best sample, $1/20$ | 1.00140625 |
| Coefficient, $1/17$ | 1 |

**Nodal error (b).** With equal weights the error attains its [maximum magnitude](References/Interfaces/Mesh.md#weight-resolution-and-nodal-error) of $495/256$ with opposite signs at heights $1/4$ and $3/4$. Coefficient weighting gives zero error at every node.

[Derivation and sources](References/Interfaces/Mesh.md) · [Matrix calculations](References/Interfaces/mesh.py) · [Nodal values](References/Interfaces/correction.csv) · [Five vector figures](References/Interfaces/mesh.pdf?raw=1)

[Back to contents](#contents)

<a id="what-determines-the-best-bddc-weight"></a>

## Optimal BDDC weights

Beyond [proportional forms](#vertex-bddc-under-mesh-refinement), the optimal weight depends on the available stiffness data. Choose left and right weights $t$ and $1-t$ to minimize the preconditioned spectral condition number $\kappa(t)$.

**Material uncertainty.** Suppose reflected triangle pairs have positive coefficients with left-to-right ratios in $[l,u]$, $l>0$. The [unique minimax weight](References/Interfaces/DualPrimal.lean#L1542) and endpoint factors are

```math
\begin{aligned}
t_{\mathrm{rob}}&=\frac{\sqrt{lu}}{1+\sqrt{lu}},\\[8pt]
g(r,t)&=(1+r)\left(\frac{t^2}{r}+(1-t)^2\right).\\[0pt]{}
\end{aligned}
```

<p align="center">
  <a href="References/Interfaces/envelope.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/envelope-mobile.svg">
      <img src="References/Interfaces/envelope.svg" width="1080" alt="The two proportional endpoint spectra cross at two thirds. A different weight minimizes the measured condition number for each mixed grid.">
    </picture>
  </a>
</p>

**Sharp bound at every resolution.** For any fixed right material, the larger of $g(l,t)$ and $g(u,t)$ gives the worst condition number over admissible left materials. At $l=1/4$ and $u=16$ the curves meet at $t=2/3$ with value $85/36$. [Seven mixed grids](References/Interfaces/contrast.csv) compare three averaging rules.

**Known interface.** For real symmetric positive definite trace forms $A$ and $B$, write $A[d]=d^\top A d$. For each nonzero admissible jump $d$, minimize $A[x]+B[y]$ under $x-y=d$ to obtain $J_d$, allowing shared primal values to vary. For any nonzero proper linear jump space $D$, the [single-jump theorem](References/Interfaces/DualPrimal.lean#L2283) gives

```math
\begin{gathered}
\min_t\kappa(t)=
\max_{0\ne d\in D}
\frac{A[d]B[d]}{(A[d]+B[d])J_d}.\\[0pt]{}
\end{gathered}
```

A maximizing $`d_*`$ determines $`t_*=A[d_*]/(A[d_*]+B[d_*])`$. The [derivation](References/Interfaces/Contrast.md#the-spectral-problem) bounds losses at other weights.

<details>
<summary>Soft and stiff inclusions</summary>

<p align="center">
  <a href="References/Interfaces/saddle.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/saddle-mobile.svg">
      <img src="References/Interfaces/saddle.svg" width="1080" alt="The even and odd jump quotients cross with opposite slopes. The stationary combination has its minimum at the crossing.">
    </picture>
  </a>
</p>

**Coincident worst modes.** Soft and stiff [interface inclusions](References/Interfaces/Contrast.md#two-active-modes-on-a-p1-grid) (three intervals per side) give optimal weights 0.88747 and 0.67067, respectively. At each crossing, even and odd modes have opposite slopes. Their stationary combination attains the same value. For the soft inclusion, the condition number falls from **2.08696** (robust) to **1.02998** (optimal). [Rational energies](References/Interfaces/parity.csv) locate both crossings.

</details>

**Hidden couplings.** Two grounded networks with four trace variables have identical primal and dual diagonal blocks but different [couplings](References/Interfaces/Contrast.md#four-visible-blocks). Any scalar rule using only these four blocks must choose a common weight. For conductance ratio $p\ge1$, the [sharp relative cost](References/Interfaces/Contrast.md#the-price-of-a-common-weight) is

```math
\begin{gathered}
\min_t\max_{i\in\{0,1\}}
\frac{\kappa_i(t)}{\min_s\kappa_i(s)}
=\frac{(p+1)^2}{4p}.\\[0pt]{}
\end{gathered}
```

<details>
<summary>Two assemblies with opposite optimal weights</summary>

<p align="center">
  <a href="References/Interfaces/price.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/price-mobile.svg">
      <img src="References/Interfaces/price.svg" width="1080" alt="Two networks prefer opposite weights. The cost of a common weight grows with the conductance ratio.">
    </picture>
  </a>
</p>

**Missing coupling data.** At $p=4$ the two optimal weights are 0.2 and 0.8. Equal averaging minimizes the worst relative cost. Circles in (b) show [nine matrix tests](References/Interfaces/penalty.csv). With fixed primal constraints, [no contrast-independent bound](References/Interfaces/DualPrimal.lean#L2934) holds for scalar rules based only on the diagonal blocks.

</details>

**Matrix weights.** Let $d=x-y$ be the jump and $A_D,B_D$ the stiffness forms restricted to the jump space. Both rules return $x-w$. The [deluxe correction](References/Interfaces/Contrast.md#matrix-weights-on-the-same-data) solves a linear system on that space.

```math
\begin{aligned}
w_{\mathrm{scalar}}&=(1-t)d,\\[8pt]
(A_D+B_D)w_{\mathrm{deluxe}}&=B_Dd.\\[0pt]{}
\end{aligned}
```

In finite dimensions, suppose the energy ratio on a nonzero proper jump subspace lies between $1/p$ and $p$. Equal averaging yields at most $(p+1)^2/(4p)$ times the optimal matrix condition number. This [bound](References/Interfaces/DualPrimal.lean#L3286) is [sharp](References/Interfaces/DualPrimal.lean#L3314) for scalar rules using the four diagonal blocks. A [matrix weight](References/Interfaces/DualPrimal.lean#L3356) using only the dual blocks achieves **65** on both networks at $p=64$.

<details>
<summary>Scalar and matrix corrections for independent couplings</summary>

<p align="center">
  <a href="References/Interfaces/deluxe.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/deluxe-mobile.svg">
      <img src="References/Interfaces/deluxe.svg" width="1080" alt="Two traces yield a jump and a correction. As the hidden couplings change, the optimal scalar weight moves from 0.2 to 0.8 while the matrix correction remains fixed.">
    </picture>
  </a>
</p>

**Scalar and matrix corrections.** Panels (a) and (b) show the jump operators. In (c) and (d), contrast is four. The [left coupling share](References/Interfaces/corrections.csv) changes only off-diagonal entries. The optima coincide at both endpoints. Equal coupling gives **1.66015625** (scalar) and **1.0625** (matrix). Panel (d) normalizes by the matrix optimum.

**Full information.** Varying $q,r$ independently from zero to four preserves all diagonal blocks. Matching the matrix optimum at $(4,0)$ and $(0,4)$ requires different scalars. Along $q=r$ the [optimal scalar](References/Interfaces/DualPrimal.lean#L3721) still costs $25/16$ times the matrix optimum.

<p align="center">
  <a href="References/Interfaces/links.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/links-mobile.svg">
      <img src="References/Interfaces/links.svg" width="1080" alt="Optimal weight and condition number ratio for independent left and right couplings. The white circle marks two equal strengths.">
    </picture>
  </a>
</p>

**Independent couplings.** Panel (a) shows the [unique optimal scalar weight](References/Interfaces/DualPrimal.lean#L3866). Panel (b) divides its condition number by the deluxe value. The dashed line follows $q+r=4$ and the circle marks its [midpoint](References/Interfaces/DualPrimal.lean#L3730). The [formula](References/Interfaces/Contrast.md#independent-links) agrees with [1,681 assembled spectra](References/Interfaces/links.csv). Let $W_0$ map each jump to its deluxe correction. For $p\ge1$, fix the dual blocks at $\mathrm{diag}(p,1)$ and $\mathrm{diag}(1,p)$ and retain two primal coordinates. All positive definite completions give the [same relative cost](References/Interfaces/DualPrimal.lean#L3529) for equal weighting.

</details>

```math
\begin{gathered}
\frac{\kappa(1/2)}{\kappa(W_0)}
=\frac{(p+1)^2}{4p}.\\[0pt]{}
\end{gathered}
```

<a id="two-diagonal-weights"></a>

**Two weights.** In the [three-coordinate example](References/Interfaces/Contrast.md#two-diagonal-weights), two coordinates may jump and the third is shared. Let $R$ denote the ratio of complementary energy to minimum input energy for jump $d$ and real diagonal weights $w=(s,t)$.

```math
\begin{aligned}
\min_w\max_{d\ne0} R(w,d)&=\frac74,\\[9pt]
\max_{d\ne0}\min_w R(w,d)&=\frac{28}{17}.\\[0pt]{}
\end{aligned}
```

<p align="center">
  <a href="References/Interfaces/gap.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/gap-mobile.svg">
      <img src="References/Interfaces/gap.svg" width="1080" alt="Two fixed tests meet at a quotient of seven fourths. Every jump optimized separately has a lower quotient, even at the isolated axis values.">
    </picture>
  </a>
</p>

**Fixed and fitted weights.** (a) Along $s=t$, the curves for $(1,1)$ and $(1,-1)$ cross at the [unique optimum](References/Interfaces/DualPrimal.lean#L3960) $s=t=5/8$. (b) Weights adapt to the jump direction (degrees). Dots mark axis values and open circles mark excluded limits. The [strict gap](References/Interfaces/DualPrimal.lean#L4005) quantifies the underestimate from a single jump.

[Back to contents](#contents)

## Bounded diagonal weights

On the [same interface](References/Interfaces/Bounded.md#the-trace-problem), restrict weights to $I_h=[1/2-h,1/2+h]$, $h\ge0$. Then $h=0$ forces equal averaging and $h=1/2$ allows all convex combinations. For nonzero jump $d$ let $m_h(d)$ be the minimum fitted quotient.

```math
\begin{aligned}
 C(h)&=\min_{w\in I_h^2}\max_{d\ne0}R(w,d),\\[8pt]
 V(h)&=\max_{d\ne0}m_h(d).\\[0pt]{}
\end{aligned}
```

The [minimum eigenvalue](References/Interfaces/DualPrimal.lean#L5085) is one. The [optimal condition number](References/Interfaces/DualPrimal.lean#L5001) $C(h)$ requires both weights to equal $1/2+\min(h,1/8)$. Fitting the weights separately for each jump gives the lower bound $V(h)$ but need not define a linear operator.

<p align="center">
  <a href="References/Interfaces/bounded.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/bounded-mobile.svg">
      <img src="References/Interfaces/bounded.svg" width="1080" alt="The two values separate above one eighth. An interval of maximizing ratios at the first switch gives way to a single ratio that falls to zero at four seventeenths.">
    </picture>
  </a>
</p>

**One-jump certification.** Panel (a) gives the [thresholds](References/Interfaces/DualPrimal.lean#L4734). In (b), $r$ is the ratio of the smaller to the larger absolute jump component. At $h=1/8$, [ratios from one half to one](References/Interfaces/DualPrimal.lean#L4844) tie for same-sign components. From $4/17$ onward, [only the axes](References/Interfaces/DualPrimal.lean#L4850) maximize the fitted quotient.

Each pair lists the best fixed quotient first and the worst fitted quotient second. The last column gives the component ratio that maximizes the fitted quotient.

| Half-width | Fixed · fitted | Ratio |
|---|---:|---:|
| $0$ | $28/13$ · $28/13$ | $1$ |
| $1/8$ | $7/4$ · $7/4$ | $[1/2,1]$ |
| $3/16$ | $7/4$ · $1.68220702$ | $0.40404925$ |
| $4/17$ to $1/2$ | $7/4$ · $28/17$ | $0$ |

Decimals are rounded. The [interior formula](References/Interfaces/Bounded.md#two-thresholds) follows from a double root of a quadratic. The [1,089 sampled half-widths](References/Interfaces/bounded.csv) span both transitions. The [largest gap](References/Interfaces/DualPrimal.lean#L4716) is $7/4-28/17=7/68$.

[Back to contents](#contents)

## Directions near a coordinate axis

Let $m_\infty$ denote the minimum over unrestricted real weights. Subtract it for each jump to obtain $E_h=m_h-m_\infty$ before taking the supremum $S(h)=\sup_{d\ne0}E_h(d)$. For aligned jumps with positive component ratio $r\le1$, set $a=4h$ and $`v_+=\max(0,v)`$.

```math
\begin{aligned}
 D(r)&=17(1+r^2)-8r,\\[8pt]
 E_h(1,r)&=\frac{7[(r-a)_+^2+(1-ar)_+^2]}{D(r)}.\\[0pt]{}
\end{aligned}
```

<p align="center">
  <a href="References/Interfaces/excess.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/excess-mobile.svg">
      <img src="References/Interfaces/excess.svg" width="1080" alt="On the axis the excess is zero. Nearby it tends to seven seventeenths. The fixed-direction errors eventually vanish but their supremum does not.">
    </picture>
  </a>
</p>

**Discontinuity at the axis.** In (a), the [open point](References/Interfaces/DualPrimal.lean#L5634) marks the right limit $7/17$ and the filled point gives $E_h(1,0)=0$. In (b), horizontal positions scale as $\sqrt h$ and ticks show $h$. The diamond marks $(17-\sqrt{273})/16$. From $h=1/17$ onward, no jump attains the [supremum](References/Interfaces/DualPrimal.lean#L5560) $7/17$. For each fixed positive ratio the excess [vanishes](References/Interfaces/DualPrimal.lean#L5272) at $h=1/(4r)$. [Three branches](References/Interfaces/Bounded.md#the-cost-of-restricting-a-fit) · [Data](References/Interfaces/excess.csv)

For $h\ge1/4$ positive excess requires $0<r<1/(4h)$. Rescale by $t=4hr$ and define $G_h(t)=E_h(1,t/(4h))$ and $H_h(t)=h[G_h(t)-g(t)]$. On $0<t\le1$ the [limit and first correction](References/Interfaces/DualPrimal.lean#L5830) are

```math
\begin{aligned}
 g(t)&=\frac{7(1-t)^2}{17},\\[8pt]
 c(t)&=\frac{14t(1-t)^2}{289}.\\[0pt]{}
\end{aligned}
```

Set $g(0)=c(0)=0$. For $h\ge1$ the uniform bound includes the axis.

```math
\begin{gathered}
 \left|G_h(t)-g(t)-\frac{c(t)}h\right|
 \le\frac{1}{500h^2}.\\[0pt]{}
\end{gathered}
```

<details>
<summary>Rescaled error and the shift of the peak</summary>

<p align="center">
  <a href="References/Interfaces/layer.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/layer-mobile.svg">
      <img src="References/Interfaces/layer.svg" width="1080" alt="A magnified interval reveals the limiting profile. The rescaled discrepancy approaches a cubic with a maximum at one third.">
    </picture>
  </a>
</p>

**Rescaled error.** The inset in (a) compares profiles at finite widths. In (b), $H_h$ approaches $c$, whose [peak](References/Interfaces/DualPrimal.lean#L5859) is $56/7803$ at $t=1/3$. Width denotes the half-width $h$. Values above $1/2$ allow signed weights. [Derivation](References/Interfaces/Bounded.md#directions-near-an-axis) · [601 rescaled ratios](References/Interfaces/layer.csv)

<p align="center">
  <a href="References/Interfaces/finite.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/finite-mobile.svg">
      <img src="References/Interfaces/finite.svg" width="1080" alt="The unique maximizer at each finite half-width moves toward one third from below. Its displacement times the half-width approaches twenty-five over eight hundred sixteen.">
    </picture>
  </a>
</p>

**Peak location.** For $h\ge1$ the [unique maximizer](References/Interfaces/DualPrimal.lean#L6035) $t_h$ of $H_h$ lies strictly between zero and one third and [increases with width](References/Interfaces/DualPrimal.lean#L6138). At $h=1$, $t_h\approx0.295386$. The [leading shift](References/Interfaces/DualPrimal.lean#L6090) and [next term](References/Interfaces/DualPrimal.lean#L6207) satisfy

</details>

```math
\begin{aligned}
 s_h&=h(1/3-t_h),\\[8pt]
 \lim_{h\to\infty}s_h&=\frac{25}{816},\\[8pt]
 \lim_{h\to\infty} h\left(s_h-\frac{25}{816}\right)
 &=\frac{49771}{5992704}.\\[0pt]{}
\end{aligned}
```

Logarithmic horizontal axes show the first 321 of [513 half-widths](References/Interfaces/finite.csv) through $h=32$. At $h=256$, $s_h\approx0.03066969$. The limit is $0.03063725$. For these matrices the [scaled shift](References/Interfaces/DualPrimal.lean#L6183) always exceeds its limit.

[Derivation and numerical checks](References/Interfaces/Bounded.md#peak-location-at-finite-width) · [Interface figures](References/Interfaces/scaling.pdf?raw=1) · [Source comparisons](References/Interfaces/ScalingSources.md)

[Back to contents](#contents)

## Primal stiffness and diagonal averaging

Replace the primal diagonal entry $14$ in each [trace matrix](References/Interfaces/Phases.md#elimination-of-the-primal-coordinate) by $\tau/2$. Both remain positive definite for $\tau>16$. On the original energy scale, $C_\tau$ is the optimal fixed condition number and $V_\tau$ the worst fitted quotient. The [derivation](References/Interfaces/Phases.md) cancels $(1+b)/3$.

The coupling $b$ determines two critical half-widths.

```math
\begin{aligned}
 b&=\frac{16}{3\tau-16},\\[8pt]
 h_1&=\begin{cases}
 \dfrac{b}{1+\sqrt{1-4b^2}}, & b<2/5,\\[8pt]
 1/4,& b\ge2/5,
 \end{cases}\\[9pt]
 h_2&=\min(b,1/4).\\[0pt]{}
\end{aligned}
```

Both [optimal fixed weights](References/Interfaces/DualPrimal.lean#L7347) equal $1/2+\min(h,h_1)$ on the right trace. For $b<2/5$, the gap [opens](References/Interfaces/DualPrimal.lean#L6569) above $h_1$ and [saturates](References/Interfaces/DualPrimal.lean#L8647) at $h_2$. For $b\ge2/5$, the optima always coincide.

<p align="center">
  <a href="References/Interfaces/phase.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/phase-mobile.svg">
      <img src="References/Interfaces/phase.svg" width="1080" alt="Thresholds in the half-width of the weight interval and the saturated difference between fixed and fitted values">
    </picture>
  </a>
</p>

**Sharp bounds.** (a) The black points mark $1/8$ and $4/17$ at $\tau=28$. (b) The gap at saturation varies across [438 couplings](References/Interfaces/phase.csv). The [bounds](References/Interfaces/DualPrimal.lean#L8663) hold for the entire family.

```math
\begin{aligned}
 \frac{C_\tau}{V_\tau}&\le 8-4\sqrt3,\\[9pt]
 C_\tau-V_\tau&\le
  \frac{5}{12}(4-2\sqrt3)^2 .\\[0pt]{}
\end{aligned}
```

Equality in either bound holds exactly when $\tau=80/3$ and $h\ge1/4$. The largest ratio and difference are approximately $1.07180$ and $0.11966$, respectively.

<details>
<summary>Assembly and individual jump tests</summary>

<p align="center">
  <a href="References/Interfaces/primal.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/primal-mobile.svg">
      <img src="References/Interfaces/primal.svg" width="1080" alt="Assembled eigenvalues versus primal stiffness and relative fitted energy versus component ratio">
    </picture>
  </a>
</p>

**Worst jump.** In (a), dots mark assembled eigenvalues at saturation on a logarithmic stiffness scale. In (b), $r$ is the ratio of the smaller to the larger absolute jump component. Each [curve](References/Interfaces/primal.csv) is normalized by its axis value. At $b=h=1/4$, all aligned ratios [tie for the maximum](References/Interfaces/DualPrimal.lean#L6714). At $b=1/4$ and $h=1/2$, only [the endpoints](References/Interfaces/DualPrimal.lean#L6719) attain it.

</details>

### Direction selection near a tie

Fix $0<r<1$, set $a=4h$ and increase $a$ toward one with $r<a<1$. Define

```math
\begin{gathered}
 b_r(a)=
 \frac{a(1-r^2)+(1-a^2)r}
      {4-(3+a^2)r^2}.\\[0pt]{}
\end{gathered}
```

This [coupling](References/Interfaces/DualPrimal.lean#L7416) keeps the unique maximizing ratio at $r$. All paths share an endpoint, ruling out [continuous selection](References/Interfaces/DualPrimal.lean#L7476) there.

<p align="center">
  <a href="References/Interfaces/fan.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/fan-mobile.svg">
      <img src="References/Interfaces/fan.svg" width="1080" alt="Parameter paths approach the same tie with four distinct prescribed worst ratios and a fifth limit along fixed coupling">
    </picture>
  </a>
</p>

**Four prescribed directions.** The dotted path fixes $b=1/4$ with [limiting ratio](References/Interfaces/DualPrimal.lean#L7592) $\sqrt6-2\approx0.44949$. The vertical segment marks a tie at the endpoint, included among the [141 widths](References/Interfaces/fan.csv). For approaches from $a<1$, the [rate formula](References/Interfaces/Phases.md#rate-of-approach) applies whenever the rate has a finite or infinite limit.

### Two tests for a fixed operator

Common weights on [a mixture](References/Interfaces/DualPrimal.lean#L8082) of [at most two jumps](References/Interfaces/DualPrimal.lean#L8141) recover the fixed optimum. A strict gap [requires two independent real directions](References/Interfaces/DualPrimal.lean#L8047).

At $\tau=28$ and $h=1/4$, normalize each jump energy by its minimum input energy. Assign probabilities $p$ to $(1,1)$ and $1-p$ to $(1,-1)$. Minimizing over both weights gives the [mean quotient](References/Interfaces/DualPrimal.lean#L8241)

```math
\begin{gathered}
 E(p)=\frac74-\frac{3(13-20p)^2}{52(13+8p)}.\\[0pt]{}
\end{gathered}
```

<p align="center">
  <a href="References/Interfaces/mixed.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/mixed-mobile.svg">
      <img src="References/Interfaces/mixed.svg" width="1080" alt="Two individual jumps and their mean with common offsets, followed by the best mean for each probability">
    </picture>
  </a>
</p>

**Shared weights.** In (a), the horizontal coordinate is four times the deviation of either weight from $1/2$. At $p=13/20$, both optimal right-trace weights equal $5/8$. In (b), fitting both weights independently at each of [401 probabilities](References/Interfaces/mixed.csv) gives a maximum of $7/4$. The optimized mean $E(p)$ exceeds the worst single-jump value $28/17$ [exactly when](References/Interfaces/DualPrimal.lean#L8394) $13/34<p<143/150$.

### Sensitivity of the condition number

Let $d$ be four times the larger absolute weight error. Set $z=4h_1$ and $\Delta=1+z^2-2bz$. For $0<b<2/5$ and $h>h_1$ every admissible pair has condition number $\kappa$ satisfying

```math
\begin{aligned}
 \kappa-C_\tau&\ge S d+T d^2,\\[8pt]
 S&=\frac{1+b}{3}\,\frac{2z(1-z^2)}{\Delta},\\[8pt]
 T&=\frac{1+b}{3}\,\frac{z^2}{\Delta}.\\[0pt]{}
\end{aligned}
```

The [linear coefficient](References/Interfaces/DualPrimal.lean#L8539) is sharp. If the condition number exceeds its optimum by at most $\varepsilon$, each weight differs from its optimum by at most $\varepsilon/(4S)$.

<details>
<summary>First-order sensitivity and the quadratic lower bound</summary>

<p align="center">
  <a href="References/Interfaces/sharp.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/sharp-mobile.svg">
      <img src="References/Interfaces/sharp.svg" width="1080" alt="Sharp growth coefficient and the slope of the excess along a perturbation of the reference weights">
    </picture>
  </a>
</p>

**Linear growth.** In (a), the [slope peaks](References/Interfaces/DualPrimal.lean#L8850) near [coupling](References/Interfaces/DualPrimal.lean#L8894) $0.271838$, while the gap peaks at $1/4$. In (b), dividing the excess by $d$ along the [specified perturbation](References/Interfaces/Phases.md#sensitivity-of-a-fixed-operator) at $\tau=28$ gives [secant slopes](References/Interfaces/sharp.csv) that approach $7/23$ as $d$ tends to zero.

<p align="center">
  <a href="References/Interfaces/contact.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/contact-mobile.svg">
      <img src="References/Interfaces/contact.svg" width="1080" alt="The actual and predicted excess in condition number coincide at two distinct displacements">
    </picture>
  </a>
</p>

**Finite displacement.** At $\tau=208/9$ and $h=1/4$, decrease one offset from $2/3$ and fix the other. The [quadratic coefficient](References/Interfaces/DualPrimal.lean#L9091) $26/141$ is sharp for fixed $S$. At $d=7/24$ the condition number rises by $91/864$. Panel (b) magnifies the gap above the lower bound. The [481 displacements](References/Interfaces/contact.csv) include both points of contact.

</details>

**Vanishing displacement.** At the [reference stiffness](References/Interfaces/Phases.md#sharp-curvature-at-the-reference-stiffness) $\tau=28$, let $d$ denote the larger absolute change in the offsets from $s=t=1/2$. For $h>1/8$, the [sharp quadratic coefficient](References/Interfaces/DualPrimal.lean#L9189) with the linear coefficient fixed at $7/23$ is

```math
\begin{aligned}
 \kappa(s,t)&\ge\frac74+\frac7{23}d+T_{\ast}d^2,\\[8pt]
 T_{\ast}&=\frac{5075}{36501}.\\[0pt]{}
\end{aligned}
```

A [varying test direction](References/Interfaces/DualPrimal.lean#L9122) improves $7/69$ by 37.05%. [Equality requires](References/Interfaces/DualPrimal.lean#L9179) $d=0$.

<p align="center">
  <a href="References/Interfaces/tilt.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/tilt-mobile.svg">
      <img src="References/Interfaces/tilt.svg" width="1080" alt="The curvature ratio tends to 5075/36501 from above. The gap on the tangent ray is bounded by a linear function of the displacement.">
    </picture>
  </a>
</p>

**Sharp coefficient.** For $h=1/4$ and $(s,t)=(1/2-d,1/2+7d/23)$, subtract $7/4+(7/23)d$ from the condition number and divide by $d^2$. The open circle in (a) marks the limit. Panel (b) compares the excess with its [bound](References/Interfaces/DualPrimal.lean#L9159) $7d/13$. The [data](References/Interfaces/tilt.csv) extend to $2^{-40}$.

[Proofs and formulas](References/Interfaces/Phases.md) · [Source comparisons](References/Interfaces/ScalingSources.md#sharp-growth-of-the-fixed-quotient) · [Interface figures](References/Interfaces/scaling.pdf?raw=1)

[Back to contents](#contents)

<a id="how-many-test-vectors-are-necessary"></a>

## Minimum number of test vectors

Approximate the identity by a real symmetric matrix $X$ with $\mathrm{tr}(X)=0$. For $r$ inputs $w_j$ of unit total squared norm, define

```math
\begin{gathered}
 F_r(X,w)=\sum_{j=1}^r\|(I-X)w_j\|_2^2 .\\[0pt]{}
\end{gathered}
```

A single matrix can be fitted to all $r$ inputs or fixed in advance. In dimension $n$, the [two orders of optimization](References/Interfaces/BlockTests.md) give

```math
\begin{aligned}
 \max_w\min_X F_r(X,w)
    &=\begin{cases}
       0,&1\le r < n,\\[8pt]
       1,&r\ge n,
      \end{cases}\\[10pt]
 \min_X\max_w F_r(X,w)&=1\qquad(r\ge1).\\[0pt]{}
\end{aligned}
```

For $r<n$, take a [unit vector](References/Interfaces/DualPrimal.lean#L9432) $v$ orthogonal to all inputs. Then $I-X=nvv^\top$ annihilates them. The [normalized coordinate frame](References/Interfaces/DualPrimal.lean#L9505) forces squared loss at least one, attained by the zero matrix. For $r>n$, append zeros or use a [normalized tight frame](References/Interfaces/DualPrimal.lean#L9763).

<p align="center">
  <a href="References/Interfaces/blocktest.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/blocktest-mobile.svg">
      <img src="References/Interfaces/blocktest.svg" width="1080" alt="Separate fits follow a circle in the coefficient plane. For dimension n, the matrix of optimal losses first reaches one at n inputs.">
    </picture>
  </a>
</p>

**Exact fits.** (a) For input $(\cos\theta,\sin\theta)$, the horizontal coordinate is $\theta/\pi$. The entries $\cos(2\theta)$ and $\sin(2\theta)$ determine a matrix fixing that input. (b) The [36 normalized coordinate tests](References/Interfaces/blocktest.csv) show how two probes can miss the entire error of a fixed operator in dimension three.

For [one input in dimension two](References/Interfaces/DualPrimal.lean#L9398), the two-dimensional approximation space yields 0 and 1, contradicting Faber, Liesen and Tichý’s (2026) [Conjecture 23](https://depositonce.tu-berlin.de/bitstreams/f1c1a6dd-068c-40e8-a7dd-19bf270155bd/download#page=23) for real matrices. The matrix pair appears in [Ambrozie, Kuzma and Müller, Example 3.1](https://www.imar.ro/~purice/Inst/2013/CAmbrozie/proc10184.pdf#page=7). [Two inputs in dimension three](References/Interfaces/DualPrimal.lean#L9524) contradict the unrestricted two-copy equality in [Theorem 24, (4.3)](https://depositonce.tu-berlin.de/bitstreams/f1c1a6dd-068c-40e8-a7dd-19bf270155bd/download#page=24). Taking square roots preserves both values. The polynomial spaces used in GMRES have additional structure.

[Proof](References/Interfaces/BlockTests.md) · [Published statements](References/Interfaces/ScalingSources.md#two-real-tests-in-matrix-approximation)

[Back to contents](#contents)

## Displacement tests under partial loss

Test the reaction map on $r$ displacements in $\mathbb R^n$ with $\sum_i\lVert w_i\rVert_2^2=1$. In scenario $i$, probe $i$ alone loses a fraction $1/s_i$ of its energy, where $s_i\ge1$. Let $W_i$ be the resulting block and $Q_i=W_i W_i^\top$ its moment matrix. Fit one residual $R$ to the entire block.

```math
\begin{aligned}
Q_i&=\sum_j w_jw_j^\top-\frac{w_iw_i^\top}{s_i},\\[9pt]
G_i&=\min_{R=R^\top, \mathrm{tr}R=n}
       \lVert R W_i\rVert_F^2 .\\[0pt]{}
\end{aligned}
```

The [minimum](References/Interfaces/DualPrimal.lean#L9724) $G_i$ equals $n^2/\mathrm{tr}(Q_i^{-1})$ when the moment matrix is invertible and [zero](References/Interfaces/DualPrimal.lean#L9645) otherwise. Criterion A maximizes $G=\min_i G_i$ to detect errors of prescribed trace. Criterion E maximizes the weakest squared response $D=\min_i\lambda_{\min}(Q_i)$, which controls **any fixed linear reaction error**, including nonsymmetric ones.

<p align="center">
  <a href="References/Interfaces/retention.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/retention-mobile.svg">
      <img src="References/Interfaces/retention.svg" width="1080" alt="In the plane all three curves coincide up to 16/7. The unrestricted score reaches 36/49 at x = 19/7. In four dimensions it reaches 400/529 at x = 23/12.">
    </picture>
  </a>
</p>

**Unequal losses.** The horizontal axis gives $x=s_1$ for strengths (a) $(x,9/7,1)$ and (b) $(x,11/6,22/15,1,1)$. The dashed curves assume $\sum_i w_iw_i^\top=I/n$. The unrestricted optima eventually exceed these scores by 2.04% [in the plane](References/Interfaces/DualPrimal.lean#L12660) and 1.39% [in four dimensions](References/Interfaces/DualPrimal.lean#L12676). The upper bound is $(B-n)/(B-n+1)$ for $B=\sum_i s_i$.

<details>
<summary>Energy distribution across the probes</summary>

<p align="center">
  <a href="References/Interfaces/allocation.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/allocation-mobile.svg">
      <img src="References/Interfaces/allocation.svg" width="1080" alt="The first probe takes half the energy at 16/7 in the plane, then its share falls to 3/7. In four dimensions the last two probes receive equal energy.">
    </picture>
  </a>
</p>

**Optimal probe energies.** (a) The first share peaks at $1/2$ for $x=16/7$, then falls to $3/7$ at $x=19/7$. (b) The last two shares coincide. The [244 allocations](References/Interfaces/retention.csv) cover 930 loss scenarios. [Designs and equality conditions](References/Interfaces/ProbeDesign.md)

</details>

### The cost of protecting the weakest direction

In the planar case with $x\ge16/7$, the other two probes lie perpendicular to the first and share energy in the ratio $9:7$. The optimal shares for the first probe are

```math
\begin{aligned}
 p_A&=\max\left(\frac37,\frac{9}{7x+2}\right),\\[8pt]
 p_E&=\frac{9x}{25x-16}.\\[0pt]{}
\end{aligned}
```

<p align="center">
  <a href="References/Interfaces/direction.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/direction-mobile.svg">
      <img src="References/Interfaces/direction.svg" width="1080" alt="The first energy shares meet at 16/7 and 4. At 3 the E design raises the weakest squared response from 2/7 to 18/59.">
    </picture>
  </a>
</p>

At $x=3$, increasing the first share from $3/7$ to $27/59$ raises $D$ from $2/7$ to $18/59$ and lowers $G$ from $36/49$ to $216/295$. Both criteria [agree](References/Interfaces/DualPrimal.lean#L13116) at $x=16/7$ and $x=4$. [Paired tests](References/Interfaces/direction.csv) cover 481 planar and 435 four-dimensional cases.

Under the constraint $D\ge d$, the [optimal first share](References/Interfaces/DualPrimal.lean#L13053) is the projection of $p_A$ onto the following interval, provided it is nonempty.

```math
\begin{gathered}
 \frac{dx}{x-1}\le p\le 1-\frac{16d}{9}.\\[0pt]{}
\end{gathered}
```

<details>
<summary>The tradeoff between average and worst-direction accuracy</summary>

<p align="center">
  <a href="References/Interfaces/frontier.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/frontier-mobile.svg">
      <img src="References/Interfaces/frontier.svg" width="1080" alt="The A score falls slowly near the A optimum. At a first parameter of 3 the E design gains 6.78% in the weakest direction and costs 0.339% of the A score. At 5 the gain is 2.75% and the cost is 0.102%.">
    </picture>
  </a>
</p>

**Planar tradeoff.** Both panels plot the percentage loss $100(1-G/G_A)$ against the minimum squared gain, with $G_A=36/49$ for all [338 points from A to E](References/Interfaces/frontier.csv). At $x=3$, a 6.78% gain costs 0.339% of the score. At $x=5$, reducing the first share yields a 2.75% gain at a cost of 0.102%.

</details>

<a id="how-many-corners-can-the-optimal-score-have"></a>

### A sharp bound on the number of corners

Let $F(d)$ be the maximum of $G$ subject to $D\ge d$. An interior corner admits two distinct upper supporting lines at a positive floor below the feasibility limit. Active constraints can change without a slope jump.

<p align="center">
  <a href="References/Interfaces/switches.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/switches-mobile.svg">
      <img src="References/Interfaces/switches.svg" width="1080" alt="The optimal score stays at 81/289 until the first threshold, then falls to about 0.25664. The second scenario's multiplier drops from 36/91 to zero while the third rises from 55/91 to one.">
    </picture>
  </a>
</p>

**Three probes in three dimensions.** For $s=(2,103/91,100/91)$, [four branches](References/Interfaces/DualPrimal.lean#L14527) meet at $72/1751$, $180/4223$ and $36/829$. At the middle transition, scenarios 2 and 3 tie as the second scenario’s weight vanishes. [Differences between adjacent branches](References/Interfaces/DualPrimal.lean#L14552) vanish quadratically. The [193 samples](References/Interfaces/switches.csv) include all three transitions.

**Sharp bound.** In dimension $n$ there are [at most](References/Interfaces/DualPrimal.lean#L16972) $n-1$ interior corners. [Explicit designs](References/Interfaces/DualPrimal.lean#L17517) attain this bound for every $r\ge n$. With arbitrary real probe directions, the [scalar reduction](References/Interfaces/DualPrimal.lean#L14116) uses leverage values $\ell_i=\min(1,s_i/q)$ with $q>1$ and $\sum_i\ell_i=n$ whenever a positive score is feasible. Set $h_i=\ell_i/(s_i-\ell_i)$. Each corner corresponds to a nonmaximal value $k$ among the $h_i$ and occurs at the floor

```math
\begin{aligned}
A_k&=1+1/k,\\[8pt]
d_k&=\frac{1}{\sum_i\ell_i\max(1+h_i,A_kh_i)}.\\[0pt]{}
\end{aligned}
```

The [corner test](References/Interfaces/Corners.md#the-finite-test) uses two sums over $h_i>k$.

<details>
<summary>Five slope changes in six dimensions</summary>

<p align="center">
  <a href="References/Interfaces/corners.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/corners-mobile.svg">
      <img src="References/Interfaces/corners.svg" width="1080" alt="The relative loss in trace score has five corners. The first slope jump is about 0.052 and the fifth is about 0.827 in percentage points per unit of normalized gain.">
    </picture>
  </a>
</p>

**Five corners in six dimensions.** For $h_i=24,\ldots,29$ and $s_i=1+1/h_i$, the first corner $d_1=8/1325$ and the feasibility limit $d_E=1/165$ differ by $1/43725$. On the normalized horizontal axis $\xi=(d-d_1)/(d_E-d_1)$, the loss $100(1-F(d)/F(d_1))$ reaches 0.25004%. Panel (b) shows its derivative with respect to $\xi$ on a square-root scale. Tick labels give the slopes. Open circles and filled squares mark [left and right limits](References/Interfaces/corners.csv) at the [five levels](References/Interfaces/DualPrimal.lean#L17042).

</details>

### Allocating energy to protect an interface iteration

For $n$ probes in $n$ dimensions with unit total squared length, one partial loss leads to [different optimal allocations](References/Interfaces/Allocation.md) for two quarter-step margins. The contraction margin is the least squared response cost permitting unit gain on some vector. The spectral margin is the corresponding cost for an eigenvalue of modulus at least one.

Let $k$ and $\ell$ be the two smallest divisors of the squared response, with $k<\ell$. Under the [stated bounds](References/Interfaces/Allocation.md#measurements-and-failure-costs), every design maximizing the contraction margin has orthogonal probes. When attenuated, the first probe retains energy $u$ and each other probe retains $v$. Let $f(g)$ denote the [cost of losing contraction](References/Interfaces/Allocation.md#optimal-allocation) for an orthogonal pair of squared lengths $1$ and $g$. Then $\tau=u/v$ is the unique solution of

```math
\begin{gathered}
 \tau f(\ell/\tau)=f(k\tau),
 \qquad \frac34<\tau<1.\\[0pt]{}
\end{gathered}
```

As the spectral requirement tightens, the optimal ratio rises to one, where equal retained energies maximize the spectral margin.

<details>
<summary>The allocation frontier for six probes</summary>

<p align="center">
  <a href="References/Interfaces/optimal-probes.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/optimal-probes-mobile.svg">
      <img src="References/Interfaces/optimal-probes.svg" width="1080" alt="With six probes the best contraction margin occurs at a ratio of 0.998776. The improvement and the spectral cost both decrease across the sampled dimensions.">
    </picture>
  </a>
</p>

**[Six probes](References/Interfaces/Allocation.md#optimal-allocation).** Each trial divides one squared response by its corresponding entry in $(25,26,27,28,29,30)$. Relative to equal retained energies, the optimal allocation raises the contraction margin by **0.014895%** and lowers the spectral margin by **0.103895%**. Panel (b) plots percentage changes on a logarithmic vertical scale for divisors $4n+1,\ldots,5n$ in [ten dimensions](References/Interfaces/balance_examples.csv).

<p align="center">
  <a href="References/Interfaces/probe-chord.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/probe-chord-mobile.svg">
      <img src="References/Interfaces/probe-chord.svg" width="1080" alt="The best contraction margin decreases as the required spectral margin rises. Subtracting the chord reveals a positive gap of about nine ten-billionths at the midpoint.">
    </picture>
  </a>
</p>

**[Strict concavity](References/Interfaces/Allocation.md#the-spectral-endpoint-and-the-shape-of-the-frontier).** (a) The optimal contraction margin nearly follows its chord as the required spectral margin increases. (b) The gap is magnified by $10^9$. Its unscaled midpoint value is about $9.062\times10^{-10}$. [Rational bounds](References/Interfaces/probe-chord.csv) confirm a positive gap at all 99 interior samples.

</details>

### Redundant displacement tests

For a [tight frame](References/Interfaces/Frame.md) of bound $b$, let probe $i$ lose a fraction $\ell_i$ of its squared response, one probe at a time. Both failure thresholds depend on the family only through $b$ and the least surviving weight $a$. For $a>0$ and relaxation $1/(t+2)$ with $t\ge0$, the smallest squared budget permitting a fixed step with spectral radius at least one is

```math
\begin{aligned}
 a&=b-\max_i\ell_i\lVert w_i\rVert^2,\\[8pt]
 S&=\min\{(2t+2)^2a,(2t+4)(a+b)\}.\\[0pt]{}
\end{aligned}
```

With more probes than dimensions and the same partial loss $0<\ell<1$, equal probe lengths maximize both the spectral threshold and the [one-step contraction threshold](References/Interfaces/Frame.md#two-failure-thresholds) among tight frames of the same bound.

<p align="center">
  <a href="References/Interfaces/redundant-frame.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/redundant-frame-mobile.svg">
      <img src="References/Interfaces/redundant-frame.svg" width="1080" alt="Contraction and spectral thresholds for four probes. Both peak at an equal division of energy between two pairs.">
    </picture>
  </a>
</p>

**[Four probes in the plane](References/Interfaces/redundant-frame.csv).** Two orthonormal bases rotated by $45^\circ$ share unit energy. (a) At equal allocation, a loss of $5/6$ gives thresholds $3.7354$ and $19/3$ for a quarter step. (b) At this loss, the spectral branches cross at allocations $1/7$ and $6/7$.

[Back to contents](#contents)

## Spectra of BDDC and FETI-DP

$T$ embeds assembled traces into the energy space, $L$ averages copies, $M$ measures jumps and $S$ lifts them. Assume $LT=I$, $MS=I$ and $TL+SM=I$. In [finite dimensions](References/Interfaces/README.md#setting), local adjoints use the energy inner product. The preconditioned operators are

```math
\begin{aligned}
K_p &= LL^{\ast}T^{\ast}T,\\[8pt]
K_d &= S^{\ast}SMM^{\ast}.\\[0pt]{}
\end{aligned}
```

The algebraic multiplicities $m_p(\lambda)$ and $m_d(\lambda)$ [agree](References/Interfaces/DualPrimal.lean#L311) for all real roots [except possibly at one](References/Interfaces/DualPrimal.lean#L318).

```math
\begin{gathered}
m_p(\lambda)=m_d(\lambda)\qquad(\lambda\ne1).\\[0pt]{}
\end{gathered}
```

```math
\begin{gathered}
m_p(1)-m_d(1)=\dim U-\dim W,\\[0pt]{}
\end{gathered}
```

where $U$ and $W$ are the assembled and multiplier spaces. For [three copies of one scalar](References/Interfaces/README.md#three-copies-of-a-shared-scalar) and two independent jumps, the multiplicities at one are one and two, respectively.

<p align="center">
  <a href="References/Interfaces/spectra.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/spectra-mobile.svg">
      <img src="References/Interfaces/spectra.svg" alt="Shared roots at matched projections and the effect of changing the dual weight">
    </picture>
  </a>
</p>

**Dual lift.** (a) Nonunit eigenvalues coincide at all 32 stiffness ratios. The dashed line marks the extra primal root at one. (b) At contrast eight with fixed primal averaging, only the midpoint lift preserves complementarity. The [polynomial test](References/Interfaces/README.md#a-pair-of-local-interface-matrices) compares coefficients exactly. General spectral bounds use the energy norm of the averaging map.

[Back to contents](#contents)

## Optimal reconstruction after two parallel updates

With two subdomains, two parallel restricted additive Schwarz (RAS) exchanges return trace errors to their original interface. Let $T$ be the one-step error map and $P$ the [product of interface map norms](References/TwoPass.md). In finite dimensions,

```math
\begin{gathered}
\rho(T^2)\le P,\qquad \rho(T)\le\sqrt{P}.\\[0pt]{}
\end{gathered}
```

[Gander, Loisel and Szyld (2012), Theorem 3.2](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9) analyze powers of $T^2$. The [four-node Poisson example](References/PoissonFour.lean#L48) distinguishes single updates from pairs.

<p align="center">
  <a href="References/Figures/parallel.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/parallel-mobile.svg">
      <img src="References/Figures/parallel.svg" alt="The peak of a four-point error falls from one to one quarter to one sixteenth. The dashed curve predicts twice the actual number of error halvings.">
    </picture>
  </a>
</p>

**Error decay.** $(1,2,2,1)$ scales by $1/4$ per update and $1/16$ per pair.

In the overlap, interior errors can decay more slowly than trace errors during the first pair.

<details>
<summary>Nodal error before and after reconstruction</summary>

<p align="center">
  <a href="References/Figures/retained.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/retained-mobile.svg">
      <img src="References/Figures/retained.svg" alt="The first pair scales both exchanged errors by one tenth. At site 5 it scales the error by one quarter. After the first reconstruction every site follows the one-tenth law.">
    </picture>
  </a>
</p>

**Trace and interior errors.** (a) Starting from unit error throughout the interior, two updates leave errors of 0.10 at nodes 2 and 8 and 0.25 at node 5. (b) The rescaled profiles agree one update later by [the identity](References/TwoPass.md#a-check-using-the-discrete-residual) $T^3=T/10$.

</details>

<a id="where-to-join-two-local-solutions"></a>

### Optimal cut on a uniform grid

On a uniform Poisson grid with $L$ intervals and integer endpoints $0<b<a<L$, solve Dirichlet problems on $[0,a]$ and $[b,L]$ in parallel.

For each integer cut $b\le m<a$, retain the left solution through node $m$ and the right solution from node $m+1$ onward. With one-step error operator $T_m$ and $s=L-a$, the two-step gain $G(m)=\lVert T_m^2\rVert_\infty$ satisfies

```math
\begin{gathered}
G(m)=\frac{\max\{sm,b(L-m-1)\}}{a(L-b)}.\\[0pt]{}
\end{gathered}
```

As $m$ increases, the left term grows and the right shrinks.

Let $\mathcal M$ be the set of cuts minimizing $G$. Set $D=s+b$ and divide $bL$ by $D$ to obtain $bL=kD+r$ with $0\le r<D$. [Comparing adjacent cuts](References/TwoPass.md#a-direct-integer-formula) gives

```math
\begin{gathered}
\mathcal M
=\begin{cases}
\{k\}, & r>0,\\[0.55em]
\{k-1,k\}, & r=0.
\end{cases}\\[0pt]{}
\end{gathered}
```

<p align="center">
  <a href="References/Figures/cuts.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/cuts-mobile.svg">
      <img src="References/Figures/cuts.svg" alt="The dashed line marks the crossing. Rings mark the optimal integer cuts at 3 and 4 in (a) and at 1 and 2 in (b).">
    </picture>
  </a>
</p>

**Two minimizers in each example.** (a) Moving the cut from 5 to 4 reduces the peak error from 0.25 to 0.20 at a fixed trace factor of 0.10. (b) The better central cut still costs 1.5 times the minimum. An [independent calculation](References/check_stencil.py) checks [715 cuts](References/Figures/cuts.csv).

The admissible integers bracketing $x=b(L-1)/D$ must be compared directly. In the [counterexample](References/TwoPass.md#a-counterexample-to-rounding) with $(L,a,b)=(12,6,1)$, the crossing $11/7$ rounds to 2, yet $G(1)=5/33$ and $G(2)=2/11$.

The choice of cut affects the initial two-step gain. After the first reconstruction, the [cubic identity](References/OptimalCut.lean#L306) gives every cut the same two-step factor.

<details>
<summary>Proof dependencies for the uniform-grid cut</summary>

<p align="center">
  <a href="References/Figures/cut_proof.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/cut-proof-mobile.svg">
      <img src="References/Figures/cut_proof.svg" alt="The norm estimates and the integer comparison determine the optimal cuts. Arrows show direct proof references.">
    </picture>
  </a>
</p>

**OptimalCut.** The diagram shows 16 of 23 theorems and 21 direct references. [Assembly](References/OptimalCut.lean#L287) derives the operator from both local residual equations.

</details>

[Derivation](References/TwoPass.md#where-to-join-the-reconstructed-fields) · [Diagram PDF](References/Figures/cut_proof.pdf?raw=1) · [Proof inputs](References/cut_graph.csv)

### Unequal edge resistances

For a chain of $N$ edges with resistances $r_e>0$ and exchange nodes $0<b<a<N$, the cumulative resistance $X_i$ up to node $i$ is

```math
\begin{gathered}
X_0=0,\qquad X_i=\sum_{e=0}^{i-1}r_e.\\[0pt]{}
\end{gathered}
```

Total resistance is $D=X_N$, with exterior resistances $p=X_b$ and $r=D-X_a$.

For $b\le m<a$ the [two-step gain](References/Columns/ColumnCut.lean#L650) is

```math
\begin{gathered}
G(m)=\frac{\max\{rX_m,p(D-X_{m+1})\}}{X_a(D-p)}.\\[0pt]{}
\end{gathered}
```

Moving the cut one step changes the contribution of a single node. The left and right contributions agree when $rY=p(D-Y)$, giving the target resistance

```math
\begin{gathered}
Y=\frac{pD}{p+r}=\frac{X_bX_N}{X_N-X_a+X_b}.\\[0pt]{}
\end{gathered}
```

A cut is [optimal](References/Columns/ColumnCut.lean#L714) precisely when its interval contains the target.

```math
\begin{gathered}
m\in\mathcal M
\quad\Longleftrightarrow\quad
X_m\le Y\le X_{m+1}.\\[0pt]{}
\end{gathered}
```

Two adjacent cuts tie only when the target coincides with a node.

<p align="center">
  <a href="References/Columns/graded.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/graded-mobile.svg">
      <img src="References/Columns/graded.svg" alt="A graded chain with the resistance target and the six exact gains">
    </picture>
  </a>
</p>

**[Graded chain](References/Columns/ColumnCut.md#a-chain-with-unequal-resistances).** Since $Y=19/2$ lies between $X_4=8$ and $X_5=10$, cut 4 uniquely minimizes the error. The uniform-grid rule selects cuts 5 and 6, whose errors exceed the minimum by 11.1% and 33.3%, respectively.

### Straight cuts on a finite grid

Let $c_i$ denote the column of node $i$ on a finite nonempty grid. The left map $P$ reads only column $a$ and the right map $Q$ only column $b$, with $b<a$. A cut $b\le m<a$ retains the left solution through column $m$ and the right solution thereafter.

Fix a reference field $z$ and a nonempty box of initial fields $\ell\le u\le h$ ordered componentwise. For either composition $F$, the worst deviation of $F_i(u)$ at node $i$ is

```math
\begin{gathered}
E_i(F)=\sup_{\ell\le u\le h}\bigl|F_i(u)-z_i\bigr|.\\[0pt]{}
\end{gathered}
```

Two parallel updates give left and right errors

```math
\begin{aligned}
L_i &= E_i(P\circ Q),\\[8pt]
R_i &= E_i(Q\circ P).\\[0pt]{}
\end{aligned}
```

Assume both suprema are finite at every node. Let $A_i$ be the largest left error through column $c_i$.

```math
\begin{gathered}
A_i=\max_{j:\,c_j\le c_i}L_j.\\[0pt]{}
\end{gathered}
```

Mark column $c_i<a$ if any node in it satisfies $R_i>A_i$. Write $\mathcal C$ for the set of marked columns.

A [straight cut](References/Columns/ColumnCut.lean#L532) minimizing peak error is

```math
\begin{gathered}
m^\star=\max\bigl(\{b\}\cup\mathcal C\bigr).\\[0pt]{}
\end{gathered}
```

If no marked column lies beyond $b$, the rule selects $b$.

<p align="center">
  <a href="References/Columns/straight.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/straight-mobile.svg">
      <img src="References/Columns/straight.svg" alt="Same scale for the straight and row-dependent reconstructions, with exchange columns in blue">
    </picture>
  </a>
</p>

**Row-dependent cuts.** Color shows the absolute error after two updates divided by the input radius. On the heterogeneous $15\times9$ grid at unit input radius, the best straight cut follows column 9. [Row-dependent cuts](References/Columns/ColumnCut.lean#L555) lower the peak error from 0.05520 to 0.04683 (15.17%) without a length penalty. [Independent calculations](References/Columns/matrix.py) reproduce the cuts and [ten straight-cut gains](References/Columns/limits.svg).

<a id="how-far-must-the-cut-move-between-rows"></a>

### Bounds on the shift between adjacent rows

A shift of at most one column per row reduces the optimal two-step gain from 0.05520 to 0.05322. Two columns suffice for the unrestricted minimum of 0.04683.

<p align="center">
  <a href="References/Columns/movement.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/movement-mobile.svg">
      <img src="References/Columns/movement.svg" alt="Minimum linear gain for three step allowances and smallest allowance attaining the independent-row optimum at eleven input radii">
    </picture>
  </a>
</p>

**Movement limits.** Panel (a) varies the maximum shift between adjacent rows. Panel (b) gives the smallest shift limit preserving optimality at each sampled radius for the cubic reaction below. [Rational checks](References/Columns/movement.py) compare the formula and the path calculation at both ends of [120 gain intervals](References/Columns/movement.csv).

Let $t_p$ be the last column retained on the left in row $p$. For a movement limit $s$, require $b\le t_p<a$ and $|t_p-t_q|\le s|p-q|$. If the right error at node $i$ exceeds $v$, the cut in row $r_i$ must reach column $c_i$. In row $q$, the [smallest candidate cut](References/Columns/ColumnCut.lean#L827) is

```math
\begin{gathered}
t_q(v)=\max\bigl(\{b\}\cup B_q(v)\bigr),\\[0pt]{}
\end{gathered}
```

where the nodes that require the left solution impose the lower bounds

```math
\begin{gathered}
B_q(v)=\{c_i-s|r_i-q|:R_i>v\}.\\[0pt]{}
\end{gathered}
```

If this cut violates either constraint, the problem is infeasible. Incompatible site pairs determine the [exact optimum](References/Columns/Corridor.md) after any positive number of parallel updates. Each solver reads only its exchange column. The schedule is fixed before the initial field is chosen. If [site scores](References/Columns/ColumnCut.lean#L1148) have errors at most $\varepsilon$, the cut costs at most $2\varepsilon$ above the optimum. This bound is [sharp for general score tables](References/Columns/ColumnCut.lean#L1189).

### Evaluating the error at the corners of the box

If $P$ and $Q$ preserve componentwise order, either composition $F$ satisfies

```math
\begin{gathered}
F_i(\ell)\le F_i(u)\le F_i(h).\\[0pt]{}
\end{gathered}
```

Both endpoints are attainable, so the [maximum error](References/Columns/ColumnCut.lean#L177) at node $i$ is

```math
\begin{gathered}
E_i(F)=\max\!\{z_i-F_i(\ell),F_i(h)-z_i\}.\\[0pt]{}
\end{gathered}
```

The [existence and comparison theorem](References/Columns/ColumnCut.lean#L443) specifies the sign, grounding, continuity and boundary-weight assumptions. [Signed transfer weights](References/Columns/ColumnCut.lean#L475) can invalidate the formula.

A cubic reaction acts on the first six columns.

<p align="center">
  <a href="References/Columns/reacting.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/reacting-mobile.svg">
      <img src="References/Columns/reacting.svg" alt="Normalized full-field errors and optimal cuts for three cubic-reaction cases">
    </picture>
  </a>
</p>

**Cubic reaction.** Input radii 1, 4 and 16 give optimal cuts after columns 9, 10 and 11, respectively. Color represents absolute error divided by the input radius.

<details>
<summary>Optimal columns at the sampled input radii</summary>

<p align="center">
  <a href="References/Columns/amplitude.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/amplitude-mobile.svg">
      <img src="References/Columns/amplitude.svg" alt="Gains for each candidate and the minimizing column for eleven sampled radii">
    </picture>
  </a>
</p>

**Sampled radii.** [Verification](References/Columns/verify.py) identifies the optimal cut at each of eleven radii using 10,368 rational residual inequalities. The transition radii between samples remain undetermined.

</details>

[Derivation](References/Columns/ColumnCut.md) · [Proof map](References/Columns/proof.svg) · [Literature](References/Columns/Sources.md)

[Back to contents](#contents)

<a id="when-a-neural-operator-predicts-the-reaction"></a>

## Inexact interface solves and learned reactions

The outward FE reactions $r_N(x)$ and $r_D(x)$ at displacement $x$ include applied loads. Equilibrium requires $r(x)=r_N(x)+r_D(x)=0$. Replacing $r_D$ by $\widehat r_D$ introduces error $\delta(x)=\widehat r_D(x)-r_D(x)$.

For symmetric positive definite receiving stiffness $N$ and nonzero relaxation $\omega$, the [update](DDM/Interface.lean#L43) is

```math
\begin{gathered}
x^+=x-\omega N^{-1}\bigl(r(x)+\delta(x)\bigr).\\[0pt]{}
\end{gathered}
```

Invertibility of $N$ gives the [fixed-point condition](DDM/Interface.lean#L46)

```math
\begin{gathered}
x^+=x \quad\Longleftrightarrow\quad r(x)=-\delta(x).\\[0pt]{}
\end{gathered}
```

Prediction error can mask a force imbalance. The [solver](docs/Results.md#learned-reactions-on-the-poisson-mesh) compares each prediction with the FE reaction at the same displacement. In the norm defined by $\lVert v\rVert_{N^{-1}}^2=v^\top N^{-1}v$, acceptance requires

```math
\begin{gathered}
\lVert\delta(x)\rVert_{N^{-1}}
\le\eta\,\lVert r(x)+\delta(x)\rVert_{N^{-1}}.\\[0pt]{}
\end{gathered}
```

Otherwise, the solver uses the FE reaction. Let $D\succeq0$ be the stiffness of the subdomain whose reaction we predict. Assume $N+D\preceq\Lambda N$ with $\Lambda\ge1$. For $\eta\ge0$, the [iteration converges in energy](DDM/MatrixEnergy.lean#L199) to the unique equilibrium for any prediction sequence if

```math
\begin{gathered}
0<\omega\Lambda<2(1-\eta).\\[0pt]{}
\end{gathered}
```

In the Poisson test, both acceptance and the [nodal stopping bound](#learned-and-exact-reactions-on-the-same-mesh) require FE evaluation.

### A sharp bound for a linear interface step

Let $T$ and $M$ denote the exact Dirichlet–Neumann error map and the relaxed exterior compliance. Replacing the interior stiffness $K$ with $N$ gives the error map $T+M(K-N)$. Assume a common fixed point, Euclidean gain bounds $\rho$ and $\eta$ for $T$ and $M$, and an observed block $W'$ satisfying $\lVert(K-N)W'\rVert_F\le\varepsilon$.

For $\rho\ge0$ and positive $\eta,\varepsilon,\tau$, vary $T$, $M$ and $A=K-N$ independently within these bounds. The [gain](References/Interfaces/DualPrimal.lean#L17744) is at most $\rho+\tau$ for all admissible losses and triples exactly when

```math
\begin{gathered}
 D\ge\left(\frac{\eta\varepsilon}{\tau}\right)^2.\\[0pt]{}
\end{gathered}
```

In the [six-mode example](References/Interfaces/LinearStep.md), both stiffness matrices are identities and the relaxation weight is $1/4$. The directionally optimal design gives $D=1/165$ and the sharp uniform bound

```math
\begin{gathered}
 q(\varepsilon)=\frac12+\frac{\sqrt{165}}4\varepsilon.\\[0pt]{}
\end{gathered}
```

<p align="center">
  <a href="References/Interfaces/step.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/step-mobile.svg">
      <img src="References/Interfaces/step.svg" width="1080" alt="The uniform gain reaches one at a probe error of 0.1557. After twelve steps the relative error is 1/4096 with exact reactions, 0.0940 at probe error 0.10 and 1.7139 at probe error 0.17.">
    </picture>
  </a>
</p>

**Sharpness.** With the first probe attenuated, the gain reaches one at $\varepsilon=2/\sqrt{165}$. Starting along the first axis gives twelve-step relative errors of 0.0940 at $\varepsilon=0.10$ and 1.7139 at $\varepsilon=0.17$. Panel (b) uses a logarithmic vertical scale. Both examples use a prescribed [rank-one discrepancy](References/Interfaces/DualPrimal.lean#L17828) and an indefinite reaction. The [260 rows](References/Interfaces/step.csv) are independent of the trained models.

### Positive semidefinite reactions

For symmetric positive semidefinite $N$ in this example, set $c=\sqrt{165} \varepsilon$. The [sharp gain](References/Interfaces/LinearStep.md#positive-semidefinite-reactions) becomes

```math
\begin{gathered}
\Psi(c)=
\begin{cases}
\dfrac{1}{2}+\dfrac{c}{4}, & 0\le c\le 1,\\[8pt]
\dfrac{3}{4}, & 1 < c\le 5,\\[8pt]
\dfrac{c}{4}-\dfrac{1}{2}, & c>5.
\end{cases}\\[0pt]{}
\end{gathered}
```

<details>
<summary>Positive semidefinite reactions and odd iterates</summary>

<p align="center">
  <a href="References/Interfaces/passive.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/passive-mobile.svg">
      <img src="References/Interfaces/passive.svg" width="1080" alt="The largest one-step gain is 0.75 between levels 1 and 5. The positive semidefinite bound reaches one at level 6, compared with 2 without the constraint. The first mode alternates at level 6 and grows in magnitude at level 6.25.">
    </picture>
  </a>
</p>

At weight $1/4$, symmetry and positive semidefiniteness triple the [error threshold](References/Interfaces/DualPrimal.lean#L18183). In (a), the horizontal axis and legend give $c$. The gain reaches one at $c=2$ (dashed) and $c=6$ (solid). In (b), the signed first component starts at one with multipliers $3/4$, $-3/4$, $-1$ and $-17/16$. Only odd steps distinguish the first two trajectories. The [table](References/Interfaces/passive.csv) includes the initial state and twelve updates.

</details>

The [optimal common weight](References/Interfaces/DualPrimal.lean#L18445) is $2/(4+c-\min(c,1))$. At $c=6$, reducing the weight from $1/4$ to $2/9$ lowers the [gain](References/Interfaces/DualPrimal.lean#L18464) from one to $7/9$. A [nonsymmetric example](References/Interfaces/LinearStep.md#the-role-of-reciprocity) shows why positive work alone is insufficient.

### Optimal trace score at the minimax gain

Fix $\omega=1/4$. Let $F(d)$ be the [best trace score](References/Interfaces/Corners.md#five-corners-in-six-dimensions) with directional floor $d$. For normalized squared allowance $z=165\varepsilon^2/25>0$, the [best score](References/Interfaces/LinearStep.md#optimal-trace-score-at-the-minimax-gain) among minimax six-probe designs is $F(d_{\mathrm{req}})$, where

```math
\begin{gathered}
165d_{\mathrm{req}}=
\begin{cases}
z, & 1/25\le z\le 1,\\[8pt]
1, & \text{otherwise}.
\end{cases}\\[0pt]{}
\end{gathered}
```

<details>
<summary>The jump in the required directional floor</summary>

<p align="center">
  <a href="References/Interfaces/allowance.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/allowance-mobile.svg">
      <img src="References/Interfaces/allowance.svg" width="1080" alt="At a normalized allowance of 0.04 the required floor drops from 1 to 0.04 on the displayed scale. The relative trace loss falls to zero and stays there until 264/265. The inset shows five corners on the continuous rise to 0.25004 percent.">
    </picture>
  </a>
</p>

**[Trace score](References/Interfaces/DualPrimal.lean#L18283).** At $z=1/25$ the minimax gain levels off and the floor in (a) drops. In (b), the loss relative to $F(0)$ falls from 0.25004% to zero, stays there through $z=264/265$, then rises continuously to 0.25004% at $z=1$. The [data](References/Interfaces/allowance.csv) resolve both sides of the jump.

</details>

### A sharp threshold without symmetry

For a real two-dimensional discrepancy $A$, assume $x^\top(I-A)x\ge 0$ for all $x$. Give the second column weight $g\ge1$ in the squared cost $c^2=\lVert Ae_1\rVert_2^2+g\lVert Ae_2\rVert_2^2$. The [least cost](References/Interfaces/Oblique.md) at which the Euclidean operator norm of $(2I+A)/4$ reaches one is determined by the unique nonnegative root $r$.

```math
\begin{aligned}
 g r(2+r)^3 &= 8(r+4),\\[8pt]
 a &= 2+\frac{4}{2+r},\\[8pt]
 c_{\min}(g)^2 &= a^2+g r^2.\\[0pt]{}
\end{aligned}
```

The [minimizer](References/Interfaces/Oblique.md#unique-minimum-and-equality) has column lengths $a,r$. With equal weights, a [matrix at this threshold](References/Interfaces/Oblique.md#one-step-and-many-steps) reduces every error norm by a factor of four in four steps.

<details>
<summary>The critical cost at a fixed column weight</summary>

<p align="center">
  <a href="References/Interfaces/oblique.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/oblique-mobile.svg">
      <img src="References/Interfaces/oblique.svg" width="1080" alt="The critical cost rises from 3.46410 toward four as the second column weight increases. At weight 25 a second column of norm 0.13583 minimizes the squared cost at 15.45989.">
    </picture>
  </a>
</p>

In (a), the $g$ axis is logarithmic. At $g=25$ the threshold is about $3.93191$. In (b), the squared cost along the unit-gain curve reaches its minimum at $b\approx0.13583$, where it equals $15.45989$. Using only the first column gives $b=0$ and a squared cost of $16$. The [table](References/Interfaces/oblique.csv) gives rational bounds and exact samples.

</details>

[Back to contents](#contents)

### One step and spectral stability

Under the same planar constraint, $c_{\mathrm{spec}}$ is the [least cost](References/Interfaces/Spectral.md) for a fixed $T=(2I+A)/4$ to reach unit spectral radius.

```math
\begin{gathered}
 c_{\mathrm{spec}}(g)=
 \begin{cases}
   \sqrt{8(1+g)} & 1\le g\le 7/2,\\[8pt]
   6 & g>7/2.
 \end{cases}\\[0pt]{}
\end{gathered}
```

<p align="center">
  <a href="References/Interfaces/spectral.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/spectral-mobile.svg">
      <img src="References/Interfaces/spectral.svg" width="1080" alt="The spectral threshold exceeds the norm threshold, increasing from four to six at weight 3.5 and then staying constant. With equal weights, the norm example has gains of one quarter, one sixteenth and one sixty-fourth at four, eight and twelve steps. A rotation preserves the norm.">
    </picture>
  </a>
</p>

In (a), the $g$ axis is logarithmic. Below $g=7/2$, a conjugate pair on the unit circle attains the threshold. Above it, the minimizing matrix has eigenvalue $-1$. In (b), at $g=1$, vertical ticks show $\lVert T^k\rVert_2$ in successive halvings. At cost $\sqrt{12}$ the [norm example](References/Interfaces/Oblique.md#one-step-and-many-steps) satisfies $T^4=-I/4$. A rotation of cost $4$ preserves norms. The [data](References/Interfaces/spectral.csv) cover 141 weights and powers zero through twelve.

For $0<\omega\le1/2$ set $T_\omega=(1-2\omega)I+\omega A$. Given $c\ge0$, every fixed admissible $A$ costing at most $c$ satisfies $\rho(T_\omega)<1$ [exactly when](References/Interfaces/Spectral.md)

```math
\begin{gathered}
 \omega(c+2)<2,\qquad \omega c^2<2(1+g).\\[0pt]{}
\end{gathered}
```

<details>
<summary>Relaxation limits and changes of the critical mode</summary>

<p align="center">
  <a href="References/Interfaces/spectral_cap.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/spectral-cap-mobile.svg">
      <img src="References/Interfaces/spectral_cap.svg" width="1080" alt="Relaxation one half is admissible until the cost reaches two. At cost four the limit is one quarter for equal weights and one third for weights 3.5 and 25. A conjugate pair becomes critical beyond the labeled crossing for each weight.">
    </picture>
  </a>
</p>

In (a), the upper limit on stable relaxation weights [is attained](References/Interfaces/spectral_cap.csv) only on the initial plateau. At $c=4$, equal weights require $\omega<1/4$, while $g=25$ allows $\omega<1/3$. On the log–log axes in (b), each weight follows the solid curve up to the marked cost and its own broken curve thereafter.

</details>

Set $t=1/\omega-2$. The [least squared cost for unit gain](References/Interfaces/Spectral.md#strict-separation) is

```math
\begin{aligned}
 m_t(g)&=\left(2+\frac{2t}{2+r}\right)^2+gr^2,\\[8pt]
 gr(2+r)^3&=4t(2+r+t),\qquad r\ge0.\\[0pt]{}
\end{aligned}
```

The [spectral threshold](References/Interfaces/Spectral.md#two-distinct-failures) has squared cost

```math
\begin{aligned}
 s_t(g)&=\min\{s_{-},s_{\mathrm{rot}}\},\\[8pt]
 s_{-}&=(2t+2)^2,\\[8pt]
 s_{\mathrm{rot}}&=(2t+4)(1+g).\\[0pt]{}
\end{aligned}
```

For every $\omega<1/2$ in this range, the unit-gain threshold is lower. At $\omega=1/2$ both thresholds equal $c=2$.

<details>
<summary>The gap between one-step and spectral thresholds</summary>

<p align="center">
  <a href="References/Interfaces/gainwindow.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/gainwindow-mobile.svg">
      <img src="References/Interfaces/gainwindow.svg" width="1080" alt="The lower one-step and upper spectral thresholds coincide at cost two for half relaxation. For a quarter step the two costs are 3.46410 and 4 at equal weights, compared with 3.93191 and 6 at weight 25.">
    </picture>
  </a>
</p>

**[Spectral stability without guaranteed one-step contraction](References/Interfaces/Spectral.md#strict-separation).** Both panels plot log-scaled cost $c$ against relaxation $\omega$. Shading includes $c=\sqrt{m_t(g)}$ (solid) and excludes $c=\sqrt{s_t(g)}$ (dashed). At $\omega=1/4$ the thresholds are $\sqrt{12}$ and $4$ for equal weights, about $3.93191$ and exactly $6$ for $g=25$. The diamond marks $2$ at $\omega=1/2$.

</details>

### Changing the reaction between exchanges

All updates share a fixed point. Both $I-A_j$ and $I$ do nonnegative work. Each $A_j$ has squared Frobenius norm at most $B$ in an orthonormal basis. With constant relaxation $0<\omega\le1/2$, the error satisfies

```math
\begin{gathered}
 t=\omega^{-1}-2,\qquad
 x_{j+1}=\frac{tI+A_j}{t+2}\,x_j.\\[0pt]{}
\end{gathered}
```

At quarter relaxation, set $b=\sqrt5-1$ and alternate this matrix with its transpose.

```math
\begin{gathered}
 A=\begin{pmatrix}0&-b\\[8pt]2+b&0\end{pmatrix},
 \qquad \lVert A\rVert_F^2=12.\\[0pt]{}
\end{gathered}
```

<p align="center">
  <a href="References/Interfaces/switching.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/switching-mobile.svg">
      <img src="References/Interfaces/switching.svg" width="1080" alt="A fixed step reduces the error norm to one sixty-fourth after twelve exchanges. The transpose pair keeps it at one. At quarter relaxation the two-step return first occurs at budget 12 and fixed-matrix spectral failure at 16.">
    </picture>
  </a>
</p>

**[Two-step return](References/Interfaces/Exchange.md#a-two-step-return).** The update swaps the components of the unit vector along $(2+b,b)^\top$. The transpose restores them. Repeating the original step multiplies norms by $1/4$ every four steps. All fixed steps remain spectrally stable across the shaded band $12\le B<16$ in (b).

Under arbitrary switching, the [maximum norm ratio](References/Interfaces/Exchange.md#the-sharp-gain-at-every-horizon) after $m$ exchanges is $L^m$. Set $R=\sqrt{4t(t+1)+B}$. In real inner product spaces of finite dimension at least two,

```math
\begin{gathered}
 (t+2)L=
 \begin{cases}
  t+\sqrt B, & B\le1,\\[8pt]
  R-t, & B>1.
 \end{cases}\\[0pt]{}
\end{gathered}
```

<details>
<summary>Single and repeated exchanges at three budgets</summary>

<p align="center">
  <a href="References/Interfaces/exchange-envelope.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/exchange-envelope-mobile.svg">
      <img src="References/Interfaces/exchange-envelope.svg" width="1080" alt="At quarter relaxation the maximum one-step gain is 0.75 at budget 1 and reaches one at budget 12. After twelve exchanges the worst norm ratios are 0.341, 1 and 2.550 at budgets 8, 12 and 16.">
    </picture>
  </a>
</p>

Uniform exponential decay holds exactly when $B<4(t+1)$. At $\omega=1/4$, the [largest norm ratios after twelve exchanges](References/Interfaces/exchange-envelope.csv) are approximately $0.341$, $1$ and $2.550$ for budgets $8$, $12$ and $16$, respectively. Panel (b) uses a logarithmic vertical scale.

</details>

### Optimal relaxation for changing reactions

One [constant relaxation](References/Interfaces/Exchange.md#optimal-constant-relaxation) uniquely minimizes worst-case growth at every positive horizon. Set $B_0=6-2\sqrt5$ and, for $B>B_0$, $s=\sqrt{(B-1)/(B+4)}$. Then

```math
\begin{gathered}
 \omega_{\ast}(B)=
 \begin{cases}
  \dfrac12, & B\le B_0,\\[10pt]
  \dfrac{6-4s}{B+8}, & B>B_0.
 \end{cases}\\[0pt]{}
\end{gathered}
```

<details>
<summary>Optimal relaxation compared with a quarter step</summary>

<p align="center">
  <a href="References/Interfaces/optimal-exchange.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/optimal-exchange-mobile.svg">
      <img src="References/Interfaces/optimal-exchange.svg" width="1080" alt="Half relaxation remains optimal up to budget 1.52786. At budget 12 the optimum is 0.13417 and reduces the maximum gain from one to 0.92665.">
    </picture>
  </a>
</p>

At $B=12$ the [optimum](References/Interfaces/optimal-exchange.csv) $(6-\sqrt{11})/20\approx0.13417$ reduces the worst one-step gain from $1$ to about $0.92665$, giving $0.40086$ after twelve linear exchanges. Bias at the common fixed point adds a forcing term.

</details>

### Stability under weighted measurements

Let $t=1/\omega-2\ge0$. At each exchange the linear discrepancy $A_j$ may change, subject to nonnegative work of $I-A_j$ and the same equilibrium. Give one direction of a fixed orthonormal basis weight one and every other direction weight at least $g$. Set $s=(t+2)(2t+1)$. Under the budget $\sum_i q_i\lVert A_j e_i\rVert^2\le B$, [uniform exponential decay](References/Interfaces/Switching.md) in any real finite dimension of at least two holds exactly for $B<B_{\rm crit}$ in the following range.

```math
\begin{gathered}
 B_{\rm crit}=(2t+2)^2,\qquad g\ge s^2.\\[0pt]{}
\end{gathered}
```

The restriction on $g$ suffices for this threshold. For $1\le g<(t+1)^2$, [two reflected matrices](References/Interfaces/Switching.md#a-necessary-weight-in-the-plane) return a nonzero error in two exchanges below that budget. A [product bound](References/Interfaces/Switching.md#changes-of-measurement-basis-and-relaxation) also allows the measured axes, budgets and relaxation to vary.

<details>
<summary>Norm growth during the first exchange</summary>

<p align="center">
  <a href="References/Interfaces/weighted-switch.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/weighted-switch-mobile.svg">
      <img src="References/Interfaces/weighted-switch.svg" width="1080" alt="Necessary and sufficient weight bounds for the sign-reversal threshold. At a quarter step the squared Euclidean error can grow while a common quadratic energy decreases.">
    </picture>
  </a>
</p>

**[Weighted exchanges](References/Interfaces/weighted-switch.csv).** (a) At $t=2$, the critical budget is $36$ for $g\ge400$. The necessary weight is at least $9$. (b) With $g=400$ and $B=25$, the first exchange raises the squared Euclidean error by a factor $17/16$ but reduces the weighted energy to $9/80$ of its initial value.

</details>

### Critical measurement weight

The [finite-product criterion](References/Interfaces/Coupling/Weights.md) closes the interval between a necessary weight and a sufficient bound. Put $M=2t+2$ and let $z$ be the unit-cost axis. Write $H(A)=\lVert Az\rVert^2$ and $D(A)$ for the remaining squared column norms weighted by their fixed baseline prices. The measured cost is $H(A)+gD(A)$.

For a list $W$ of admissible discrepancies with $H(A)<M^2$, let $P_W$ be the ordered product of the updates $(tI+A)/(t+2)$. Retain lists with $\lvert\langle z,P_Wz\rangle\rvert>1$. Define

```math
\begin{aligned}
p(W)&=\min_{\substack{A\in W\\D(A)>0}}
\frac{M^2-H(A)}{D(A)},\\[8pt]
g_{\ast}&=\sup\big(\{1\}\cup\{p(W)\}\big).\\[0pt]{}
\end{aligned}
```

Uniform exponential decay for arbitrary products at **every** fixed budget $0\le B<M^2$ holds exactly for $g\ge g_{\ast}$. The formula uses lists of unrestricted length. With $t=2$ and unit minimum transverse price the critical multiplier lies in $(12.570137,12.570138]$. The least multiplier for the axial quadratic energy lies in $(12.980696,12.980697]$.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=26" title="Open vector plate 26">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/weights-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/weights.svg" width="1080" alt="Stability and a common quadratic bound. Stability needs less weight at shift two. Both multipliers have the same leading cubic term.">
    </picture>
  </a>
</p>

**A gap between stability and a quadratic estimate.** At fixed minimum price $m$, both thresholds divided by $t^3$ tend to $1/(4m)$. Panel (a) varies the price at $t=2$. Panel (b) fixes $m=1$. The shaded estimates apply for $t\ge18$. [Proof and dimension reduction](References/Interfaces/Coupling/Weights.md#reduction-to-three-coordinates)

[Back to contents](#contents)

### Relaxation with varying budgets

For separate isotropic budgets $B_j$, write $v_B=\omega_{\ast}(B)$ and let $G_B$ be its worst one-step gain. Even a policy $\pi$ that observes each current matrix before selecting the weight cannot improve on the [prescribed schedule](References/Interfaces/Vary.md). For $u_0\ne0$,

```math
\begin{gathered}
 \min_\pi\sup_{A_0,\ldots,A_{n-1}}
 \frac{\lVert u_n\rVert}{\lVert u_0\rVert}
 =\prod_{j=0}^{n-1}G_{B_j}.\\[0pt]{}
\end{gathered}
```

For each nonzero input, one admissible matrix forces an excess squared gain of at least $c_B(r-v_B)^2$ for every response $0<r\le1/2$. The [largest such coefficient](References/Interfaces/Vary.md#sharp-quadratic-loss) is $c_B=(1-G_B^2)/v_B^2$.

<details>
<summary>Optimal weights for alternating budgets</summary>

<p align="center">
  <a href="References/Interfaces/varied-exchanges.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/varied-exchanges-mobile.svg">
      <img src="References/Interfaces/varied-exchanges.svg" width="1080" alt="Worst norm ratios for alternating budgets and the quadratic loss from changing the response to one disclosed matrix.">
    </picture>
  </a>
</p>

**[Alternating budgets](References/Interfaces/varied-exchanges.csv).** (a) Six pairs of budgets $1$ and $16$ give final ratios of $1$ at a half step, $0.28422$ at a quarter step and $0.01101$ with optimal weights. (b) At $B=16$, the example attains $c_{16}=8\sqrt3-4$. The dashed curve uses coefficient one.

</details>

### Completing a dissipative matrix

Among matrices with first column $(1,3)^\top$ and nonnegative work, the [minimum squared Frobenius norm](References/Interfaces/Completion.md) is $12$, even over the complex numbers. The [2021 preprint, equation (3.16)](References/Interfaces/ScalingSources.md#minimum-norm-with-one-prescribed-column) gives $19$. The feasible second columns $(-1,1)^\top$ and $(-3,0)^\top$ yield squared norms $12$ and $19$, respectively.

```math
\begin{gathered}
 \begin{aligned}
 M&=\begin{pmatrix}1&u\\[8pt]3&v\end{pmatrix},\\[8pt]
 \lVert M\rVert_F^2&=10+u^2+v^2
 \qquad (u,v\in\mathbb{R}).
 \end{aligned}\\[0pt]{}
\end{gathered}
```

<details>
<summary>Feasible columns and the least squared norm</summary>

<p align="center">
  <a href="References/Interfaces/completion.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/completion-mobile.svg">
      <img src="References/Interfaces/completion.svg" width="1080" alt="The circle of squared cost twelve touches the feasible region at the second column minus one, one. Fixing the lower entry at zero forces the upper entry to minus three and raises the cost to nineteen.">
    </picture>
  </a>
</p>

In (a), feasible real columns satisfy $4v\ge(u+3)^2$. The circle $u^2+v^2=2$ touches the boundary at $(-1,1)$. In (b), the [minimum for each fixed upper entry](References/Interfaces/completion.csv) lies on this boundary. The square at $(-3,0)$ marks a squared norm of $19$. The dot marks the unique minimum of $12$.

</details>

For real $(a,b)^\top$ with $a>0$, write $b=a(r^3+2r)$. The [unique optimal column](References/Interfaces/Completion.md#an-arbitrary-real-first-column-with-positive-leading-entry) is $(-ar^3,ar^2)^\top$. The quoted squared norm exceeds the minimum by $a^2(3r^4+4r^2)$. Gillis and Sicilia’s later analysis also implies the real minimum.

### Cancellation in nested iterations

For $F(x)=x/2$ and $S(y)=-y/2$, the unperturbed composition fixes zero. Adding one to the inner output and $\delta$ to the outer output gives

```math
\begin{aligned}
x_{m+1} &= S(F(x_m)+1)+\delta\\[8pt]
        &= -\frac{x_m}{4}+\delta-\frac{1}{2},\\[8pt]
x_\infty &= \frac{4}{5}\left(\delta-\frac{1}{2}\right).\\[0pt]{}
\end{aligned}
```

<details>
<summary>Cancellation of persistent inner and outer errors</summary>

<p align="center">
  <a href="References/Interfaces/nested.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/nested-mobile.svg">
      <img src="References/Interfaces/nested.svg" width="1080" alt="Three sequences start at one. Outer errors of zero, one half and one yield limits of minus 0.4, zero and 0.4. At exact cancellation the upper bound on the absolute error is four thirds.">
    </picture>
  </a>
</p>

**Persistent errors can cancel.** In (a), all runs start at $x_0=1$. The outer map turns the inner error into $-1/2$. At $\delta=1/2$, every iterate matches the unperturbed run. In (b), the signed limit (solid) has magnitude at most $4(\delta+1/2)/3$ (dashed) for $0\le\delta\le1$. Bound (17) equals $4/3$ at cancellation. The [counterexample](References/Interfaces/DualPrimal.lean#L18643) concerns the necessity of separate decay for individual runs in [Birken’s preprint, v2, Theorem 4](References/Interfaces/NestedErrors.md#the-pointwise-converse). The [data](References/Interfaces/nested.csv) cover 41 outer errors.

</details>

For a contractive composition, a convergent run has the exact limit precisely when the [signed full-step error](References/Interfaces/DualPrimal.lean#L18553) tends to zero. Consider [two convergent runs](References/Interfaces/NestedErrors.md#two-trajectories-with-opposite-outer-errors) with identical inner and opposite outer errors. If the outer map has a Lipschitz inverse on its range, both limits are exact if and only if both errors tend to zero.

### Newton steps on the full and reduced systems

Let $R$ be a bounded linear restriction. Assume the differentiable full and reduced residuals $F$ and $G$ satisfy $R\circ F=G\circ R$ globally. The [chain rule](References/RestrictedNewton.lean#L39) gives $RF'(u)=G'(Ru)R$. With equal initial traces, exact Newton solves and an injective reduced derivative at each iterate, the [traces remain equal](References/RestrictedNewton.lean#L56).

Start inexact solves at $v=Ru$ with relative tolerance $\eta\ge0$. Bound each linear residual norm by $\eta$ times its nonlinear counterpart.

Assume $\lVert G'(v)w\rVert\ge\beta\lVert w\rVert$ for every $w$, with $`\beta>0`$. Then the [trace discrepancy after one step](References/NewtonBudget.lean#L17) satisfies

```math
\begin{gathered}
\lVert v^+-Ru^+\rVert
\le \frac{2\eta\lVert R\rVert\lVert F(u)\rVert}{\beta}.\\[0pt]{}
\end{gathered}
```

The [factor two is sharp](References/NewtonBudget.lean#L40). Errors in a learned approximation of the reduced residual and its derivative contribute [two additional terms](References/NewtonDefect.lean#L23).

<p align="center">
  <a href="References/Figures/newton.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/newton-mobile.svg">
      <img src="References/Figures/newton.svg" alt="Two residuals equal one at zero but have distinct roots. Equal relative solver tolerances also permit different updates.">
    </picture>
  </a>
</p>

In (a), $F(x)=1+x$ and $G(x)=1+2x$ agree at zero but have different slopes. One exact Newton step from zero gives $-1$ and $-1/2$, respectively. With unit slopes in [panel (b)](References/Figures/README.md#starting-at-the-same-trace), opposite residuals at the tolerance limit attain the bound. Equal residuals give identical updates.

### Robin transmission and directional sampling

Consider two uncoupled modes with impedances $t_1=1$ and $t_2=16$. Each pass uses the same positive parameter $p$. The additive perturbation has Lipschitz constant at most $\varepsilon_i\ge0$ on mode $i$. The sharp Lipschitz constant for a round trip is

```math
\begin{gathered}
Q(p)=\max_{i=1,2}
\left(\left|\frac{p-t_i}{p+t_i}\right|+\varepsilon_i\right)^2.\\[0pt]{}
\end{gathered}
```

<p align="center">
  <a href="References/Figures/transmission.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/transmission-mobile.svg">
      <img src="References/Figures/transmission.svg" alt="Exact reflection curves have their best common parameter at four. With a defect on impedance one the optimum is two and the original choice can amplify errors.">
    </picture>
  </a>
</p>

With exact reflections, the minimum is $9/25$ at $p=4$. With $\varepsilon_1=4/9$ and $\varepsilon_2=0$, this choice permits amplification by $(47/45)^2$. The minimum shifts to $49/81$ at $p=2$. The [finite-band calculation](References/RobinBand.md) and [admissible parameter intervals](References/ModeBudget.md) assume prescribed, uncoupled modes.

<details>
<summary>Robin transmission with equal and unequal spectra</summary>

<p align="center">
  <a href="References/Figures/unpaired.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/unpaired-mobile.svg">
      <img src="References/Figures/unpaired.svg" alt="Aligned modes give the best parameter at four. Replacing the second pair by one and sixteen moves the minimum to 8.5 and makes four unstable.">
    </picture>
  </a>
</p>

For [one Robin–Neumann exchange](References/UnpairedRobin.md) over independent ranges $f\ge1$ and $1\le g\le16$, the worst $`|p-g|/(p+f)`$ attains its minimum at $p=8.5$ with factor $15/19$. At $p=4$, $(f,g)=(1,16)$ gives 2.4.

</details>

To estimate asymptotic growth for a fixed linear map with [random probes](References/PowerTests.md), first choose a sufficiently long horizon, then increase the sample size. Uniform bounds over all bounded linear maps on a real Hilbert space require [directional coverage](References/ProbeCoverage.md). If each unit vector has absolute inner product at least $c>0$ with some unit probe $x_j$, then

```math
\begin{gathered}
\lVert A\rVert\le\frac{\max_j \lVert A x_j\rVert}{c}.\\[0pt]{}
\end{gathered}
```

<details>
<summary>A nonnormal map and a rotating rank-one map</summary>

<p align="center">
  <a href="References/Figures/sampling.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/sampling-mobile.svg">
      <img src="References/Figures/sampling.svg" alt="The power estimates approach 0.6. Two coordinate probes underestimate the norm most strongly near 45 degrees.">
    </picture>
  </a>
</p>

In (a), as the horizon $K$ grows, transient amplification gives way to an asymptotic factor of 0.6. In [panel (b)](References/Figures/README.md#long-run-growth-and-a-finite-test), the larger of the two gains at 45 degrees rounds to 0.849. Applying the coverage factor $c=1/\sqrt{2}$ to the unrounded gain recovers the norm 1.2. The uniform inequality also implies coverage.

</details>

[All 18 panels and data](References/Figures/README.md) · [Vector PDF](References/Figures/examples.pdf?raw=1) · [Source editions](References/EditionNotes.md) · [Proof register](References/Companions.md)

### Reconstruction from a limited number of reactions

Consider $Ax=f$ on a finite-dimensional real space $V$. The load $f$ and the symmetric positive definite matrix $B$ are known. The unknown symmetric matrix $A$ satisfies $B\preceq A\preceq q^2 B$ for $q>1$.

A deterministic algorithm can adapt each query to earlier responses. Querying $x$ returns $Ax$ exactly. Set $t=(q-1)/(q+1)$. The initial compliance width is

```math
\begin{gathered}
\Delta_0=(1-q^{-2})f^\top B^{-1}f.\\[0pt]{}
\end{gathered}
```

After $n$ queries these minimax bounds are attainable and sharp for every indicated dimension $d=\dim V$.

| Quantity | Dimension | Bound |
|---|---:|---:|
| [Compliance width](Supplements/Probes/GameOptimal.lean#L59) for $f^\top A^{-1}f$ | $d\ge 2n+1$ | $t^{2n}\Delta_0$ |
| [Squared energy error](Supplements/Probes/GameEnergy.lean#L99) | $d\ge 2n+2$ | $t^{2n+1}\Delta_0$ |

For $q=2$, $t=1/3$. Under the first dimension bound, one optimal query leaves one ninth of the initial worst-case width.

The squared energy error of a reconstruction $y$ is $(y-A^{-1}f)^\top A(y-A^{-1}f)$. Only queries to the unknown operator count. Solves with known matrices are free. The [heavy-ball construction](Supplements/Probes/Momentum.md) uses a specific starting pair. Restricting the physical coefficients may simplify identification.

[Derivation and example](Supplements/Probes/Adaptive.md) · [Source comparisons](Supplements/Probes/Sources.md) · [Limits on priority claims](Supplements/Probes/Sources.md#source-status-and-priority)

[Back to contents](#contents)

## Numerical experiments

On the [Poisson mesh](docs/Proofs.md#one-poisson-problem-on-a-common-mesh) of 4,096 linear triangles, each method starts from zero interface data. The stopping tolerance is $10^{-8}$ for the maximum absolute nodal difference from the global FE solution.

<p align="center">
  <a href="docs/figures/poisson-figures.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/png" srcset="docs/figures/comparison-mobile.png">
      <img src="docs/figures/comparison.png" alt="Global FE solution, reconstructed solution and absolute error for overlapping Schwarz, Dirichlet–Neumann and Robin–Robin on the same mesh.">
    </picture>
  </a>
</p>

**Poisson solutions.** The fields share a color scale. Panels (c), (f) and (i) interpolate absolute nodal errors in units of $10^{-9}$. Schwarz, Dirichlet–Neumann and Robin–Robin reach tolerance in 24, 27 and 11 sweeps, respectively.

Adding [vertical mode 15](docs/Proofs.md#dependence-of-sweep-counts-on-the-test-problem) changes only the Robin–Robin count, which rises to 61 at fixed impedance. The cost per sweep varies by method.

[Eight figures with captions](docs/figures/poisson-figures.pdf?raw=1) · [Local fields and reconstruction](docs/figures/schwarz.png) · [Convergence histories](docs/figures/rates.png) · [Sweep records](docs/figures/poisson.csv)

<a id="learned-and-exact-reactions-on-the-same-mesh"></a>

### Learned and exact reactions

A DeepONet (seed 617) predicts the homogeneous left reaction from 31 interface displacements. Both runs use the exact load term and the same mesh, relaxation and right subdomain solver.

Method (a) accepts every prediction. Method (b) applies the [FE fallback criterion](#inexact-interface-solves-and-learned-reactions) with $\eta=1/4$.

<p align="center">
  <a href="docs/figures/reaction-check.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/reaction-check-mobile.svg">
      <img src="docs/figures/reaction-check.svg" alt="Direct prediction leaves a 5.45% force imbalance at update 27 despite a tiny displacement change. With FE fallback from update 6 the relative force imbalance falls to 1.40 times ten to the minus eight.">
    </picture>
  </a>
</p>

**Step 27.** The relative increments are $6.51\times10^{-9}$ in (a) and $9.03\times10^{-9}$ in (b). We normalize the increments (circles) by the reference trace norm and the FE force imbalances (squares) by the condensed load norm.

| Method | Maximum absolute nodal error | Relative FE force imbalance |
|---|---:|---:|
| Exact FE | $8.05\times10^{-9}$ | $7.45\times10^{-9}$ |
| Direct | $1.33\times10^{-2}$ | $5.45\times10^{-2}$ |
| Fallback | $1.04\times10^{-8}$ | $1.40\times10^{-8}$ |

Let $S$ be the interface stiffness matrix, $g$ the condensed load and $r_k=Sx_k-g$ the residual. On this mesh, the [discrete maximum principle](docs/Proofs.md#a-field-error-bound-without-a-reference-solve) implies that the maximum nodal error $E_k$ occurs on the interface for exact interior solves.

```math
\begin{gathered}
E_k=\lVert S^{-1}r_k\rVert_\infty.\\[0pt]{}
\end{gathered}
```

Precomputing the inverse norm gives a stopping test based on the residual.

```math
\begin{gathered}
E_k\le B_k=\lVert S^{-1}\rVert_\infty\,\lVert r_k\rVert_\infty.\\[0pt]{}
\end{gathered}
```

The computed bound first fell below $10^{-8}$ at **step 29**, after five predictions and 24 FE corrections. The bound was $B_k=8.67\times10^{-9}$ and the measured error was $2.61\times10^{-9}$.

Without fallback, the relative force imbalance was still 5.45% at step 64.

[Vector PDF](docs/figures/reaction-check.pdf?raw=1) · [Full fields](docs/figures/trace-fields.svg) · [Decision history](docs/figures/decisions.png) · [All updates](docs/figures/matched.csv) · [Training and linear control](docs/Results.md#learned-reactions-on-the-poisson-mesh)

<details>
<summary>Nonmatching trace grids and a change in diffusivity</summary>

Five DeepONets predict the left reaction from seven displacements. Linear interpolation transfers displacements to ten nodes on the right. Its transpose transfers forces back.

All five nominal runs reached increments below $10^{-11}$. After the material change, every frozen trace exceeded the squared energy error tolerance of $10^{-3}$. One exact reaction per trace certified failure and supplied the correction data.

<p align="center">
  <a href="docs/figures/reaction-bounds.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/reaction-bounds-mobile.svg">
      <img src="docs/figures/reaction-bounds.svg" alt="For all five seeds the original error interval lies above tolerance and the corrected upper bound lies below it. A separate experiment tracks the compliance interval.">
    </picture>
  </a>
</p>

**Nonmatching grids.** (a) Offset symbols distinguish the meshes. (b) The predicted and corrected traces are compared with the target for seed 617. (c) Both trial intervals (orange) and independent FE errors (dots) exceed tolerance. All corrected upper bounds lie below $7.2\times10^{-4}$.

**Compliance.** Panel (d) starts without a learned trace. The interval width (solid line) is at most $\Delta_0/9^k$ after $k$ queries at weighted centers. Filled and open circles indicate rational and 90-digit arithmetic, respectively.

[Vector PDF](docs/figures/reaction-bounds.pdf?raw=1) · [Problem, training and checks](Experiments/ReactionBounds/README.md) · [Numerical values](Experiments/ReactionBounds/results.json)

For 16 materials and seven initial traces, both corrections share a load solve and one measured response. Each requires one further reference solve. Conditioning uses the measurement to tighten the stiffness bounds.

<p align="center">
  <a href="docs/figures/material-catalogue.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/material-catalogue-mobile.svg">
      <img src="docs/figures/material-catalogue.svg" alt="Seven starts on sixteen materials. The reference bound certifies three corrections. The conditioned bound certifies all 112.">
    </picture>
  </a>
</p>

**Bounds on the squared energy error.** The dark and white quadrants have diffusivities 2 and $1/2$, respectively. Columns 617–621 use the five learned traces. FE and Ref. use the nominal and scaled reference solutions. The bounds are rounded up in units of $10^{-6}$, so the tolerance is 1,000 on this scale.

For material `0000` and seed 617, conditioning reduced the bound from 1,614 to 5.

Independent FE solves confirmed that 84 of 112 reference corrections met the tolerance. The error bound certified only 3. All 112 conditioned corrections met the tolerance and were certified. Counts include both FE starts and exclude prediction cost.

[Original target](Experiments/ReactionBounds/README.md) · [All 112 cases](Visualization/catalogue.csv) · [Exact arithmetic and controls](docs/ReactionReuse.md#finite-catalogue-check) · [Mesh refinement](docs/ReactionReuse.md#under-mesh-refinement)

</details>

<a id="a-three-dimensional-tube"></a>

### Three-dimensional tube

In the [quarter-tube problem of Wang et al. (2026), Section 3.4](https://arxiv.org/html/2606.08796v2#S3.SS4), the [published DeepONet](Supplements/Refinement/README.md#network-and-finite-element-models-for-the-tube) predicts inner displacements. We compute strain from the displacement gradient and stress from the elastic law, then apply the integrated traction to the outer FE model with the opposite sign.

<p align="center">
  <a href="docs/Results.md#a-three-dimensional-tube">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/tube-section-mobile.svg">
      <img src="docs/figures/tube-section.svg" alt="Tube cross sections, displacement differences and convergence histories for relaxation and IQN-ILS.">
    </picture>
  </a>
</p>

**Displacement at $z=2$.** Panels (a) and (b) share a scale for $10^3\lVert u\rVert_2$. Panel (c) shows $10^3\lVert u-u_{\mathrm{FE}}\rVert_2$. IQN-ILS reduces the iteration count from 118 to 24. The trace error and force imbalance agree across runs to the precision reported below.

The P2 runs use fixed relaxation $0.1$ or IQN-ILS with a history of 8 updates.

| P2 discretization | Fixed relaxation | IQN-ILS |
|---|---:|---:|
| Updates | 118 | 24 |
| Residual | $9.46\times10^{-8}$ | $7.13\times10^{-8}$ |
| Relative trace error | 2.094% | 2.094% |
| Relative force imbalance | 23.16% | 23.16% |

[Equation (27) of Wang et al.](https://arxiv.org/html/2606.08796v2#S2.E27) sums the $L^2$ norms of the two subdomain displacement increments. The table instead reports the residual of the unaccelerated map $T$, normalized by the norm of the tied FE trace $x_{\mathrm{FE}}$.

```math
\begin{gathered}
\frac{\lVert T(x)-x\rVert_2}{\lVert x_{\mathrm{FE}}\rVert_2}.\\[0pt]{}
\end{gathered}
```

We divide the norm of the summed outward FE reactions at the final trace by the inner reaction norm at the reference solution.

The [reference-free criterion](docs/TubeBalance.md) uses the sum of the current reaction norms instead.

<details>
<summary>Additional tests with nonmatching meshes and nonlinear local solves</summary>

| Experiment | Result |
|---|---|
| [Seven-node interface](Supplements/Stopping/README.md) | At the increment threshold the force imbalance spans 1.34%–1.85% across ten fits. |
| [Nonmatching grids](docs/Results.md#three-strips-on-nonmatching-grids) | An inconsistent force transfer changes the trace by 2.402% under the forward load, even with exact subdomain solves. |
| [Plane strain](docs/Results.md#plane-strain-with-predicted-stresses) | With seed 17, IQN-ILS required nine updates and three FE solves on the left subdomain. |

[Suite C](docs/Results.md#nonlinear-interior-prediction) reports **local Newton calls** across 96 cases per load. Both hybrid methods require more calls than Picard iteration at the lowest load. The counts exclude training and residual checks.

The baseline takes two Picard steps. Each network supplies the initial prediction for one Picard step. The two readouts differ in whether they include a linear term. Each total covers 288 runs.

| Load | Picard | With term | Without term |
|---|---:|---:|---:|
| 0.03 | **28** | 96 | 88 |
| 0.65 | 484 | **234** | 236 |
| 3.5 | 440 | **237** | 238 |
| Total | 952 | 567 | **562** |

[Detailed results and figures](docs/Results.md#numerical-experiments) · [Numerical records](docs/FIGURES.md#numerical-records) · [Seven solver figures](docs/figures/solver-figures.pdf?raw=1)

</details>

[Back to contents](#contents)

<a id="scope-of-the-verification"></a>

## Proofs and sources

[Repository guide](docs/README.md) · [Proof index](docs/Foundations.md) · [Numerical results](docs/Results.md) · [Figure index](docs/FIGURES.md) · [Theory guide](docs/ROADMAP.md)

The [proofs](docs/Coverage.md) cover the [mathematical models](docs/ScientificReview.md). The [numerical experiments](docs/Results.md) and [figure checks](docs/FigureAudit.md) provide separate evidence for the implementations. The [numerical enclosures](References/Interfaces/Coupling/Data.md) check hypotheses for specific fitted coefficients. The Lean kernel checks the mathematical deductions. The numerical libraries and implementations have separate tests.

[Classical theory](References/Classical.md) · [Schwarz (1870)](https://www.e-rara.ch/download/pdf/29398852.pdf#page=11) · [Lions (1988)](https://www.ddm.org/DD01/On_the_Schwarz_Alternating_Method._I.pdf#page=5) · [Xu (1992)](https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Xu1992.pdf#page=7) · [Xu and Zikatanov (2002)](https://geodesic.mathdoc.fr/articles/10.1090/S0894-0347-02-00398-3/) · [Toselli and Widlund (2005)](https://link.springer.com/book/10.1007/b137868)

The [nonlinear coupling study](References/Interfaces/Coupling/Reading.md) compares [100 PDF editions](References/Interfaces/Coupling/Sources.md) with 192 page markers. The [interface source register](References/Interfaces/ScalingSources.md) compares 203 passages from 137 PDF editions. [Literature survey](docs/LiteratureSurvey.md) · [Edition notes](docs/LiteratureSurvey.md#editions-and-online-access) · [Claim audit](References/ClaimAudit.md) · [Historical sources](References/Archive/README.md)

<details>
<summary>Proof counts and dependencies</summary>

The [joint graph](Visualization/README.md#reading-the-graph) contains 13,384 declarations in 219 modules, including [25 root modules](docs/Foundations.md#root-modules). Its 55,522 direct references connect 752 ordered module pairs. Of the [6,143 source locations](Visualization/README.md#counting-the-theorem-points), 6,129 are explicit theorem declarations, 13 are proof-field projections and one is an instance.

[Explore type and proof references](Visualization/explorer.html?raw=1) · [129 step-by-step proofs](docs/Foundations.md) · [90 proof paths](Supplements/Atlas/Paths.md)

The [companion index](References/ProofIndex.md#how-to-read-the-evidence) links 167 theorems to their sources. The search covers 3,794 entries, including [71 results on grounded patches and cuts](References/Columns/Proofs.md), [1,735 on spectra, probes and interface iterations](References/Interfaces/Proofs.md) and [1,821 on nonlinear coupling and force errors](References/Interfaces/ForceProofs.md).

</details>

[Back to contents](#contents)

## Reproduce the results

<a id="lean-and-the-proof-graph"></a>

The project uses [Lean 4.36.0](lean-toolchain), [Mathlib fc4f59e](lake-manifest.json), [elan](https://github.com/leanprover/elan) and Python 3.13. From the repository root, replay the interface proofs, check the 44 scaling figures and reproduce the nonlinear experiments with 27 further plates.

```sh
lake env python References/Interfaces/replay.py
lake env python References/Interfaces/check_force.py
python References/Interfaces/check_scaling.py --plates
python -m pip install -r References/Interfaces/Coupling/requirements.txt
python References/Interfaces/Coupling/comparison.py
python References/Interfaces/Coupling/reproduce.py
```

<details>
<summary>Full kernel replay and source checks</summary>

```sh
python Verification/Scripts/verify.py --cache
lake env python Verification/Scripts/recheck_atlas.py
python Verification/Scripts/foundations.py
python Verification/Scripts/check_scope.py
python Verification/Scripts/check_readme.py
python References/check_passages.py
lake env python References/check_field.py
python References/check_schur_notes.py
lake env python References/check_schur.py
python References/check_review.py
python References/check_paths.py
lake env python References/check_models.py
lake env python References/check_parallel.py
lake env python References/check_weighted.py
lake env python References/check_newton.py
python References/Archive/check.py
```

The [kernel audit](Verification/README.md) permits only `propext`, `Classical.choice` and `Quot.sound`. The parallel and Schur checks replay [column cuts](References/Columns/Proofs.md) and [interface spectra](References/Interfaces/Proofs.md), respectively. [CI results](https://github.com/cyhcyh070126-bot/Lean-DDM/actions)

</details>

<a id="numerical-checks"></a>

<details>
<summary>Numerical experiments and figure checks</summary>

Run in a Python 3.13 virtual environment.

```sh
python -m pip install -r Experiments/Figures/requirements.txt
python -m pip install sympy==1.14.0 mpmath==1.3.0
python References/check_chain.py
python References/Interfaces/check.py
python References/Interfaces/mesh.py
python References/Interfaces/scaling.py
python References/Interfaces/check_scaling.py
python Experiments/ReactionBounds/study.py
python Experiments/ReactionBounds/stress.py
python Visualization/catalogue.py
python Visualization/check_points.py
```

</details>

[Other numerical checks](docs/Results.md#numerical-checks) · [Graph and film reproduction](Visualization/README.md#reproduce-the-animations) · [Progress log](docs/PROGRESS.md)

[Back to contents](#contents)
