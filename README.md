<a id="lean-ddm"></a>
<h1 align="center">Formalizing Domain Decomposition Methods in Lean 4</h1>

<p align="center"><em>From Classical Schwarz Theory to Hybrid Finite Element–Neural Operator Solvers</em></p>

A shear load acts on the common edge of two elastic strips. The finite element (FE) solution fixes the edge displacement and the reactions on both sides. A Dirichlet–Neumann iteration must recover that displacement. **Which strip receives the force can determine whether the iteration converges.** On the eight triangles below, exchanging the roles of the two strips changes the signed error factor of one mode from −96/53 to 96/245 at the same relaxation.

Lean-DDM derives the interface equation from element virtual work and proves convergence and error estimates for discrete Schwarz methods. With a learned subdomain response, equilibrium of the predicted forces can leave a residual in the FE equations.

<div align="center">

[Contents](#contents) · [Shear problem](#shear-equilibrium) · [Hybrid solver](#nonlinear-interface-equilibrium) · [Experiments](#numerical-experiments) · [Reproduce](#reproduce-the-results)

</div>

<p align="center">
  <a href="docs/figures/proof-graph.svg?raw=1" title="Open the rotating graph">
    <picture>
      <source media="(prefers-reduced-motion: reduce) and (max-width: 680px)" srcset="docs/figures/proof-graph-mobile.png">
      <source media="(prefers-reduced-motion: reduce)" srcset="docs/figures/proof-graph.png">
      <source media="(update: fast) and (prefers-reduced-transparency: no-preference) and (max-width: 680px)" type="image/svg+xml" srcset="docs/figures/proof-graph-motion-mobile.svg">
      <source media="(update: fast) and (prefers-reduced-transparency: no-preference)" type="image/svg+xml" srcset="docs/figures/proof-graph-motion.svg">
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/proof-graph-mobile.svg">
      <img src="docs/figures/proof-graph.svg" width="1080" alt="A single Lean dependency graph with 31 labels. The graph rotates from a front view with the Poisson equation and Schur complement at the base, Schwarz methods in the middle and hybrid solvers at the top.">
    </picture>
  </a>
</p>
<p align="center"><strong>Fig. 1.</strong> <em>The graph links 235 Lean modules and 6,263 source locations. The dark path connects Schur elimination to acceleration by previous interface updates.</em></p>

<p align="center">
  <a href="docs/figures/proof-graph-motion.svg?raw=1">Animated SVG</a> &nbsp;·&nbsp;
  <a href="Visualization/proof-graph.html?raw=1"><strong>Interactive graph</strong></a> &nbsp;·&nbsp;
  <a href="docs/figures/proof-graph.pdf?raw=1">Vector PDF</a> &nbsp;·&nbsp;
  <a href="Visualization/media/proof-graph.mp4?raw=1">Film · 60 fps</a> &nbsp;·&nbsp;
  <a href="Visualization/README.md#theory-labels">31&nbsp;theory&nbsp;labels</a> &nbsp;·&nbsp;
  <a href="docs/FIGURES.md">All figures</a>
</p>

<div align="center">

The [figure book](docs/FigureBook.pdf?raw=1) links 145 plates and [78 chapter diagrams](docs/FIGURES.md#chapter-diagrams) to their sources.

</div>

## Contents

**Mechanics** · [Shear equilibrium](#shear-equilibrium) · [Choice of subdomain](#choice-of-subdomain) · [Derivation and sources](References/Elasticity.md) · [Chapter index](docs/Mechanics.md)

**Coupling** · [Interface equilibrium](#nonlinear-interface-equilibrium) · [Model comparison](#comparing-two-interface-models) · [FE correction](#a-physical-correction) · [Inexact solves](#inexact-interface-solves-and-learned-reactions)

**Domain decomposition** · [Estimates](#classical-methods-and-interface-estimates) · [Schwarz](#schwarz-iteration-and-interface-error-estimates) · [BDDC](#vertex-bddc-under-mesh-refinement) · [Dual spectra](#spectra-of-bddc-and-feti-dp) · [Reconstruction](#optimal-reconstruction-after-two-parallel-updates)

**Interface design** · [Optimal weights](#optimal-bddc-weights) · [Weight limits](#bounded-diagonal-weights) · [Near-axis limits](#directions-near-a-coordinate-axis) · [Primal stiffness](#primal-stiffness-and-diagonal-averaging) · [Test vectors](#minimum-number-of-test-vectors) · [Lost measurements](#displacement-tests-under-partial-loss)

**Evidence** · [Experiments](#numerical-experiments) · [Proofs and sources](#proofs-and-sources) · [Reproduce](#reproduce-the-results)

## Shear equilibrium

Clamp the outer ends of two layered strips. The long edges carry no traction. The out-of-plane displacement <var>w</var> is continuous at the interface. In each strip the shear stress <var>τ</var> and the body force <var>b</var> satisfy

```math
\tau=G\nabla w,\qquad -\nabla\cdot\tau=b .
```

The [three-dimensional stress law](References/AxialShear.lean) gives this reduction for small strains. Integration against a [virtual displacement](References/Antiplane.lean) gives the internal work. In the example $b=0$. The two outward tractions on the common edge sum to the applied line load $2(1-y)$. Integrating against the linear basis functions gives the [nodal forces](References/ConsistentLoad.lean) $p=(2/3,1/3)^\top$, ordered from bottom to top.

<p align="center">
  <a href="References/Figures/strip-field.pdf?raw=1" title="Open vector figure">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="References/Figures/strip-field-mobile.svg">
      <img src="References/Figures/strip-field.svg" width="1080" alt="Eight linear triangles, their shear moduli and the recovered displacement compared with the global FE solution.">
    </picture>
  </a>
</p>

**Fig. 2. Antiplane shear on eight triangles.** The numbers in (a) give the shear moduli. The dashed line marks the loaded edge. Panels (c) and (d) use one displacement scale. Panel (b) shows the absolute difference after four iterations from zero with the left strip receiving the force and $\omega=53/202$. Its maximum is 0.03163. Lengths, moduli and displacements are in [reference units](References/Elasticity.md#reading-the-plates). The color scales give displacement <var>u</var> (the field <var>w</var> above) and absolute error <var>e</var> at $(x,y)$. [Global solution](References/strip_field.csv) · [Element assembly](References/GlobalStrip.lean)

For linear elements the free stiffness is $K=B^\top C B$, where <var>B</var> collects gradients and <var>C</var> includes moduli and cell areas. With <var>C</var> positive definite, the [kernel test](References/Elasticity.lean) for <var>B</var> determines whether the supports remove every zero-energy mode. Here [every free vertex](References/Strip.lean) is connected to a clamp.

Eliminating the interior degrees of freedom leaves a displacement <var>z</var> and two Schur complements $S_L,S_R$ on the common edge. The [six free nodal equations](References/GlobalStrip.lean) reduce to

```math
(S_L+S_R)z=p,\qquad z=\frac{1}{745}\binom{462}{432}.
```

## Choice of subdomain

Let <var>N</var> denote the Schur complement of the strip that receives the Neumann data. With $r_k=(S_L+S_R)z_k-p$, one relaxed update is

```math
z_{k+1}=z_k-\omega N^{-1}r_k .
```

For $N=S_L$, the [two modes](References/StripTest.lean) have factors $1-2\omega$ and $1-298\omega/53$. The iteration converges from every start exactly for $0\lt\omega\lt53/149$. At the upper endpoint the second mode changes sign without decaying. The optimal fixed step 53/202 gives a sharp factor of 48/101.

<p align="center">
  <a href="References/Figures/strip-trace.pdf?raw=1" title="Open vector figure">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="References/Figures/strip-trace-mobile.svg">
      <img src="References/Figures/strip-trace.svg" width="1080" alt="With the same half step the trace error and force residual grow on the left receiver and decay on the right.">
    </picture>
  </a>
</p>

**Fig. 3. Displacement and force errors.** Each legend entry identifies the receiver and relaxation parameter. Panel (a) uses the same <var>S</var><sub><var>L</var></sub> energy norm for all four runs, relative to the exact trace. Panel (b) divides the Euclidean norm of the force imbalance by that of <var>p</var>. After 12 steps at half relaxation, this ratio is 394.4 with the left receiver and 4.14 × 10<sup>−6</sup> with the right. The index <var>k</var> counts interface updates. [Exact iterates](References/strip_trace.csv) · [Independent assembly](References/strip_test.py)

For any two positive definite interface stiffnesses, write $\ell,u$ for the extreme ratios of right to left elastic energy. With the left receiver, half relaxation converges for every start if and only if $u\lt3$. With the right receiver the condition is $\ell\gt1/3$. These [reciprocal bounds](References/Receiver.lean) require no common Euclidean eigenbasis.

<p align="center">
  <a href="References/Figures/strip-order.pdf?raw=1" title="Open vector figure">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="References/Figures/strip-order-mobile.svg">
      <img src="References/Figures/strip-order.svg" width="1080" alt="The factor increases past one for the left receiver and remains below one half on the right.">
    </picture>
  </a>
</p>

**Fig. 4. Layer order and convergence at half relaxation.** The legend gives layer width divided by strip height. Each side has one stiff and one compliant layer. The stiff layer touches the interface on the right. Dashed horizontal lines mark the stability limit of one in (a) and a strict upper bound of one half in (b). The ordinate scales differ. <var>κ</var> denotes modulus contrast and <var>ρ</var> the convergence factor. [General formula](References/Elasticity.md#a-family-of-reversed-layers) · [Proof](References/LayerOrder.lean) · [273 material and geometry pairs](References/strip_contrast.csv)

On different interface meshes, mapping displacements by <var>P</var> requires mapping assembled forces by <var>P</var><sup>⊤</sup> to preserve virtual work. This [duality](References/Elasticity.md#nonmatching-displacement-traces) also fixes the sign and units of the residual used to test a learned response.

[Contents](#contents)

<a id="nonlinear-interface-equilibrium"></a>

## Interface equilibrium

A line load acts on the common edge of two unit squares. A fitted map predicts the displacement field on the nonlinear left subdomain. The assembled nodal reaction drives the linear FE solve on the right.

The relaxed iteration converged in all [60 nonlinear shear cases](#nonlinear-interface-equilibrium). In six of them, **no interface displacement met both the learned force tolerance and the 1% FE trace target**.

[One physical correction](#a-physical-correction) brought both the trace and the displacement field within 1% of the FE solution for all 180 solver outputs. These counts refer to the tested meshes, fits and loads. The [proofs](docs/Proofs.md) specify the assumptions on the discrete operators.

The [antiplane shear experiment](References/Interfaces/Coupling/Shear.md) uses 12 fitted models at five loads each. The interface grids differ in 40 of the 60 cases.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=1" title="Open vector plate 1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/fields-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/fields.svg" width="1080" alt="Antiplane shear on two meshes. Displacement and absolute nodal error on the two FE meshes. Only the first two panels share a scale.">
    </picture>
  </a>
</p>

**Fig. 5. Antiplane displacement, model 9, load 4.** The stress law on the left includes a cubic term. Panels (a) and (b) share a displacement scale. Panel (c) interpolates the absolute nodal error with respect to the FE solution. <var>x</var> and <var>y</var> are the mesh coordinates and <var>u</var> is the antiplane displacement. [Data and fit](References/Interfaces/Coupling/Shear.md#fit-and-loads)

Let <var>P</var> interpolate the displacement trace <var>v</var> from the right grid to the left. Equality of virtual work gives the transpose <var>P</var><sup>⊤</sup> for transfer of nodal forces.

With outward reactions $t_L,t_R$ and applied nodal load <var>b</var>, the FE and learned residuals in nodal coordinates are

```math
\begin{gathered}
R_h(v)=P^\top t_L(Pv)+t_R(v)-b,\\[8pt]
M_h(v)=P^\top \widehat t_L(Pv)+t_R(v)-b .\\[0pt]{}
\end{gathered}
```

The hat marks the reaction assembled from the predicted field. In [reference energy coordinates](References/Interfaces/Coupling/Shear.md#traces-work-and-norms), denote the trace by <var>x</var>, the FE and learned residuals by $R,M$ and the exterior compliance by <var>C</var>.

The full Dirichlet–Neumann update is $x-CM(x)$. A short step can conceal a large imbalance, so the stopping test uses the learned force residual.

<a id="convergence-and-physical-error"></a>

### Convergence and FE error

Starting from zero with a relaxation factor of 0.25, all 60 iterations enter a verified neighborhood and converge to a root of the learned equation. The stopping tolerance is 10<sup>−8</sup> times the load norm.

Aitken relaxation and IQN-ILS reach the tolerance in fewer steps. All three methods miss the 1% trace target in the **same six cases**.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=2" title="Open vector plate 2">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/history-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/history.svg" width="1080" alt="Stopping on the learned residual. Increments, residuals and trace errors in one run. Meeting the proxy tolerance leaves a physical defect.">
    </picture>
  </a>
</p>

**Fig. 6. Residuals and trace error, model 1, load 3.** The displacement increment and error are relative to the FE trace norm. Both force residuals are relative to the applied load. The FE residual remains near 1.946% and the trace error near 1.855%. <var>k</var> counts Schwarz iterations. Step length measures the change in the interface displacement. [Iteration histories](References/Interfaces/Coupling/Shear.md#iteration-and-stopping)

Let $R(z)=0$ define the FE solution. Write <var>M</var> for the learned residual and set $\eta=\lVert M(z)\rVert$. If the following growth bounds hold throughout the region of interest,

```math
\begin{aligned}
m\lVert x-z\rVert&\le \lVert M(x)-M(z)\rVert\\[8pt]
&\le L\lVert x-z\rVert,\\[0pt]{}
\end{aligned}
```

then every trace with $\lVert M(x)\rVert\le\tau$ in that region satisfies the bounds below for $0\lt m\le L$.

```math
\frac{\max(\eta-\tau,0)}{L}
\le\lVert x-z\rVert\le\frac{\eta+\tau}{m}.
```

If $\eta\gt L\varepsilon+\tau$ and the bounds hold throughout the target ball of radius <var>ε</var>, **no trace meets both tolerances**. Accelerating the same equation cannot remove this incompatibility.

If $\eta+\tau\le m\varepsilon$, every trace that meets the learned force tolerance in the region also meets the displacement target. The [interval checks](References/Interfaces/Coupling/data/confirmed.csv) give six exclusions and 54 local guarantees.

[Proofs and sharp examples](References/Interfaces/Coupling/Bounds.md) · [Failure modes and safeguards](References/Interfaces/Coupling/Diagnostics.md) · [Comparison with earlier estimates](References/Interfaces/Coupling/Reading.md)

<details>
<summary>Prediction errors, relaxation and entry into the convergence region</summary>

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=3" title="Open vector plate 3">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/prediction-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/prediction.svg" width="1080" alt="Field and interface errors. The force error at the FE solution and the shift of the learned trace have different denominators.">
    </picture>
  </a>
</p>

**Fig. 7. [Field and interface errors](References/Interfaces/Coupling/README.md).** The force discrepancy at the FE solution and the displacement of the learned equilibrium use different reference norms.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=5" title="Open vector plate 5">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/rates-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/rates.svg" width="1080" alt="Cost of reaching a proxy root. Iterations to the learned tolerance and the spectral radius of the undamped map at its root.">
    </picture>
  </a>
</p>

**Fig. 8. [Iterations to equilibrium](References/Interfaces/Coupling/Shear.md).** Panel (a) gives the number of iterations to reach the force tolerance for the learned model. Panel (b) plots the spectral radius <var>ρ</var> of the unrelaxed map at its fixed point against the relative tangent error.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=6" title="Open vector plate 6">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/relaxation-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/relaxation.svg" width="1080" alt="Effect of the relaxation factor. Local stability ends where a multiplier reaches the unit circle. Load cases are ordered as in the study.">
    </picture>
  </a>
</p>

**Fig. 9. [Effect of the relaxation factor](References/Interfaces/Coupling/Shear.md).** A multiplier on the unit circle marks the boundary of linear stability. Load cases follow the order in the experiment. <var>ω</var> is the relaxation factor, <var>ρ</var> the spectral radius and $\omega_{\mathrm{cr}}$ the critical relaxation factor.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=7" title="Open vector plate 7">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/basin-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/basin.svg" width="1080" alt="Local stability and entry from zero. Only the first trajectory enters the certified ball. The second hits the guard after 51 updates.">
    </picture>
  </a>
</p>

**Fig. 10. [Local stability and entry from zero](References/Interfaces/Coupling/Shear.md).** The first trajectory enters the certified ball. The second reaches the stopping guard after 51 updates. <var>k</var> counts Schwarz iterations. Distances from the computed proxy root are measured in units of the load norm.

Without relaxation, 53 runs reach the guard and seven exhaust the 120-step budget. Extending those seven runs to 2,500 steps gives six stops and one more guard event.

In two runs the iteration reaches the guard despite a locally attracting root. A guard event records a finite excursion and does not establish divergence. [Enclosed events](References/Interfaces/Coupling/Shear.md#local-stability-and-entry)

</details>

<a id="comparing-two-interface-models"></a>

### Two interface models

Measure displacement from the common FE solution. Each scalar map represents one complete interface exchange. Both slopes have magnitude 0.5.

```math
\begin{gathered}
T_A(x)=0.030-0.5x,\\[8pt]
T_B(x)=0.015+0.5x .\\[0pt]{}
\end{gathered}
```

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=27" title="Open vector plate 27">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/comparison-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/comparison.svg" width="1080" alt="Model B halves the intercept but moves the intersection with the identity from 0.02 to 0.03. Iterates from zero converge to these two distinct fixed points.">
    </picture>
  </a>
</p>

**Fig. 11. A smaller offset can give a larger equilibrium error.** In this [scalar example](References/Interfaces/ForceLoop.lean#L29789), model B halves the offset at the FE solution. Positive feedback raises the equilibrium error from 0.020 to 0.030. The intersections in (a) are the limits in (b). $T(x)$ is the displacement returned for input <var>x</var>, and <var>k</var> is the interface update index. [Exact iterates](References/Interfaces/Coupling/data/comparison.csv) · [Calculation](References/Interfaces/Coupling/comparison.py)

Consider two independently chosen displacement maps on a common ball in a nontrivial real Hilbert space. Let $A,B$ denote the offset norms, $p,q\lt 1$ the Lipschitz bounds and <var>r</var> the radius. Assume $A\le(1-p)r$ and $B\le(1-q)r$.

Let $u,v\ge0$ bound the unrelaxed displacement residuals. For **all admissible pairs** of maps, every accepted trace from B in the ball is closer to the FE solution than every accepted trace from A in the ball if and only if

```math
(1+p)(B+v)\lt (1-q)(A-u).
```

Equality permits a tie. Taking $u=v=0$ compares exact equilibria. For a displacement target $\varepsilon\lt r$, the largest allowable stopping residual for a uniform guarantee on model B is $(1-q)\varepsilon-B$. A negative budget rules out that guarantee.

[Sharp bounds and assumptions](References/Interfaces/Coupling/Comparison.md) · [Lean comparison](References/Interfaces/ForceLoop.lean#L29709) · [Lean budget](References/Interfaces/ForceLoop.lean#L29762)

<a id="critical-fraction-of-a-learned-reaction"></a>

### Mixing reaction laws

Hold both reaction laws fixed and scale the discrepancy between them. For $0\le a\le1$, solve

```math
(1-a)R(x_a)+aM(x_a)=0.
```

Fix an injective linear response <var>B</var>. Suppose the endpoint iterations $I-BR$ and $I-BM$ have Lipschitz bounds $k,g\lt 1$.

In a real Hilbert space of dimension at least two, the distance from <var>x</var><sub>0</sub> is nondecreasing in the learned fraction for **every** such pair of global contractions if and only if

```math
k^2+\max(k,g)^2\le1.
```

For an affine first map the criterion reduces to $k^2+g^2\le1$. Sufficiency extends to invariant closed convex regions. The [proof](References/Interfaces/Coupling/Path.md) compares two increments along the equilibrium path. An individual path can remain ordered outside the uniform bounds.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=4" title="Open vector plate 4">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/path-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/path.svg" width="1080" alt="Six crossings of a displacement target. The target is 1%. Force errors at the reference trace and displacement errors are in percent.">
    </picture>
  </a>
</p>

**Fig. 12. Crossings of the 1% target.** Each curve follows one fixed pair of reaction laws. For model 1 at load 3, the critical fraction lies between 0.5417390381 and 0.5417390384. The assembled force error at the FE trace is then about 1.04223% of the load. The critical fraction is the first crossing of the target as the learned contribution increases. [All six intervals and the effect of finite tolerance](References/Interfaces/Coupling/Path.md#continuous-paths-for-the-fitted-shear-models)

<details>
<summary>Directional thresholds, repeated crossings and probe placement</summary>

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=23" title="Open vector plate 23">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/limits-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/limits.svg" width="1080" alt="Directional and uniform force limits. A soft mode and a stiff mode set distinct exact thresholds. Feedback separates three uniform tolerances.">
    </picture>
  </a>
</p>

**Fig. 13. [Directional and uniform force limits](References/Interfaces/Coupling/Bounds.md).** A soft mode and a stiff mode give distinct exact thresholds. Feedback separates the three uniform tolerances. The angle of the force error is measured in degrees from the soft direction.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=22" title="Open vector plate 22">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/ordering-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/ordering.svg" width="1080" alt="Order of roots under a force perturbation. For a piecewise affine contraction the trace can meet the target again after a first crossing.">
    </picture>
  </a>
</p>

**Fig. 14. [Order of roots under a force perturbation](References/Interfaces/Coupling/Path.md).** For a piecewise affine contraction the trace error can fall back below the target after a first crossing. The two factors in (a) bound the FE and learned maps on the same interval.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=21" title="Open vector plate 21">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/observations-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/observations.svg" width="1080" alt="Choosing the second reaction to measure. The first reading can change which reaction to request next. The relative reduction is in percent.">
    </picture>
  </a>
</p>

**Fig. 15. [Choosing the second reaction to measure](References/Interfaces/Coupling/Bounds.md).** The optimal second measurement can depend on the first reading. The reduction is relative and expressed in percent.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=25" title="Open vector plate 25">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/grid-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/grid.svg" width="1080" alt="Optimal scalar test locations. Four tests on each interval and the largest excess allowance for up to 32 tests. Both ordinates are in percent.">
    </picture>
  </a>
</p>

**Fig. 16. [Optimal scalar test locations](References/Interfaces/Coupling/Bounds.md).** Panel (a) shows the excess allowance for four tests on each interval. Panel (b) gives the peak excess as the test count <var>n</var> increases to 32. Both ordinates are percentages.

</details>

[Back to contents](#contents)

<a id="a-physical-correction"></a>

### FE residual correction

In the shear benchmark, evaluate the full FE residual <var>H</var> at the predicted field <var>u</var> in reference energy coordinates. A single linear solve with the reference stiffness corrects the trace and the interior. Reassemble the FE residual to test the corrected field.

```math
\begin{gathered}
\text{Predicted field } u\\[10pt]
\downarrow\ \text{FE residual and reference solve}\\[10pt]
u(t)=u-tH(u)\\[10pt]
\downarrow\ \text{Residual check at trace }x(t)\\[10pt]
\lVert H(u(t))\rVert\le\frac{e}{1+e}\lVert x(t)\rVert\\[0pt]{}
\end{gathered}
```

For a nonzero reference trace, the [last inequality](References/Interfaces/Coupling/Correction.md#a-single-full-field-correction) bounds the relative trace and field errors by <var>e</var>. The same step gives a 1% guarantee for all 180 solver outputs.

The step that minimizes the **common bound at the stored root estimates** lies between 0.828518075 and 0.828518076.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=11" title="Open vector plate 11">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/correction-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/correction.svg" width="1080" alt="Accuracy after one physical update. Both steps pass the 1% test. A smaller worst bound need not minimize the measured trace error.">
    </picture>
  </a>
</p>

**Fig. 17. One correction after IQN-ILS.** A step of 0.8285 gives a maximum observed field error of 0.37689%, compared with 0.56456% for a unit step. The unit step gives the smaller maximum trace error. The axes compare errors before and after the correction. [Bound, optimizer and measured errors](References/Interfaces/Coupling/Correction.md)

<details>
<summary>Reaction estimates and the loads that determine the common step</summary>

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=8" title="Open vector plate 8">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/transfer-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/transfer.svg" width="1080" alt="Harmonic tests and field accuracy. Changing the test space brings 60 traces within 1%. Only 51 reconstructed fields meet the same target.">
    </picture>
  </a>
</p>

**Fig. 18. [Harmonic tests and field accuracy](References/Interfaces/Coupling/Correction.md).** Changing the test space brings all 60 traces within 1% of the FE solution. Only 51 reconstructed fields meet the same target. Each panel compares the error obtained with nodal reactions against that obtained with harmonic tests.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=9" title="Open vector plate 9">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/tangent-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/tangent.svg" width="1080" alt="Eliminating the interior residual. Tangent elimination and reassembly are compared at fixed trace, load, material and network weights.">
    </picture>
  </a>
</p>

**Fig. 19. [Eliminating the interior residual](References/Interfaces/Coupling/Correction.md).** Tangent elimination and reassembly use the same trace, load, material and network weights.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=10" title="Open vector plate 10">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/common-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/common.svg" width="1080" alt="A common correction for sixty cases. Two loads determine the minimum of the largest residual bound. Vertical scales are in percent.">
    </picture>
  </a>
</p>

**Fig. 20. [A common correction for sixty cases](References/Interfaces/Coupling/Correction.md).** Two loads determine the correction step <var>t</var> that minimizes the largest relative residual bound. Both panels report bounds in percent.

</details>

For repeated corrections take a new measurement <var>v</var> at trace <var>y</var>, with error bounded by $\lVert v-BR(y)\rVert\le\delta\lVert v\rVert$. Set $G=I-BM$. Between measurements the iteration is

```math
\begin{gathered}
x_1=y-v,\\[8pt]
x_{j+1}=x_1+G(x_j)-G(y).\\[0pt]{}
\end{gathered}
```

Let <var>k</var> bound the radial contraction of the FE update about its root, and let <var>g</var> bound the Lipschitz constant of <var>G</var>. For $0\le k,g,\delta\lt 1$, convergence for **every restart schedule** holds uniformly over the [stated class](References/Interfaces/Coupling/Restart.md) if and only if

```math
\frac{k+\delta}{1-\delta}+2g\lt 1.
```

The number of learned steps between measurements may vary. A fixed number of steps gives a separate sharp bound.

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

**Fig. 21. [Refresh length and the error budget](References/Interfaces/Coupling/Restart.md).** The sufficient and exclusion bounds use different growth constants. Between the two thresholds neither test decides whether the target is met. The force error in (b) is evaluated at the FE equilibrium.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=12" title="Open vector plate 12">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/refresh-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/refresh.svg" width="1080" alt="Restarts from measured reactions. The residual includes all free coordinates. One and four steps use the same relative reaction test.">
    </picture>
  </a>
</p>

**Fig. 22. [Restarts from measured reactions](References/Interfaces/Coupling/Restart.md).** The residual includes all free degrees of freedom. The one-step and four-step runs use the same relative reaction tolerance.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=13" title="Open vector plate 13">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/work-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/work.svg" width="1080" alt="Assembly counts for sixty cases. Each integer counts all residual assemblies. Hatching identifies updates of the interior field.">
    </picture>
  </a>
</p>

**Fig. 23. [Assembly counts for sixty cases](References/Interfaces/Coupling/Restart.md).** Each count includes all residual assemblies. Hatching marks updates to the interior field.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=14" title="Open vector plate 14">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/timing-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/timing.svg" width="1080" alt="Batch times for corrected solvers. Seconds per batch of 60 cases. The markers give medians and the bars the range of eleven runs.">
    </picture>
  </a>
</p>

**Fig. 24. [Batch times for corrected solvers](References/Interfaces/Coupling/Restart.md).** Times are in seconds per batch of 60 cases. Markers show the median and bars span the range of eleven runs.

</details>

<details>
<summary>Nonlinear bar, root stability and secant history</summary>

For three elements in series, the [bar model](References/Interfaces/Coupling/Bar.md) gives closed forms for the fitted root, its derivative and the limiting states. In 17 of 40 tests, half relaxation, Aitken and IQN-ILS meet the learned stopping tolerance and miss the FE target.

A separate construction fits every training sample yet permits a prescribed error in the force computed by differentiating through the learned extension.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=15" title="Open vector plate 15">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/calibration-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/calibration.svg" width="1080" alt="Bias in a fitted interior displacement. The two fits interpolate different training pairs. Force and displacement errors are in percent.">
    </picture>
  </a>
</p>

**Fig. 25. [Bias in a fitted interior displacement](References/Interfaces/Coupling/Bar.md).** The two fits interpolate different training pairs. Force and displacement errors are in percent. <var>w</var> denotes the interior displacement. The displacement error retains its sign.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=16" title="Open vector plate 16">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/barcost-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/barcost.svg" width="1080" alt="Iterations and reaction evaluations. Crosses indicate the 80-step limit. Physical reaction counts exclude evaluations of the fitted map.">
    </picture>
  </a>
</p>

**Fig. 26. [Iterations and reaction evaluations](References/Interfaces/Coupling/Bar.md).** Crosses indicate the 80-step limit. Physical reaction counts exclude evaluations of the fitted map. <var>w</var> denotes the interior displacement.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=17" title="Open vector plate 17">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/cycle-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/cycle.svg" width="1080" alt="A two-cycle and its onset. The two branches separate when the scaled tangent passes two. At equality the decay is algebraic.">
    </picture>
  </a>
</p>

**Fig. 27. [A two-cycle and its onset](References/Interfaces/Coupling/Bar.md).** The two branches separate when the scaled tangent exceeds two. At equality the error decays algebraically. <var>z</var> is the scaled tangent and <var>k</var> the interface iteration. The error in (b) is scaled.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=18" title="Open vector plate 18">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/sensitivity-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/sensitivity.svg" width="1080" alt="Sensitivity to a fitted coefficient. The two input coefficients differ by three binary64 spacings. The separation refers to exact real iteration.">
    </picture>
  </a>
</p>

**Fig. 28. [Sensitivity to a fitted coefficient](References/Interfaces/Coupling/Bar.md).** The two coefficients differ by three binary64 spacings. The curves describe their separation under exact real arithmetic. <var>k</var> counts Schwarz iterations. Separation is the absolute difference in displacement.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=19" title="Open vector plate 19">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/memory-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/memory.svg" width="1080" alt="Effect of the secant history. A retained anchor can produce a two-cycle. Panel (b) varies the law with the iteration budget.">
    </picture>
  </a>
</p>

**Fig. 29. [Effect of the secant history](References/Interfaces/Coupling/Bar.md).** Retaining a previous anchor can induce a two-cycle. In (b) the reaction law varies with the iteration budget.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=20" title="Open vector plate 20">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/training-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/training.svg" width="1080" alt="Value error and derivative error. The two force evaluations use the same interpolant with a localized perturbation between training points.">
    </picture>
  </a>
</p>

**Fig. 30. [Value error and derivative error](References/Interfaces/Coupling/Bar.md).** The two force evaluations use the same interpolant with a localized perturbation between training points. <var>N</var> counts training samples.

</details>

[Study and proof guide](References/Interfaces/Coupling/README.md) · [Source passages](References/Interfaces/Coupling/Sources.md) · [Vector plates](References/Interfaces/Coupling/figures/coupling.pdf) · [Reproduction and checks](References/Interfaces/Coupling/Data.md)

[Back to contents](#contents)

<a id="classical-methods-and-interface-estimates"></a>

## Interface estimates

| Problem | Result |
|---|---|
| [Variable reactions](#changing-the-reaction-between-exchanges) | In the planar example, twelve applications of the same update reduce the error norm to **1/64** of its initial value. Alternating the update and its transpose restores the initial error every two steps. [Optimal relaxation](#optimal-relaxation-for-changing-reactions) bounds the worst twelve-step ratio by **0.401**. |
| [Interface averaging](#what-determines-the-best-bddc-weight) | At contrast 64, two systems have identical diagonal blocks. Any scalar rule using only those blocks gives at least **16.50** times the optimal condition number on one system. A single matrix weight is optimal for both. |
| [Vertex BDDC](#vertex-bddc-under-mesh-refinement) | On reflected meshes with coefficient ratio 16 and at least two intervals per edge, coefficient weighting reduces the condition number from **4.515625** to **1**. |
| [Field reconstruction](#optimal-reconstruction-after-two-parallel-updates) | On the heterogeneous grid, allowing the cut to vary by row reduces the maximum normalized error by **15.17%** relative to the best straight cut. |

<details>
<summary>Weight constraints, probe counts and stability thresholds</summary>

For [two diagonal weights](#two-diagonal-weights) with [interval constraints](#bounded-diagonal-weights), the fixed and fitted optima coincide up to half-width **1/8**. Their difference reaches **7/68** at **4/17**. A [near-axis expansion](#directions-near-a-coordinate-axis) locates the maximum residual.

As the [primal stiffness](#primal-stiffness-and-diagonal-averaging) varies, the ratio of fixed to fitted optima has maximum $8-4\sqrt3$. The [maximizing direction](#direction-selection-near-a-tie) can change discontinuously. [Two jumps](#two-tests-for-a-fixed-operator) suffice to recover the fixed optimum. The [excess condition number](#sensitivity-of-the-condition-number) bounds the weight error.

A [symmetric matrix of trace zero](#how-many-test-vectors-are-necessary) can match the identity on any set of fewer than <var>n</var> test vectors in dimension <var>n</var>. The best uniform error is **1**, yielding [two counterexamples](References/Interfaces/BlockTests.md).

With partial probe loss, the optimal trace score has at most $n-1$ [interior corners](#how-many-corners-can-the-optimal-score-have) in dimension <var>n</var>. This bound is sharp for every probe count $r\ge n$.

For a fixed planar reaction with nonnegative work and budget $c=4$, raising the second weight from 1 to 25 shifts the [spectral threshold](#one-step-and-spectral-stability) from 1/4 to 1/3.

In the [one-column example](#completing-a-dissipative-matrix) the minimum squared Frobenius norm is 12. Equation (3.16) of the 2021 preprint cited there gives 19 for the same data.

[BDDC and FETI-DP spectra](#spectra-of-bddc-and-feti-dp) · [Linear iteration bounds](#a-sharp-bound-for-a-linear-interface-step) · [Positive semidefinite reactions](#positive-semidefinite-reactions) · [Nonsymmetric reactions](#a-sharp-threshold-without-symmetry) · [Cancellation in nested iterations](#cancellation-in-nested-iterations)

</details>

In the [Poisson experiment](#learned-and-exact-reactions-on-the-same-mesh), both relative displacement increments fell below 10<sup>−8</sup> at step 27. The relative force imbalance was **5.45%** with direct neural predictions and 1.40 × 10<sup>−8</sup> with FE fallback.

[Back to contents](#contents)

<a id="the-model"></a>
<a id="what-is-proved"></a>
<a id="when-can-schwarz-iteration-stop"></a>

<a id="schwarz-iteration-and-interface-error-estimates"></a>

## Schwarz iteration

Overlapping Schwarz iteration transfers Dirichlet data between subdomains. In the nonoverlapping Dirichlet–Neumann method one subdomain receives a displacement trace and returns the reaction forces to the other.

<p align="center">
  <a href="docs/Results.md#the-model">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/first-exchange-mobile.svg">
      <img src="Experiments/Figures/first_exchange.svg" width="1080" alt="A unit trace error falls to four ninths after two overlapping solves. On a split rod the raw update reverses the sign and doubles the error.">
    </picture>
  </a>
</p>

**Fig. 31. Trace transfer and reaction balance.** Panel (a) shows the error on an interval of length 2 with overlap $[4/5,6/5]$. The affine Poisson error contracts by a factor of 2/3 per trace transfer and 4/9 per sweep. <var>x</var> denotes distance along the interval.

In (b) the rods have stiffnesses 2 and 1. A unit error at the junction produces a reaction of 2 and a displacement of −2. Relaxation with weight 1/3 cancels the error in one step.

Let <var>U</var><sub><var>n</var></sub> and <var>V</var><sub><var>n</var></sub> denote exact alternating Dirichlet iterates for Laplace’s equation on $[0,a]\times[0,H]$ and $[b,L]\times[0,H]$. Assume $0\lt b\lt a\lt L$, $H\gt 0$ and compatible boundary data and initial trace.

For the global solution <var>u</var> let <var>E</var><sub><var>n</var></sub> be the larger of the two local uniform errors measured against <var>u</var>.

The trace change at $x=a$ is

```math
D_n=\sup_{0\le y\le H}
\lvert U_{n+1}(a,y)-U_n(a,y)\rvert.
```

With contraction factor $\rho=b(L-a)/[a(L-b)]$, the [a posteriori estimate](DDM/Stopping.lean#L34) for integers $k\ge 0$ is

```math
E_{n+k}\le \frac{\rho^k}{1-\rho}\,D_n.
```

At $k=0$, the test $D_n\le(1-\rho)\tau$ guarantees $E_n\le\tau$. It uses the entire trace at sweep $n+1$. Point measurements require a separate bound on the variation between sensors.

As the overlap shrinks to an interior point, <var>ρ</var> tends to one. For any fixed <var>n</var> and $\varepsilon\gt 0$, a [thin positive overlap](DDM/Thin.lean#L89) can give $D_n\lt \varepsilon$ even when the midpoint error on the exchange boundary exceeds $1-\varepsilon$.

Without overlap, [Schur elimination](DDM/Schur.lean#L101) reduces the FE system to a trace equation. Assume a finite, nonempty interface with stiffness matrices $N\succ 0$ and $D\succeq 0$.

If <var>β</var> is the largest generalized eigenvalue of $(N+D,N)$, [relaxed Dirichlet–Neumann](DDM/SharpDN.lean#L269) converges from every initial trace exactly when

```math
0\lt \omega\lt \frac{2}{\beta}.
```

[Assembly](DDM/Interface.lean#L60) recovers the original block equations from the interface fixed point.

For orthogonal [subspace corrections](https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Xu1992.pdf#page=7), the [Xu–Zikatanov identity](docs/Blueprint/XZ.md) relates the error operator norm to the cost of decomposing a vector.

For a real H-matrix, choose positive weights <var>w</var><sub><var>i</var></sub> with maximum weighted off-diagonal row ratio $\mu\lt 1$. Let <var>R</var> bound the incoming error in the weighted maximum norm. On each selected row the output error <var>y</var> of an [inexact solve](References/WeightedSchwarz.md) must satisfy

```math
\lvert (Ay)_i\rvert\le\varepsilon\,\lvert a_{ii}\rvert w_i R.
```

Assume each row belongs to at least one and at most <var>q</var> patches. For $0\lt \theta q\le1$ and $\mu+\varepsilon\lt 1$, additive and successive sweep errors relative to <var>R</var> satisfy

```math
\begin{gathered}
q_{\mathrm{add}} \le 1-\theta(1-\mu-\varepsilon),\\[0.75em]
q_{\mathrm{succ}} \le \mu+\varepsilon.\\[0pt]{}
\end{gathered}
```

At $\mu+\varepsilon=1$ a [two-site example](References/SchwarzEndpoint.lean#L74) meets every local tolerance and leaves a nonzero error unchanged.

<details>
<summary>Three-site example, proof dependencies and mesh refinement</summary>

<p align="center">
  <a href="References/Figures/weighted.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/weighted-mobile.svg">
      <img src="References/Figures/weighted.svg" width="1080" alt="Both the additive and multiplicative three-site examples preserve a constant error when the relative row allowance reaches 0.4.">
    </picture>
  </a>
</p>

**Fig. 32. Three sites.** Two patches share the middle site. At $\mu=0.6$ both bounds reach one for $\varepsilon=0.4$. <var>ϵ</var> is the allowed relative error in each row.

<p align="center">
  <a href="References/Figures/weighted_proof.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/weighted-proof-mobile.svg">
      <img src="References/Figures/weighted_proof.svg" width="1080" alt="The row and patch bounds lead to convergence for both sweep orders. The right branch shows a stationary error at the limiting residual.">
    </picture>
  </a>
</p>

**Fig. 33. Proof dependencies.** The [19 weighted Schwarz theorems](References/ProofIndex.md#weightedrows) have 21 direct dependencies. The right branch proves sharpness.

<p align="center">
  <a href="References/Figures/increments.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/increments-mobile.svg">
      <img src="References/Figures/increments.svg" width="1080" alt="A shrinking element hides a fixed trace error. A penalty on a fixed spring chain improves the residual bound only up to a strict ceiling.">
    </picture>
  </a>
</p>

**Fig. 34. Displacement increments and residual bounds.** In (a), as the reciprocal element length $1/h$ increases, the trace error remains one, while the sum of the two <var>L</var><sup>2</sup> norms of the displacement increments equals $2\sqrt{h/3}$. A [fixed volume tolerance](References/FieldStop.md) therefore loses control of the trace. Each halving of the element length doubles $1/h$. Panel (b) relates the curvature penalty <var>k</var> to the residual coefficient <var>s</var>.

A larger <var>k</var> in the [four-piece spring chain](References/SchurAudit.md) raises the sharp coefficient <var>s</var> in $sE^2\le\lVert r\rVert_2^2$. The coefficient stays below $4-\sqrt{40/3}$.

</details>

<a id="when-does-a-patch-have-a-unique-solution"></a>

<a id="uniqueness-on-a-finite-patch"></a>

### Uniqueness on a patch

Let $w_{ij}\ge0$ be the weight of the directed edge from <var>i</var> to <var>j</var>. The diagonal term $d_i\ge0$ measures coupling to prescribed data. A site is pinned if $d_i\gt 0$.

```math
(Au)_i=d_i u_i+\sum_j w_{ij}(u_i-u_j).
```

On a finite patch, [invertibility](References/Columns/ColumnCut.lean#L1315) and [comparison](References/Columns/ColumnCut.lean#L1325) each hold if and only if every site can reach a pin along positive edges. The shortest distance to a pin gives the [least decreasing rank](References/Columns/ColumnCut.lean#L1255).

<p align="center">
  <a href="References/Interfaces/grounding.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/grounding-mobile.svg">
      <img src="References/Interfaces/grounding.svg" width="1080" alt="Paths to the boundary on a grounded patch and a twelve-site component with no path to a pin">
    </picture>
  </a>
</p>

**Fig. 35. Connectivity.** Squares denote unknowns. In (a) four edges connect the marked site to the boundary. In (b) the indicator of the isolated 12-site block has [zero residual](References/Interfaces/README.md#grounding-on-a-patch). <var>i</var> and <var>j</var> index columns and rows of the grid.

For continuous nondecreasing local reactions that vanish at zero, [reachability suffices](References/Columns/ColumnCut.lean#L1364) for nonnegative trace loads bounded by the pinned weights.

[Back to contents](#contents)

<a id="vertex-bddc-under-mesh-refinement"></a>

## Vertex BDDC

Two reflected squares separate the effects of mesh refinement and averaging.

The left and right squares have constant positive diffusivities <var>a</var> and <var>b</var>. Prescribe zero Dirichlet data on the outer vertical sides and zero flux on the horizontal sides. The reflected triangular meshes have <var>n</var> intervals per side and linear elements.

Balancing domain decomposition by constraints (BDDC) identifies the trace endpoints but retains separate interior trace nodes during the auxiliary solve.

<p align="center">
  <a href="References/Interfaces/assembly.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/assembly-mobile.svg">
      <img src="References/Interfaces/assembly.svg" width="1080" alt="Reflected grids and the two shared corners of a partially assembled interface">
    </picture>
  </a>
</p>

**Fig. 36. Four intervals.** <var>x</var> and <var>y</var> locate the mesh vertices. Identifying the corners of two five-node traces reduces ten unknowns to eight. Eliminating the interior nodes gives the [assembled Schur form](References/Interfaces/DualPrimal.lean#L814)

```math
S_\Gamma=aS+bS=(a+b)S,
```

where reflection identifies the two unit-coefficient Schur forms with the same form <var>S</var>.

<details>
<summary>The two vertex basis functions</summary>

<p align="center">
  <a href="References/Interfaces/coarse.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/coarse-mobile.svg">
      <img src="References/Interfaces/coarse.svg" width="1080" alt="Lower and upper minimum-energy vertex functions">
    </picture>
  </a>
</p>

**Fig. 37. Vertex basis functions.** Prescribing one at the marked corner and zero at the other determines a unique [minimum-energy extension](References/Interfaces/DualPrimal.lean#L838). The [coarse space](References/Interfaces/DualPrimal.lean#L564) has dimension two and its [corner-free complement](References/Interfaces/DualPrimal.lean#L567) has dimension $n-1$. The two plots use the same scale for the coarse basis on the mesh with coordinates <var>x</var> and <var>y</var>.

</details>

Decompose the trace as $u=c+d$, with coarse component <var>c</var> and corner-free component <var>d</var>. For left and right weights <var>t</var> and $1-t$, the [constrained solve](References/Interfaces/Mesh.md#the-constrained-solve) gives the preconditioned operator <var>K</var><sub><var>t</var></sub>.

```math
K_tu=c+\gamma d.
```

The fine component scales by

```math
\gamma=(a+b)\left(\frac{t^2}{a}+\frac{(1-t)^2}{b}\right).
```

For $n\ge 2$, both eigenvalues occur, giving the [spectral condition number](References/Interfaces/DualPrimal.lean#L862)

```math
\kappa(K_t)=1+\frac{((a+b)t-a)^2}{ab}.
```

<p align="center">
  <a href="References/Interfaces/refinement.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/refinement-mobile.svg">
      <img src="References/Interfaces/refinement.svg" width="1080" alt="Spectral conditioning for six mesh sizes and a sweep of averaging weights">
    </picture>
  </a>
</p>

**Fig. 38. Refinement and contrast.** Panel (a) illustrates the [refinement theorem](References/Interfaces/DualPrimal.lean#L868) on six meshes with 2 to 64 intervals per side. At fixed weight and diffusivities, the condition number is independent of <var>n</var>. <var>n</var> counts intervals per side, <var>t</var> is the weight on the left trace and <var>κ</var> is the spectral condition number.

Circles in (b) mark 41 equally spaced weights with $n=16$ and $b/a=16$. The largest absolute eigenvalue discrepancy in [101 comparisons](References/Interfaces/refinement.csv) was 3.70 × 10<sup>−13</sup>.

<details>
<summary>Trace corrections and the minimum at weight 1/17</summary>

<p align="center">
  <a href="References/Interfaces/correction.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/correction-mobile.svg">
      <img src="References/Interfaces/correction.svg" width="1080" alt="Separate coarse and fine trace components and the result of applying two averaging rules">
    </picture>
  </a>
</p>

**Fig. 39. Trace correction.** With $a=1$ and $b=16$, equal weights preserve <var>c</var> and scale <var>d</var> by $289/64=4.515625$. The proportional Schur forms give the [coefficient weight](References/Interfaces/DualPrimal.lean#L644) $t=1/17$. This yields $K_tu=u$ at all 17 nodes (green). General estimates use the energy norm of the averaging projection. <var>y</var> measures height along the interface.

<p align="center">
  <a href="References/Interfaces/weight_detail.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/weight-detail-mobile.svg">
      <img src="References/Interfaces/weight_detail.svg" width="1080" alt="The two sampled weights nearest the minimum and the signed error along the interface">
    </picture>
  </a>
</p>

**Fig. 40. Sampled weights and nodal errors.** Of the 41 weights sampled in (a), $t=0.05$ gives the lowest condition number. The exact minimizer lies between this weight and the next larger sample. <var>t</var> weights the left trace, <var>κ</var> is the spectral condition number and <var>y</var> is the height along the interface.

| Left weight | Spectral condition number |
|---|---:|
| Equal, 1/2 | 4.515625 |
| Best sample, 1/20 | 1.00140625 |
| Coefficient, 1/17 | 1 |

In (b), equal weighting gives errors of opposite sign, both of [maximum magnitude](References/Interfaces/Mesh.md#weight-resolution-and-nodal-error) 495/256, at heights 1/4 and 3/4. Coefficient weighting eliminates the error at all nodes.

</details>

[Derivation and sources](References/Interfaces/Mesh.md) · [Matrix calculations](References/Interfaces/mesh.py) · [Nodal values](References/Interfaces/correction.csv) · [Five vector figures](References/Interfaces/mesh.pdf?raw=1)

[Back to contents](#contents)

<a id="what-determines-the-best-bddc-weight"></a>

## Optimal BDDC weights

When the two Schur forms cease to be [proportional](#vertex-bddc-under-mesh-refinement), the optimal weight depends on the available stiffness data. Choose left and right weights <var>t</var> and $1-t$ to minimize the preconditioned spectral condition number $\kappa(t)$.

**Material uncertainty.** Suppose reflected triangle pairs have positive coefficients with left-to-right ratios in $[l,u]$, $l\gt 0$. The [unique minimax weight](References/Interfaces/DualPrimal.lean#L1542) and endpoint factors are

```math
\begin{gathered}
t_{\mathrm{rob}}=\frac{\sqrt{lu}}{1+\sqrt{lu}},\\[8pt]
g(r,t)=(1+r)\left(\frac{t^2}{r}+(1-t)^2\right).\\[0pt]{}
\end{gathered}
```

<p align="center">
  <a href="References/Interfaces/envelope.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/envelope-mobile.svg">
      <img src="References/Interfaces/envelope.svg" width="1080" alt="The two proportional endpoint spectra cross at two thirds. A different weight minimizes the measured condition number for each mixed grid.">
    </picture>
  </a>
</p>

**Fig. 41. Worst material contrast.** At any mesh resolution, fix the material on the right. The larger of $g(l,t)$ and $g(u,t)$ gives the worst condition number over all admissible materials on the left. <var>t</var> is the left weight, <var>κ</var> the condition number and <var>n</var> the number of intervals along the edge.

For $l=1/4$ and $u=16$ the curves cross at $t=2/3$ with value 85/36. [Seven mixed grids](References/Interfaces/contrast.csv) compare three averaging rules.

**Known interface.** For real symmetric positive definite trace forms <var>A</var> and <var>B</var>, write $A[d]=d^\top A d$. Given a nonzero admissible jump <var>d</var>, minimize $A[x]+B[y]$ subject to $x-y=d$, allowing the shared primal values to vary. Denote the minimum by <var>J</var><sub><var>d</var></sub>.

For any nonzero proper linear jump space <var>D</var>, the [single-jump theorem](References/Interfaces/DualPrimal.lean#L2283) gives

```math
\min_t\kappa(t)=
\max_{0\ne d\in D}
\frac{A[d]B[d]}{(A[d]+B[d])J_d}.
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

**Fig. 42. Equal worst-case factors.** With three intervals per side, soft and stiff [interface inclusions](References/Interfaces/Contrast.md#two-active-modes-on-a-p1-grid) give optimal weights of 0.88747 and 0.67067, respectively. At each crossing the even and odd modes have opposite slopes. Their stationary combination attains the same value. The parameter <var>t</var> weights the left trace.

For the soft inclusion the condition number falls from **2.08696** with the robust weight to **1.02998** with the optimal weight. [Rational energies](References/Interfaces/parity.csv) locate both crossings.

</details>

**Unobserved coupling.** Two grounded networks with four trace variables share the same primal and dual diagonal blocks but differ in their [couplings](References/Interfaces/Contrast.md#four-visible-blocks). A scalar rule using only the four diagonal blocks must select the same weight for both.

At conductance ratio $p\ge1$, the [sharp relative cost](References/Interfaces/Contrast.md#the-price-of-a-common-weight) is

```math
\min_t\max_{i\in\{0,1\}}
\frac{\kappa_i(t)}{\min_s\kappa_i(s)}
=\frac{(p+1)^2}{4p}.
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

**Fig. 43. Effect of missing coupling data.** At $p=4$ the two optimal weights are 0.2 and 0.8. Equal averaging minimizes the worst relative cost. Circles in (b) show [nine matrix tests](References/Interfaces/penalty.csv). <var>p</var> is the conductance contrast and <var>t</var> the left weight.

With the primal constraints fixed, [no contrast-independent bound](References/Interfaces/DualPrimal.lean#L2934) holds for scalar rules that use only the diagonal blocks.

</details>

**Matrix weights.** Write $d=x-y$ for the jump and $A_D,B_D$ for the stiffness forms restricted to the jump space. Both rules return $x-w$. The [deluxe correction](References/Interfaces/Contrast.md#matrix-weights-on-the-same-data) solves a linear system on the jump space.

```math
\begin{gathered}
w_{\mathrm{scalar}}=(1-t)d,\\[8pt]
(A_D+B_D)w_{\mathrm{deluxe}}=B_Dd.\\[0pt]{}
\end{gathered}
```

In finite dimensions, suppose the energy ratio on a nonzero proper jump subspace lies between $1/p$ and <var>p</var>. The condition number under equal averaging is at most $(p+1)^2/(4p)$ times the optimum over matrix weights.

This [bound](References/Interfaces/DualPrimal.lean#L3286) is [sharp](References/Interfaces/DualPrimal.lean#L3314) for scalar rules that use the four diagonal blocks. A [matrix weight](References/Interfaces/DualPrimal.lean#L3356) using only the dual blocks gives a condition number of **65** on both networks at $p=64$.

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

**Fig. 44. Scalar and matrix corrections.** Panels (a) and (b) show the jump operators. In (c) and (d) the contrast is four. Varying the [left coupling share](References/Interfaces/corrections.csv) changes only off-diagonal entries. <var>θ</var> is the left share of the coupling and <var>t</var> the left weight. The cost ratio compares the two condition numbers.

Both optima agree at the endpoints. Equal coupling gives **1.66015625** for scalar weights and **1.0625** for matrix weights. Panel (d) normalizes by the matrix optimum.

**Known couplings.** Varying $q,r$ independently from zero to four preserves all diagonal blocks. Matching the matrix optimum at $(4,0)$ and $(0,4)$ requires different scalar weights. Along $q=r$ even the [optimal scalar](References/Interfaces/DualPrimal.lean#L3721) gives 25/16 times the matrix condition number.

<p align="center">
  <a href="References/Interfaces/links.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/links-mobile.svg">
      <img src="References/Interfaces/links.svg" width="1080" alt="Optimal weight and condition number ratio for independent left and right couplings. The white circle marks two equal strengths.">
    </picture>
  </a>
</p>

**Fig. 45. Independent couplings.** Panel (a) gives the [unique optimal scalar weight](References/Interfaces/DualPrimal.lean#L3866). Panel (b) divides its condition number by the deluxe value. The dashed line follows $q+r=4$ and the circle marks its [midpoint](References/Interfaces/DualPrimal.lean#L3730). The [formula](References/Interfaces/Contrast.md#independent-links) agrees with [1,681 assembled spectra](References/Interfaces/links.csv). <var>q</var> and <var>r</var> give the strengths of the left and right links.

</details>

Let <var>W</var><sub>0</sub> map each jump to its deluxe correction. For $p\ge1$ fix the dual blocks at $\mathrm{diag}(p,1)$ and $\mathrm{diag}(1,p)$ and retain two primal coordinates. Every positive definite completion gives the [same relative cost](References/Interfaces/DualPrimal.lean#L3529) for equal weighting.

```math
\frac{\kappa(1/2)}{\kappa(W_0)}
=\frac{(p+1)^2}{4p}.
```

<a id="two-diagonal-weights"></a>

**Two weights.** In the [three-coordinate example](References/Interfaces/Contrast.md#two-diagonal-weights), two coordinates may jump and the third is shared. Let <var>R</var> denote the ratio of complementary energy to minimum input energy for jump <var>d</var> and real diagonal weights $w=(s,t)$.

```math
\begin{gathered}
\min_w\max_{d\ne0} R(w,d)=\frac74,\\[9pt]
\max_{d\ne0}\min_w R(w,d)=\frac{28}{17}.\\[0pt]{}
\end{gathered}
```

<p align="center">
  <a href="References/Interfaces/gap.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/gap-mobile.svg">
      <img src="References/Interfaces/gap.svg" width="1080" alt="Two fixed tests meet at a quotient of seven fourths. Every jump optimized separately has a lower quotient, even at the isolated axis values.">
    </picture>
  </a>
</p>

**Fig. 46. Fixed and fitted weights.** Along $s=t$ in (a), the curves for $(1,1)$ and $(1,-1)$ cross at the [unique optimum](References/Interfaces/DualPrimal.lean#L3960) $s=t=5/8$. In (b) the weights vary with the jump direction. Dots mark values on the axes and open circles denote excluded limits. <var>θ</var> measures the jump angle in degrees.

The [strict gap](References/Interfaces/DualPrimal.lean#L4005) measures the underestimate obtained by fitting to a single jump.

[Back to contents](#contents)

<a id="bounded-diagonal-weights"></a>

## Diagonal weight bounds

On the [same interface](References/Interfaces/Bounded.md#the-trace-problem) restrict both weights to $I_h=[1/2-h,1/2+h]$, with $h\ge0$. At $h=0$ only equal averaging is possible. At $h=1/2$ every convex combination is admissible. For each nonzero jump <var>d</var>, let $m_h(d)$ denote the minimum fitted quotient.

```math
\begin{gathered}
C(h)=\min_{w\in I_h^2}\max_{d\ne0}R(w,d),\\[8pt]
V(h)=\max_{d\ne0}m_h(d).\\[0pt]{}
\end{gathered}
```

The [minimum eigenvalue](References/Interfaces/DualPrimal.lean#L5085) is one. The [optimal condition number](References/Interfaces/DualPrimal.lean#L5001) $C(h)$ requires both weights to equal $1/2+\min(h,1/8)$. Fitting the weights to each jump gives a lower bound $V(h)$ but need not yield a linear operator.

<p align="center">
  <a href="References/Interfaces/bounded.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/bounded-mobile.svg">
      <img src="References/Interfaces/bounded.svg" width="1080" alt="The two values separate above one eighth. An interval of maximizing ratios at the first switch gives way to a single ratio that falls to zero at four seventeenths.">
    </picture>
  </a>
</p>

**Fig. 47. Certification from one jump.** Panel (a) shows the [thresholds](References/Interfaces/DualPrimal.lean#L4734). Panel (b) tracks the maximizing component ratio <var>r</var> as the weight interval widens. At $h=1/8$ all [ratios from one half to one](References/Interfaces/DualPrimal.lean#L4844) tie for components of the same sign. From 4/17 onward [only the axes](References/Interfaces/DualPrimal.lean#L4850) maximize the fitted quotient. <var>h</var> is the half-width of the weight interval. Compute <var>r</var> by dividing the smaller component magnitude by the larger.

For each half-width, the first line gives the best fixed quotient followed by the worst fitted quotient. The second line gives the maximizing component ratio.

| Half-width | Fixed and fitted quotients |
|---|---:|
| 0 | 28/13 · 28/13 <br> Ratio 1 |
| 1/8 | 7/4 · 7/4 <br> Ratio $[1/2,1]$ |
| 3/16 | 7/4 · 1.68220702 <br> Ratio 0.40404925 |
| 4/17 to 1/2 | 7/4 · 28/17 <br> Ratio 0 |

Decimal values are rounded. The [interior formula](References/Interfaces/Bounded.md#two-thresholds) follows from a double root of a quadratic. The [1,089 sampled half-widths](References/Interfaces/bounded.csv) cover both transitions. The [largest gap](References/Interfaces/DualPrimal.lean#L4716) is $7/4-28/17=7/68$.

[Back to contents](#contents)

<a id="directions-near-a-coordinate-axis"></a>

## Near-axis limits

Let <var>m</var><sub>∞</sub> be the minimum over unrestricted real weights. For each jump form the difference $E_h=m_h-m_\infty$, then take the supremum $S(h)=\sup_{d\ne0}E_h(d)$. For same-sign jumps with positive component ratio $r\le1$, set $a=4h$ and $`v_+=\max(0,v)`$.

```math
\begin{gathered}
D(r)=17(1+r^2)-8r,\\[8pt]
E_h(1,r)=\frac{7[(r-a)_+^2+(1-ar)_+^2]}{D(r)}.\\[0pt]{}
\end{gathered}
```

<p align="center">
  <a href="References/Interfaces/excess.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/excess-mobile.svg">
      <img src="References/Interfaces/excess.svg" width="1080" alt="On the axis the excess is zero. Nearby it tends to seven seventeenths. The fixed-direction errors eventually vanish but their supremum does not.">
    </picture>
  </a>
</p>

**Fig. 48. Discontinuity at the axis.** In (a) the [open point](References/Interfaces/DualPrimal.lean#L5634) marks the right limit 7/17 and the filled point gives $E_h(1,0)=0$. In (b) the horizontal coordinate scales as $\sqrt h$ and the ticks report <var>h</var>. The diamond marks $(17-\sqrt{273})/16$. <var>r</var> is the component ratio and <var>h</var> the weight half-width.

From $h=1/17$ onward, no jump attains the [supremum](References/Interfaces/DualPrimal.lean#L5560) 7/17. For a fixed positive ratio the excess [vanishes](References/Interfaces/DualPrimal.lean#L5272) at $h=1/(4r)$. [Three branches](References/Interfaces/Bounded.md#the-cost-of-restricting-a-fit) · [Data](References/Interfaces/excess.csv)

For $h\ge1/4$ a positive excess requires $0\lt r\lt 1/(4h)$. Rescale the component ratio by $t=4hr$ and set $G_h(t)=E_h(1,t/(4h))$ and $H_h(t)=h[G_h(t)-g(t)]$. On $0\lt t\le1$ the [limit and first correction](References/Interfaces/DualPrimal.lean#L5830) are

```math
\begin{gathered}
g(t)=\frac{7(1-t)^2}{17},\\[8pt]
c(t)=\frac{14t(1-t)^2}{289}.\\[0pt]{}
\end{gathered}
```

Set $g(0)=c(0)=0$. For $h\ge1$ the uniform bound includes the axis.

```math
\left|G_h(t)-g(t)-\frac{c(t)}h\right|
\le\frac{1}{500h^2}.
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

**Fig. 49. Rescaled error.** The inset in (a) compares profiles at finite widths. In (b), <var>H</var><sub><var>h</var></sub> tends to <var>c</var>, whose [peak](References/Interfaces/DualPrimal.lean#L5859) is 56/7803 at $t=1/3$. The plotted width is the half-width <var>h</var>. Values above 1/2 allow signed weights. The abscissa <var>t</var> is the component ratio multiplied by four times the weight half-width. [Derivation](References/Interfaces/Bounded.md#directions-near-an-axis) · [601 rescaled ratios](References/Interfaces/layer.csv)

</details>

<p align="center">
  <a href="References/Interfaces/finite.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/finite-mobile.svg">
      <img src="References/Interfaces/finite.svg" width="1080" alt="The unique maximizer at each finite half-width moves toward one third from below. Its displacement times the half-width approaches twenty-five over eight hundred sixteen.">
    </picture>
  </a>
</p>

**Fig. 50. Peak location.** For $h\ge1$ the [unique maximizer](References/Interfaces/DualPrimal.lean#L6035) <var>t</var><sub><var>h</var></sub> of <var>H</var><sub><var>h</var></sub> lies strictly between zero and one third and [increases with width](References/Interfaces/DualPrimal.lean#L6138). At $h=1$ it has value $t_h\approx0.295386$. <var>h</var> is the half-width of the weight interval.

The [leading shift](References/Interfaces/DualPrimal.lean#L6090) and [next term](References/Interfaces/DualPrimal.lean#L6207) satisfy

```math
\begin{gathered}
s_h=h(1/3-t_h),\\[8pt]
\lim_{h\to\infty}s_h=\frac{25}{816},\\[8pt]
\lim_{h\to\infty} h\left(s_h-\frac{25}{816}\right)
=\frac{49771}{5992704}.\\[0pt]{}
\end{gathered}
```

The logarithmic horizontal axes in the peak-location plot cover the first 321 of [513 half-widths](References/Interfaces/finite.csv) through $h=32$. At $h=256$, $s_h\approx0.03066969$, compared with the limiting value 0.03063725. For these matrices the [scaled shift](References/Interfaces/DualPrimal.lean#L6183) approaches its limit from above.

[Derivation and numerical checks](References/Interfaces/Bounded.md#peak-location-at-finite-width) · [Interface figures](References/Interfaces/scaling.pdf?raw=1) · [Source comparisons](References/Interfaces/ScalingSources.md)

[Back to contents](#contents)

<a id="primal-stiffness-and-diagonal-averaging"></a>

## Primal stiffness

Replace the primal diagonal entry 14 of each [trace matrix](References/Interfaces/Phases.md#elimination-of-the-primal-coordinate) by $\tau/2$. Both matrices remain positive definite for $\tau\gt 16$.

On the original energy scale, <var>C</var><sub><var>τ</var></sub> is the optimal fixed condition number and <var>V</var><sub><var>τ</var></sub> the worst fitted quotient. The [derivation](References/Interfaces/Phases.md) cancels the factor $(1+b)/3$.

The coupling <var>b</var> determines two critical half-widths.

```math
\begin{gathered}
b=\frac{16}{3\tau-16},\\[8pt]
h_1=\begin{cases}
\dfrac{b}{1+\sqrt{1-4b^2}}, & b\lt 2/5,\\[8pt]
1/4,& b\ge2/5,
\end{cases}\\[9pt]
h_2=\min(b,1/4).\\[0pt]{}
\end{gathered}
```

Both [optimal fixed weights](References/Interfaces/DualPrimal.lean#L7347) on the right trace equal $1/2+\min(h,h_1)$. For $b\lt 2/5$ the gap [opens](References/Interfaces/DualPrimal.lean#L6569) above <var>h</var><sub>1</sub> and [saturates](References/Interfaces/DualPrimal.lean#L8647) at <var>h</var><sub>2</sub>. For $b\ge2/5$ the optima coincide at every half-width.

<p align="center">
  <a href="References/Interfaces/phase.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/phase-mobile.svg">
      <img src="References/Interfaces/phase.svg" width="1080" alt="Thresholds in the half-width of the weight interval and the saturated difference between fixed and fitted values">
    </picture>
  </a>
</p>

**Fig. 51. Sharp bounds.** The black points in (a) mark 1/8 and 4/17 for $\tau=28$. Panel (b) shows the gap at saturation for [438 couplings](References/Interfaces/phase.csv). The [bounds](References/Interfaces/DualPrimal.lean#L8663) hold over the entire family. <var>b</var> denotes the coupling and <var>h</var> the weight half-width. The gap is a difference of energy quotients.

```math
\begin{gathered}
\frac{C_\tau}{V_\tau}\le 8-4\sqrt3,\\[9pt]
C_\tau-V_\tau\le
\frac{5}{12}(4-2\sqrt3)^2 .\\[0pt]{}
\end{gathered}
```

Equality in either bound holds exactly when $\tau=80/3$ and $h\ge1/4$. The largest ratio and difference are approximately 1.07180 and 0.11966, respectively.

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

**Fig. 52. Worst jump direction.** Dots in (a) mark the assembled eigenvalues at saturation on a logarithmic stiffness scale. In (b), <var>r</var> is the smaller absolute jump component divided by the larger. Each [curve](References/Interfaces/primal.csv) is normalized by its value on the axis. <var>τ</var> denotes the primal stiffness. Equal component magnitudes give the largest possible ratio <var>r</var>.

For $b=h=1/4$ all same-sign ratios [tie for the maximum](References/Interfaces/DualPrimal.lean#L6714). With $b=1/4$ and $h=1/2$, only [the endpoints](References/Interfaces/DualPrimal.lean#L6719) attain it.

</details>

<a id="direction-selection-near-a-tie"></a>

### Ties between directions

Fix $0\lt r\lt 1$, set $a=4h$ and increase <var>a</var> toward one with $r\lt a\lt 1$. Define

```math
b_r(a)=
\frac{a(1-r^2)+(1-a^2)r}
{4-(3+a^2)r^2}.
```

This choice of [coupling](References/Interfaces/DualPrimal.lean#L7416) keeps <var>r</var> as the unique maximizing ratio. The paths meet at a common endpoint, which rules out a [continuous selection](References/Interfaces/DualPrimal.lean#L7476) of the maximizing direction there.

<p align="center">
  <a href="References/Interfaces/fan.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/fan-mobile.svg">
      <img src="References/Interfaces/fan.svg" width="1080" alt="Parameter paths approach the same tie with four distinct prescribed worst ratios and a fifth limit along fixed coupling">
    </picture>
  </a>
</p>

**Fig. 53. Four prescribed directions.** The dotted path holds $b=1/4$ fixed and has [limiting ratio](References/Interfaces/DualPrimal.lean#L7592) $\sqrt6-2\approx0.44949$. The vertical segment marks a tie at the endpoint, one of the [141 widths](References/Interfaces/fan.csv). <var>h</var> is the weight half-width, <var>b</var> the coupling parameter and <var>r</var> the component ratio.

For approaches from $a\lt 1$ the [rate formula](References/Interfaces/Phases.md#rate-of-approach) applies whenever the rate has a finite or infinite limit.

<a id="two-tests-for-a-fixed-operator"></a>

### Two tests for one operator

Choosing one pair of weights for [a mixture](References/Interfaces/DualPrimal.lean#L8082) of [at most two jumps](References/Interfaces/DualPrimal.lean#L8141) recovers the fixed optimum. A strict gap [requires two independent real directions](References/Interfaces/DualPrimal.lean#L8047).

At $\tau=28$ and $h=1/4$ normalize each jump energy by its minimum input energy. Assign probability <var>p</var> to $(1,1)$ and probability $1-p$ to $(1,-1)$. Minimizing over the two shared weights gives the [mean quotient](References/Interfaces/DualPrimal.lean#L8241)

```math
E(p)=\frac74-\frac{3(13-20p)^2}{52(13+8p)}.
```

<p align="center">
  <a href="References/Interfaces/mixed.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/mixed-mobile.svg">
      <img src="References/Interfaces/mixed.svg" width="1080" alt="Two individual jumps and their mean with common offsets, followed by the best mean for each probability">
    </picture>
  </a>
</p>

**Fig. 54. Shared weights.** In (a) the horizontal coordinate is four times the deviation of either weight from 1/2. At $p=13/20$ both optimal right-trace weights equal 5/8. The probability in (b) is that of the aligned jump.

In (b) separate optimization at each of [401 probabilities](References/Interfaces/mixed.csv) gives a maximum of 7/4. The optimized mean $E(p)$ exceeds the worst single-jump value 28/17 [exactly when](References/Interfaces/DualPrimal.lean#L8394) $13/34\lt p\lt 143/150$.

<a id="sensitivity-of-the-condition-number"></a>

### Condition number sensitivity

Let <var>d</var> be four times the larger absolute weight error. Set $z=4h_1$ and $\Delta=1+z^2-2bz$. For $0\lt b\lt 2/5$ and $h\gt h_1$ the condition number <var>κ</var> of any admissible pair satisfies

```math
\begin{gathered}
\kappa-C_\tau\ge S d+T d^2,\\[8pt]
S=\frac{1+b}{3}\,\frac{2z(1-z^2)}{\Delta},\\[8pt]
T=\frac{1+b}{3}\,\frac{z^2}{\Delta}.\\[0pt]{}
\end{gathered}
```

The [linear coefficient](References/Interfaces/DualPrimal.lean#L8539) is sharp. If the condition number exceeds its optimum by at most <var>ε</var>, each weight differs from its optimum by at most $\varepsilon/(4S)$.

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

**Fig. 55. Linear growth.** In (a) the [slope peaks](References/Interfaces/DualPrimal.lean#L8850) near [coupling](References/Interfaces/DualPrimal.lean#L8894) 0.271838, while the maximum gap occurs at 1/4. <var>b</var> is the coupling parameter. Panel (b) divides the excess by the offset distance.

Along the [specified perturbation](References/Interfaces/Phases.md#sensitivity-of-a-fixed-operator) in (b), dividing the excess by <var>d</var> at $\tau=28$ gives [secant slopes](References/Interfaces/sharp.csv) that tend to 7/23 as <var>d</var> tends to zero.

<p align="center">
  <a href="References/Interfaces/contact.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/contact-mobile.svg">
      <img src="References/Interfaces/contact.svg" width="1080" alt="The actual and predicted excess in condition number coincide at two distinct displacements">
    </picture>
  </a>
</p>

**Fig. 56. Finite change in the weights.** At $\tau=208/9$ and $h=1/4$ decrease one offset from 2/3 while holding the other fixed. The [quadratic coefficient](References/Interfaces/DualPrimal.lean#L9091) 26/141 is sharp for fixed <var>S</var>. The excess in (b) is measured above the bound.

At $d=7/24$ the condition number rises by 91/864. Panel (b) magnifies the difference between the condition number and its lower bound. The [481 displacements](References/Interfaces/contact.csv) include both points of contact.

</details>

**Small changes in the weights.** For the [reference stiffness](References/Interfaces/Phases.md#sharp-curvature-at-the-reference-stiffness) $\tau=28$, let <var>d</var> denote the larger absolute change in the offsets from $s=t=1/2$. At $h\gt 1/8$, fixing the linear coefficient at 7/23 gives the [sharp quadratic coefficient](References/Interfaces/DualPrimal.lean#L9189)

```math
\begin{gathered}
\kappa(s,t)\ge\frac74+\frac7{23}d+T_{\ast}d^2,\\[8pt]
T_{\ast}=\frac{5075}{36501}.\\[0pt]{}
\end{gathered}
```

A [varying test direction](References/Interfaces/DualPrimal.lean#L9122) raises the coefficient by 37.05% relative to 7/69. [Equality requires](References/Interfaces/DualPrimal.lean#L9179) $d=0$.

<p align="center">
  <a href="References/Interfaces/tilt.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/tilt-mobile.svg">
      <img src="References/Interfaces/tilt.svg" width="1080" alt="The curvature ratio tends to 5075/36501 from above. The gap on the tangent ray is bounded by a linear function of the displacement.">
    </picture>
  </a>
</p>

**Fig. 57. Sharp coefficient.** For $h=1/4$ and $(s,t)=(1/2-d,1/2+7d/23)$, subtract $7/4+(7/23)d$ from the condition number and divide by <var>d</var><sup>2</sup>. The open circle in (a) marks the limit. The excess in (b) is measured above the limiting ratio.

Panel (b) compares the excess with its [bound](References/Interfaces/DualPrimal.lean#L9159) $7d/13$. The [data](References/Interfaces/tilt.csv) extend to 2<sup>−40</sup>.

[Proofs and formulas](References/Interfaces/Phases.md) · [Source comparisons](References/Interfaces/ScalingSources.md#sharp-growth-of-the-fixed-quotient) · [Interface figures](References/Interfaces/scaling.pdf?raw=1)

[Back to contents](#contents)

<a id="how-many-test-vectors-are-necessary"></a>

<a id="minimum-number-of-test-vectors"></a>

## Number of test vectors

Approximate the identity by a real symmetric matrix <var>X</var> subject to $\mathrm{tr}(X)=0$. For <var>r</var> test vectors <var>w</var><sub><var>j</var></sub> with unit total squared norm, define

```math
F_r(X,w)=\sum_{j=1}^r\|(I-X)w_j\|_2^2 .
```

One may fit a common matrix to all <var>r</var> inputs or fix it before observing them. In dimension <var>n</var> the [two orders of optimization](References/Interfaces/BlockTests.md) give

```math
\begin{gathered}
\max_w\min_X F_r(X,w)
=\begin{cases}
0,&1\le r \lt n,\\[8pt]
1,&r\ge n,
\end{cases}\\[10pt]
\min_X\max_w F_r(X,w)=1\quad(r\ge1).\\[0pt]{}
\end{gathered}
```

For $r\lt n$ choose a [unit vector](References/Interfaces/DualPrimal.lean#L9432) <var>v</var> orthogonal to all inputs. Then $I-X=nvv^\top$ annihilates every test vector.

The [normalized coordinate frame](References/Interfaces/DualPrimal.lean#L9505) forces squared loss at least one, attained by the zero matrix. For $r\gt n$ append zeros or use a [normalized tight frame](References/Interfaces/DualPrimal.lean#L9763).

<p align="center">
  <a href="References/Interfaces/blocktest.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/blocktest-mobile.svg">
      <img src="References/Interfaces/blocktest.svg" width="1080" alt="Separate fits follow a circle in the coefficient plane. For dimension n, the matrix of optimal losses first reaches one at n inputs.">
    </picture>
  </a>
</p>

**Fig. 58. Exact fits.** In (a) the input is $(\cos\theta,\sin\theta)$ and the horizontal coordinate is $\theta/\pi$. The entries $\cos(2\theta)$ and $\sin(2\theta)$ determine a matrix that fixes the input. Panel (b) uses [36 normalized coordinate tests](References/Interfaces/blocktest.csv) to show how two probes can miss the entire error of a fixed operator in dimension three. The direction angle <var>θ</var> is in units of <var>π</var>. The frame has <var>r</var> test vectors in dimension <var>n</var>.

With [one input in dimension two](References/Interfaces/DualPrimal.lean#L9398) the two optimization orders give 0 and 1 on a two-dimensional approximation space. These values contradict Faber, Liesen and Tichý’s (2026) [Conjecture 23](https://depositonce.tu-berlin.de/bitstreams/f1c1a6dd-068c-40e8-a7dd-19bf270155bd/download#page=23) for real matrices. The pair of matrices appears in [Ambrozie, Kuzma and Müller, Example 3.1](https://www.imar.ro/~purice/Inst/2013/CAmbrozie/proc10184.pdf#page=7).

[Two inputs in dimension three](References/Interfaces/DualPrimal.lean#L9524) contradict the unrestricted two-copy equality in [Theorem 24, (4.3)](https://depositonce.tu-berlin.de/bitstreams/f1c1a6dd-068c-40e8-a7dd-19bf270155bd/download#page=24). Taking square roots leaves both values unchanged. Polynomial spaces used in GMRES have additional structure.

[Proof](References/Interfaces/BlockTests.md) · [Published statements](References/Interfaces/ScalingSources.md#two-real-tests-in-matrix-approximation)

[Back to contents](#contents)

<a id="displacement-tests-under-partial-loss"></a>

## Partial loss of probe data

Test a reaction map on <var>r</var> displacements in $\mathbb R^n$ with $\sum_i\lVert w_i\rVert_2^2=1$. In scenario <var>i</var> only probe <var>i</var> loses a fraction $1/s_i$ of its energy, where $s_i\ge1$.

Write <var>W</var><sub><var>i</var></sub> for the resulting block and $Q_i=W_i W_i^\top$ for its moment matrix. Fit one residual matrix <var>R</var> to the entire block.

```math
\begin{gathered}
Q_i=\sum_j w_jw_j^\top-\frac{w_iw_i^\top}{s_i},\\[9pt]
G_i=\min_{R=R^\top, \mathrm{tr}R=n}
\lVert R W_i\rVert_F^2 .\\[0pt]{}
\end{gathered}
```

The [minimum](References/Interfaces/DualPrimal.lean#L9724) <var>G</var><sub><var>i</var></sub> equals $n^2/\mathrm{tr}(Q_i^{-1})$ for an invertible moment matrix and [zero](References/Interfaces/DualPrimal.lean#L9645) otherwise. Criterion A maximizes $G=\min_i G_i$ to detect errors of prescribed trace.

Criterion E maximizes the weakest squared response $D=\min_i\lambda_{\min}(Q_i)$. This quantity controls **any fixed linear reaction error**, including a nonsymmetric one.

<p align="center">
  <a href="References/Interfaces/retention.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/retention-mobile.svg">
      <img src="References/Interfaces/retention.svg" width="1080" alt="In the plane all three curves coincide up to 16/7. The unrestricted score reaches 36/49 at x = 19/7. In four dimensions it reaches 400/529 at x = 23/12.">
    </picture>
  </a>
</p>

**Fig. 59. Unequal losses.** The horizontal axis gives $x=s_1$ for strengths $(x,9/7,1)$ in (a) and $(x,11/6,22/15,1,1)$ in (b). The dashed curves impose $\sum_i w_iw_i^\top=I/n$. <var>x</var> is the parameter of the first probe.

The unrestricted optima eventually exceed these scores by 2.04% [in the plane](References/Interfaces/DualPrimal.lean#L12660) and 1.39% [in four dimensions](References/Interfaces/DualPrimal.lean#L12676). The upper bound is $(B-n)/(B-n+1)$ for $B=\sum_i s_i$.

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

**Fig. 60. Optimal probe energies.** In (a) the first share peaks at 1/2 for $x=16/7$ and falls to 3/7 at $x=19/7$. In (b) the last two shares coincide. The [244 allocations](References/Interfaces/retention.csv) cover 930 loss scenarios. <var>x</var> is the parameter of the first probe. [Designs and equality conditions](References/Interfaces/ProbeDesign.md)

</details>

<a id="the-cost-of-protecting-the-weakest-direction"></a>

### The weakest direction

In the planar case with $x\ge16/7$, the other two probes lie perpendicular to the first and share energy in the ratio $9:7$. The optimal shares for the first probe are

```math
\begin{gathered}
p_A=\max\left(\frac37,\frac{9}{7x+2}\right),\\[8pt]
p_E=\frac{9x}{25x-16}.\\[0pt]{}
\end{gathered}
```

<p align="center">
  <a href="References/Interfaces/direction.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/direction-mobile.svg">
      <img src="References/Interfaces/direction.svg" width="1080" alt="The first energy shares meet at 16/7 and 4. At 3 the E design raises the weakest squared response from 2/7 to 18/59.">
    </picture>
  </a>
</p>

**Fig. 61. Allocation between two probes.** At $x=3$, increasing the first share from 3/7 to 27/59 raises <var>D</var> from 2/7 to 18/59 and lowers <var>G</var> from 36/49 to 216/295. <var>x</var> is the parameter of the first probe. The gain floor is the minimum squared gain.

The criteria [agree](References/Interfaces/DualPrimal.lean#L13116) at $x=16/7$ and $x=4$. [Paired tests](References/Interfaces/direction.csv) cover 481 planar and 435 four-dimensional cases.

Under the constraint $D\ge d$, the [optimal first share](References/Interfaces/DualPrimal.lean#L13053) is the projection of <var>p</var><sub><var>A</var></sub> onto the following interval, provided it is nonempty.

```math
\frac{dx}{x-1}\le p\le 1-\frac{16d}{9}.
```

<details>
<summary>Average accuracy and accuracy in the weakest direction</summary>

<p align="center">
  <a href="References/Interfaces/frontier.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/frontier-mobile.svg">
      <img src="References/Interfaces/frontier.svg" width="1080" alt="The A score falls slowly near the A optimum. At a first parameter of 3 the E design gains 6.78% in the weakest direction and costs 0.339% of the A score. At 5 the gain is 2.75% and the cost is 0.102%.">
    </picture>
  </a>
</p>

**Fig. 62. Planar trade-off.** Both panels plot the percentage loss in the A score, $100(1-G/G_A)$, against the minimum squared gain, with $G_A=36/49$ for all [338 points from A to E](References/Interfaces/frontier.csv).

At $x=3$ a gain of 6.78% costs 0.339% of the score. At $x=5$ reducing the first share gives a gain of 2.75% at a cost of 0.102%.

</details>

<a id="how-many-corners-can-the-optimal-score-have"></a>

<a id="a-sharp-bound-on-the-number-of-corners"></a>

### Number of corners

Let $F(d)$ be the maximum of <var>G</var> subject to $D\ge d$. At an interior corner, two distinct lines support the curve from above at a positive floor below the feasibility limit. A change of active constraint need not produce a slope discontinuity.

<p align="center">
  <a href="References/Interfaces/switches.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/switches-mobile.svg">
      <img src="References/Interfaces/switches.svg" width="1080" alt="The optimal score stays at 81/289 until the first threshold, then falls to about 0.25664. The second scenario's multiplier drops from 36/91 to zero while the third rises from 55/91 to one.">
    </picture>
  </a>
</p>

**Fig. 63. Three probes in three dimensions.** For $s=(2,103/91,100/91)$, [four branches](References/Interfaces/DualPrimal.lean#L14527) meet at 72/1751, 180/4223 and 36/829. At the middle transition scenarios 2 and 3 tie as the weight of scenario 2 vanishes.

[Differences between adjacent branches](References/Interfaces/DualPrimal.lean#L14552) vanish quadratically. The [193 samples](References/Interfaces/switches.csv) include all three transitions.

**Sharp bound.** In dimension <var>n</var> the curve has [at most](References/Interfaces/DualPrimal.lean#L16972) $n-1$ interior corners. [Explicit designs](References/Interfaces/DualPrimal.lean#L17517) attain this bound for every $r\ge n$.

For arbitrary real probe directions the [scalar reduction](References/Interfaces/DualPrimal.lean#L14116) uses leverage values $\ell_i=\min(1,s_i/q)$ with $q\gt 1$ and $\sum_i\ell_i=n$ whenever a positive score is feasible. Set $h_i=\ell_i/(s_i-\ell_i)$. Each corner corresponds to a nonmaximal value <var>k</var> among the <var>h</var><sub><var>i</var></sub> and occurs at the floor

```math
\begin{gathered}
A_k=1+1/k,\\[8pt]
d_k=\frac{1}{\sum_i\ell_i\max(1+h_i,A_kh_i)}.\\[0pt]{}
\end{gathered}
```

The [corner test](References/Interfaces/Corners.md#the-finite-test) uses two sums over $h_i\gt k$.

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

**Fig. 64. Five corners in six dimensions.** For $h_i=24,\ldots,29$ and $s_i=1+1/h_i$ the first corner $d_1=8/1325$ and the feasibility limit $d_E=1/165$ differ by 1/43725. On the normalized horizontal axis $\xi=(d-d_1)/(d_E-d_1)$, the loss $100(1-F(d)/F(d_1))$ reaches 0.25004%. Panel (b) plots the slope of the relative loss.

Panel (b) plots its derivative with respect to <var>ξ</var> on a square-root scale. Ticks give the slopes. Open circles and filled squares mark [left and right limits](References/Interfaces/corners.csv) at the [five levels](References/Interfaces/DualPrimal.lean#L17042).

</details>

<a id="allocating-energy-to-protect-an-interface-iteration"></a>

### Probe energy and stability

Consider <var>n</var> probes in <var>n</var> dimensions with unit total squared length. After one partial loss, the two stability margins for a quarter step lead to [different optimal allocations](References/Interfaces/Allocation.md).

The contraction margin is the least squared response cost that permits unit gain on some vector. The spectral margin is the least cost that permits an eigenvalue of modulus at least one.

Let <var>k</var> and <var>ℓ</var> be the two smallest divisors of the squared response, with $k\lt \ell$. Under the [stated bounds](References/Interfaces/Allocation.md#measurements-and-failure-costs) every design maximizing the contraction margin uses orthogonal probes. After attenuation the first probe retains energy <var>u</var> and each other probe retains <var>v</var>.

Let $f(g)$ denote the [cost of losing contraction](References/Interfaces/Allocation.md#optimal-allocation) for an orthogonal pair of squared lengths 1 and <var>g</var>. The ratio $\tau=u/v$ is the unique solution of

```math
\tau f(\ell/\tau)=f(k\tau),
\qquad \frac34\lt \tau\lt 1.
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

**Fig. 65. [Six probes](References/Interfaces/Allocation.md#optimal-allocation).** Each trial divides one squared response by its corresponding entry in $(25,26,27,28,29,30)$. Relative to equal retained energies, the optimal allocation raises the contraction margin by **0.014895%** and lowers the spectral margin by **0.103895%**. <var>n</var> is the dimension.

Panel (b) shows percentage changes for divisors $4n+1,\ldots,5n$ in [ten dimensions](References/Interfaces/balance_examples.csv). Its vertical scale is logarithmic.

<p align="center">
  <a href="References/Interfaces/probe-chord.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/probe-chord-mobile.svg">
      <img src="References/Interfaces/probe-chord.svg" width="1080" alt="The best contraction margin decreases as the required spectral margin rises. Subtracting the chord reveals a positive gap of about nine ten-billionths at the midpoint.">
    </picture>
  </a>
</p>

**Fig. 66. [Strict concavity](References/Interfaces/Allocation.md#the-spectral-endpoint-and-the-shape-of-the-frontier).** In (a) the optimal contraction margin nearly coincides with its chord as the required spectral margin increases. Panel (b) magnifies the gap by $10^9$. Its unscaled midpoint value is about 9.062 × 10<sup>−10</sup>. [Rational bounds](References/Interfaces/probe-chord.csv) confirm a positive gap at all 99 interior samples.

</details>

<a id="redundant-displacement-tests"></a>

### Redundant probes

For a [tight frame](References/Interfaces/Frame.md) with bound <var>b</var>, let probe <var>i</var> lose a fraction <var>ℓ</var><sub><var>i</var></sub> of its squared response, one probe at a time. Only <var>b</var> and the least surviving weight <var>a</var> enter the two failure thresholds.

For $a\gt 0$ and relaxation $1/(t+2)$ with $t\ge0$, the smallest squared budget that permits a fixed step with spectral radius at least one is

```math
\begin{gathered}
a=b-\max_i\ell_i\lVert w_i\rVert^2,\\[8pt]
S=\min\{(2t+2)^2a,(2t+4)(a+b)\}.\\[0pt]{}
\end{gathered}
```

With more probes than dimensions and the same partial loss $0\lt \ell\lt 1$, equal probe lengths maximize both the spectral threshold and the [one-step contraction threshold](References/Interfaces/Frame.md#two-failure-thresholds) among tight frames of the same bound.

<p align="center">
  <a href="References/Interfaces/redundant-frame.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/redundant-frame-mobile.svg">
      <img src="References/Interfaces/redundant-frame.svg" width="1080" alt="Contraction and spectral thresholds for four probes. Both peak at an equal division of energy between two pairs.">
    </picture>
  </a>
</p>

**Fig. 67. [Four probes in the plane](References/Interfaces/redundant-frame.csv).** Two orthonormal bases rotated by $45^\circ$ share unit energy. With equal allocation in (a), a loss of 5/6 gives thresholds 3.7354 and 19/3 for a quarter step. At this loss, the spectral branches in (b) cross at allocations 1/7 and 6/7. Energy loss and the share of the first pair are fractions of the total.

[Back to contents](#contents)

<a id="spectra-of-bddc-and-feti-dp"></a>

## BDDC and FETI-DP

Let <var>T</var> embed assembled traces in the energy space, <var>L</var> average the copies, <var>M</var> measure jumps and <var>S</var> lift them. Assume $LT=I$, $MS=I$ and $TL+SM=I$. In [finite dimensions](References/Interfaces/README.md#setting) the local adjoints use the energy inner product. The preconditioned operators are

```math
\begin{gathered}
K_p = LL^{\ast}T^{\ast}T,\\[8pt]
K_d = S^{\ast}SMM^{\ast}.\\[0pt]{}
\end{gathered}
```

The algebraic multiplicities $m_p(\lambda)$ and $m_d(\lambda)$ [agree](References/Interfaces/DualPrimal.lean#L311) at every real eigenvalue [except possibly at one](References/Interfaces/DualPrimal.lean#L318).

```math
m_p(\lambda)=m_d(\lambda)\qquad(\lambda\ne1).
```

```math
m_p(1)-m_d(1)=\dim U-\dim W,
```

where <var>U</var> and <var>W</var> are the assembled and multiplier spaces. For [three copies of one scalar](References/Interfaces/README.md#three-copies-of-a-shared-scalar) and two independent jumps, the multiplicities at one are one and two, respectively.

<p align="center">
  <a href="References/Interfaces/spectra.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/spectra-mobile.svg">
      <img src="References/Interfaces/spectra.svg" width="1080" alt="Shared roots at matched projections and the effect of changing the dual weight">
    </picture>
  </a>
</p>

**Fig. 68. Dual lift.** In (a) the nonunit eigenvalues coincide for all 32 stiffness ratios. The dashed line marks the extra primal root at one. In (b), at contrast eight with fixed primal averaging, only the midpoint lift preserves complementarity. The parameter <var>t</var> weights the dual lift.

The [polynomial test](References/Interfaces/README.md#a-pair-of-local-interface-matrices) compares coefficients exactly. General spectral bounds use the energy norm of the averaging map.

[Back to contents](#contents)

<a id="optimal-reconstruction-after-two-parallel-updates"></a>

## Field reconstruction

In a two-subdomain restricted additive Schwarz (RAS) iteration, two parallel exchanges return each trace error to its original interface. Let <var>T</var> denote the one-step error map and <var>P</var> the [product of interface map norms](References/TwoPass.md). In finite dimensions,

```math
\rho(T^2)\le P,\qquad \rho(T)\le\sqrt{P}.
```

The analysis in [Gander, Loisel and Szyld (2012), Theorem 3.2](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9) treats powers of <var>T</var><sup>2</sup>. The [four-node Poisson example](References/PoissonFour.lean#L48) illustrates why one update and a pair of updates can have different gains.

<p align="center">
  <a href="References/Figures/parallel.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/parallel-mobile.svg">
      <img src="References/Figures/parallel.svg" width="1080" alt="The peak of a four-point error falls from one to one quarter to one sixteenth. The dashed curve predicts twice the actual number of error halvings.">
    </picture>
  </a>
</p>

**Fig. 69. Error decay.** The vector $(1,2,2,1)$ scales by 1/4 per update and 1/16 per pair. The indices <var>i</var> and <var>k</var> count grid sites and parallel updates, respectively.

During the first two updates the interior error in the overlap can decay more slowly than the trace error.

<details>
<summary>Nodal error before and after reconstruction</summary>

<p align="center">
  <a href="References/Figures/retained.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/retained-mobile.svg">
      <img src="References/Figures/retained.svg" width="1080" alt="The first pair scales both exchanged errors by one tenth. At site 5 it scales the error by one quarter. After the first reconstruction every site follows the one-tenth law.">
    </picture>
  </a>
</p>

**Fig. 70. Trace and interior errors.** Panel (a) starts with unit error at every interior node. Two updates leave an error of 0.10 at nodes 2 and 8 and 0.25 at node 5. In (b) the rescaled profiles coincide one update later by [the identity](References/TwoPass.md#a-check-using-the-discrete-residual) $T^3=T/10$. The index <var>i</var> labels grid sites.

</details>

<a id="where-to-join-two-local-solutions"></a>

<a id="optimal-cut-on-a-uniform-grid"></a>

### Cuts on a uniform grid

On a uniform Poisson grid with <var>L</var> intervals and integer endpoints $0\lt b\lt a\lt L$, solve Dirichlet problems on $[0,a]$ and $[b,L]$ in parallel.

At each integer cut $b\le m\lt a$ retain the left solution through node <var>m</var> and the right solution from node $m+1$ onward. Write <var>T</var><sub><var>m</var></sub> for the one-step error operator and set $s=L-a$. The two-step gain $G(m)=\lVert T_m^2\rVert_\infty$ satisfies

```math
G(m)=\frac{\max\{sm,b(L-m-1)\}}{a(L-b)}.
```

Moving <var>m</var> to the right increases the left contribution and decreases the right.

Let $\mathcal M$ be the set of cuts that minimize <var>G</var>. Set $D=s+b$. Division of $bL$ by <var>D</var> gives $bL=kD+r$ with $0\le r\lt D$. [Comparing adjacent cuts](References/TwoPass.md#a-direct-integer-formula) yields

```math
\begin{gathered}
\mathcal M
=\begin{cases}
\{k\}, & r\gt 0,\\[0.55em]
\{k-1,k\}, & r=0.
\end{cases}\\[0pt]{}
\end{gathered}
```

<p align="center">
  <a href="References/Figures/cuts.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/cuts-mobile.svg">
      <img src="References/Figures/cuts.svg" width="1080" alt="The dashed line marks the crossing. Rings mark the optimal integer cuts at 3 and 4 in (a) and at 1 and 2 in (b).">
    </picture>
  </a>
</p>

**Fig. 71. Two optimal cuts in each example.** In (a) moving the cut from 5 to 4 reduces the peak error from 0.25 to 0.20 at a fixed trace factor of 0.10. In (b) even the better central cut gives 1.5 times the minimum. An [independent calculation](References/check_stencil.py) checks [715 cuts](References/Figures/cuts.csv). The cut follows site <var>m</var>, the last sample retained from the left solution.

Rounding the crossing $x=b(L-1)/D$ can select the wrong cut. Compare the two neighboring admissible integers directly. In the [counterexample](References/TwoPass.md#a-counterexample-to-rounding) with $(L,a,b)=(12,6,1)$ the crossing 11/7 rounds to 2, yet $G(1)=5/33$ and $G(2)=2/11$.

The cut affects the first two-step gain. After reconstruction the [cubic identity](References/OptimalCut.lean#L306) gives every cut the same factor over each subsequent pair of updates.

<details>
<summary>Proof dependencies for the uniform-grid cut</summary>

<p align="center">
  <a href="References/Figures/cut_proof.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/cut-proof-mobile.svg">
      <img src="References/Figures/cut_proof.svg" width="1080" alt="The norm estimates and the integer comparison determine the optimal cuts. Arrows show direct proof references.">
    </picture>
  </a>
</p>

**Fig. 72. Optimal cut on a uniform grid.** The diagram includes 16 of 23 theorems and 21 direct references. [Assembly](References/OptimalCut.lean#L287) derives the operator from the two local residual equations.

</details>

[Derivation](References/TwoPass.md#where-to-join-the-reconstructed-fields) · [Diagram PDF](References/Figures/cut_proof.pdf?raw=1) · [Proof inputs](References/cut_graph.csv)

### Unequal edge resistances

Consider a chain of <var>N</var> edges with resistances $r_e\gt 0$ and exchange nodes $0\lt b\lt a\lt N$. The cumulative resistance <var>X</var><sub><var>i</var></sub> through node <var>i</var> is

```math
X_0=0,\qquad X_i=\sum_{e=0}^{i-1}r_e.
```

Total resistance is $D=X_N$, with exterior resistances $p=X_b$ and $r=D-X_a$.

For $b\le m\lt a$ the [two-step gain](References/Columns/ColumnCut.lean#L650) is

```math
G(m)=\frac{\max\{rX_m,p(D-X_{m+1})\}}{X_a(D-p)}.
```

Moving the cut by one edge changes the contribution of a single node. The two contributions coincide at $rY=p(D-Y)$, which determines the target resistance

```math
Y=\frac{pD}{p+r}=\frac{X_bX_N}{X_N-X_a+X_b}.
```

A cut is [optimal](References/Columns/ColumnCut.lean#L714) precisely when its interval contains the target.

```math
m\in\mathcal M
\quad\Longleftrightarrow\quad
X_m\le Y\le X_{m+1}.
```

Two adjacent cuts tie only when the target coincides with a node.

<p align="center">
  <a href="References/Columns/graded.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/graded-mobile.svg">
      <img src="References/Columns/graded.svg" width="1080" alt="A graded chain with the resistance target and the six exact gains">
    </picture>
  </a>
</p>

**Fig. 73. [Graded chain](References/Columns/ColumnCut.md#a-chain-with-unequal-resistances).** The target $Y=19/2$ lies between $X_4=8$ and $X_5=10$, so cut 4 uniquely minimizes the error. The uniform-grid rule gives cuts 5 and 6. Their errors exceed the minimum by 11.1% and 33.3%, respectively. <var>X</var> measures cumulative resistance along the chain.

<a id="straight-cuts-on-a-finite-grid"></a>

### Straight cuts in two dimensions

Let <var>c</var><sub><var>i</var></sub> be the column of node <var>i</var> on a nonempty finite grid. The left map <var>P</var> reads only column <var>a</var> and the right map <var>Q</var> only column <var>b</var>, with $b\lt a$.

A cut $b\le m\lt a$ retains the left solution through column <var>m</var> and the right solution thereafter.

Fix a reference field <var>z</var> and a nonempty box of initial fields $\ell\le u\le h$ in the componentwise order. For either composition <var>F</var> the worst deviation of $F_i(u)$ at node <var>i</var> is

```math
E_i(F)=\sup_{\ell\le u\le h}\bigl|F_i(u)-z_i\bigr|.
```

Two parallel updates give left and right errors

```math
\begin{gathered}
L_i = E_i(P\circ Q),\\[8pt]
R_i = E_i(Q\circ P).\\[0pt]{}
\end{gathered}
```

Assume both suprema are finite at every node. Let <var>A</var><sub><var>i</var></sub> be the largest left error through column <var>c</var><sub><var>i</var></sub>.

```math
A_i=\max_{j:\,c_j\le c_i}L_j.
```

Mark column $c_i\lt a$ if at least one of its nodes satisfies $R_i\gt A_i$. Let $\mathcal C$ be the set of marked columns.

A [straight cut](References/Columns/ColumnCut.lean#L532) minimizing peak error is

```math
m^\star=\max\bigl(\{b\}\cup\mathcal C\bigr).
```

If no marked column lies beyond <var>b</var>, the rule selects <var>b</var>.

<p align="center">
  <a href="References/Columns/straight.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/straight-mobile.svg">
      <img src="References/Columns/straight.svg" width="1080" alt="Same scale for the straight and row-dependent reconstructions, with exchange columns in blue">
    </picture>
  </a>
</p>

**Fig. 74. Straight and row-dependent cuts.** On the heterogeneous $15\times9$ grid, <var>i</var> and <var>j</var> index columns and rows. Both panels show the absolute two-step error divided by the input radius. At unit radius the optimal straight cut follows column 9.

[Row-dependent cuts](References/Columns/ColumnCut.lean#L555) lower the peak error from 0.05520 to 0.04683 (15.17%). The comparison assigns no cost to added boundary length. [Independent calculations](References/Columns/matrix.py) reproduce the cuts and [ten straight-cut gains](References/Columns/limits.svg).

<a id="how-far-must-the-cut-move-between-rows"></a>

<a id="bounds-on-the-shift-between-adjacent-rows"></a>

### Shifts between adjacent rows

Allowing the cut to shift by one column per row reduces the optimal two-step gain from 0.05520 to 0.05322. Allowing two columns recovers the unrestricted minimum of 0.04683.

<p align="center">
  <a href="References/Columns/movement.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/movement-mobile.svg">
      <img src="References/Columns/movement.svg" width="1080" alt="Minimum linear gain for three step allowances and smallest allowance attaining the independent-row optimum at eleven input radii">
    </picture>
  </a>
</p>

**Fig. 75. Limits on cut movement.** Panel (a) gives the peak two-step gain as the permitted shift between adjacent rows increases. For the cubic reaction in (b), each point gives the smallest shift limit that preserves optimality at input radius <var>t</var>.

[Rational checks](References/Columns/movement.py) compare the formula with the path calculation at both endpoints of [120 gain intervals](References/Columns/movement.csv).

Let <var>t</var><sub><var>p</var></sub> be the last column retained on the left in row <var>p</var>. A shift limit <var>s</var> requires $b\le t_p\lt a$ and $|t_p-t_q|\le s|p-q|$.

If the right error at node <var>i</var> exceeds <var>v</var>, the cut in row <var>r</var><sub><var>i</var></sub> must reach column <var>c</var><sub><var>i</var></sub>. In row <var>q</var> the [smallest candidate cut](References/Columns/ColumnCut.lean#L827) is

```math
t_q(v)=\max\bigl(\{b\}\cup B_q(v)\bigr),
```

where the nodes that require the left solution impose the lower bounds

```math
B_q(v)=\{c_i-s|r_i-q|:R_i\gt v\}.
```

If the candidate violates either constraint, no feasible cut exists. Incompatible pairs of sites determine the [exact optimum](References/Columns/Corridor.md) after any positive number of parallel updates.

Each subdomain solver reads only its exchange column. The schedule is fixed before the initial field is chosen. If the [site scores](References/Columns/ColumnCut.lean#L1148) have errors at most <var>ε</var>, the cut costs at most $2\varepsilon$ above the optimum. The bound is [sharp for general score tables](References/Columns/ColumnCut.lean#L1189).

<a id="evaluating-the-error-at-the-corners-of-the-box"></a>

### Extrema on an order interval

If <var>P</var> and <var>Q</var> preserve componentwise order, either composition <var>F</var> satisfies

```math
F_i(\ell)\le F_i(u)\le F_i(h).
```

Both endpoints are attainable, so the [maximum error](References/Columns/ColumnCut.lean#L177) at node <var>i</var> is

```math
E_i(F)=\max\!\{z_i-F_i(\ell),F_i(h)-z_i\}.
```

The [existence and comparison theorem](References/Columns/ColumnCut.lean#L443) specifies the assumptions on signs, grounding, continuity and boundary weights. [Signed transfer weights](References/Columns/ColumnCut.lean#L475) can invalidate the endpoint formula.

A cubic reaction acts on the first six columns.

<p align="center">
  <a href="References/Columns/reacting.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/reacting-mobile.svg">
      <img src="References/Columns/reacting.svg" width="1080" alt="Normalized full-field errors and optimal cuts for three cubic-reaction cases">
    </picture>
  </a>
</p>

**Fig. 76. Cubic reaction.** For input radii 1, 4 and 16 the optimal cuts lie just after columns 9, 10 and 11, respectively. The indices <var>i</var> and <var>j</var> denote columns and rows. The common scale gives the absolute two-step error divided by the input radius.

<details>
<summary>Optimal columns at the sampled input radii</summary>

<p align="center">
  <a href="References/Columns/amplitude.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/amplitude-mobile.svg">
      <img src="References/Columns/amplitude.svg" width="1080" alt="Gains for each candidate and the minimizing column for eleven sampled radii">
    </picture>
  </a>
</p>

**Fig. 77. Sampled radii.** [Verification](References/Columns/verify.py) uses 10,368 rational residual inequalities to determine the optimal cut at each of eleven radii. These tests locate the optima at the sampled radii only. <var>m</var> is the last column retained from the left solution and <var>t</var> the input radius.

</details>

[Derivation](References/Columns/ColumnCut.md) · [Proof map](References/Columns/proof.svg) · [Literature](References/Columns/Sources.md)

[Back to contents](#contents)

<a id="when-a-neural-operator-predicts-the-reaction"></a>

<a id="inexact-interface-solves-and-learned-reactions"></a>

## Inexact interface solves

The outward FE reactions $r_N(x)$ and $r_D(x)$ at displacement <var>x</var> include applied loads. The equilibrium condition is $r(x)=r_N(x)+r_D(x)=0$.

Replacing <var>r</var><sub><var>D</var></sub> by $\widehat r_D$ introduces a reaction error $\delta(x)=\widehat r_D(x)-r_D(x)$.

For symmetric positive definite receiving stiffness <var>N</var> and nonzero relaxation <var>ω</var>, the [update](DDM/Interface.lean#L43) is

```math
x^+=x-\omega N^{-1}\bigl(r(x)+\delta(x)\bigr).
```

Invertibility of <var>N</var> gives the [fixed-point condition](DDM/Interface.lean#L46)

```math
x^+=x \quad\Longleftrightarrow\quad r(x)=-\delta(x).
```

A predicted reaction can conceal a force imbalance. The [solver](docs/Results.md#learned-reactions-on-the-poisson-mesh) compares the predicted and FE reactions at the same displacement. In the dual norm defined by $\lVert v\rVert_{N^{-1}}^2=v^\top N^{-1}v$, acceptance requires

```math
\lVert\delta(x)\rVert_{N^{-1}}
\le\eta\,\lVert r(x)+\delta(x)\rVert_{N^{-1}}.
```

If the test fails, the solver uses the FE reaction. Let $D\succeq0$ be the stiffness of the subdomain whose reaction is predicted. Assume $N+D\preceq\Lambda N$ with $\Lambda\ge1$.

With this fallback and $\eta\ge0$, the [iteration converges in energy](DDM/MatrixEnergy.lean#L199) to the unique equilibrium for **any** sequence of predictions provided that

```math
0\lt \omega\Lambda\lt 2(1-\eta).
```

In the Poisson test, both acceptance and the [nodal stopping bound](#learned-and-exact-reactions-on-the-same-mesh) require FE evaluation.

<a id="a-sharp-bound-for-a-linear-interface-step"></a>

### Gain of a linear step

Here <var>T</var> denotes the exact Dirichlet–Neumann error map and <var>M</var> the relaxed exterior compliance. Replacing the interior stiffness <var>K</var> by <var>N</var> gives the error map $T+M(K-N)$.

Assume a common fixed point, Euclidean gain bounds <var>ρ</var> and <var>η</var> on <var>T</var> and <var>M</var>, and a measured block $W'$ satisfying $\lVert(K-N)W'\rVert_F\le\varepsilon$.

For $\rho\ge0$ and positive $\eta,\varepsilon,\tau$, allow <var>T</var>, <var>M</var> and $A=K-N$ to vary independently within the stated bounds. The [gain](References/Interfaces/DualPrimal.lean#L17744) is at most $\rho+\tau$ for every admissible loss and operator triple if and only if

```math
D\ge\left(\frac{\eta\varepsilon}{\tau}\right)^2.
```

In the [six-mode example](References/Interfaces/LinearStep.md) both stiffness matrices are identities and the relaxation factor is 1/4. Optimizing the weakest direction gives $D=1/165$ and the sharp uniform bound

```math
q(\varepsilon)=\frac12+\frac{\sqrt{165}}4\varepsilon.
```

<p align="center">
  <a href="References/Interfaces/step.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/step-mobile.svg">
      <img src="References/Interfaces/step.svg" width="1080" alt="The uniform gain reaches one at a probe error of 0.1557. After twelve steps the relative error is 1/4096 with exact reactions, 0.0940 at probe error 0.10 and 1.7139 at probe error 0.17.">
    </picture>
  </a>
</p>

**Fig. 78. Sharpness under a prescribed error.** With the first probe attenuated, the gain reaches one at $\varepsilon=2/\sqrt{165}$. Starting along the first axis gives twelve-step relative errors of 0.0940 at $\varepsilon=0.10$ and 1.7139 at $\varepsilon=0.17$. Panel (b) uses a logarithmic vertical scale. <var>k</var> counts updates.

Both examples impose a [rank-one discrepancy](References/Interfaces/DualPrimal.lean#L17828) and use an indefinite reaction. The [260 rows](References/Interfaces/step.csv) are independent of the trained models.

<a id="positive-semidefinite-reactions"></a>

### Semidefinite reactions

For symmetric positive semidefinite <var>N</var> in this example, set $c=\sqrt{165} \varepsilon$. The [sharp gain](References/Interfaces/LinearStep.md#positive-semidefinite-reactions) becomes

```math
\begin{gathered}
\Psi(c)=
\begin{cases}
\dfrac{1}{2}+\dfrac{c}{4}, & 0\le c\le 1,\\[8pt]
\dfrac{3}{4}, & 1 \lt c\le 5,\\[8pt]
\dfrac{c}{4}-\dfrac{1}{2}, & c\gt 5.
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

**Fig. 79. Effect of symmetry.** At weight 1/4, symmetry and positive semidefiniteness triple the [error threshold](References/Interfaces/DualPrimal.lean#L18183). The horizontal axis and legend in (a) give <var>c</var>. The gain reaches one at $c=2$ (dashed) and $c=6$ (solid). <var>k</var> counts updates.

In (b) the signed first component starts at one with multipliers 3/4, −3/4, −1 and −17/16. Only odd steps distinguish the first two trajectories. The [table](References/Interfaces/passive.csv) includes the initial state and twelve updates.

</details>

The [optimal common weight](References/Interfaces/DualPrimal.lean#L18445) is $2/(4+c-\min(c,1))$. At $c=6$ reducing the weight from 1/4 to 2/9 lowers the [gain](References/Interfaces/DualPrimal.lean#L18464) from one to 7/9. A [nonsymmetric example](References/Interfaces/LinearStep.md#the-role-of-reciprocity) shows why nonnegative work alone gives a weaker guarantee.

<a id="optimal-trace-score-at-the-minimax-gain"></a>

### Trace score at minimax gain

Fix $\omega=1/4$ and let $F(d)$ be the [best trace score](References/Interfaces/Corners.md#five-corners-in-six-dimensions) subject to a directional floor <var>d</var>. For normalized squared allowance $z=165\varepsilon^2/25\gt 0$, the [best score](References/Interfaces/LinearStep.md#optimal-trace-score-at-the-minimax-gain) among minimax six-probe designs is $F(d_{\mathrm{req}})$, where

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

**Fig. 80. [Trace score](References/Interfaces/DualPrimal.lean#L18283).** At $z=1/25$ the minimax gain levels off and the required floor in (a) drops. In (b) the loss relative to $F(0)$ falls from 0.25004% to zero, remains zero through $z=264/265$ and then rises continuously to 0.25004% at $z=1$. The [data](References/Interfaces/allowance.csv) resolve both sides of the jump.

</details>

<a id="a-sharp-threshold-without-symmetry"></a>

### Nonsymmetric reactions

For a real planar discrepancy <var>A</var> assume $x^\top(I-A)x\ge 0$ for every <var>x</var>. Give the second column weight $g\ge1$ in the squared cost $c^2=\lVert Ae_1\rVert_2^2+g\lVert Ae_2\rVert_2^2$.

The [least cost](References/Interfaces/Oblique.md) at which the Euclidean operator norm of $(2I+A)/4$ reaches one depends on the unique nonnegative root <var>r</var>.

```math
\begin{gathered}
g r(2+r)^3 = 8(r+4),\\[8pt]
a = 2+\frac{4}{2+r},\\[8pt]
c_{\min}(g)^2 = a^2+g r^2.\\[0pt]{}
\end{gathered}
```

The columns of the [minimizer](References/Interfaces/Oblique.md#unique-minimum-and-equality) have lengths $a,r$. With equal weights, a [matrix at this threshold](References/Interfaces/Oblique.md#one-step-and-many-steps) reduces every error norm by a factor of four in four steps.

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

**Fig. 81. Critical cost.** Panel (a) uses a logarithmic axis for <var>g</var>. At $g=25$ the threshold is about 3.93191. In (b) the squared cost along the unit-gain curve reaches its minimum at $b\approx0.13583$, where it equals 15.45989. <var>g</var> weights the second column in the measurement cost.

Using only the first column gives $b=0$ and a squared cost of 16. The [table](References/Interfaces/oblique.csv) gives rational bounds and exact samples.

</details>

[Back to contents](#contents)

<a id="one-step-and-spectral-stability"></a>

### Gain and spectral stability

Under the same planar constraint, $c_{\mathrm{spec}}$ is the [least cost](References/Interfaces/Spectral.md) for a fixed $T=(2I+A)/4$ to reach unit spectral radius.

```math
\begin{gathered}
c_{\mathrm{spec}}(g)=
\begin{cases}
\sqrt{8(1+g)} & 1\le g\le 7/2,\\[8pt]
6 & g\gt 7/2.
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

**Fig. 82. Modes at the stability limit.** The <var>g</var> axis in (a) is logarithmic. Below $g=7/2$ a conjugate pair on the unit circle attains the threshold. Above it the minimizing matrix has eigenvalue −1. <var>g</var> weights the second column and <var>k</var> counts steps.

In (b), for $g=1$, vertical ticks show successive halvings of $\lVert T^k\rVert_2$. At cost $\sqrt{12}$ the [norm example](References/Interfaces/Oblique.md#one-step-and-many-steps) satisfies $T^4=-I/4$. A rotation of cost 4 preserves norms. The [data](References/Interfaces/spectral.csv) cover 141 weights and powers zero through twelve.

For $0\lt \omega\le1/2$ set $T_\omega=(1-2\omega)I+\omega A$. Given $c\ge0$, every fixed admissible <var>A</var> costing at most <var>c</var> satisfies $\rho(T_\omega)\lt 1$ [exactly when](References/Interfaces/Spectral.md)

```math
\omega(c+2)\lt 2,\qquad \omega c^2\lt 2(1+g).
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

**Fig. 83. Relaxation limits.** In (a) the upper limit on stable relaxation weights [is attained](References/Interfaces/spectral_cap.csv) only on the initial plateau. At $c=4$, equal weights require $\omega\lt 1/4$, while $g=25$ permits $\omega\lt 1/3$.

On the log–log axes in (b), each weight follows the solid curve up to its marked cost and the corresponding broken curve thereafter.

</details>

Set $t=1/\omega-2$. The [least squared cost for unit gain](References/Interfaces/Spectral.md#strict-separation) is

```math
\begin{gathered}
m_t(g)=\left(2+\frac{2t}{2+r}\right)^2+gr^2,\\[8pt]
gr(2+r)^3=4t(2+r+t),\quad r\ge0.\\[0pt]{}
\end{gathered}
```

The [spectral threshold](References/Interfaces/Spectral.md#two-distinct-failures) has squared cost

```math
\begin{gathered}
s_t(g)=\min\{s_{-},s_{\mathrm{rot}}\},\\[8pt]
s_{-}=(2t+2)^2,\\[8pt]
s_{\mathrm{rot}}=(2t+4)(1+g).\\[0pt]{}
\end{gathered}
```

The unit-gain threshold lies below the spectral threshold for every $\omega\lt 1/2$ in this range. At $\omega=1/2$ the two coincide at $c=2$.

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

**Fig. 84. [Spectral stability without guaranteed one-step contraction](References/Interfaces/Spectral.md#strict-separation).** Both panels plot cost <var>c</var> on a logarithmic scale against the relaxation factor <var>ω</var>. The shaded interval includes $c=\sqrt{m_t(g)}$ (solid) and excludes $c=\sqrt{s_t(g)}$ (dashed). Where the curves meet, the two tests have the same threshold at that <var>ω</var>.

At $\omega=1/4$ the thresholds are $\sqrt{12}$ and 4 for equal weights. They are approximately 3.93191 and exactly 6 for $g=25$. The diamond marks 2 at $\omega=1/2$.

</details>

<a id="changing-the-reaction-between-exchanges"></a>

### Varying reactions

All updates share an equilibrium. The two reactions $I-A_j$ and <var>I</var> do nonnegative work. In orthonormal coordinates each <var>A</var><sub><var>j</var></sub> has squared Frobenius norm at most <var>B</var>. With fixed relaxation $0\lt \omega\le1/2$ the error satisfies

```math
t=\omega^{-1}-2,\quad
x_{j+1}=\frac{tI+A_j}{t+2}\,x_j.
```

For relaxation by a quarter step, set $b=\sqrt5-1$ and alternate the following matrix with its transpose.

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

**Fig. 85. [Two-step return](References/Interfaces/Exchange.md#a-two-step-return).** The first update exchanges the components of the unit vector along $(2+b,b)^\top$. The transpose restores them. Repeating the first update alone multiplies norms by 1/4 every four steps. <var>k</var> counts exchanges, <var>ω</var> is the relaxation factor and <var>B</var> the squared cost.

Each fixed update remains spectrally stable throughout the shaded band $12\le B\lt 16$ in (b).

Under arbitrary switching the [maximum norm ratio](References/Interfaces/Exchange.md#the-sharp-gain-at-every-horizon) after <var>m</var> exchanges is <var>L</var><sup><var>m</var></sup>. Set $R=\sqrt{4t(t+1)+B}$. In a real inner product space of finite dimension at least two,

```math
\begin{gathered}
(t+2)L=
\begin{cases}
t+\sqrt B, & B\le1,\\[8pt]
R-t, & B\gt 1.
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

**Fig. 86. Decay under switching.** Uniform exponential decay holds if and only if $B\lt 4(t+1)$. For $\omega=1/4$ the [largest norm ratios after twelve exchanges](References/Interfaces/exchange-envelope.csv) are approximately 0.341, 1 and 2.550 at budgets 8, 12 and 16, respectively. The vertical axis in (b) is logarithmic. <var>B</var> is the measurement budget per exchange and <var>k</var> the number of exchanges.

</details>

<a id="optimal-relaxation-for-changing-reactions"></a>

### Optimal fixed relaxation

The same [constant relaxation](References/Interfaces/Exchange.md#optimal-constant-relaxation) uniquely minimizes worst-case growth for every positive number of exchanges. Set $B_0=6-2\sqrt5$ and, for $B\gt B_0$, $s=\sqrt{(B-1)/(B+4)}$. Then

```math
\begin{gathered}
\omega_{\ast}(B)=
\begin{cases}
\dfrac12, & B\le B_0,\\[10pt]
\dfrac{6-4s}{B+8}, & B\gt B_0.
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

**Fig. 87. Optimal step at a fixed budget.** At $B=12$ the [optimum](References/Interfaces/optimal-exchange.csv) $(6-\sqrt{11})/20\approx0.13417$ reduces the worst one-step gain from 1 to about 0.92665. After twelve exchanges the worst ratio is 0.40086. Bias at the common fixed point adds a forcing term. <var>B</var> is the measurement budget and <var>ω</var> the relaxation factor.

</details>

<a id="stability-under-weighted-measurements"></a>

### Weighted measurements

Let $t=1/\omega-2\ge0$. The linear discrepancy <var>A</var><sub><var>j</var></sub> may change at every exchange. Require nonnegative work of $I-A_j$ and a common equilibrium. In a fixed orthonormal basis give one direction weight one and every other direction weight at least <var>g</var>.

Set $s=(t+2)(2t+1)$. Subject to the budget $\sum_i q_i\lVert A_j e_i\rVert^2\le B$, [uniform exponential decay](References/Interfaces/Switching.md) in any finite-dimensional real space of dimension at least two holds if and only if $B\lt B_{\rm crit}$ under the following parameter restrictions.

```math
B_{\rm crit}=(2t+2)^2,\qquad g\ge s^2.
```

The condition on <var>g</var> suffices for this threshold. For $1\le g\lt (t+1)^2$, [two reflected matrices](References/Interfaces/Switching.md#a-necessary-weight-in-the-plane) can restore a nonzero error in two exchanges below this budget. A [product bound](References/Interfaces/Switching.md#changes-of-measurement-basis-and-relaxation) also permits changes in the measured axes, budgets and relaxation factors.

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

**Fig. 88. [Weighted exchanges](References/Interfaces/weighted-switch.csv).** At $t=2$ the critical budget in (a) is 36 for $g\ge400$. The necessary weight is at least 9. <var>t</var> is the shift in relaxation and <var>k</var> the exchange count. The norm in (b) is squared and normalized.

In (b), with $g=400$ and $B=25$, the first exchange multiplies the squared Euclidean error by 17/16 and reduces the weighted energy to 9/80 of its initial value.

</details>

<a id="critical-measurement-weight"></a>

### Critical weight

The [finite-product criterion](References/Interfaces/Coupling/Weights.md) gives an exact threshold between the necessary and sufficient weight bounds. Set $M=2t+2$ and let <var>z</var> denote the unit-cost direction.

Write $H(A)=\lVert Az\rVert^2$ for the squared response along that direction and $D(A)$ for the sum of the remaining squared column norms weighted by their fixed baseline prices. The total cost is $H(A)+gD(A)$.

For a list <var>W</var> of admissible discrepancies satisfying $H(A)\lt M^2$, let <var>P</var><sub><var>W</var></sub> denote the ordered product of the updates $(tI+A)/(t+2)$. Retain only lists with $\lvert\langle z,P_Wz\rangle\rvert\gt 1$. Define

```math
\begin{gathered}
p(W)=\min_{\substack{A\in W\\D(A)\gt 0}}
\frac{M^2-H(A)}{D(A)},\\[8pt]
g_{\ast}=\sup\big(\{1\}\cup\{p(W)\}\big).\\[0pt]{}
\end{gathered}
```

Uniform exponential decay under arbitrary switching at **every** fixed budget $0\le B\lt M^2$ holds if and only if $g\ge g_{\ast}$. The criterion allows products of any finite length.

At $t=2$ with minimum transverse price one, the critical multiplier lies in $(12.570137,12.570138]$. The least multiplier that certifies decay with the axial quadratic energy lies in $(12.980696,12.980697]$.

<p align="center">
  <a href="References/Interfaces/Coupling/figures/coupling.pdf#page=26" title="Open vector plate 26">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="References/Interfaces/Coupling/figures/weights-mobile.svg">
      <img src="References/Interfaces/Coupling/figures/weights.svg" width="1080" alt="Stability and a common quadratic bound. Stability needs less weight at shift two. Both multipliers have the same leading cubic term.">
    </picture>
  </a>
</p>

**Fig. 89. Stability and the quadratic energy bound.** For fixed minimum price <var>m</var>, both thresholds divided by <var>t</var><sup>3</sup> tend to $1/(4m)$. Panel (a) varies the minimum transverse price at $t=2$. Panel (b) fixes $m=1$ and divides each multiplier by the cube of the step shift. The shaded estimates apply for $t\ge18$. [Proof and dimension reduction](References/Interfaces/Coupling/Weights.md#reduction-to-three-coordinates)

[Back to contents](#contents)

<a id="relaxation-with-varying-budgets"></a>

### Varying budgets

For separate isotropic budgets <var>B</var><sub><var>j</var></sub>, set $v_B=\omega_{\ast}(B)$ and let <var>G</var><sub><var>B</var></sub> denote the associated worst one-step gain. Even a policy <var>π</var> that observes the current matrix before selecting a weight cannot improve the worst-case ratio of the [prescribed schedule](References/Interfaces/Vary.md). For $u_0\ne0$,

```math
\min_\pi\sup_{A_0,\ldots,A_{n-1}}
\frac{\lVert u_n\rVert}{\lVert u_0\rVert}
=\prod_{j=0}^{n-1}G_{B_j}.
```

For each nonzero input, one admissible matrix forces an excess squared gain of at least $c_B(r-v_B)^2$ for every choice $0\lt r\le1/2$. The [largest such coefficient](References/Interfaces/Vary.md#sharp-quadratic-loss) is $c_B=(1-G_B^2)/v_B^2$.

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

**Fig. 90. [Alternating budgets](References/Interfaces/varied-exchanges.csv).** Six pairs of budgets 1 and 16 in (a) give final ratios of 1 at a half step, 0.28422 at a quarter step and 0.01101 with optimal weights. <var>k</var> counts exchanges and <var>r</var> is the relaxation weight.

In (b) the example at $B=16$ attains $c_{16}=8\sqrt3-4$. The dashed curve uses coefficient one.

</details>

<a id="completing-a-dissipative-matrix"></a>

### Dissipative completion

Among matrices with first column $(1,3)^\top$ and nonnegative work, the [minimum squared Frobenius norm](References/Interfaces/Completion.md) is 12, including for complex matrices. The expression in the [2021 preprint, equation (3.16)](References/Interfaces/ScalingSources.md#minimum-norm-with-one-prescribed-column) gives 19 for these data.

The admissible second columns $(-1,1)^\top$ and $(-3,0)^\top$ give squared norms of 12 and 19, respectively.

```math
\begin{gathered}
M=\begin{pmatrix}1&u\\[8pt]3&v\end{pmatrix},\\[8pt]
\lVert M\rVert_F^2=10+u^2+v^2
\quad (u,v\in\mathbb{R}).\\[0pt]{}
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

**Fig. 91. Feasible second columns.** In (a) the admissible real columns satisfy $4v\ge(u+3)^2$. The circle $u^2+v^2=2$ touches the boundary at $(-1,1)$. The variable second column has upper entry <var>u</var> and lower entry <var>v</var>.

In (b) the [minimum for each fixed upper entry](References/Interfaces/completion.csv) lies on this boundary. The square at $(-3,0)$ gives a squared norm of 19. The dot marks the unique minimum of 12.

</details>

For a real first column $(a,b)^\top$ with $a\gt 0$ write $b=a(r^3+2r)$. The [unique optimal column](References/Interfaces/Completion.md#an-arbitrary-real-first-column-with-positive-leading-entry) is $(-ar^3,ar^2)^\top$. The squared norm from the quoted formula exceeds the minimum by $a^2(3r^4+4r^2)$. The later analysis of Gillis and Sicilia also implies the real minimum.

<a id="cancellation-in-nested-iterations"></a>

### Cancellation of errors

For $F(x)=x/2$ and $S(y)=-y/2$, the unperturbed composition fixes zero. Adding one to the inner output and <var>δ</var> to the outer output gives

```math
\begin{aligned}
x_{m+1}&=S(F(x_m)+1)+\delta\\[8pt]
&=-\frac{x_m}{4}+\delta-\frac{1}{2},\\[8pt]
x_\infty&=\frac{4}{5}\left(\delta-\frac{1}{2}\right).\\[0pt]{}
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

**Fig. 92. Cancellation of persistent errors.** In (a) every run starts at $x_0=1$. The outer map sends the inner perturbation to −1/2. For $\delta=1/2$ every iterate agrees with the unperturbed trajectory. The abscissa <var>k</var> counts iterations in (a).

Panel (b) shows the signed limit (solid) and its absolute upper bound $4(\delta+1/2)/3$ (dashed) for $0\le\delta\le1$. At cancellation, bound (17) equals 4/3.

The [counterexample](References/Interfaces/DualPrimal.lean#L18643) concerns the necessity of separate error decay along individual runs in [Birken’s preprint, v2, Theorem 4](References/Interfaces/NestedErrors.md#the-pointwise-converse). The [data](References/Interfaces/nested.csv) cover 41 outer errors.

</details>

For a contractive composition, a convergent run reaches the correct limit if and only if the [signed full-step error](References/Interfaces/DualPrimal.lean#L18553) tends to zero.

Consider [two convergent runs](References/Interfaces/NestedErrors.md#two-trajectories-with-opposite-outer-errors) with identical inner errors and opposite outer errors. If the outer map has a Lipschitz inverse on its range, both limits are exact if and only if both errors tend to zero.

<a id="newton-steps-on-the-full-and-reduced-systems"></a>

### Full and reduced Newton steps

Let <var>R</var> be a bounded linear restriction. Suppose the differentiable full and reduced residuals <var>F</var> and <var>G</var> satisfy $R\circ F=G\circ R$ globally. The [chain rule](References/RestrictedNewton.lean#L39) gives $RF'(u)=G'(Ru)R$.

If the initial traces agree, the Newton solves are exact and the reduced derivative is injective at every iterate, the [traces remain equal](References/RestrictedNewton.lean#L56).

For inexact solves start at $v=Ru$ with relative tolerance $\eta\ge0$. Bound each linear residual norm by <var>η</var> times the corresponding nonlinear residual norm.

Assume $\lVert G'(v)w\rVert\ge\beta\lVert w\rVert$ for every <var>w</var>, with $`\beta\gt 0`$. Then the [trace discrepancy after one step](References/NewtonBudget.lean#L17) satisfies

```math
\lVert v^+-Ru^+\rVert
\le \frac{2\eta\lVert R\rVert\lVert F(u)\rVert}{\beta}.
```

The [factor two is sharp](References/NewtonBudget.lean#L40). Errors in a learned approximation of the reduced residual and its derivative contribute [two additional terms](References/NewtonDefect.lean#L23).

<p align="center">
  <a href="References/Figures/newton.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/newton-mobile.svg">
      <img src="References/Figures/newton.svg" width="1080" alt="Two residuals equal one at zero but have distinct roots. Equal relative solver tolerances also permit different updates.">
    </picture>
  </a>
</p>

**Fig. 93. Newton corrections.** In (a), $F(x)=1+x$ and $G(x)=1+2x$ coincide at zero but have different slopes. One exact step from zero gives −1 and −1/2, respectively. <var>x</var> denotes the current state and <var>η</var> the relative tolerance of the linear solve.

With unit slopes in [panel (b)](References/Figures/README.md#starting-at-the-same-trace), opposite linear residuals at the tolerance limit attain the bound. Equal residuals give identical updates.

<a id="robin-transmission-and-directional-sampling"></a>

### Robin data and mode sampling

Consider two independent modes with impedances $t_1=1$ and $t_2=16$. Both passes use the same positive parameter <var>p</var>. The additive perturbation has Lipschitz constant at most $\varepsilon_i\ge0$ on mode <var>i</var>. The sharp Lipschitz constant for a round trip is

```math
Q(p)=\max_{i=1,2}
\left(\left|\frac{p-t_i}{p+t_i}\right|+\varepsilon_i\right)^2.
```

<p align="center">
  <a href="References/Figures/transmission.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/transmission-mobile.svg">
      <img src="References/Figures/transmission.svg" width="1080" alt="Exact reflection curves have their best common parameter at four. With a defect on impedance one the optimum is two and the original choice can amplify errors.">
    </picture>
  </a>
</p>

**Fig. 94. Exact and perturbed Robin reflections.** With exact reflections the minimum is 9/25 at $p=4$. With $\varepsilon_1=4/9$ and $\varepsilon_2=0$ the same parameter permits amplification by $(47/45)^2$. The new minimum is 49/81 at $p=2$. Both panels vary the Robin parameter <var>p</var>.

The [finite-band calculation](References/RobinBand.md) and [admissible parameter intervals](References/ModeBudget.md) apply to prescribed, uncoupled modes.

<details>
<summary>Robin transmission with equal and unequal spectra</summary>

<p align="center">
  <a href="References/Figures/unpaired.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/unpaired-mobile.svg">
      <img src="References/Figures/unpaired.svg" width="1080" alt="Aligned modes give the best parameter at four. Replacing the second pair by one and sixteen moves the minimum to 8.5 and makes four unstable.">
    </picture>
  </a>
</p>

**Fig. 95. Different impedance ranges.** For [one Robin–Neumann exchange](References/UnpairedRobin.md) over independent ranges $f\ge1$ and $1\le g\le16$, the worst value of $`|p-g|/(p+f)`$ is minimized at $p=8.5$ with factor 15/19. At $p=4$, the pair $(f,g)=(1,16)$ gives 2.4. The abscissa is the common Robin parameter <var>p</var>.

</details>

To estimate asymptotic growth of a fixed linear map with [random probes](References/PowerTests.md), first choose a sufficiently long horizon, then increase the sample size. Uniform bounds over all bounded linear maps on a real Hilbert space require [directional coverage](References/ProbeCoverage.md).

If each unit vector has absolute inner product at least $c\gt 0$ with some unit probe <var>x</var><sub><var>j</var></sub>, then

```math
\lVert A\rVert\le\frac{\max_j \lVert A x_j\rVert}{c}.
```

<details>
<summary>A nonnormal map and a rotating rank-one map</summary>

<p align="center">
  <a href="References/Figures/sampling.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="docs/figures/sampling-mobile.svg">
      <img src="References/Figures/sampling.svg" width="1080" alt="The power estimates approach 0.6. Two coordinate probes underestimate the norm most strongly near 45 degrees.">
    </picture>
  </a>
</p>

**Fig. 96. Transient growth and directional coverage.** In (a), as the horizon <var>K</var> increases, transient amplification gives way to an asymptotic factor of 0.6. <var>K</var> is the largest power tested and <var>θ</var> is the projection angle in degrees.

In [panel (b)](References/Figures/README.md#long-run-growth-and-a-finite-test) the larger of the two gains at 45 degrees rounds to 0.849. Applying the coverage factor $c=1/\sqrt{2}$ to the unrounded gain recovers the norm 1.2. The uniform inequality also implies coverage.

</details>

[All 18 panels and data](References/Figures/README.md) · [Vector PDF](References/Figures/examples.pdf?raw=1) · [Source editions](References/EditionNotes.md) · [Proof register](References/Companions.md)

<a id="reconstruction-from-a-limited-number-of-reactions"></a>

### Recovery from reactions

Consider $Ax=f$ on a finite-dimensional real space <var>V</var>. The load <var>f</var> and the symmetric positive definite matrix <var>B</var> are known. The unknown symmetric matrix <var>A</var> satisfies $B\preceq A\preceq q^2 B$ for $q\gt 1$.

A deterministic algorithm may choose each query using the previous responses. A query at <var>x</var> returns $Ax$ exactly. Set $t=(q-1)/(q+1)$. The initial compliance interval has width

```math
\Delta_0=(1-q^{-2})f^\top B^{-1}f.
```

After <var>n</var> queries the following minimax bounds are sharp and attainable in the indicated dimensions $d=\dim V$.

| Quantity and dimension | Sharp bound |
|---|---:|
| [Compliance width](Supplements/Probes/GameOptimal.lean#L59) for $f^\top A^{-1}f$ <br> $d\ge 2n+1$ | $t^{2n}\Delta_0$ |
| [Squared energy error](Supplements/Probes/GameEnergy.lean#L99) <br> $d\ge 2n+2$ | $t^{2n+1}\Delta_0$ |

For $q=2$, $t=1/3$. Under the first dimension bound, one optimal query leaves one ninth of the initial worst-case width.

The squared energy error of a reconstruction <var>y</var> is $(y-A^{-1}f)^\top A(y-A^{-1}f)$. The cost counts only queries to the unknown operator. Solves with known matrices are free.

The [heavy-ball construction](Supplements/Probes/Momentum.md) uses a particular starting pair. Restricting the material coefficients can simplify identification.

[Derivation and example](Supplements/Probes/Adaptive.md) · [Source comparisons](Supplements/Probes/Sources.md) · [Limits on priority claims](Supplements/Probes/Sources.md#source-status-and-priority)

[Back to contents](#contents)

## Numerical experiments

All methods start from zero interface data on the [Poisson mesh](docs/Proofs.md#one-poisson-problem-on-a-common-mesh) of 4,096 linear triangles. The stopping test requires a maximum absolute nodal difference of at most 10<sup>−8</sup> from the global FE solution.

<p align="center">
  <a href="docs/figures/poisson-figures.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/png" srcset="docs/figures/comparison-mobile.png">
      <img src="docs/figures/comparison.png" width="1080" alt="Global FE solution, reconstructed solution and absolute error for overlapping Schwarz, Dirichlet–Neumann and Robin–Robin on the same mesh.">
    </picture>
  </a>
</p>

**Fig. 97. Poisson solutions.** The solutions share one color scale. Panels (c), (f) and (i) interpolate the absolute nodal errors, with tick spacing given in multiples of 10<sup>−9</sup>. Schwarz, Dirichlet–Neumann and Robin–Robin reach tolerance in 24, 27 and 11 sweeps, respectively. The field scale gives <var>u</var> directly. Multiply the error readings by 10<sup>−9</sup> to recover the absolute difference.

Adding [vertical mode 15](docs/Proofs.md#dependence-of-sweep-counts-on-the-test-problem) at fixed impedance changes only the Robin–Robin count, which rises to 61. The cost per sweep depends on the method.

[Eight figures with captions](docs/figures/poisson-figures.pdf?raw=1) · [Local fields and reconstruction](docs/figures/schwarz.png) · [Convergence histories](docs/figures/rates.png) · [Sweep records](docs/figures/poisson.csv)

<a id="learned-and-exact-reactions-on-the-same-mesh"></a>

<a id="learned-and-exact-reactions"></a>

### Learned and FE reactions

A DeepONet trained with seed 617 predicts the homogeneous left reaction from 31 interface displacements. Both runs use the exact load term and the same mesh, relaxation factor and right subdomain solver.

Method (a) accepts every prediction. Method (b) applies the [FE fallback criterion](#inexact-interface-solves-and-learned-reactions) with $\eta=1/4$.

<p align="center">
  <a href="docs/figures/reaction-check.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/reaction-check-mobile.svg">
      <img src="docs/figures/reaction-check.svg" width="1080" alt="Direct prediction leaves a 5.45% force imbalance at update 27 despite a tiny displacement change. With FE fallback from update 6 the relative force imbalance falls to 1.40 times ten to the minus eight.">
    </picture>
  </a>
</p>

**Fig. 98. Step 27.** The relative increments are 6.51 × 10<sup>−9</sup> in (a) and 9.03 × 10<sup>−9</sup> in (b). Circles show the increment divided by the reference trace norm. Squares show the FE force imbalance divided by the condensed load norm. The index <var>k</var> counts completed interface updates.

The table reports maximum absolute nodal error and relative FE force imbalance at this step.

| Method | Errors at step 27 |
|---|---:|
| Exact FE | Nodal 8.05 × 10<sup>−9</sup> <br> Force 7.45 × 10<sup>−9</sup> |
| Direct | Nodal 1.33 × 10<sup>−2</sup> <br> Force 5.45 × 10<sup>−2</sup> |
| Fallback | Nodal 1.04 × 10<sup>−8</sup> <br> Force 1.40 × 10<sup>−8</sup> |

Write <var>S</var> for the interface stiffness matrix, <var>g</var> for the condensed load and $r_k=Sx_k-g$ for the residual. On this mesh the [discrete maximum principle](docs/Proofs.md#a-field-error-bound-without-a-reference-solve) places the maximum nodal error <var>E</var><sub><var>k</var></sub> on the interface when the interior solves are exact.

```math
E_k=\lVert S^{-1}r_k\rVert_\infty.
```

The precomputed inverse norm turns the residual into a stopping bound.

```math
E_k\le B_k=\lVert S^{-1}\rVert_\infty\,\lVert r_k\rVert_\infty.
```

The bound first fell below 10<sup>−8</sup> at **step 29**, after five predictions and 24 FE corrections. The bound was $B_k=8.67\times10^{-9}$ and the measured error was 2.61 × 10<sup>−9</sup>.

Without fallback, the relative force imbalance was still 5.45% at step 64.

[Vector PDF](docs/figures/reaction-check.pdf?raw=1) · [Full fields](docs/figures/trace-fields.svg) · [Decision history](docs/figures/decisions.png) · [All updates](docs/figures/matched.csv) · [Training and linear control](docs/Results.md#learned-reactions-on-the-poisson-mesh)

<details>
<summary>Nonmatching trace grids after a change in diffusivity</summary>

Five DeepONets predict the left reaction from seven displacements. Linear interpolation transfers displacements to ten nodes on the right. Its transpose transfers forces back.

All five nominal runs reached increments below 10<sup>−11</sup>. After the material change every frozen trace exceeded the squared energy error tolerance of 10<sup>−3</sup>. One exact reaction per trace certified the violation and supplied the correction data.

<p align="center">
  <a href="docs/figures/reaction-bounds.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/reaction-bounds-mobile.svg">
      <img src="docs/figures/reaction-bounds.svg" width="1080" alt="For all five seeds the original error interval lies above tolerance and the corrected upper bound lies below it. A separate experiment tracks the compliance interval.">
    </picture>
  </a>
</p>

**Fig. 99. Nonmatching grids.** Offset symbols in (a) distinguish the meshes. Panel (b) compares the predicted and corrected traces with the target for seed 617. <var>t</var> is the displacement trace at height <var>y</var>. The index <var>k</var> counts additional reaction queries.

In (c) both the trial intervals (orange) and the independent FE errors (dots) exceed the tolerance. All corrected upper bounds lie below 7.2 × 10<sup>−4</sup>.

**Compliance.** Panel (d) starts without a learned trace. The interval width (solid line) is at most $\Delta_0/9^k$ after <var>k</var> queries at weighted centers. Filled and open circles indicate rational and 90-digit arithmetic, respectively.

[Vector PDF](docs/figures/reaction-bounds.pdf?raw=1) · [Problem, training and checks](Experiments/ReactionBounds/README.md) · [Numerical values](Experiments/ReactionBounds/results.json)

For 16 materials and seven starting traces, the corrections share a load solve and one measured response. Each requires one further reference solve. Conditioning uses the measurement to tighten the stiffness bounds.

<p align="center">
  <a href="docs/figures/material-catalogue.pdf?raw=1">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/material-catalogue-mobile.svg">
      <img src="docs/figures/material-catalogue.svg" width="1080" alt="Seven starts on sixteen materials. The reference bound certifies three corrections. The conditioned bound certifies all 112.">
    </picture>
  </a>
</p>

**Fig. 100. Bounds on squared energy error.** The dark and white quadrants have diffusivities 2 and 1/2, respectively. Columns 617–621 use the learned traces. FE and Ref. use the nominal and scaled reference solutions. Each cell gives an upper bound in units of 10<sup>−6</sup>.

The displayed bounds round up in units of 10<sup>−6</sup>. The tolerance is 1,000 on this scale.

For material `0000` and seed 617, conditioning reduced the bound from 1,614 to 5.

Independent FE solves confirmed that 84 of 112 reference corrections met the tolerance. The bound certified only 3. All 112 conditioned corrections met the tolerance and received a certificate. The counts include both FE starts and exclude prediction cost.

[Original target](Experiments/ReactionBounds/README.md) · [All 112 cases](Visualization/catalogue.csv) · [Exact arithmetic and controls](docs/ReactionReuse.md#finite-catalogue-check) · [Mesh refinement](docs/ReactionReuse.md#under-mesh-refinement)

</details>

<a id="a-three-dimensional-tube"></a>

### Three-dimensional tube

In the [quarter-tube problem of Wang et al. (2026), Section 3.4](https://arxiv.org/html/2606.08796v2#S3.SS4), the [published DeepONet](Supplements/Refinement/README.md#network-and-finite-element-models-for-the-tube) predicts displacements in the inner subdomain. We compute strain from the displacement gradient and stress from the elastic law. The outer FE model receives the integrated traction with the opposite sign.

<p align="center">
  <a href="docs/Results.md#a-three-dimensional-tube">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="docs/figures/tube-section-mobile.svg">
      <img src="docs/figures/tube-section.svg" width="1080" alt="Tube cross sections, displacement differences and convergence histories for relaxation and IQN-ILS.">
    </picture>
  </a>
</p>

**Fig. 101. Displacement at $z=2$.** Panels (a) and (b) share the scale $10^3\lVert u\rVert_2$. Panel (c) shows $10^3\lVert u-u_{\mathrm{FE}}\rVert_2$. IQN-ILS reduces the iteration count from 118 to 24. The two solvers give the same relative trace error (2.094%) and the same relative force imbalance (23.16%) to the reported precision.

On the P2 mesh, we compare a fixed relaxation factor of 0.1 with IQN-ILS using the last eight updates. The middle column gives the update count and normalized fixed-point residual. The last column reports the relative trace error and relative FE force imbalance.

| Solver | Steps <br> Residual | Trace <br> Force |
|---|---:|---:|
| Fixed | 118 <br> 9.46 × 10<sup>−8</sup> | 2.094% <br> 23.16% |
| IQN-ILS | 24 <br> 7.13 × 10<sup>−8</sup> | 2.094% <br> 23.16% |

[Equation (27) of Wang et al.](https://arxiv.org/html/2606.08796v2#S2.E27) sums the <var>L</var><sup>2</sup> norms of the displacement increments in both subdomains. The residual in the table measures the defect of the unaccelerated map <var>T</var> relative to the norm of the tied FE trace $x_{\mathrm{FE}}$.

```math
\frac{\lVert T(x)-x\rVert_2}{\lVert x_{\mathrm{FE}}\rVert_2}.
```

The force imbalance is the norm of the summed outward FE reactions at the final trace divided by the inner reaction norm at the reference solution.

The [reference-free criterion](docs/TubeBalance.md) uses the sum of the current reaction norms as the denominator.

<details>
<summary>Nonmatching meshes and nonlinear subdomain solves</summary>

| Experiment | Result |
|---|---|
| [Seven-node interface](Supplements/Stopping/README.md) | At the increment threshold the force imbalance spans 1.34%–1.85% across ten fits. |
| [Nonmatching grids](docs/Results.md#three-strips-on-nonmatching-grids) | An inconsistent force transfer changes the trace by 2.402% under the forward load, even with exact subdomain solves. |
| [Plane strain](docs/Results.md#plane-strain-with-predicted-stresses) | With seed 17, IQN-ILS required nine updates and three FE solves on the left subdomain. |

[Suite C](docs/Results.md#nonlinear-interior-prediction) counts **local Newton calls** over 96 cases per load. At the lowest load both hybrid methods require more calls than Picard iteration. The counts exclude training and residual checks.

The baseline takes two Picard steps. Each network supplies the initial iterate for a single Picard step. The hybrid readouts include (+L) or omit (−L) a linear term. Each total covers 288 runs.

| Load | Picard | +L | −L |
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

<div align="center">

[Repository guide](docs/README.md) · [Proof index](docs/Foundations.md) · [Numerical results](docs/Results.md) · [Figure index](docs/FIGURES.md) · [Theory guide](docs/ROADMAP.md)

</div>

The Lean kernel checks the [proofs](docs/Coverage.md) for the stated [mathematical models](docs/ScientificReview.md). The [numerical experiments](docs/Results.md) and [figure checks](docs/FigureAudit.md) test the implementations separately. The [numerical enclosures](References/Interfaces/Coupling/Data.md) verify hypotheses for specific fitted coefficients.

[Classical theory](References/Classical.md) · [Schwarz (1870)](https://www.e-rara.ch/download/pdf/29398852.pdf#page=11) · [Lions (1988)](https://www.ddm.org/DD01/On_the_Schwarz_Alternating_Method._I.pdf#page=5) · [Xu (1992)](https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Xu1992.pdf#page=7) · [Xu and Zikatanov (2002)](https://geodesic.mathdoc.fr/articles/10.1090/S0894-0347-02-00398-3/) · [Toselli and Widlund (2005)](https://link.springer.com/book/10.1007/b137868)

The [nonlinear coupling study](References/Interfaces/Coupling/Reading.md) records 192 page markers across [100 PDF editions](References/Interfaces/Coupling/Sources.md). The [interface source register](References/Interfaces/ScalingSources.md) compares 203 passages from 137 PDF editions.

[Literature survey](docs/LiteratureSurvey.md) · [Edition notes](docs/LiteratureSurvey.md#editions-and-online-access) · [Claim audit](References/ClaimAudit.md) · [Historical sources](References/Archive/README.md)

<details>
<summary>Proof counts and dependencies</summary>

The [joint graph](Visualization/README.md#reading-the-graph) covers 13,676 declarations in 235 modules, including [26 root modules](docs/Foundations.md#root-modules). Its 56,686 direct references connect 803 ordered module pairs.

The [6,263 source locations](Visualization/README.md#counting-the-theorem-points) comprise 6,249 explicit theorem declarations, 13 proof-field projections and one instance.

[Explore type and proof references](Visualization/explorer.html?raw=1) · [135 step-by-step proofs](docs/Foundations.md) · [90 proof paths](Supplements/Atlas/Paths.md)

The [companion index](References/ProofIndex.md#how-to-read-the-evidence) links 287 theorems to their sources, including 120 in [finite element mechanics](docs/Mechanics.md). The search covers 3,914 entries, including [71 results on grounded patches and cuts](References/Columns/Proofs.md), [1,735 on spectra, probes and interface iterations](References/Interfaces/Proofs.md) and [1,821 on nonlinear coupling and force errors](References/Interfaces/ForceProofs.md).

</details>

[Back to contents](#contents)

<a id="reproduce-the-results"></a>

## Reproduction

<a id="lean-and-the-proof-graph"></a>

The project uses [Lean 4.36.0](lean-toolchain), [Mathlib fc4f59e](lake-manifest.json), [elan](https://github.com/leanprover/elan) and Python 3.13. From the repository root, run the commands below to replay the interface proofs, check the 44 scaling figures and reproduce the nonlinear experiments with 27 additional plates.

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
