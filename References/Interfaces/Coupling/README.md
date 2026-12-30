# Physical accuracy of a learned subdomain solve

A learned field supplies a reaction to a finite element (FE) solver across a common interface. Acceleration changes how the solver approaches equilibrium. It can also make an error in the equilibrium force hard to see. This study separates the rate of the iteration, the error at its limit and the cost of checking that error.

<p align="center">
  <a href="figures/coupling.pdf#page=1" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/fields-mobile.svg">
      <img src="figures/fields.svg" width="1080" alt="Antiplane shear on two meshes">
    </picture>
  </a>
</p>

**Fig. 1. Antiplane shear.** Two triangular meshes with ten and eight divisions along the interface carry a common trace. The left material has a cubic stress contribution. The learned interior field in (b) induces a reaction by element assembly. The right subdomain is solved by static condensation. The first two panels use one displacement scale. Panel (c) interpolates the absolute errors at the nodes of each mesh. The interface values on the left are interpolated from the right. This is model 9, load 4 in [the case table](data/shear_cases.csv). $x$ and $y$ are the mesh coordinates and $u$ is the antiplane displacement.

## Equilibrium and accuracy

Fix the mesh, load, material state and force pairing. Write $R$ for the assembled FE residual, $M$ for the residual with a learned subdomain and $z$ for the equilibrium trace. The learned field enters the error test through the **difference in reactions at a common trace**.

```math
\begin{aligned}
R(z)&=0,\\[5pt]
e(x)&=M(x)-R(x).
\end{aligned}
```

A returned trace must satisfy two independent tolerances. We use the trace norm from the linear reference energy and its dual force norm. For a nonzero load $f$ and trace $z$ the tests are

```math
\begin{aligned}
\lVert M(x)\rVert &\le 10^{-8}\lVert f\rVert,\\[6pt]
\lVert x-z\rVert &\le 0.01\lVert z\rVert.
\end{aligned}
```

<p align="center">
  <a href="figures/coupling.pdf#page=2" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/history-mobile.svg">
      <img src="figures/history.svg" width="1080" alt="Stopping on the learned residual">
    </picture>
  </a>
</p>

**Fig. 2. High accuracy in the learned equation.** Model 1, load 3. Fixed relaxation, Aitken and IQN-ILS all reach the proxy tolerance in (b). The physical residual in (c) remains near 0.01946 of the load. The trace error in (d) settles near 1.855%. Both the step and the trace error use the norm of the FE trace as denominator. A step starts at iteration 1. The horizontal lines in (b) and (d) mark different tolerances. The temporary dip in (d) illustrates why the exclusion below concerns *simultaneous* acceptance. $k$ counts Schwarz iterations. Step length measures the change in the interface displacement.

Twelve fitted maps and five loads per map give 60 deterministic cases. For each map we reconstruct the actual finite element operators, enclose the exact-real iteration for the stored coefficients and check the following alternatives.

| Result | Evidence |
|---|---|
| Halving a displacement offset can increase the equilibrium error. | [Sharp comparison of two contractive maps](Comparison.md) and [exact iterates](data/comparison.csv) |
| In six cases **no trace** meets both tests. | The target ball lies in a region where the learned residual forces a larger displacement error. See [`Proxy.force_limit`](../ForceLoop.lean#L24604). |
| In 54 cases every proxy-accurate return **in the checked neighborhood** meets the trace target. | [`Proxy.local_acceptance`](../ForceLoop.lean#L24613) and the [individual enclosures](data/confirmed.csv). |
| The quarter step converges to a learned root from zero in all 60 cases. | Finite entry, invariance and contraction under [`Proxy.frozen_run`](../ForceLoop.lean#L24621). The accelerated paths are checked up to their stopping events. |
| Six paths have a unique crossing as the learned reaction replaces the exact reaction. | The [force continuation](Path.md) verifies order for a continuum of mixtures. It bounds the effect of finite solver tolerance separately. |
| A single physical correction passes the 1% trace and full-field tests on the 180 returned fields. | [One reference solve](Correction.md) uses the full residual. Two loads determine the best common step for the bound at the stored centers. |
| Repeated reaction measurements can recover the FE limit. | [Restart theorem](Restart.md) and [`Condensed.Patch.fitted_restart`](../ForceLoop.lean#L27280). The measured error condition applies at each refresh. |

<p align="center">
  <a href="figures/coupling.pdf#page=3" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/prediction-mobile.svg">
      <img src="figures/prediction.svg" width="1080" alt="Field and interface errors">
    </picture>
  </a>
</p>

**Fig. 3. Three distinct errors.** The horizontal coordinate of (a) is the relative full-field prediction error at $z$. The common force coordinate is $\lVert e(z)\rVert/\lVert f\rVert$. The ordinate of (b) is the error of the proxy trace relative to $z$. The diagonal denotes equal relative errors. Forty of the 60 problems have nonmatching meshes. The points correspond to test loads, including 42 with reference trace norm above the training radius. The harmonic labels identify the second sine term in the imposed load.

## Results and proofs

| Analysis | Results |
|---|---|
| Bias, tangent errors and false stopping | [Diagnosis, counterexamples and measured fallback](Diagnostics.md) |
| Interface data and convergence from zero | [Weak assembly, training, transfer and solver histories](Shear.md) |
| Admissible fraction of the learned force | [An order criterion and a counterexample](Path.md) |
| Dependence on the error direction | [Force limits, scalar tests and local observations](Bounds.md) |
| Interface forces from an unequilibrated field | [Harmonic tests, tangent elimination and one physical step](Correction.md) |
| Reuse of a physical measurement | [Restart lengths, accuracy and measured work](Restart.md) |
| Perturbations of the training data and weights | [A nonlinear bar, two-cycles and stored secants](Bar.md) |
| Critical weight in a stability test | [Arbitrary switching and quadratic bounds](Weights.md) |

The formal results concern specified discrete maps and norm bounds. Interval checks establish numerical hypotheses for the stored finite problems using a separate arithmetic library. Floating-point runs measure errors, work and time. The distinction matters for a new mesh, load or set of weights. Its constants must be checked on the intended states. The study treats a fixed load with no history evolution. The public fit is a supervised interior displacement map with a fixed feature layer.

## Reproduction

From the repository root, use the [pinned Lean environment](../../../README.md#reproduce-the-results) and Python 3.12 or 3.13 with the [numerical packages](requirements.txt).

```sh
lake env python References/Interfaces/check_force.py
lake env python References/Interfaces/replay.py
python -m pip install -r References/Interfaces/Coupling/requirements.txt
python References/Interfaces/Coupling/reproduce.py
```

[The driver](reproduce.py) checks the field fit, independently assembles residuals and tangents, compares the iteration histories, replays the ball enclosures and checks the figures. It never replaces the saved inputs. [The data guide](Data.md) gives the scaling of the integer bounds, timing protocol, plotting commands and the consequences of refitting.

[Primary sources and comparison](Reading.md) · [Proof dependencies](../ForceProofs.md) · [Vector figures](figures/coupling.pdf)
