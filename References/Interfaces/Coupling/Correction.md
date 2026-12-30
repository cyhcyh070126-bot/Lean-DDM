# Reaction estimates and one physical correction

Use the [reference energy coordinates](Shear.md). At the proposed trace $x$ the predicted interior gives a full residual $(g,r)$. The desired reaction $R$ would instead use an equilibrated interior at that same trace. There are three different operations available. Change the test function, eliminate the linearized free defect, or change the field.

## The estimate from one residual

Suppose the only constitutive information at the two states is a two-point sector bound $[m,M]$, with $0<m\le M$. For instance, a symmetric secant matrix with eigenvalues in this interval has this property. In the sector model, the free displacement $v$ from the equilibrated state satisfies

```math
\begin{aligned}
&\lVert g-R\rVert^2+\lVert r\rVert^2+mM\lVert v\rVert^2\\[4pt]
&\qquad\le (m+M)\langle v,r\rangle .
\end{aligned}
```

Completing the square gives the full set of possible reactions,

```math
\lVert R-g\rVert\le\theta\lVert r\rVert,
\qquad
\theta=\frac{M-m}{2\sqrt{mM}} .
```

Indeed the right side of the squared bound is attainable by taking $v=(m+M)r/(2mM)$. For a proposed reaction $p$, the largest error compatible with the observation is

```math
\max_R\lVert p-R\rVert=
\lVert p-g\rVert+\theta\lVert r\rVert .
```

The harmonic test $p=g$ is the unique minimax choice on a nontrivial trace space. The nodal test $p=g-Tr$ pays an extra $\lVert Tr\rVert$ in this worst case. An individual material may favor either choice. This optimization uses the sector and one residual only. See [`Condensed.reaction`](../ForceLoop.lean#L21348), [`Condensed.estimator_cost`](../ForceLoop.lean#L29264), [`Condensed.unique_output`](../ForceLoop.lean#L29275) and [`Condensed.nodal_cost`](../ForceLoop.lean#L29284).

<p align="center">
  <a href="figures/coupling.pdf#page=8" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/transfer-mobile.svg">
      <img src="figures/transfer.svg" width="1080" alt="Harmonic tests and field accuracy">
    </picture>
  </a>
</p>

**Fig. 1. Changing the test on the same predicted fields.** Each dot compares two IQN-ILS runs with the same discretization, fit and load. Errors are relative to the physical FE trace in (a) and to the full FE field in (b). Both axes use the same reference energy metric within each panel. The harmonic test removes all six violations of the 1% trace target. Nine of the 60 reconstructed fields still miss the 1% field target. Each panel compares the error obtained with nodal reactions against that obtained with harmonic tests.

[Interval replay](harmonic.py) verifies the same classifications for the quarter step and Aitken. The [trace bounds](data/harmonic.csv) are at most 0.2319632%. In model 0, load 0 the IQN fit drops a singular mode. The filtered inverse uses enclosed spectral projectors for the smaller Gram matrix and checks separation from the cutoff. A full-rank inverse throughout would test a different algorithm.

## A reaction from a free Newton step

Write $J_{xy},J_{yy}$ for the trace and free blocks of the derivative with respect to the interior. The unique linear transfer that eliminates the first-order defect is

```math
D=J_{xy}J_{yy}^{-1},\qquad p=g-Dr.
```

Solving $J_{yy}v=r$ and subtracting $J_{xy}v$ from $g$ gives the same reaction. Reassembling at the **new** interior $y-v$ also includes nonlinear terms. See [`Condensed.Patch.unique_transfer`](../ForceLoop.lean#L29401) and [`Condensed.Patch.newton_equivalence`](../ForceLoop.lean#L29427).

In the cubic patch, let $s_i$ be the trial strain and $K_i$ bound the free-to-strain operator norm on element $i$. The lower stiffness in the reference metric is one. Take $M\ge 1+3\beta_i\lVert s_i\rVert^2$ for every element and set

```math
L=\max_i\beta_i K_i(3\lVert s_i\rVert+K_i\lVert r\rVert).
```

The linear terms cancel, leaving the bound

```math
\lVert p-R\rVert\le
\sqrt{1+\theta^2}\,L\lVert r\rVert^2,
\quad m=1.
```

Here the upper stiffness for the tangent is evaluated at the trial. The bound for the harmonic estimate needs control all the way to free equilibrium. See [`Condensed.Patch.tangent_quadratic`](../ForceLoop.lean#L29539).

<p align="center">
  <a href="figures/coupling.pdf#page=9" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/tangent-mobile.svg">
      <img src="figures/tangent.svg" width="1080" alt="Eliminating the interior residual">
    </picture>
  </a>
</p>

**Fig. 2. Same trace, increasing interior defect.** The two panels use (model, load) equal to (1, 3) and (9, 4). Starting from a physical trial interior, multiply the difference to the predicted interior at that trace by $j/32$, with $j=1,2,4,8,16,32,64$. The trace remains fixed. Both axes report upper endpoints divided by $\lVert f\rVert$. Each force difference includes the uncertainty in the physical comparison solve. The last two curves share one linear solve. The [78 comparisons](data/tangent.csv) include $j=32$ for all 60 cases and three extended sweeps at (1, 3), (9, 4) and (8, 2) as detailed in [the checker](tangent.py).

## A single full-field correction

At the predicted field $u$ use one solve with the linear reference stiffness. In reference coordinates it gives the line

```math
u(t)=u-tH(u),\qquad x(t)=x-tg.
```

It is essential to update **both** the trace and the interior. The right field follows by its linear extension. After this step one residual assembly is enough to check a relative tolerance $e\ge0$. Put $\sigma=e/(1+e)$ and test

```math
\Phi_\sigma(t)=\lVert H(u(t))\rVert^2
-\sigma^2\lVert x(t)\rVert^2\le0 .
```

Indeed $\lVert u(t)-u_{\ast}\rVert\le\lVert H(u(t))\rVert$, and $\lVert z\rVert\ge\lVert x(t)\rVert-\lVert H(u(t))\rVert$ for the exact field $u_{\ast}$ with trace $z$. For nonzero $z$ this gives

```math
\begin{aligned}
\lVert x(t)-z\rVert&\le e\lVert z\rVert,\\[4pt]
\lVert u(t)-u_{\ast}\rVert&\le e\lVert z\rVert
\le e\lVert u_{\ast}\rVert.
\end{aligned}
```

See [`Condensed.Patch.line_identity`](../ForceLoop.lean#L27540) and [`Condensed.Patch.line_errors`](../ForceLoop.lean#L27855). The estimate uses neither an exact trace nor a converged interior solve.

### Selecting one step for a family of loads

The stress is cubic in the strain. Along this line the test is therefore a polynomial of degree at most six. On $[-L,L]$ let $d_j$ denote its coefficients at the largest tolerance of interest. The number

```math
c=d_2-\sum_{j=3}^6\binom{j}{2}
L^{j-2}\lvert d_j\rvert
```

bounds half its second derivative from below. Decreasing the tolerance adds a nonnegative multiple of a squared norm of an affine function. Thus $c>0$ makes every admissible set an interval, including at stricter tolerances. The proof uses a direct polynomial remainder estimate, [`LineStep.triangle_bound`](../ForceLoop.lean#L27561) and [`LineStep.convex_interval`](../ForceLoop.lean#L27626).

A successful step must also satisfy

```math
(1-\sigma)|t|\lVert H(u)\rVert
\le \lVert H(u)\rVert+\sigma\lVert x\rVert
```

by strong monotonicity. One load satisfying $99\lVert H(u)\rVert>\lVert x\rVert$ suffices to confine every common 1% pass to $|t|<2$. We check the positive curvature bound with $L=2$ on all 60 problems. The denominator in

```math
E(t)=\frac{\lVert H(u(t))\rVert}
{\lVert x(t)\rVert-\lVert H(u(t))\rVert}
```

must be positive to use this expression as an error bound. One can use $\Phi_\sigma$ to search admissible levels without dividing. With closed interval sublevel sets, two loads suffice to determine the optimum over the family. See [`Condensed.Patch.line_localization`](../ForceLoop.lean#L28062), [`LineStep.Sweep.worst_pair`](../ForceLoop.lean#L27732) and [`LineStep.Sweep.crossing`](../ForceLoop.lean#L27981).

<p align="center">
  <a href="figures/coupling.pdf#page=10" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/common-mobile.svg">
      <img src="figures/common.svg" width="1080" alt="A common correction for sixty cases">
    </picture>
  </a>
</p>

**Fig. 3. Optimizing the bound.** At the stored proxy root estimates $p$, the maximum is over all 60 predicted fields. Both ordinates show $100E(t)$. The lower endpoint of the common 1% interval lies between 0.65736805 and 0.65736806. The upper endpoint lies between 1.06098409 and 1.06098410. At the unique optimum the decreasing bound for model 1, load 3 meets the increasing bound for model 9, load 4. $t$ is the correction step. The bounds are relative and expressed in percent.

| Quantity | Lower endpoint | Upper endpoint |
|---|---:|---:|
| Minimizing step | 0.828518075 | 0.828518076 |
| Smallest common relative bound | 0.003957820880 | 0.003957820882 |

The [interval tests](line.py) check signs and slopes on opposite sides of each boundary, with a strictly better common trial than the outer bounds permit. Every other load passes the lower comparison level throughout the crossing bracket. Only the two indicated loads can be active there.

### Finite stopping tolerance

For each case consider **any** return within $10^{-5}\lVert f\rVert$ of the stored $p$ that satisfies $\lVert M(x)\rVert\le10^{-8}\lVert f\rVert$. The [enclosures](data/line_bounds.csv) verify the hypothesis for 180 quarter-step, Aitken and IQN-ILS returns. The smaller ball obtained from the proxy residual then bounds **all** such predicted fields. The 1% test holds throughout $[0.66,1.06]$. At steps 0.75 and 0.8285 the common relative bounds are at most 0.006690 and 0.003989. No claim of optimality for these larger sets of starting fields is needed.

<p align="center">
  <a href="figures/coupling.pdf#page=11" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/correction-mobile.svg">
      <img src="figures/correction.svg" width="1080" alt="Accuracy after one physical update">
    </picture>
  </a>
</p>

**Fig. 4. Observed error after correction.** Each point starts from an IQN-ILS return. The axes use relative trace and full-field error, respectively, with the corresponding physical FE norm as denominator. The horizontal line marks 1%. The diagonal marks equal errors. The axes compare errors before and after the correction.

| Step | Largest observed trace error | Largest observed field error |
|---|---:|---:|
| 1 | 0.25573% | 0.56456% |
| 0.8285 | 0.26772% | 0.37689% |

The step chosen from the common residual bound reduces the largest observed field error. Here the unit step gives a slightly smaller maximum trace error. This distinction is why the optimization refers specifically to the **bound**. A failed upper test calls for a new measurement or a [restart](Restart.md).

[Study overview](README.md) · [Sources](Reading.md) · [Lean proof index](../ForceProofs.md) · [All plates](figures/coupling.pdf)
