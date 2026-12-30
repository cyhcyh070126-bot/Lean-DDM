# Refreshing the physical reaction

At fixed load let $R$ denote the physical condensed reaction including the load term, $M$ the learned balance and $z$ the physical trace. Use a fixed linear force-to-trace map $B$. For a fresh trace $y$, measure an approximation $v$ to $BR(y)$ with a controlled relative error. Take one physical step and, optionally, additional inexpensive steps,

```math
\begin{aligned}
G(x)&=x-BM(x),\\[4pt]
x_1&=y-v,\\[4pt]
x_{j+1}&=y-v+G(x_j)-G(y).
\end{aligned}
```

The next refresh starts at the last $x_j$. A constant error in $M$ cancels exactly. A state-dependent error need not cancel. No inner solve to convergence is required. A fresh measurement changes the equation used inside the restart. The implementation retains no IQN columns from the initial learned solve.

## An exact accuracy budget

On a closed ball about $z$ assume

```math
\begin{aligned}
\lVert y-z-BR(y)\rVert&\le k\lVert y-z\rVert,\\[5pt]
\lVert v-BR(y)\rVert&\le\delta\lVert v\rVert,\\[5pt]
\lVert G(u)-G(y)\rVert&\le g\lVert u-y\rVert,
\end{aligned}
```

where $0\le k,g,\delta<1$. The physical estimate is radial. The learned estimate compares two traces. The measurement tolerance uses the observed norm so that it can be checked before the step.

For a refresh followed by $j\ge1$ updates **including the first**, define

```math
\begin{aligned}
h&=\frac{k+\delta}{1-\delta},\\[6pt]
t_j&=\frac{h+g-(1+h)g^j}{1-g}.
\end{aligned}
```

Then $\lVert x_j-z\rVert\le t_j\lVert y-z\rVert$ while the preceding updates stay in the ball. Indeed the observation test gives $t_1=h$. Successive bounds satisfy $t_{j+1}=h+g(1+t_j)$. They increase weakly, so $t_j\le1$ keeps the preceding states in the ball. Lean indexes the first update by zero. See [`Restart.first_move`](../ForceLoop.lean#L26225), [`Restart.inner_bound`](../ForceLoop.lean#L26236) and [`Restart.factor_formula`](../ForceLoop.lean#L26152).

The bound is attained simultaneously at all lengths by the scalar laws

```math
BR(y)=(1+k)y,\qquad v=(1+h)y,
```

with $G(x)=gx$ and $z=0$. Here $x_j=-t_j y$. Consequently a given $Q\in[0,1]$ works for **every positive length** uniformly over this information class exactly when

```math
k+\delta\le(1-\delta)\big[(1-g)Q-g\big].
```

The sufficient direction holds in the normed-space model. The one-dimensional laws give necessity for a uniform theorem over all models. See [`Restart.after_refresh`](../ForceLoop.lean#L26258), [`Restart.sharp`](../ForceLoop.lean#L26377) and [`Restart.critical_observation`](../ForceLoop.lean#L26390). The estimate can be conservative on a particular mechanical system.

**Variable lengths.** The sharp uniform condition for convergence under every schedule is

```math
h+2g<1.
```

Under strict inequality one gets a uniform $Q<1$. When $h+2g>1$, a single fixed length suffices to make a scalar example grow without bound. At equality and $g>0$, each finite factor is strictly below one, yet the lengths can increase so fast that the product stays positive. For $g=0$ the endpoint gives a two-cycle. The counterexamples use global bounds. See [`Restart.true_limit`](../ForceLoop.lean#L26298), [`Restart.schedule_iff`](../ForceLoop.lean#L26459), [`Restart.constant_blowup`](../ForceLoop.lean#L26472) and [`Restart.persistent`](../ForceLoop.lean#L26430).

<p align="center">
  <a href="figures/coupling.pdf#page=24" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/policy-mobile.svg">
      <img src="figures/policy.svg" width="1080" alt="Refresh length and the error budget">
    </picture>
  </a>
</p>

**Fig. 1. Two different uses of an error bound.** Panel (a) fixes $k=15/64$ and $\delta=1/80$ and changes $g$. At $g=0.4$ even the second update has factor 0.75 and the sequence eventually exceeds one. Panel (b) concerns a solver that retains the uncorrected force. The [growth bounds](Bounds.md) use a unit displacement target, residual tolerance 0.1 and lower and upper growth factors 0.8 and 2. The solid line bounds the displacement error above and the dash-dotted line bounds it below. Equality at 0.7 certifies the target. Exclusion requires a force error **strictly greater** than 2.1. The force error in (b) is evaluated at the FE equilibrium.

## Constructing the measurements

Suppose a trial at the anchor has harmonic residual $g_y$ and free residual $r_y$. A verified secant band $[1,M_y]$ up to free equilibrium gives

```math
\begin{aligned}
v &= B g_y,\\[4pt]
\lVert v-BR(y)\rVert
&\le L\,\frac{M_y-1}{2\sqrt{M_y}}\lVert r_y\rVert
\end{aligned}
```

for $\lVert B\rVert\le L$. This gives a stopping test for the local FE calculation. Improve the free field until the right side is at most $\delta\lVert v\rVert$ or until the full residual passes. An excessive upper bound calls for another evaluation. It does not establish that the field is inaccurate. See [`Condensed.Patch.Read.valid`](../ForceLoop.lean#L26916) and the [one-residual estimate](Correction.md).

A separate test for **the current trace**, requiring no exact solution, is

```math
(1+e)(1+\delta)\lVert v\rVert
\le e(1-k)\lVert y\rVert .
```

It guarantees $\lVert y-z\rVert\le e\lVert z\rVert$ by [`Restart.relative_accept`](../ForceLoop.lean#L27382). For the reconstructed interior one must also control the free defect. Equilibrated reconstructions converge with the trace when $B$ is bounded below. More generally it suffices to drive the free residual to zero by [`Condensed.Patch.Test.full_limit`](../ForceLoop.lean#L27340). A decoupled unit interior spring with a constant prediction of one already shows why this additional check matters.

## Shear example with verified first measurements

At the stored proxy center $p$ take $B=M'(p)^{-1}$. The [enclosure program](enclose.py) constructs the region for restarts using the predicted field, the load and $p$ alone. Apply the [three-quarter correction](Correction.md) to the field at $p$ to obtain a trial $\bar u$. With $\bar x$ its trace and $\Delta$ the [proxy location bound](Shear.md), choose

```math
r=\lVert \bar x-p\rVert+\lVert H(\bar u)\rVert+\Delta.
```

A Schur tangent at this trial and a remainder over all lifted interior fields bound the physical displacement step. An independent derivative enclosure for the learned map gives the second bound below. On all 60 balls the checks give

```math
\begin{aligned}
k&\le 15/64,\qquad g\le 1/8,\\[5pt]
r&\le\frac{11}{500}\big(\lVert p\rVert-r\big).
\end{aligned}
```

For $Q=3/7$ the sharp budget with these constants is $\delta\le1/80$ by [`Restart.sample_iff`](../ForceLoop.lean#L26403). In the 180 finite returns from the three learned methods, taking **one free Newton step** at the returned trace bounds the relative measurement error by 0.008506 or less. This first measurement passes even though the initial trace can miss the physical tolerance. See the [per-return upper endpoints](data/line_bounds.csv).

Thus even one restart of any positive length gives

```math
\lVert y_1-z\rVert\le\frac{33}{3500}\lVert z\rVert.
```

If every subsequent measurement passes the same test, [`Condensed.Patch.fitted_restart`](../ForceLoop.lean#L27280) gives

```math
\lVert y_n-z\rVert\le(3/7)^n r .
```

The interval checks certify the local constants, initial returns and first measurements. This theorem does not assume that a single free step passes at every later visit. The [finite implementation](study.py) tests each visit, improves the interior as needed and reports an inner limit if its budget is exhausted.

<p align="center">
  <a href="figures/coupling.pdf#page=12" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/refresh-mobile.svg">
      <img src="figures/refresh.svg" width="1080" alt="Restarts from measured reactions">
    </picture>
  </a>
</p>

**Fig. 2. Refreshing a nonmatching patch.** Model 9, load 4 starts from a learned IQN-ILS return. The initial observation precedes the first restart. The first panel shows relative trace error. The second shows the full physical residual, including free coordinates, divided by $\lVert f\rVert$. The stopping line is $10^{-8}$. One and four steps use the same inexact observation test. The third run instead solves the interior at fixed trace before each single step.

## Work and reuse of the interior

A residual assembly includes one evaluation of the physical element forces. The comparison counts predictor calls, tangent builds, accepted or rejected trace proposals, and full interior equilibrations separately. The following are totals over the 60 runs in [the solver table](data/shear_solvers.csv).

| Method | Assemblies | Tangents | Refresh visits | Interior updates | Complete local solves |
|---|---:|---:|---:|---:|---:|
| FE with IQN-ILS | 3,668 | 2,172 | — | 1,496 | 676 |
| FE with warm start | 2,696 | 1,686 | — | 1,010 | 676 |
| One update per inexact refresh | 1,899 | 683 | 225 | 323 | 0 |
| Two updates per inexact refresh | 2,072 | 686 | 226 | 326 | 0 |
| Four updates per inexact refresh | 2,404 | 686 | 226 | 326 | 0 |
| One update per equilibrated refresh | 2,546 | 1,119 | 223 | 536 | 223 |
| Four updates per equilibrated refresh | 3,046 | 1,123 | 224 | 539 | 224 |

The cost includes the initial proxy path, five proxy Newton updates, one more tangent to form $B$, and the final visit for the restart methods. It excludes training, fixed reference setup and diagnostic solves at known states. Complete local solves exclude the initial training solves. Zero in that column still involves FE work.

<p align="center">
  <a href="figures/coupling.pdf#page=13" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/work-mobile.svg">
      <img src="figures/work.svg" width="1080" alt="Assembly counts for sixty cases">
    </picture>
  </a>
</p>

**Fig. 3. Assemblies and interior updates.** The hatched length counts one assembly per interior update. All additional evaluations, including line searches and tangent evaluations that assemble a residual, contribute to the remaining length. Panel (b) compares alternatives for the free field after each trace step. Reset uses the entire new prediction. Copy retains the corrected interior in free coordinates. Increment adds the change in the prediction, subject to bounds on its size and on the resulting state.

### Accepting a trace proposal

In a local sector $[1,M]$, set

```math
c=\frac{M+1}{2M},\qquad
\rho=\frac{M-1}{2M}\lVert H(u)\rVert .
```

The true trace displacement from equilibrium belongs to the ball of radius $\rho$ about $c g$, with $g$ the trace part of the trial residual. Take $q=M/(1+M)$. A proposed subtracted step $s$ is accepted if

```math
\lVert (1-q^2)c g-s\rVert
+(1-q^2)\rho\le q\lVert s\rVert .
```

This says the uncertainty ball lies inside the set of displacements $d$ satisfying $\lVert d-s\rVert\le q\lVert d\rVert$. The choice $s=(1-q^2)c g$ therefore works whenever $\rho\le q c\lVert g\rVert$. Until this test holds the free iteration uses step $2/(1+M)$. The carry variants also require $\lVert r\rVert\le\lVert g\rVert$ before changing the trace. See [`Condensed.Patch.trace_transfer`](../ForceLoop.lean#L23970), [`Condensed.Patch.safeguarded`](../ForceLoop.lean#L24316) and [the implementation](shear.py).

The initial IQN proposals for the protected method use the nodal learned residual, whereas the carry variants fit the measured harmonic residuals after free corrections. The same containment test applies even for a rank-deficient or inaccurate fit. In the protected runs, 73 proposals pass and 1,296 trace steps use the fallback. Holding unverified proposals fixed would provide no such safeguard.

### A rate per assembly

Write $E$ for the trace error and $I$ for the free residual norm. In the reduced cost model a trace move gives $E'\le qE$ and $I'\le C E$. A free correction is allowed when $E\le B_0 I$ and gives $E'=E$, $I'\le\lambda I$. For $B_0,C\ge1$ and $0<\lambda\le q<1$ define

```math
j=\max\{i\ge1:q\le B_0 C\lambda^{i-1}\}.
```

A block with $i\ge1$ free steps after its trace move has trace multiplier at most $\min(q,B_0 C\lambda^{i-1})$. The last free step still has to be admissible. The sharp uniform geometric rate per operation is the larger of

```math
q^{1/(j+1)}
\quad\text{and}\quad
(B_0 C\lambda^j)^{1/(j+2)}.
```

Only the two adjacent lengths need to be tested. The extremal sequences establish sharpness for the reduced two-scalar model. The constants and extremizers need not be realized by a given mesh. See [`Carry.two_checks`](../ForceLoop.lean#L23183), [`Carry.periodic`](../ForceLoop.lean#L23383) and [`Carry.optimal`](../ForceLoop.lean#L23461).

<p align="center">
  <a href="figures/coupling.pdf#page=14" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/timing-mobile.svg">
      <img src="figures/timing.svg" width="1080" alt="Batch times for corrected solvers">
    </picture>
  </a>
</p>

**Fig. 4. Observed wall time.** Markers are medians for a batch of 60 cases. The bars give the range of eleven runs in seconds. The comparison holds the load set, mesh family, solver budgets and thread count fixed. Using learned increments with the safeguarded fit reduces the assembly count from 1,468 to 1,408 relative to copying. Its median time here rises from 0.240 to 0.268 seconds. These small dense problems do not establish a speedup for a production FE code. See [the measurement protocol](Data.md) and [batch timings](data/timing.csv).

[Study overview](README.md) · [Sources](Reading.md) · [Lean proof index](../ForceProofs.md) · [All plates](figures/coupling.pdf)
