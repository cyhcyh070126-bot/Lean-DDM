# A nonlinear bar with a fitted displacement law

A three-element bar admits a direct comparison of the physical balance, the fitted balance and the actual sequence of iterates. Both ends are clamped. Each element has unit length and area. From left to right the strains are $w,d-w,-d$. A force $f$ acts at the interface $d$. Only the first element is nonlinear.

## Condensation and the fitted residual

The potential and the two equilibrium equations are

```math
\begin{aligned}
\Pi(w,d)={}&\tfrac12 w^2+\tfrac14 w^4\\[3pt]
 &+\tfrac12(d-w)^2+\tfrac12 d^2-fd,\\[5pt]
T(w)&=2w+w^3=d,\\[4pt]
2d-w&=f .
\end{aligned}
```

The inverse $W=T^{-1}$ exists on the real line. The physical residual $R(d)=2d-W(d)-f$ has slope between $3/2$ and 2. Setting $d=T(w)$ gives $f=3w+2w^3$. See [`SeriesBar.virtual_work`](../ForceLoop.lean#L13617), [`SeriesBar.physical_strong`](../ForceLoop.lean#L13682) and [`SeriesBar.only_minimizer`](../ForceLoop.lean#L13735).

Use training values $w=0,a,b$ with $0<a<b$ and input traces $T(w)$. The supervised fit uses a linear term and a square feature,

```math
\widehat W(d)=Ad-Bd^2 .
```

Set $H=2+a^2+ab+b^2$ and $D=(2+a^2)(2+b^2)H$. The unique least-squares fit is

```math
\begin{aligned}
B&=\frac{a+b}{D},\\[5pt]
A&=\frac1{2+a^2}+BT(a).
\end{aligned}
```

It interpolates all three training fields by [`SeriesBar.training_values`](../ForceLoop.lean#L13854) and [`SeriesBar.unique_fit`](../ForceLoop.lean#L13877). The predicted boundary stress on the left is $d-\widehat W(d)$. Thus the proxy residual is $M(d)=(2-A)d+Bd^2-f$ and the force error is $e=W-\widehat W$.

For an arbitrary physical interior value $w$ the error factors exactly,

```math
D e(T(w))=w(w-a)(w-b)Q(w),
```

```math
\begin{aligned}
Q(w)={}&(a+b)w^3+(a+b)^2w^2\\[4pt]
 &+(a+b)(H+2)w\\[4pt]
 &+ab(H+2)-4 .
\end{aligned}
```

The cubic has one positive root exactly when $ab(H+2)<4$. That root may coincide with a training point. For $d=T(w)$ and the positive proxy root $p$ at the same load,

```math
(p-d)(2-A+B(p+d))=-e(d).
```

Consequently a persistent shift in the equilibrium force can survive an arbitrarily accurate solve of the fitted equation. See [`SeriesBar.defect_product`](../ForceLoop.lean#L13920), [`SeriesBar.extra_root`](../ForceLoop.lean#L13968) and [`SeriesBar.root_error`](../ForceLoop.lean#L13939).

<p align="center">
  <a href="figures/coupling.pdf#page=15" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/calibration-mobile.svg">
      <img src="figures/calibration.svg" width="1080" alt="Bias in a fitted interior displacement">
    </picture>
  </a>
</p>

**Fig. 1. Training pairs and equilibrium errors.** The pairs are $(0.25,1)$ and $(0.6,1.2)$, each augmented by zero. Panel (a) gives $100|e(d)|/f$ and (b) gives $100(p-d)/d$. Enlarged markers mark the two positive training values. The first cubic has a positive zero and the second does not. The [force table](data/bar-fit.csv) includes 200 positive interior values for each fit. $w$ denotes the interior displacement. The displacement error retains its sign.

## Stopping and recovery

The [experiment](fitted_bar.py) uses the first pair, 40 values $w=j/20$ for $1\le j\le40$, zero initial trace, relative residual tolerance $10^{-10}$ and 80 updates. The learned and physical stops divide by the same positive force. Only the equation being solved enters the stopping decision. The other residual is computed at matching states for diagnostics.

<p align="center">
  <a href="figures/coupling.pdf#page=16" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/barcost-mobile.svg">
      <img src="figures/barcost.svg" width="1080" alt="Iterations and reaction evaluations">
    </picture>
  </a>
</p>

**Fig. 2. Solving two different balance equations.** Crosses in (a) indicate exhaustion of 80 updates. They do not give convergence times. Panel (b) counts physical evaluations, including the initial and final calls. It omits the separate work of the proxy. All loads, failures and increments are recorded in the [iteration table](data/bar-history.csv). $w$ denotes the interior displacement.

| Method | Residual used | Stops | Stops above 1% trace error | Physical evaluations | Proxy evaluations |
|---|---|---:|---:|---:|---:|
| Raw learned step | Learned | 16 | 0 | 0 | 2,739 |
| Half step | Learned | 40 | 17 | 0 | 559 |
| Aitken | Learned | 40 | 17 | 0 | 278 |
| IQN-ILS | Learned | 40 | 17 | 0 | 362 |
| Physical step of $4/7$ | FE | 40 | 0 | 395 | 0 |
| Newton | FE | 40 | 0 | 191 | 0 |
| Secant | FE | 40 | 0 | 238 | 0 |
| IQN-ILS | FE | 40 | 0 | 346 | 0 |
| One measured discrepancy | FE | 40 | 0 | 392 | 392 |
| Two measured discrepancies | FE | 40 | 0 | 223 | 1,485 |

The half step, untruncated Aitken update and IQN-ILS all return the same inaccurate root to numerical tolerance on the 17 failed accuracy tests. The largest relative error is 13.415%. The scalar accelerators start with a unit step. The IQN fit uses the last five current-minus-history differences. In exact arithmetic the quadratic model permits more general histories, as shown below.

**Two measurements.** At two distinct traces $u,v$ set $V=|R(u)|$, $U=|R(v)|$ with $0<U<V$. Subtract the affine interpolant of $e=M-R$ through these observations from $M$. For a continuous physical residual with lower secant slope $m>0$, assume $e'$ has Lipschitz bound $K$. Choose $0<q<1$ and $\tau\ge0$. In the interval $|x-v|\le(1+q)U/m$, require that every corrected level between $-\tau$ and $\tau$ be attainable and all such returns give $|R(x)|\le qU$. The exact uniform condition over these data is

```math
K\le\frac{2m^2(qU-\tau)}{(1+q)U(V+qU)} .
```

This is a worst-case statement by [`Secant.sharp_curvature`](../ForceLoop.lean#L13231). For the fitted bar the smallest global derivative Lipschitz bound is

```math
K=2B+\frac{25\sqrt{30}}{864}
```

by [`SeriesBar.critical_constant`](../ForceLoop.lean#L14145). The code takes $m=3/2$, $q=1/2$ and $\tau=0.035 UV$. It uses physical preparation steps until its sufficient test holds, then bisects the corrected equation. A single bisection reached the resolution limit and fell back to the physical step. The count includes this event. Newton uses fewer physical evaluations on this problem.

## Dynamics of the learned equation

Fix a positive load and relaxation $\omega>0$. Scale the error from the proxy root $p$ by $u_k=\omega B(d_k-p)$ and the tangent by $z=\omega(2-A+2Bp)$. Substitution in the update gives

```math
u_{k+1}=(1-z-u_k)u_k .
```

For $0<z\le2$ convergence to $p$ holds exactly when $-z<u_0<1$ by [`QuadraticRun.training_basin`](../ForceLoop.lean#L19541). For $z>2$ convergence to $p$ requires an exact hit at a finite step by [`QuadraticRun.beyond`](../ForceLoop.lean#L19633). The nontrivial two-cycle has coordinates

```math
u_\pm=\frac{2-z\pm\sqrt{z^2-4}}{2}.
```

Its two-step multiplier is $5-z^2$. For $2<z<\sqrt6$ both coordinates attract locally under the two-step map by [`QuadraticRun.pair_cycle`](../ForceLoop.lean#L19420) and [`QuadraticRun.pair_attracts`](../ForceLoop.lean#L19435). The multiplier alone does not imply that an arbitrary starting trace reaches that cycle.

<p align="center">
  <a href="figures/coupling.pdf#page=17" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/cycle-mobile.svg">
      <img src="figures/cycle.svg" width="1080" alt="A two-cycle and its onset">
    </picture>
  </a>
</p>

**Fig. 3. Loss of stability.** The first training pair is used at $w=1.5$. The markers in (a) give the last two of 1,200 updates from zero. The curves are the root and cycle expressed in displacement coordinates. At $z=2$ the two-step map still attracts from the stated basin. Panel (b) compares $|u_k|$ with $1/\sqrt{2k}$. For every converging orbit that misses the root at every finite step, $k u_k^2\to1/2$. Starting from zero displacement meets the non-hit condition here by [`QuadraticRun.from_zero`](../ForceLoop.lean#L19609). $z$ is the scaled tangent and $k$ the interface iteration. The error in (b) is scaled.

### A coefficient perturbation

On the first pair the exact coefficients are $301/583$ and $320/5247$. Their floating-point approximation can depend on the least-squares implementation. The published benchmark solves the two nonzero fitting equations rationally and rounds once. The following separate test fixes two neighboring approximations $B,C$ of the quadratic coefficient and holds $A$ and the force constant.

<p align="center">
  <a href="figures/coupling.pdf#page=18" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/sensitivity-mobile.svg">
      <img src="figures/sensitivity.svg" width="1080" alt="Sensitivity to a fitted coefficient">
    </picture>
  </a>
</p>

**Fig. 4. Three binary spacings.** The [dyadic inputs](sensitivity.py) satisfy $C-B=3/2^{57}$ at the load corresponding to $w=1.95$, rounded to binary64. Panel (a) uses the first coefficient. Panel (b) shows the absolute difference, omitting the identical first iterate on the logarithmic scale. At update 79 the unrelaxed separation lies strictly between 0.113 and 0.114. The [interval calculation](data/sensitivity.csv) evaluates real recurrences for the two fixed inputs, with integer enclosures at 448 and 640 fractional bits. $k$ counts Schwarz iterations. Separation is the absolute difference in displacement.

For the quarter step both maps preserve $[0,10]$. Their derivatives lie between zero and $1-(2-A)/4$. Forcing the difference by at most $100(C-B)/4$ per step gives the uniform bound

```math
\begin{aligned}
\lvert d_k(C)-d_k(B)\rvert
&\le\frac{100(C-B)}{2-A}\\[4pt]
&<1.41\times10^{-15}.
\end{aligned}
```

The separation test concerns the initial coefficient perturbation. Rounding each subsequent multiply and addition defines a different experiment.

## Historical secants and the convergence target

For scalar current-minus-history IQN-ILS let $V_i=R(x)-R(y_i)$ and $X_i=x-y_i$. If $\sum_i V_i^2>0$, the minimum-norm row fit gives a weighted mean of secant intercepts,

```math
x_+=\sum_{i: V_i\ne0}
\frac{V_i^2}{\sum_j V_j^2}
\left(x-\frac{R(x)X_i}{V_i}\right).
```

A nondegenerate scalar Aitken update without clipping gives the most recent secant. The row identity uses current-minus-history differences. A filter removing all columns needs a separate fallback. See [`CurrentRow.mean_identity`](../ForceLoop.lean#L19678).

On the fitted quadratic with positive load and zero starting trace, an arbitrary positive first relaxation followed by a scalar row fit retaining at least the previous state converges to $p$. The same holds for untruncated dynamic Aitken. Convergence to the physical trace occurs exactly when $w=a$, $w=b$ or $Q(w)=0$. See [`CurrentRow.trained_limit`](../ForceLoop.lean#L20984) and [`CurrentRow.dynamic_limit`](../ForceLoop.lean#L20999). These are specific results for the fitted law.

For a general scalar residual with root $p$, keep all states in an interval of width $W$ where every secant slope lies in $[m,M]$, $m>0$. Assume $R(x)/(x-p)$ is nondecreasing for $x>p$ there. With $\kappa=M/m$, a bounded history age gives contraction of the asymmetric error window $[p-t/\kappa,p+t]$ by $1-1/\kappa$ after the old states expire. See [`CurrentRow.bounded_age`](../ForceLoop.lean#L19986). If permanent anchors are permitted, the sharp uniform threshold for convergence is $\kappa\le2$ by [`CurrentRow.memory_threshold`](../ForceLoop.lean#L20457). The theorem uses a positive first step and nonzero subsequent row mass unless the step returns the root.

<p align="center">
  <a href="figures/coupling.pdf#page=19" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/memory-mobile.svg">
      <img src="figures/memory.svg" width="1080" alt="Effect of the secant history">
    </picture>
  </a>
</p>

**Fig. 5. One retained anchor.** In (a) the law is $R(x)=\max(x-a,\kappa(x-1))$. For $\kappa=3$, $a=1.5$ and anchor zero the iterate alternates between $6/7$ and $6/5$. Retaining the most recent pair changes this behavior. The third sequence uses $\kappa=2$ and $a=1.125$. In (b) the law changes with the horizon $n$, using $a=1+1/(4n)$, $\kappa=2$ and initial accelerated state $1/a$. The ordinate is $n$ times the final error. The upper bound has order $1/n$ for the whole endpoint class and a matching lower order is attained by a family of laws. See [`CurrentRow.stale_rate`](../ForceLoop.lean#L20184), [`CurrentRow.anchored_cycle`](../ForceLoop.lean#L20422) and [`CurrentRow.anchored_slow`](../ForceLoop.lean#L20467). The plot does not assert that each fixed law has an algebraic tail.

## Accurate displacement with an inaccurate derivative

Let $h=1/(2n+1)$ for $n\ge2$. Train a continuous piecewise linear interpolant $P$ at spacing $2h$ on $[0,6]$ using the exact local fields $W$. The central cell has midpoint 3. Insert two triangular features $\phi(d),\phi(6-d)$ between samples, where $s_+=\max(s,0)$ and

```math
\begin{aligned}
h^2\phi(d)={}&(d-3+h^3)_+\\[3pt]
&-2(d-3-h^3)_+\\[3pt]
&+(d-3-3h^3)_+ .
\end{aligned}
```

Choose $0\le\eta\le h/2$, $k=(1+\eta-P(3))/h$ and $|\ell|\le1$. Set

```math
\begin{aligned}
N(d)={}&P(d)+\tfrac{k+\ell}{2}\phi(d)\\[5pt]
&+\tfrac{k-\ell}{2}\phi(6-d).
\end{aligned}
```

The resulting ReLU function is exact at every sample. Its uniform displacement error is at most $3h$. Yet $N(3)=1+\eta$ and $N'(3)=P'(3)+\ell/h^2$. No derivative at an activation kink is used.

The nodal residual is $2d-N(d)-f$. Differentiating the physical energy **along the learned extension** adds a second term,

```math
N'(d)\big(T(N(d))-d\big).
```

The resulting pullback can take any prescribed value at 3 despite arbitrarily accurate displacement and nodal force by [`Hinge.arbitrary_force`](../ForceLoop.lean#L15011). At load 4 one can choose the slope so the pullback vanishes at 3 and attracts under positive relaxation, while the true residual is one and the true root is at least $1/2$ away by [`Hinge.false_equilibrium`](../ForceLoop.lean#L15156).

<p align="center">
  <a href="figures/coupling.pdf#page=20" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/training-mobile.svg">
      <img src="figures/training.svg" width="1080" alt="Value error and derivative error">
    </picture>
  </a>
</p>

**Fig. 6. Error between supervised samples.** The curves use $\eta=h/2$ and $\ell=1$ at trace 3. Both panels show absolute force error. A single interior Newton update followed by nodal assembly bounds the error by $18h^2$ throughout the interval by [`Hinge.repair`](../ForceLoop.lean#L15369). The [training table](data/bar-force.csv) gives the number of samples including both endpoints. This family is explicitly constructed. It does not measure how often an optimizer produces such slopes. $N$ counts training samples.

For load 5, $\eta=0$ and $\ell=1$, the nodal equation has the correct root at 3 but its local slope is negative. Every positive relaxation expands a nonzero error while the states remain in the central affine segment. A nondegenerate scalar secant using that same segment returns 3 in one step. See [`Hinge.positive_step`](../ForceLoop.lean#L15220), [`Hinge.leave_cell`](../ForceLoop.lean#L15228), [`Hinge.multisecant`](../ForceLoop.lean#L15262) and [`Hinge.failure_and_repair`](../ForceLoop.lean#L15458). A bad tangent and an inaccurate root call for different remedies.

[Study overview](README.md) · [Sources](Reading.md) · [Lean proof index](../ForceProofs.md) · [All plates](figures/coupling.pdf)
