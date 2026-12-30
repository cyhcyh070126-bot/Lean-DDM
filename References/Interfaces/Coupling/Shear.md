# Coupling across a nonmatching interface

The benchmark uses two unit squares meeting along a vertical edge. A line load acts on the edge. Displacement vanishes on the rest of the boundary. The unknown is a scalar out-of-plane displacement. All parameters are dimensionless.

## Traces, work and norms

Each patch has a uniform square grid divided along the rising diagonal. The mesh counts on the left and right are $(6,6)$, $(8,6)$ or $(10,8)$. Continuous piecewise linear functions on the right define the interface degrees of freedom. The matrix $P$ evaluates their trace at the left nodes. This fixes a discrete constraint even when the two trace spaces are not nested.

With outward reactions $t_L,t_R$ and applied nodal load $b$, the residual at a right trace $v$ is

```math
P^\top t_L(Pv)+t_R(v)-b.
```

The transpose follows from equality of virtual work on every trace variation. If the quantities are traction **coefficients**, use the mass matrices in the pairing. With $W_L,W_R$ the transfer $D$ must satisfy $W_R D=P^\top W_L$. See [`mass_transfer`](../ForceLoop.lean#L3790), [`weak_work`](../ForceLoop.lean#L3729) and [`weak_gain`](../ForceLoop.lean#L3738). A wrong sign or an unweighted interpolation of nodal forces generally changes the balance equation.

The left patch has element energy per unit area

```math
a_i\left(\frac{\lvert s_i\rvert^2}{2}
+\beta\frac{\lvert s_i\rvert^4}{4}\right),
\qquad s_i=\nabla u|_{K_i}.
```

The factor $a_i$ is one except in the lower half of the half-width strip next to the interface. There it is one or four. The coefficients $\beta$ are 0.025 and 0.125. The right material is linear with unit stiffness. Set $\beta=0$ temporarily and write $S_L,S_R$ for the trace stiffnesses on the common degrees of freedom. Let $A$ be the left interior block and $H_L$ its linear Dirichlet extension into the interior. Factor

```math
S_L+S_R=UU^\top,\qquad A=VV^\top.
```

For left interior values $w$ define the trace and free coordinates

```math
\begin{aligned}
x &= U^\top v,\\[4pt]
y &= V^\top(w-H_Lv).
\end{aligned}
```

The right interior is always the linear extension. Write $u=(x,y)$ in these coordinates. Its squared Euclidean norm is the linear reference energy norm squared on both patches. The trace norm is the same energy norm minimized over $y$. The dual load and exterior compliance are

```math
f=U^{-1}b,\qquad C=U^\top S_R^{-1}U.
```

For the physical residual $R$ or the learned residual $M$, the unrelaxed Dirichlet–Neumann displacement step is $-C R(x)$ or $-C M(x)$. Since $C$ is positive definite the zero sets of $M$ and $CM$ agree. For an increment $\Delta x=-\omega C M(x)$ with $\omega>0$,

```math
\begin{aligned}
\lambda_{\min}(C)\lVert M(x)\rVert
&\le \frac{\lVert\Delta x\rVert}{\omega}\\[5pt]
&\le \lambda_{\max}(C)\lVert M(x)\rVert .
\end{aligned}
```

The lower factor on the **step** shrinks with $\omega$. There is no such lower bound on an arbitrary accelerated step without further conditions. See [`trace_tolerances`](../ForceLoop.lean#L3663) and [`compliance_bounds`](../ForceLoop.lean#L3696).

## From the predicted field to a reaction

Let $Q_i u$ be the left gradient and $b_i=\beta a_i |K_i|$. The assembled residual in the reference metric has trace and free components

```math
\begin{aligned}
H(u)&=(g,r)\\[4pt]
&=u-(f,0)\\[4pt]
&\quad+\sum_i b_i Q_i^\top
\lvert Q_i u\rvert^2 Q_i u .
\end{aligned}
```

The Jacobian is bounded below by the identity. In particular, a full-field residual bounds the field error in the reference energy. With $r(x,y_{\ast}(x))=0$ we have $R(x)=g(x,y_{\ast}(x))$. The learned extension instead gives $H(x,N(x))=(g_N,r_N)$. The ordinary nodal reaction holds the interior nodes fixed in the trace test. Thus

```math
\begin{aligned}
T&=U^{-1}H_L^\top V,\\[4pt]
M(x)&=g_N-T r_N.
\end{aligned}
```

The identity follows by differentiating $y$ at fixed $w$. Even an accurate interior approximation can have an appreciable free residual. The [choice of test function](Correction.md) matters precisely through this term. The Lean model uses the weak assembly identity [`Condensed.Patch.assembled`](../ForceLoop.lean#L22062), the unique equilibrium [`Condensed.Patch.solution`](../ForceLoop.lean#L22580) and the bounds for [condensation](../ForceProofs.md). The element matrices and numerical operator bounds are checked separately.

## Fit and loads

For each mesh, material contrast and nonlinear coefficient, 48 imposed traces give 48 converged FE interior solutions. Draw a mixture of the first three discrete sine modes, each normalized in the reference trace metric. The independent Gaussian coefficients have standard deviations $1,1/2,1/3$. Rescale each trace to a radius uniform on $[0.048,0.24]$. The 24 fixed features and fitted response are

```math
\begin{aligned}
\phi(x)&=\tanh(Dx)-Dx,\\[4pt]
N(x)&=W^\top\phi(x).
\end{aligned}
```

The entries of $D$ are independent normal draws with standard deviation $1/0.48$. Each fit resets PCG64 to seed 3659. Solve least squares on the free coordinates with penalty $10^{-7}\lVert W\rVert_F^2$. Subtracting the linear term gives zero derivative at zero, in agreement with the linear harmonic extension there. The training targets are displacements. No physical loss or reaction data enter the fit.

At interior right nodes $t_j=j/n_R$ impose

```math
b_j=\frac{\ell}{n_R}
\big(\sin(\pi t_j)+c_d\sin(d\pi t_j)\big).
```

| Load index | Amplitude | Harmonic | Coefficient |
|---:|---:|---:|---:|
| 0 | 0.5 | 3 | 0.25 |
| 1 | 1 | 3 | 0.25 |
| 2 | 2 | 3 | 0.25 |
| 3 | 2 | 5 | 0.7 |
| 4 | 3 | 5 | 0.7 |

Load 3 changes the shape at fixed amplitude relative to load 2. The second sine term prescribes a load component. The resulting trace follows from equilibrium. The [model table](data/shear_cases.csv) gives zero-based indices, the solution norms and the field, force, displacement response and tangent errors evaluated at two common traces. These 60 problems form a deterministic stress test. Counts do not estimate a probability of failure.

## Iteration and stopping

Start at zero. Set $d_k=C M(x_k)$ and subtract a step $s_k$ from $x_k$. The raw method uses $s_k=d_k$. The fixed method uses $s_k=d_k/4$. The other two start with the same quarter step.

**Aitken.** For $v=d_k-d_{k-1}$ use $s_k=\omega_k d_k$, where

```math
\omega_k=-\omega_{k-1}
\frac{\langle d_{k-1},v\rangle}{\langle v,v\rangle}.
```

The implementation resets to a quarter at zero denominator and applies no clipping. All interval denominators on this path are positive.

**IQN-ILS.** Keep up to six earlier states from the current load. Form columns of $X,V$ by subtracting each earlier trace and residual from the current ones. Compute the minimum-norm least-squares fit $a$ of $Va$ to $d_k$ with relative singular value cutoff $10^{-10}$. Use

```math
s_k=Xa+(d_k-Va).
```

This is the difference fit for the output $x-d$ with unit update on the unfitted residual. Empty or rank-zero histories give a quarter step. The [floating-point solver](shear.py) uses `lstsq`. For the nodal model, [interval Cholesky tests](enclose.py) on the smaller Gram matrix prove that every available singular mode is retained. The harmonic model has a [truncation case](Correction.md). The finite histories are independent of the small-neighborhood assumptions in [`iqn_solve_cutoff`](../ForceLoop.lean#L1983). That theorem supplies a sufficient bound under explicit control of the fit, variation of the derivative and initial residual.

The proxy stop is $\lVert M(x_k)\rVert\le 10^{-8}\lVert f\rVert$. FE runs use $R$ instead. A trace norm above $50\lVert f\rVert$ triggers a guard before a new evaluation. The ordinary budget is 120 updates per load.

| Map | Update | Stops | Updates per stop | Total updates | Trace error above 1% at stop |
|---|---|---:|---:|---:|---:|
| FE | Quarter step | 60 | 22–41 | 1,928 | 0 |
| FE | IQN-ILS | 60 | 7–17 | 616 | 0 |
| Learned | Raw | 0 | — | 1,377 | — |
| Learned | Quarter step | 60 | 22–41 | 1,924 | 6 |
| Learned | Aitken | 60 | 4–17 | 695 | 6 |
| Learned | IQN-ILS | 60 | 5–16 | 608 | 6 |

Counts include the last update that reaches a guard. The FE rows come from numerical solves. The learned counts agree with the interval replay. See [individual runs](data/shear_solvers.csv) and [interval bounds](data/confirmed.csv).

<p align="center">
  <a href="figures/coupling.pdf#page=5" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/rates-mobile.svg">
      <img src="figures/rates.svg" width="1080" alt="Cost of reaching a proxy root">
    </picture>
  </a>
</p>

**Fig. 1. Rate and equilibrium shift.** The abscissa in (a) is $\lVert M(z)\rVert/\lVert f\rVert$ at the FE solution $z$. The derivative comparison in (b) uses the learned root as evaluation point for both laws. The relative tangent error is $\lVert M'-R'\rVert_2/\lVert R'\rVert_2$. The ordinate is the spectral radius of $I-C M'$. The raw tangent can have radius above one even at small prediction errors. $\rho$ is the spectral radius at the learned fixed point. Tangent errors are relative.

## Certification at an approximate root

Let $p$ be a proxy root estimate obtained by five Newton updates from the IQN-ILS return. Let $\bar u$ be a full FE trial with trace $\bar x$. Both are stored binary64 vectors. The bound $a=\lVert H(\bar u)\rVert$ encloses the distance from $\bar x$ to $z$ by strong monotonicity. Define

```math
\begin{aligned}
G(x)&=x-C M(x)/4,\\[4pt]
d&=\lVert G(p)-p\rVert,\\[4pt]
\tau&=10^{-8}\lVert f\rVert .
\end{aligned}
```

Take a closed ball centered at $p$ with radius at least

```math
\lVert p-\bar x\rVert+a
+0.01(\lVert\bar x\rVert+a)+\tau.
```

The entire 1% target ball is inside it. On this region, the spectral norm of the midpoint of the interval Jacobian of $G$ is below 0.67. The Frobenius bound on the remainder is below 0.09. Thus $q=0.76$ suffices. With $r$ the checked radius, $d<(1-q)r$ gives invariance. Entry from zero takes four to eight quarter steps. See [`Proxy.from_derivatives`](../ForceLoop.lean#L24467), [`Proxy.Check.entry`](../ForceLoop.lean#L24516) and [`Proxy.frozen_run`](../ForceLoop.lean#L24621).

Since $\lVert C/4\rVert<2$, any return in the ball meeting the proxy tolerance is within $\Delta=(d+2\tau)/(1-q)$ of $p$. Write $s=\lVert p-\bar x\rVert$. The physical error then satisfies

```math
\begin{aligned}
\frac{\lVert x-z\rVert}{\lVert z\rVert}
&\ge\frac{s-a-\Delta}{\lVert\bar x\rVert+a},\\[8pt]
\frac{\lVert x-z\rVert}{\lVert z\rVert}
&\le\frac{s+a+\Delta}{\lVert\bar x\rVert-a}.
\end{aligned}
```

All denominators are positive. Substituting zero for $\tau$ sharpens the bound at the actual proxy root. For model 1 and load 3 the first ratio is between 0.018545025 and 0.018545199 for an accepted return in the checked ball. The root error lies between 0.018545111 and 0.018545112. The larger ball covers every trace that could satisfy the physical target. Consequently no change of accelerator can produce simultaneous acceptance in this problem while keeping $M$ and both tolerances fixed. The upper estimate only applies inside the checked ball. In particular it gives no assurance about a distant zero. See [`Proxy.force_limit`](../ForceLoop.lean#L24604) and [`Proxy.local_acceptance`](../ForceLoop.lean#L24613).

## Local stability and entry

For an eigenvalue $\lambda$ of $CM'$ at a learned root, a step with $\omega>0$ multiplies its mode by $1-\omega\lambda$. The squared modulus is

```math
1-2\omega\mathrm{Re}\,\lambda
+\omega^2\lvert\lambda\rvert^2.
```

Strict linear stability requires positive real parts for all eigenvalues. In that case the exact open interval is

```math
0<\omega<\min_\lambda
\frac{2\mathrm{Re}\,\lambda}{\lvert\lambda\rvert^2}.
```

At the endpoint linear stability alone cannot decide nonlinear attraction. The [bar](Bar.md) illustrates one possible outcome. Non-normal matrices can also exhibit transient growth with every multiplier inside the unit circle.

<p align="center">
  <a href="figures/coupling.pdf#page=6" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/relaxation-mobile.svg">
      <img src="figures/relaxation.svg" width="1080" alt="Effect of the relaxation factor">
    </picture>
  </a>
</p>

**Fig. 2. Step limits.** Panel (a) fixes load 2. Panel (b) numbers the five loads from 1 to 5 in table order. The three curves use models 0, 4 and 2, respectively. The [spectrum check](stability.py) evaluates the interval tangent on a ball of radius $10^{-11}\lVert f\rVert$ about $p$ containing the root. All 60 local step limits exceed a quarter. Eight exceed one. For those eight the undamped map is also a contraction on an invariant ball of radius $10^{-5}\lVert f\rVert$ about $p$. $\omega$ is the relaxation factor, $\rho$ the spectral radius and $\omega_{\mathrm{cr}}$ the critical relaxation factor.

<p align="center">
  <a href="figures/coupling.pdf#page=7" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/basin-mobile.svg">
      <img src="figures/basin.svg" width="1080" alt="Local stability and entry from zero">
    </picture>
  </a>
</p>

**Fig. 3. Two loads on model 4.** Distance is measured from the stored $p$ in units of $\lVert f\rVert$. At load 1 the raw iteration enters the local ball at step 382 and reaches the force tolerance at step 611. At load 2 the spectral radius is smaller than one, yet the iteration from zero hits the guard at step 51. Each computed state along this second path stays farther than $0.92\lVert f\rVert$ from $p$. $k$ counts Schwarz iterations. Distances from the computed proxy root are measured in units of the load norm.

The first 120 steps give 53 guard events and seven unresolved runs. Extending only those seven to 2,500 steps gives one more guard event and six stops, at 536, 611, 678, 1,109, 1,749 and 2,336 updates. Among 54 guard events, 52 have a linearly unstable proxy root. The other two have a locally attracting root. A guard records a finite excursion. No asymptotic claim about an unguarded continuation follows from that event alone. The [stability table](data/stability.csv) reports entry times, local bounds and first events.

[Study overview](README.md) · [Sources](Reading.md) · [Lean proof index](../ForceProofs.md) · [All plates](figures/coupling.pdf)
