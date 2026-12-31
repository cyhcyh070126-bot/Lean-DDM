# Detecting and correcting a biased interface solve

Hold the geometry, discretization, load, constitutive history and preprocessing fixed. A comparison at different states mixes prediction error with the effect of moving the interface. Record the physical and learned reaction at the **same trace** whenever both are available. Use a positive reference load or displacement to normalize errors.

| Observation | Decisive check | Consequence and action |
|---|---|---|
| Large field error | Apply the same virtual work test and dual transfer to both fields. | A component in the assembly kernel is invisible. The force bounds in [`weak_gain`](../ForceLoop.lean#L3738) and [`same_field_norm`](../ForceLoop.lean#L2818) explain why a field percentage alone cannot decide acceptance. |
| Persistent imbalance | Verify that work is preserved across grids. Check the sign with the two outward normals. | In the sign-reversed case [`wrong_normal`](../ForceLoop.lean#L3710) gives twice the transmitted force. Correct the assembly before adjusting the relaxation. |
| Alternating traces | Compare signed components of two consecutive updates and evaluate the residual on both states. | A negative multiplier can be damped. The [fitted bar](Bar.md) has an attracting pair under specified loads by [`QuadraticRun.pair_cycle`](../ForceLoop.lean#L19420) and [`QuadraticRun.pair_attracts`](../ForceLoop.lean#L19435). |
| Increasing error from the correct root | Check directional growth on all relevant states. | Positive relaxation can preserve expansion. In [`Hinge.failure_and_repair`](../ForceLoop.lean#L15458) a valid local secant still reaches the correct root. |
| Tiny change of trace | Record the step factor and the unscaled residual. | For a step $s=-\omega r$ one has $\lVert s\rVert=\lvert\omega\rvert\lVert r\rVert$. Small $\omega$ can hide an appreciable residual. |
| Small learned residual, large physical error | Compare the residual at the FE solution with the two [force limits](Bounds.md), or re-evaluate the physical residual at the return. | When the exclusion test holds, changing the algorithm for the same equation cannot meet both tolerances. Refresh the physical force. |
| Small residual far from the expected load branch | Check bounds on root distance and on the trajectory. | The continuous scalar example below escapes to infinity even as its own residual tends to zero. Re-enter a verified neighborhood or use a physical solve. |
| Predicted correction outside the admissible region | Check distance from the last physical evaluation and the budget below. | A failed sufficient test leaves accuracy undecided. Obtain a new evaluation or take a fallback step with controlled error. |

The examples identify possible mechanisms. Diagnosing a particular trained model requires evidence for the corresponding check. In the [sixty shear cases](Shear.md) each of the three convergent learned methods exceeds the trace tolerance in the same six cases. The unbounded, periodic and secant examples concern different laws.

## Propagation through the outer solve

Write $F$ for a physical update with fixed point $z$ and $G_i$ for the update using a learned reaction at step $i$. Their difference includes interpolation, assembly and solution of the receiving subdomain. For nonnegative $\omega_i$ let

```math
x_{i+1}=x_i+\omega_i(G_i(x_i)-x_i).
```

On the visited states suppose $\lVert F(x_i)-z\rVert\le qE_i$, where $E_i=\lVert x_i-z\rVert$ and $q\ge0$. Set

```math
\begin{aligned}
a_i&=\lvert1-\omega_i\rvert+\omega_iq,\\[4pt]
b_i&=\omega_i\lVert G_i(x_i)-F(x_i)\rVert.
\end{aligned}
```

Expansion gives $E_{i+1}\le a_i E_i+b_i$. Iteration yields

```math
\begin{aligned}
 E_n&\le E_0\prod_{j\lt n}a_j\\[7pt]
 &\quad+\sum_{i\lt n} b_i\prod_{i\lt j\lt n}a_j.
\end{aligned}
```

See [`defect_propagation`](../ForceLoop.lean#L1408), [`propagation_le`](../ForceLoop.lean#L1492) and [`propagated_error`](../ForceLoop.lean#L1519). The products tell how long each perturbation persists. For one shock followed by exact scalar contractions the effect decays to zero by [`one_shock_decay`](../ForceLoop.lean#L1819). For a lower bound along a unit direction use signed projections in place of the norms. With $0\le\omega_i\le1$, a lower bound $q$ on directional response and a lower bound on the projected bias, [`propagated_direction`](../ForceLoop.lean#L1530) and [`propagated_exit`](../ForceLoop.lean#L1540) give a sufficient test for leaving a ball.

In the scalar case $F(x)=qx$ and $G(x)=qx+b$ with $0\le q<1$, any nonzero relaxation preserves the learned root $p=b/(1-q)$. A nondegenerate Aitken step or an exact scalar IQN fit with a nonzero history column finds $p$. The physical residual $(1-q)p$ is $b$ by [`biased_equilibrium`](../ForceLoop.lean#L1147), [`biased_aitken`](../ForceLoop.lean#L1153), [`biased_iqn`](../ForceLoop.lean#L1165) and [`biased_true_residual`](../ForceLoop.lean#L1182). For a varying sequence of factors in $[0,1]$ with divergent sum, a persistent lower bias gives eventual passage above every level strictly below $p$ by [`aligned_drift`](../ForceLoop.lean#L1748).

## Expansion without a residual floor

A stronger conclusion needs a lower growth hypothesis. Let $d$ be a direction with positive initial projection $c=\langle d,x_0-z\rangle$. Whenever the projection is at least $c$, suppose

```math
\langle d,G_i(x_i)-z\rangle
\ge (1+\alpha)\langle d,x_i-z\rangle
```

for a fixed $\alpha>0$. Nonnegative step factors with divergent sum force the projection to diverge by [`outward_feedback`](../ForceLoop.lean#L1787). If the inequality holds only in a neighborhood, this argument applies only up to exit.

A second mechanism does not require an expanding derivative. Take the continuous residual

```math
r(x)=
\begin{cases}
-x,& x<1,\\[5pt]
-1/x,& x\ge1 .
\end{cases}
```

It has a unique root at zero. From $x_0\ge1$ with positive first step, all three sequences below diverge to positive infinity while $r(x_n)\to0$.

| Rule | Witness |
|---|---|
| Fixed positive relaxation | $x_n^2\ge x_0^2+2n\omega$ by [`drift_fixed_run`](../ForceLoop.lean#L1356). |
| Unclipped scalar Aitken | $x_{n+2}=x_{n+1}+x_n$ by [`drift_aitken_run`](../ForceLoop.lean#L1313). |
| Scalar IQN, current minus earlier states, retaining the immediately preceding state | $x_{n+2}\ge x_{n+1}+1$ by [`drift_iqn_run`](../ForceLoop.lean#L1331). |

See [`drift_continuous`](../ForceLoop.lean#L1200) and [`drift_root`](../ForceLoop.lean#L1216). The example concerns unbounded trajectories. Clipping or rejecting steps changes the recurrence.

## The distance over which a physical measurement can be reused

Let $M=R+e$ with $R(z)=0$. At $y$ measure $c$ with $\lVert e(y)-c\rVert\le\delta$. For $s=\lVert x-y\rVert$ and a bound $\beta$ on defect variation the physical residual is at most

```math
\lVert M(x)-c\rVert+\delta+\beta s.
```

A bound on the defect derivative can increase the useful range. Suppose $D$ approximates $De(y)$ to operator error $\gamma$ and the derivative varies from $De(y)$ at most $K$ times distance along the segment. Write $T(x)=M(x)-c-D(x-y)$. Then

```math
\lVert R(x)\rVert \le
\lVert T(x)\rVert+\delta+\gamma s+\tfrac12 Ks^2.
```

See [`Refresh.reuse`](../ForceLoop.lean#L9966) and [`Refresh.tangent_reuse`](../ForceLoop.lean#L10056). For a physical residual budget $b$ put $A=b-\lVert T(x)\rVert-\delta$. If $A<0$ this bound does not certify the return. For $A\ge0$ and $K,\gamma\ge0$, the exact remaining restriction in the test is $s\le s_{\max}$, where

```math
s_{\max}=\frac{\sqrt{\gamma^2+2KA}-\gamma}{K}
\quad (K>0).
```

For $K=0$ the corresponding expression is

```math
s_{\max}=
\begin{cases}
A/\gamma,&\gamma>0,\\[5pt]
+\infty,&\gamma=0 .
\end{cases}
```

This is [`Refresh.admissible`](../ForceLoop.lean#L10111). All states must still lie in the region where the estimates hold. Under $m_R\lVert x-z\rVert\le\lVert R(x)\rVert$ with $m_R>0$, choosing $b=m_R\varepsilon$ certifies displacement tolerance $\varepsilon$.

**History after a refresh.** If every stored residual is shifted by the same constant, its differences are unchanged. Subtracting unequal shifts introduces a spurious secant term. For a common tangent correction, replace each residual difference by its old value minus $D$ applied to the trace difference. See [`Refresh.mixed_history`](../ForceLoop.lean#L10079) and [`Refresh.retarget`](../ForceLoop.lean#L10073). Discarding history is an alternative when the old data cannot be evaluated consistently.

## Convergence with repeated physical evaluations

At $u_i$ measure $w_i$ to defect accuracy $d_i$ and solve the corrected equation to $\lVert M(u_{i+1})-w_i\rVert\le t_i$. Assume $\lVert e(u_i)-e(z)\rVert\le\beta E_i$ and $mE_{i+1}\le\lVert M(u_{i+1})-M(z)\rVert$ for $E_i=\lVert u_i-z\rVert$, $m>0$. Then

```math
E_{i+1}\le \frac{\beta}{m}E_i+\frac{d_i+t_i}{m}.
```

With $0\le\beta<m$ and $d_i+t_i\le B$ this gives

```math
\begin{aligned}
A&=B/(m-\beta),\\[5pt]
E_n&\le A+(\beta/m)^n(E_0-A).
\end{aligned}
```

These are conditional bounds for the computed sequence. See [`Refresh.progress`](../ForceLoop.lean#L10479), [`Refresh.error_floor`](../ForceLoop.lean#L10530) and [`Refresh.call_budget`](../ForceLoop.lean#L10554). The existence argument in [`Refresh.repeated`](../ForceLoop.lean#L10598) additionally assumes local response bounds and an invariant ball. The [finite restart test](Restart.md) instead permits a prescribed number of cheap steps between physical measurements.

**Fallback.** In a real Hilbert space identify force and trace through a fixed Riesz map. Let $m>0$. Assume the physical response $R$ is $m$-strongly monotone and $L$-Lipschitz on the closed ball of radius $r$ about $u_0$. Choose $w>0$, a relative error $\eta\ge0$ and $q_0,\rho$ with

```math
\begin{aligned}
0&\le q_0,\\[3pt]
1-2wm+w^2 L^2&\le q_0^2,\\[3pt]
q_0+(1+q_0)\eta&\le\rho<1.
\end{aligned}
```

Let $B$ bound both $w(1+\eta)$ and $(1+\rho)/m$ from above. Require $B\lVert R(u_0)\rVert\le(1-\rho)r$. Accept a trial in the ball if an upper bound on its physical residual is at most $\rho$ times a lower bound on the current one. The corrected-equation certificate gives a second acceptance rule. Otherwise take $u_{i+1}=u_i-wd$ with $\lVert d-R(u_i)\rVert\le\eta\lVert R(u_i)\rVert$. With the data requirements in [`Refresh.policy_convergence`](../ForceLoop.lean#L11599), every such run stays in the ball, converges to its unique physical zero and satisfies

```math
\lVert R(u_n)\rVert\le\rho^n\lVert R(u_0)\rVert.
```

A stronger result is available when each tangent error scales as $aU$ and the sum of measurement and inner solve tolerances scales as $bU^2$ for $U=\lVert R(u_i)\rVert$. For target factor $0\le q<1$ put

```math
\begin{aligned}
D_0&=(1+q)/m,\\[4pt]
C&=b+aD_0+KD_0^2/2.
\end{aligned}
```

Under the response and derivative assumptions of [`Refresh.adaptive_convergence`](../ForceLoop.lean#L11982) with $D_0U_0\le(1-q)r$ and $CU_0\le q$, where $U_0=\lVert R(u_0)\rVert$, the corrected subproblem admits a return within radius $(1+CU)U/m$ of the current trace. Every such run respecting its solve tolerance and holding a zero fixed satisfies $U_{\rm next}\le CU^2$. These are additional accuracy requirements. Repeating a low-accuracy measurement alone need not realize them.

[Study overview](README.md) · [Sources](Reading.md) · [Lean proof index](../ForceProofs.md) · [All plates](figures/coupling.pdf)
