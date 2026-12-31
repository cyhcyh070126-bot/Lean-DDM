# Critical weights for a changing linear response

An error operator may change after every interface update. Testing one column more heavily changes the set of admissible errors. This section gives an exact threshold for that **measurement weight**. The threshold is distinct from the [force bias](Bounds.md) of a fixed learned equation.

## A finite-product characterization

Fix an orthonormal basis $e_i$ of a real space of dimension at least two, a distinguished axis $z=e_j$, and baseline weights $w_i\ge1$ for $i\ne j$. Each step uses a linear discrepancy $A$ satisfying

```math
\langle x,Ax\rangle\le\lVert x\rVert^2
\quad\text{for every }x .
```

Define the axial measurement $H$ and the transverse cost $D$ by

```math
\begin{aligned}
H(A)&=\lVert Az\rVert^2,\\[4pt]
D(A)&=\sum_{i\ne j}w_i\lVert Ae_i\rVert^2.
\end{aligned}
```

The cost at multiplier $g\ge1$ is $H(A)+gD(A)$. For $t\ge0$ set $L=t+2$, $M=2t+2$ and $T_A=(tI+A)/L$. At a fixed budget $B$ each factor may independently have cost at most $B$. Require uniform exponential decay for arbitrary products at each fixed $0\le B<M^2$. The constants may depend on $B$. At $B=M^2$ the admissible discrepancy $-Mzz^\top$ sends $z$ to $-z$ under the update, preventing decay.

Consider all finite lists $W$ of work-admissible matrices with $H(A)<M^2$ at every position. Write $P_W$ for the corresponding product of updates. Keep only lists satisfying $|\langle z,P_W z\rangle|>1$. The price of a list is

```math
p(W)=\min_{A\in W,\ D(A)>0}
\frac{M^2-H(A)}{D(A)} .
```

These lists must contain a positive transverse cost. The critical multiplier is

```math
g_{\ast}=\sup\big(\{1\}\cup\{p(W)\}\big).
```

Uniform decay at **every** fixed subcritical budget holds exactly for $g\ge g_{\ast}$. Equality belongs to the stable range. See [`critical_weight_iff`](../DualPrimal.lean#L23940), [`critical_weight_least`](../DualPrimal.lean#L23948) and [`critical_weight_witness`](../DualPrimal.lean#L24071). This formula takes a supremum over finite products of unrestricted length. In general it is a variational characterization.

For the lower bound, a list above the proposed price can be combined with a rank-one axial discrepancy to produce arbitrarily long products without uniform decay at a single subcritical budget. For the upper bound, rank-one input and output tests convert the axial bound into a norm bound on all products below the open cap. Moving to a fixed smaller budget supplies strict geometric decay by a common rescaling. The [dependency index](../Proofs.md) separates these two arguments.

## Reduction to three coordinates

In dimension at least three let $m_1\le m_2$ be the two smallest transverse prices, counted with multiplicity. Write $G_3(t)$ for the critical multiplier in three dimensions at unit baseline prices. Then

```math
\begin{aligned}
g_{\ast}&\ge\max(1,G_3(t)/m_2),\\[5pt]
g_{\ast}&\le\max(1,G_3(t)/m_1).
\end{aligned}
```

If the minimum occurs twice the two bounds coincide. In a single move the axial direction and the input and output transverse parts span at most three dimensions. Compressing each move while matching axial component and transverse length suffices for a whole product. The transverse basis may change at each step. See [`critical_weight_compare`](../DualPrimal.lean#L26935), [`critical_weight_lower_three`](../DualPrimal.lean#L26964), [`critical_weight_upper_three`](../DualPrimal.lean#L26952) and [`critical_weight_three`](../DualPrimal.lean#L26980).

At a common rescaling $a\ge1$, the exact rule is $g_{\ast}(aw)=\max(1,g_{\ast}(w)/a)$ by [`critical_weight_scale`](../DualPrimal.lean#L24794). In particular $g_{\ast}=1$ at $t=0$ by [`critical_weight_zero`](../DualPrimal.lean#L24922).

## The gap to a common quadratic form

For an axial weight $p>0$, ask for one nonincreasing energy on the whole open family,

```math
E_p(x)=\lVert x\rVert^2+(p-1)\langle z,x\rangle^2.
```

The least multiplier for such a form is $g_Q$. The admissible values of $p$ for each step intersect exactly when every pair of restrictions is compatible. See [`metric_interval`](../DualPrimal.lean#L27003) and [`metric_weight_iff`](../DualPrimal.lean#L27192). If the lowest transverse price occurs at least twice this also characterizes existence of any common positive quadratic form by [`common_form_iff`](../DualPrimal.lean#L27471).

<p align="center">
  <a href="figures/coupling.pdf#page=26" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/weights-mobile.svg">
      <img src="figures/weights.svg" width="1080" alt="Stability and a common quadratic bound">
    </picture>
  </a>
</p>

**Fig. 1. Critical multipliers.** Panel (a) shows upper endpoints of the verified intervals as the minimum transverse price increases, at $t=2$. Panel (b) divides the multiplier by $t^3$ at unit minimum price. The shaded region bounds the switching threshold for $t\ge18$. The horizontal line is the common limiting coefficient. The [plot data](data/weights.csv) use the proved inequalities. Panel (a) varies the minimum transverse price. Panel (b) divides each multiplier by the cube of the step shift.

For $t=2$ with at least one transverse price equal to one, any dimension at least two gives

```math
\begin{aligned}
12.570137 &< g_{\ast} \le 12.570138,\\[5pt]
12.980696 &< g_Q \le 12.980697 .
\end{aligned}
```

A three-step obstruction gives the first lower bound. An invariant region with a curved boundary and linear facets gives the upper one. For the quadratic obstruction, a pair of conflicting restrictions and reflected copies rule out even general common forms on an explicit range of fixed budgets. See [`critical_weight_three_steps`](../DualPrimal.lean#L24939), [`critical_weight_cap`](../DualPrimal.lean#L26474), [`critical_weight_bracket`](../DualPrimal.lean#L26486), [`metric_weight_bracket`](../DualPrimal.lean#L28383) and [`stable_without_quadratic`](../DualPrimal.lean#L27570).

More generally, for minimum price $m\le12.570138$ with $m\ge1$, [`profile_gap`](../DualPrimal.lean#L28540) gives

```math
0.410558\lt m(g_Q-g_{\ast})\lt 0.410560.
```

With $m=1$ the cubic bounds for $t\ge18$ are

```math
\frac{(M^2-1)(t-1)}{16}
\lt g_{\ast}\le\frac{(t+10)^3}{4}.
```

For each fixed profile with minimum $m$, both $g_{\ast}/t^3$ and $g_Q/t^3$ tend to $1/(4m)$. The ratio $g_Q/g_{\ast}$ tends to one. See [`critical_weight_cubic_lower`](../DualPrimal.lean#L24728), [`critical_weight_cubic_upper`](../DualPrimal.lean#L24459), [`critical_weight_profile`](../DualPrimal.lean#L24815), [`metric_weight_profile`](../DualPrimal.lean#L28567) and [`metric_weight_ratio`](../DualPrimal.lean#L28603).

## Varying the budget at fixed prices

Write $q_j=1$, $q_i=g w_i$ for $i\ne j$ and choose $Q\ge\max_i q_i$. Put $C=M\sqrt Q$. Let $\beta$ be the infimum of $M^2$ and all budgets $D\ge1$ admitting a finite product of norm at least $C$. Decay holds exactly for $B<\beta$ by [`budget_limit_iff`](../DualPrimal.lean#L29147). The plateau $\beta=M^2$ begins at $g_{\ast}$ by [`budget_plateau`](../DualPrimal.lean#L29442).

For $n\ge1$, let $B_n$ be the infimum of $M^2$ and all nonnegative budgets admitting a product of length $n$ with norm at least one. Define

```math
J=2ML\big(\sqrt{2Q}(M+1)+M\big).
```

Then

```math
B_n\le\beta\le
\min\left(M^2,B_n+\frac{J\log C}{n}\right).
```

A finite-horizon lower bound can only improve on multiples of the horizon, $B_n\le B_{kn}$ for $k\ge1$. See [`budget_window_enclosure`](../DualPrimal.lean#L29367), [`budget_window_limit`](../DualPrimal.lean#L29387) and [`budget_window_multiple`](../DualPrimal.lean#L29402). This comparison estimates the **budget** at a fixed weight. A near-plateau value by itself does not give an error bar for the critical **weight**.

[Study overview](README.md) · [Sources](Reading.md) · [Lean proof index](../ForceProofs.md) · [All plates](figures/coupling.pdf)
