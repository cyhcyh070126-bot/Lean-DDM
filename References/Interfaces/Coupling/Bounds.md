# Force error and physical accuracy

Fix the mesh, load, material history, trace norm and force norm. The statements below use absolute tolerances. To express a result as a percentage, divide by a specified positive reference value. In the [shear study](Shear.md) those scales are the norm of the FE solution trace and the norm of the applied load. The residual of the exact solution would give a zero denominator.

## An exclusion test independent of the accelerator

Let $R(z)=0$ and $M=R+e$. Set $\eta=\lVert M(z)\rVert$. Assume on the region of interest that

```math
\begin{aligned}
m\lVert x-z\rVert &\le \lVert M(x)-M(z)\rVert\\[4pt]
&\le L\lVert x-z\rVert,
\end{aligned}
```

with $0<m\le L$. Every return satisfying $\lVert M(x)\rVert\le\tau$ there obeys

```math
\frac{\max(\eta-\tau,0)}{L}
\le\lVert x-z\rVert\le\frac{\eta+\tau}{m}.
```

The reverse triangle inequality gives the lower bound. Only the upper growth estimate is needed for it. The ordinary triangle inequality gives the upper bound using only lower growth. On a line let $M(x)=a(x-z)-\eta$. For $a=m$ take $x=z+(\eta+\tau)/m$ to attain the upper bound. For $a=L$ take $x=z+\max(\eta-\tau,0)/L$ to attain the lower bound.

* If the upper growth bound covers the entire target ball and $\eta>L\varepsilon+\tau$, there is **no simultaneous pass**. Equality can permit a return on the boundary.
* If $\eta+\tau\le m\varepsilon$, **every accepted return in the region** meets the displacement target. This does not imply existence or entry.
* Between the tests, the two growth bounds alone need not resolve the question. A trajectory can pass close to $z$ before it meets the proxy stop.

See [`bias_distance_lower`](../ForceLoop.lean#L2032), [`bias_distance_upper`](../ForceLoop.lean#L2040), [`incompatible_bias`](../ForceLoop.lean#L2046) and [`safe_bias`](../ForceLoop.lean#L2064). These results apply unchanged to a relaxation, Aitken step or IQN-ILS update that still requires the same proxy stop. A method that refreshes the physical reaction changes the premise.

At a measured state $x$, $\lVert e(x)\rVert>\varepsilon_R+\tau$ rules out a physical residual at most $\varepsilon_R$ together with a learned residual at most $\tau$. This is a pointwise test by [`force_exclusion`](../ForceLoop.lean#L2027). A loose upper estimate above the threshold cannot justify exclusion. In particular one should compare the two subdomains at the same trace, normal orientation and load. With the opposite force sign a nominal balance can leave twice the transmitted force by [`wrong_normal`](../ForceLoop.lean#L3710).

## Exact thresholds for prescribed perturbations

For a fixed error shape $d$ define $M_\alpha(x)=R(x)+\alpha d(x)$. Take the union over the target set $D$ of traces. No continuity or monotonicity is needed for this identity.

```math
\begin{aligned}
S&=\bigcup_{x\in D} S_x,\\[4pt]
S_x&=\{\alpha\ge0:\lVert M_\alpha(x)\rVert\le\tau\}.
\end{aligned}
```

At fixed $x$ set $A=\lVert d(x)\rVert^2$, $B=\langle R(x),d(x)\rangle$, $C=\lVert R(x)\rVert^2-\tau^2$ and $\Delta=B^2-AC$. The test is $A\alpha^2+2B\alpha+C\le0$. For $A>0$ and $\Delta\ge0$ its nonnegative solutions form the interval

```math
[0,\infty)\cap
\left[\frac{-B-\sqrt\Delta}{A},
      \frac{-B+\sqrt\Delta}{A}\right].
```

The intersection may be empty. A negative discriminant gives no solution. When $A=0$ every nonnegative amplitude works if $C\le0$, and none works otherwise. Take the union over $D$ by [`amplitude_union`](../ForceLoop.lean#L2227). If $D$ is compact, the two maps continuous and $S$ bounded and nonempty, the last amplitude is attained by [`amplitude_max`](../ForceLoop.lean#L2318). A vanishing error shape at any qualifying point gives every amplitude by [`all_amplitudes`](../ForceLoop.lean#L2241).

The last amplitude need not mark the first failure. On $[-1,1]$ take $R(x)=x$, $d(x)=1-\ell\max(x,0)$ and $\tau=0$. For $1<\ell<2$ the feasible set is

```math
[0,1]\cup[1/(\ell-1),\infty)
```

by [`two_intervals`](../ForceLoop.lean#L2417). For strict monotonicity of the error along a branch see [order of roots](Path.md).

### Fixed direction

For the affine law $J(x-z)+\alpha d$ with $d\ne0$, work in finite-dimensional real inner product spaces. Separating the sum of the image of the target ball and a residual ball gives the threshold

```math
\alpha_{\max}=
\inf_{\langle v,d\rangle=1}
\big(\varepsilon\lVert J^{\ast}v\rVert+\tau\lVert v\rVert\big).
```

This is necessary and sufficient for **one acceptable trace to exist** at a nonnegative amplitude up to the threshold. It also applies to rank-deficient $J$. If $d$ has a component orthogonal to the range, taking a dual vector in that direction gives a zero threshold at $\tau=0$. When $J$ is invertible and $\tau=0$,

```math
\alpha_{\max}=\frac{\varepsilon}{\lVert J^{-1}d\rVert}.
```

For unit directions, every direction permits a return up to $\tau+\varepsilon\sigma_{\min}$, while some direction permits one up to $\tau+\varepsilon\sigma_{\max}$. Here the extremes are taken over $\lVert J^{\ast}v\rVert$ for unit force vectors. In particular the lower extreme vanishes if the force range has a nonzero orthogonal complement. See [`directional_threshold`](../ForceLoop.lean#L2599), [`limit_inverse`](../ForceLoop.lean#L2625), [`every_direction`](../ForceLoop.lean#L2686) and [`some_direction`](../ForceLoop.lean#L2749).

<p align="center">
  <a href="figures/coupling.pdf#page=23" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/limits-mobile.svg">
      <img src="figures/limits.svg" width="1080" alt="Directional and uniform force limits">
    </picture>
  </a>
</p>

**Fig. 1. Direction and feedback.** Panel (a) uses stiffnesses 1 and 4, unit displacement tolerance and zero residual tolerance. The angle is in degrees from the soft direction. Equal force norms can yield trace errors differing by a factor of four. Panel (b) fixes the smallest stiffness at one and the force tolerance at 0.1. The three lines concern different quantifiers over admissible nonlinear models and returns. The angle of the force error is measured in degrees from the soft direction.

## Nonlinear feedback and field measurements

Translate the desired trace to zero. Let the proxy balance be

```math
Jx+N(x)+b,\qquad N(0)=0,
```

where $J$ is invertible, its smallest singular value is $m>0$ and $N$ is globally $\gamma$-Lipschitz with $0\le\gamma<m$. Put $a=(m-\gamma)\varepsilon$. The largest uniform allowance for $\lVert b\rVert\le\alpha$ depends on the test.

| Requirement for each allowed bias | Necessary and sufficient inequality |
|---|---|
| Every return meeting the residual tolerance for every $N$ meets the target | $\alpha\le a-\tau$ |
| For every $N$ at least one return meets both tests | $\alpha\le a+\tau$ |
| For some $N$ at least one return meets both tests | $\alpha\le(m+\gamma)\varepsilon+\tau$ |

A negative right side makes that uniform requirement infeasible even at zero bias. See [`three_force_limits`](../ForceLoop.lean#L3506). The extremal directions of the adjoint attain the limits. Local information about $N$ alone cannot exclude a distant spurious zero.

Suppose that $b$ is augmented by $P f$ where the field error has norm at most $\alpha$ and $P$ is a nonzero linear assembly operator. For a fixed baseline $b$ already satisfying the first row, write

```math
\begin{aligned}
D(v)&=\varepsilon\lVert J^{\ast}v\rVert-\langle v,b\rangle,\\[5pt]
A(s)&=\inf_{\lVert P^*v\rVert=1}
\big(D(v)+s\lVert v\rVert\big).
\end{aligned}
```

The respective maximal **field** radii are

```math
\begin{aligned}
\alpha_1&=A(-\tau-\varepsilon\gamma),\\[4pt]
\alpha_2&=A(\tau-\varepsilon\gamma),\\[4pt]
\alpha_3&=A(\tau+\varepsilon\gamma).
\end{aligned}
```

These thresholds are uniform over the entire field ball by [`three_field_limits`](../ForceLoop.lean#L3421). For one field with a known direction, the image can be much smaller. When the projection has a nontrivial kernel and attains its norm, two errors of norm $\alpha$ can produce force errors zero and $\alpha\lVert P\rVert$ by [`same_field_norm`](../ForceLoop.lean#L2818). This rules out a universal threshold expressed only as a test-set relative field error.

### A local measurement away from the desired trace

Let $J$ now denote an invertible map **from forces to traces**. At a measured trace $p$ observe $d=-JM(p)$. In local coordinates define

```math
F(u)=u-JM(p+u)+JM(p).
```

Assume $F(0)=0$ and a Lipschitz bound $q<1$ on $\lVert u\rVert\le r$. The target is a ball about $p+z$ with $\lVert z\rVert+\varepsilon\le r$. Over all laws agreeing with this observation, each law has a simultaneous pass if and only if, for **every** $\lVert n\rVert=1$ and $\lVert v\rVert\le q$,

```math
\begin{aligned}
&\langle n+v,d\rangle-\tau\lVert J^{\ast}(n+v)\rVert\\[4pt]
&\qquad\le(1-q^2)(\varepsilon+\langle n,z\rangle).
\end{aligned}
```

The extremal family in the proof adds a term in one direction to a scalar multiple of the identity. To test whether **all** returns are safe, check every $\lVert u\rVert\le r$ satisfying

```math
\langle w,d-u\rangle
\le\tau\lVert J^{\ast}w\rVert+q\lVert u\rVert\lVert w\rVert
```

for every $w$. Each such $u$ must be within $\varepsilon$ of $z$. This latter test alone is vacuous if no return exists. See [`ProbePoint.local_force_iff`](../ForceLoop.lean#L25803), [`ProbePoint.rank_one_iff`](../ForceLoop.lean#L25419) and [`ProbePoint.every_force_iff`](../ForceLoop.lean#L25873).

For a measurement at the target center set $z=0$, take $0\le\varepsilon<r$ and write $d=\alpha d_0$ for fixed $d_0\ne0$. Define

```math
H(s,t)=\inf_{\langle w,d_0\rangle=1}
\big(s\lVert J^{\ast}w\rVert+t\lVert w\rVert\big).
```

By [`ProbePoint.three_amplitudes`](../ForceLoop.lean#L26072) the thresholds for some law and for every law to admit a qualifying return are respectively $H(\tau,(1+q)\varepsilon)$ and $H(\tau,(1-q)\varepsilon)$. To guarantee existence and the accuracy of **every** return inside the checked region for every law, require both

```math
\begin{aligned}
\tau\lVert J\rVert &\le (1-q)\varepsilon,\\[4pt]
\alpha &\le H(-\tau,(1-q)\varepsilon).
\end{aligned}
```

At zero residual tolerance the two existence thresholds reduce to $(1\pm q)\varepsilon/\lVert d_0\rVert$. All these tests compare equations at one fixed physical state.

## The cost of a finite scalar test

The support bounds involve sums of two nonnegative terms. Suppose the desired comparison is $b\le a+c$ for $a,b,c\ge0$. At a test location $0<t<1$ check

```math
b^2\le\frac{a^2}{t}+\frac{c^2}{1-t}.
```

For $a+c>0$ put $w=a/(a+c)$. The infimum over all $t$ is $(a+c)^2$. If $a+c=0$, a single successful test implies $b=0$. For a known band $0\le L<U\le1$ containing $w$, the best $n\ge1$ fixed tests guarantee $b\cos\theta\le a+c$. To construct them solve

```math
\begin{aligned}
\phi(w)&=\arcsin((2w-1)\cos\theta),\\[5pt]
\phi(U)-\phi(L)&=2n\theta.
\end{aligned}
```

There is exactly one solution with $0<\theta<\pi/2$. For $i=0,\ldots,n-1$ take

```math
t_i=\frac{1+\sin(\phi(L)+(2i+1)\theta)}2 .
```

The tests cover the whole interval and no fixed grid of the same size gives a larger guaranteed multiplier in this information model. This is an allowance for replacing a continuum of scalar comparisons. It is unrelated to a percentage of neural prediction error. See [`ScalarTest.field_test`](../ForceLoop.lean#L7252), [`ScalarTest.unique_angle`](../ForceLoop.lean#L9783), [`ScalarTest.spectral_grid`](../ForceLoop.lean#L9768) and [`ScalarTest.band_improves`](../ForceLoop.lean#L9815).

<p align="center">
  <a href="figures/coupling.pdf#page=25" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/grid-mobile.svg">
      <img src="figures/grid.svg" width="1080" alt="Optimal scalar test locations">
    </picture>
  </a>
</p>

**Fig. 2. Cost of testing finitely many shares.** At each $w$ the ordinate in (a) is the percent excess of the tightest of the four limits over $a+c$. Panel (b) gives the maximum excess $100(1/\cos\theta-1)$ for each grid size. The bands are $[0,1]$, $[0.2,0.8]$ and $[0.5,0.8]$. For the full interval $\theta=\pi/(2n+2)$ by [`ScalarTest.unrestricted_angle`](../ForceLoop.lean#L9805). $n$ counts tests. Panel (b) gives the largest excess allowance in percent.

## Exact local reads at one state

When three subdomains contribute to two interfaces, the errors need not be orthogonal. Consider a shared response $u$ acting with opposite signs and two terminal responses $v,w$. Normalize by the terminal uncertainty radius and let

```math
\begin{aligned}
Z&=(c+u+v,\ c-u+w),\\[4pt]
c&=1+h,\qquad h>0,\\[4pt]
|u|&\le D,\qquad |v|,|w|\le1 .
\end{aligned}
```

The independent intervals allow all completions. The two force components sum to at least $2h$. Each read reveals one unknown exactly. The objective is to estimate $Z$ with the smallest **worst relative** Euclidean error over the remaining possibilities. Squaring the tolerance, put

```math
\begin{aligned}
e_0&=\frac{D^2}{D^2+h^2},\\[6pt]
e_1&=\frac1{c^2+h^2},\\[6pt]
e_2&=\frac1{c^2-h+h\sqrt{c^2+1}}.
\end{aligned}
```

Two prescribed reads have optimal squared tolerance $\min(e_0,e_1)$. Choosing the second index after observing the first gives $\min(e_0,e_2)$. In the first branch, observe both terminals. In the adaptive branch, observe $u$ and then the terminal on the side with the smaller shifted center. When $u\ge0$, read $w$ and use $(1-e_2)(c+u)$ for the unknown first component. Reflect the rule for $u<0$. Since $e_2<e_1$ for $h>0$, adapting gives a strict advantage exactly when $e_0>e_2$. See [`Joint.adaptive_iff`](../ForceLoop.lean#L18228), [`Joint.cost_curve`](../ForceLoop.lean#L19042) and the [checks for zero to three reads](check_cost.py).

<p align="center">
  <a href="figures/coupling.pdf#page=21" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/observations-mobile.svg">
      <img src="figures/observations.svg" width="1080" alt="Choosing the second reaction to measure">
    </picture>
  </a>
</p>

**Fig. 3. Value of the second read.** The load margin is $h$. The shared radii are 0.1, 0.25 and 1. Panel (a) plots the optimal fixed relative error bound. Panel (b) plots the reduction in that relative error bound in percent. For small shared uncertainties the best pair can already be the two terminals, leaving no gain from adaptation. The result assumes exact reads on this one state. The [restart analysis](Restart.md) treats errors in a measurement used at subsequent states.

[Study overview](README.md) · [Sources](Reading.md) · [Lean proof index](../ForceProofs.md) · [All plates](figures/coupling.pdf)
