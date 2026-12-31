# Primal stiffness and optimal diagonal averaging

[Reference matrices](Bounded.md) · [Source comparisons](ScalingSources.md#primal-coupling-and-mixed-tests) · [Lean dependencies](Proofs.md) · [Vector plates](scaling.pdf?raw=1)

The conditioning of a BDDC operator depends on how the averaging weights are chosen. Fixing the weights before observing the jump gives a minimax problem. Allowing the weights to depend on the jump reverses the order of optimization. For the trace matrices below, with two dual coordinates and one primal coordinate, both problems admit explicit solutions.

For the family below the largest ratio of their values is $8-4\sqrt{3}$. The same parameters maximize their difference. The worst jump can change discontinuously even as the values converge. A weighted test with at most two jumps recovers the fixed optimum throughout the parameter range.

## Elimination of the primal coordinate

Replace the common diagonal entry $14$ in the [reference problem](Bounded.md#the-trace-problem) by $\tau/2$. The matrices are

```math
\begin{aligned}
 B_\tau&=\begin{pmatrix}
 1/2&1/4&1\\[4pt]
 1/4&1/2&1\\[4pt]
 1&1&\tau/2
 \end{pmatrix},\\[9pt]
 A_\tau&=\mathrm{diag}(1,1,\tau)-B_\tau .
\end{aligned}
```

Both forms are [positive definite exactly for](DualPrimal.lean#L6807) $\tau>16$. The jump is $(x,y,0)$, with $(x,y)\ne(0,0)$. Eliminate the common trace, including its free primal value, by [completing the square](DualPrimal.lean#L6817). The [minimum energy](DualPrimal.lean#L6825) is

```math
J_\tau=\frac{3(x^2+y^2)}{16}
       -\frac{(x+y)^2}{\tau}.
```

Write the two averaging weights as $1/2+s/4$ and $1/2+t/4$. A half-width $h\ge0$ gives $|s|,|t|\le a=4h$. The quotient separates into a scalar factor $m$ and a normalized quotient.

```math
\begin{aligned}
 b&=\frac{16}{3\tau-16},\qquad m=\frac{1+b}{3},\\[7pt]
 D_b&=x^2+y^2-2bxy,\\[5pt]
 Q_{s,t}&=3(x^2+y^2)\\[4pt]
 &\quad +(sx-y)^2+(ty-x)^2.
\end{aligned}
```

The [minimum input](DualPrimal.lean#L6837) is $D_b/(16m)$ and the [complementary energy](DualPrimal.lean#L6898) is $Q_{s,t}/16$. Thus the physical quotient is $mQ_{s,t}/D_b$. The local forms realize [the range](DualPrimal.lean#L6766) $0<b<1/2$. The normalized problem makes sense for $0\le b<1$. All computations use real jumps and real diagonal entries.

Define $C$ and $V$ in normalized units. In each expression the weight box and the set of nonzero jumps are the same.

```math
\begin{aligned}
 C&=\min_{s,t}\max_{x,y}
     \frac{Q_{s,t}(x,y)}{D_b(x,y)},\\[9pt]
 V&=\max_{x,y}\min_{s,t}
     \frac{Q_{s,t}(x,y)}{D_b(x,y)} .
\end{aligned}
```

For fixed weights the [least eigenvalue](DualPrimal.lean#L6955) of the assembled operator is one. Its greatest eigenvalue is the maximum of the physical quotient. Hence $mC$ is the best fixed condition number. The quantity $mV$ measures what a single test can force when the weights are fitted after observing that test.

## Two thresholds

Let $z$ denote the saturation point for the fixed weights, in offset units. The second threshold $\sigma$ concerns the fitted value.

```math
\begin{aligned}
 z&=\begin{cases}
 \dfrac{4b}{1+\sqrt{1-4b^2}},
           & b<2/5,\\[8pt]
 1, & b\ge 2/5,
 \end{cases}\\[9pt]
 \sigma&=\min(4b,1).
\end{aligned}
```

The [unique optimal fixed pair](DualPrimal.lean#L7347) is $s=t=u=\min(a,z)$. The equal jump $(1,1)$ gives its maximum. Indeed, with $f_b(u)=b(4+u^2)-2u$,

```math
\begin{aligned}
 C&=\frac{3+(1-u)^2}{1-b},\\[8pt]
 CD_b-Q_{u,u}
   &=\frac{f_b(u)}{1-b}(x-y)^2 .
\end{aligned}
```

The [residual](DualPrimal.lean#L6294) is nonnegative. If $u=a$ or $u=1$, the equal jump alone certifies optimality. When $f_b(u)=0$, combine the residuals $Q_{s,t}-CD_b$ at $(1,1)$ and $(1,-1)$ with respective multipliers $1+u$ and $1-u$. Their sum is $2[(s-u)^2+(t-u)^2]$. This gives [uniqueness](DualPrimal.lean#L6308) without imposing equality of the two weights.

For the reversed order, a [strict gap](DualPrimal.lean#L6569) occurs exactly when $0<b<2/5$ and $a>z$. At $a=z$ with $b<2/5$, every aligned ratio from $z$ through one [ties for the maximum](DualPrimal.lean#L8593). The fitted value [decreases strictly](DualPrimal.lean#L8612) until $a=\sigma$. Its [limiting value](DualPrimal.lean#L6520) is

```math
 M=\max\left\{4,\frac{3}{1-b}\right\}.
```

The first term is the quotient on an axis. The second is the lower bound from the aligned jump $(1,1)$. For $0<b<2/5$ the [largest gap at fixed coupling](DualPrimal.lean#L8647) is $m(4+z^2-M)$, attained exactly for $a\ge\sigma$. For larger couplings the two thresholds coincide and the gap is zero at every width.

<p align="center">
  <a href="phase.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/phase-mobile.svg">
      <img src="phase.svg" width="1080" alt="Two half-width thresholds as functions of coupling and the saturated difference of the physical quotients">
    </picture>
  </a>
</p>

**Fig. 1. Thresholds and limiting difference.** Panel (a) uses $h=a/4$. At $\tau=28$ the two thresholds are [exactly](DualPrimal.lean#L6747) $1/8$ and $4/17$. Panel (b) shows the difference in physical units. The [438 couplings](phase.csv) include $b=4/17$, where the difference reaches $7/68$. The [assembly checks](check_scaling.py) compare the result with the full operator. $b$ denotes the coupling and $h$ the weight half-width. The gap is a difference of energy quotients.

Over the whole family, the two [sharp inequalities](DualPrimal.lean#L8663) are

```math
\begin{aligned}
 \frac{C}{V}&\le 8-4\sqrt{3},\\[9pt]
 m(C-V)&\le\frac{5}{12}(4-2\sqrt{3})^2 .
\end{aligned}
```

Equality in either holds exactly at $b=1/4$ and $a\ge1$, or $\tau=80/3$ and $h\ge1/4$. For the ratio, use $C=4+z^2$ in the strict region and test $V$ against both terms in $M$. The bounds $1+z^2/4$ and $1+(1-z)^2/3$ cross at $z=4-2\sqrt{3}$. For the saturated difference on $0<b<2/5$, the factor $m$ varies with $b$. Substituting $b=2z/(4+z^2)$ gives [strict increase](DualPrimal.lean#L7151) up to the crossing and [strict decrease](DualPrimal.lean#L7165) thereafter, the latter expressed using $1-z$. For $b\ge2/5$ the gap remains zero. The [scalar comparison](DualPrimal.lean#L7060) also admits a free positive parameter in place of three. The trace calculation here uses three.

<p align="center">
  <a href="primal.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/primal-mobile.svg">
      <img src="primal.svg" width="1080" alt="Fixed and fitted values against primal stiffness and four normalized fitted quotients against jump ratio">
    </picture>
  </a>
</p>

**Fig. 2. Primal stiffness and jump direction.** Panel (a) shows saturated values over $17\le\tau\le48$ on a logarithmic horizontal scale. The dots mark selected assembled eigenvalues. Panel (b) divides each fitted quotient by its value on an axis. The three narrow cases use $h=1/4$. At $b=h=1/4$ all aligned ratios tie. Holding $b$ fixed and increasing the half-width to $1/2$ leaves exactly the two endpoint ratios. $\tau$ is the primal stiffness and $r$ is the component ratio. [Directional data](primal.csv)

## Selection of the worst jump

Sorting the absolute components and choosing like signs reduces the fitted maximum to one real variable. Write $r$ for the smaller absolute component divided by the larger one, and $`\xi_+=\max(0,\xi)`$. The [reduction](DualPrimal.lean#L6425) allows independent signs of the original components and includes the axes.

```math
\begin{aligned}
 N_a(r)&=3(1+r^2)+(r-a)_+^2\\[4pt]
 &\quad +(1-ar)_+^2,\\[6pt]
 V&=\max_{0\le r\le1}
       \frac{N_a(r)}{1+r^2-2br}.
\end{aligned}
```

Suppose $z<a<\sigma$. The [unique maximizing ratio](DualPrimal.lean#L6699) lies strictly between zero and $a$. It solves $H(r)=0$, where

```math
\begin{aligned}
 H(r)&=4b-a-(1-a^2)r\\[3pt]
 &\quad+[a-b(3+a^2)]r^2.
\end{aligned}
```

At zero the polynomial is positive. At $a$ it equals $(1-a^2)f_b(a)<0$. For a root $x$ in this interval put $V_x=N_a(x)/D_b(1,x)$. On $0\le r\le a$,

```math
\begin{aligned}
  &V_x D_b(1,r)-N_a(r)\\[5pt]
  &\quad=(V_x-3-a^2)(r-x)^2 .
\end{aligned}
```

The coefficient is $(1-a^2)/(1-x^2)>0$. For $a<r\le1$, subtracting the quotient at $a$ and clearing the positive denominators gives $2f_b(a)(r-a)(1-ar)$, strictly negative for $r>a$. These [comparisons](DualPrimal.lean#L6635) establish global optimality. The fitted value is the larger root in $v$ of

```math
\begin{aligned}
 0={}&(1-b^2)v^2\\[4pt]
     &-(7+a^2-2ab)v\\[4pt]
     &+3(4+a^2).
\end{aligned}
```

### A discontinuous choice of direction

At $b=1/4$ and $a=1$, [every ratio maximizes](DualPrimal.lean#L6714) the quotient. For $a>1$ only [zero and one](DualPrimal.lean#L6719) do. To approach the common tie while prescribing the unique worst ratio, fix $0<r<1$ and let $r<a<1$. Solving $H(r)=0$ for $b$ gives

```math
 b_r(a)=
 \frac{a(1-r^2)+(1-a^2)r}
      {4-(3+a^2)r^2}.
```

Each such [path](DualPrimal.lean#L7416) lies in the intermediate region and [converges](DualPrimal.lean#L7439) to $(b,a)=(1/4,1)$. Along that path the maximizing ratio remains $r$. Two distinct ratios force two different limits. Thus [no selection of maximizing ratios](DualPrimal.lean#L7476) on the physical parameter domain is continuous at this point.

<p align="center">
  <a href="fan.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/fan-mobile.svg">
      <img src="fan.svg" width="1080" alt="Four coupling paths converge to the same tie while their unique maximizing ratios stay separated">
    </picture>
  </a>
</p>

**Fig. 3. Approach to the common tie.** The four prescribed ratios are $0.10$, $0.30$, $0.60$ and $0.70$. The dotted curve holds $b$ fixed at $1/4$. Its limiting ratio is $\sqrt{6}-2$. The vertical segment in (b) denotes the complete maximizing set at the common endpoint. The final row of the [141 widths](fan.csv) records the incoming limit for the dotted curve. The remaining rows give 700 cases with a unique maximizing ratio. $h$ is the weight half-width, $b$ the coupling parameter and $r$ the component ratio.

### Rate of approach

For $0<b<1/2$ and $z<a<1$, define a nonnegative rate $w$. It accounts for directions on the axis as well as those in the interior.

```math
\begin{aligned}
 w&=\frac{(4b-a)_+}{1-a^2},\\[8pt]
 r&=\frac{2w}{1+\sqrt{1+4w(w-b)}},\\[8pt]
 V&=4+\frac{(4b-a)_+r}{1-br}.
\end{aligned}
```

Indeed, the [stationary equation](DualPrimal.lean#L7508) reduces to $w(1-r^2)=r(1-br)$, with $r=0$ on the saturated branch. The [ratio formula](DualPrimal.lean#L7525) takes the root in $[0,1)$. Substituting into the quotient gives the [value formula](DualPrimal.lean#L7540).

As $b\to1/4$ and $a\uparrow1$, a [finite limiting rate](DualPrimal.lean#L7566) determines the limiting ratio by substitution. A [rate tending to infinity](DualPrimal.lean#L7576) forces $r\to1$. On the fixed line $b=1/4$, the rate is $1/(1+a)$, so the [incoming ratio](DualPrimal.lean#L7592) tends to $\sqrt6-2$. The value tends to four in normalized units along every such approach, since the denominator $1-br$ stays bounded away from zero.

## Two jumps with common weights

A single jump permits the two weights to fit that jump alone. A mixture tests the same pair of weights on several directions. Let $X$ be a normalized second moment with entries $u,v$ on the diagonal and $w$ off the diagonal. A single jump $d$ contributes $dd^\top/D_b(d)$.

```math
\begin{aligned}
 u,v&\ge0,\qquad w^2\le uv,\\[4pt]
 u+v-2bw&=1.
\end{aligned}
```

Every such moment has a [representation by at most two jumps](DualPrimal.lean#L8141). A [single jump](DualPrimal.lean#L8130) suffices precisely when $uv=w^2$. The normalized mean at common offsets is

```math
\begin{aligned}
 \Phi(X;s,t)&=(4+s^2)u+(4+t^2)v\\[4pt]
 &\quad-2(s+t)w .
\end{aligned}
```

Maximizing the minimum of $\Phi$ over these moments [recovers the fixed value](DualPrimal.lean#L8082) $C$. In particular, $V<C$ holds exactly when [every optimal moment has rank two](DualPrimal.lean#L8047). This equivalence includes existence. The [comparison with Sion and spectral approximation](ScalingSources.md#primal-coupling-and-mixed-tests) relates the result to the general minimax framework.

In the strict region $0<b<2/5$ and $a>z$, the [unique optimal moment](DualPrimal.lean#L7705) is

```math
 X_{\ast}=\frac{1}{2(1-bz)}
 \begin{pmatrix}1&z\\ z&1\end{pmatrix}.
```

To see why, evaluate $\Phi$ at $s=t=z$. Every feasible moment gives $C$ there. Since both weights lie strictly inside the box, an optimal moment must satisfy $zu=w=zv$. The trace constraint fixes the normalization. Conversely, the [difference](DualPrimal.lean#L7694) from $C$ is $[(s-z)^2+(t-z)^2]/[2(1-bz)]$ at this moment.

The boundary allows additional solutions. At $0<b<2/5$ and $a=z$, the optimal moments satisfy [the inequalities](DualPrimal.lean#L8014) $zu\le w$ and $zv\le w$. Some are rank one and others are rank two. Across all normalized parameters, [uniqueness](DualPrimal.lean#L8163) holds exactly when $b>0$ and either $b\ge2/5$ or $a\ne z$.

The [two jumps](DualPrimal.lean#L7791) $(1,1)$ and $(1,-1)$ realize $X_{\ast}$ with probabilities $`p_+`$ and $`1-p_+`$, where

```math
 p_+=\frac{(1+z)(1-b)}{2(1-bz)} .
```

For $\tau=28$ and $h=1/4$, take an arbitrary aligned probability $p\in[0,1]$. Minimizing the physical mean over the two independent offsets yields [the same offset](DualPrimal.lean#L8241) in both coordinates and an explicit value $E(p)$.

```math
\begin{aligned}
 s=t&=\frac{34p-13}{13+8p},\\[8pt]
 E(p)&=\frac74-\frac{3(13-20p)^2}{52(13+8p)}.
\end{aligned}
```

<p align="center">
  <a href="mixed.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/mixed-mobile.svg">
      <img src="mixed.svg" width="1080" alt="Common offset for two normalized jumps and the optimized mean as the probability of the aligned jump varies">
    </picture>
  </a>
</p>

**Fig. 4. Common weights versus individual fits.** In (a) the mean for probabilities $13/20$ and $7/20$ is minimized at $s=t=1/2$, or weights $5/8$ on the right trace. In (b) each of the [401 probabilities](mixed.csv) gives a new fit over the full box. The maximum $7/4$ occurs [only at](DualPrimal.lean#L8266) $13/20$. The [worst individual fit](Bounded.md) is $28/17$. The mean exceeds that value [precisely for](DualPrimal.lean#L8394) $13/34<p<143/150$. The probability in (b) is that of the aligned jump.

## Sensitivity of a fixed operator

How much can a diagonal weight move if the condition number is within a specified tolerance of its optimum? Assume $0<b<2/5$ and $a>z$. Write $\kappa(s,t)$ for the assembled condition number and $\kappa_{\ast}=mC$. Measure displacement in offset units.

```math
\begin{aligned}
 d&=\max\{|s-z|,|t-z|\},\\[5pt]
 \Delta&=1+z^2-2bz,\\[5pt]
 L&=\frac{2z(1-z^2)}{\Delta},
 \qquad S=mL .
\end{aligned}
```

The [largest uniform linear coefficient](DualPrimal.lean#L8539) is $S$. In particular,

```math
 \kappa(s,t)-\kappa_{\ast}\ge S d .
```

Thus a condition number at most $\kappa_{\ast}+\varepsilon$ limits the error of each **averaging weight** to $\varepsilon/(4S)$. The factor four converts the offsets to weights.

To see the two [one-sided estimates](DualPrimal.lean#L8450), suppose the first offset realizes the distance $d$. For $s=z+d$, use the jump $(1,0)$. For $s=z-d$, use $(z,1)$. This second test eliminates the term linear in $t-z$. Interchanging coordinates covers the other case.

To rule out a larger coefficient, put $e=1-2z^2-L(z-b)$ and take the path

```math
 (s,t)=(z-d,z+ed).
```

Here $|e|<1$. The [linear residual](DualPrimal.lean#L8496) in $Q_{s,t}-(C+Ld)D_b$ is $-(2z+L)d(x-zy)^2$. Bounding the quadratic remainder gives, for $0<d\le a-z$,

```math
 S < \frac{\kappa(s,t)-\kappa_{\ast}}{d}
   \le S+\frac{md}{1-b}.
```

The [strict inequality](DualPrimal.lean#L8478) holds at every positive distance in the box. Its coefficient is sharp by the [upper estimate](DualPrimal.lean#L8508) on this path.

<p align="center">
  <a href="sharp.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/sharp-mobile.svg">
      <img src="sharp.svg" width="1080" alt="Sharp linear coefficient across couplings and the secant approaching its limiting value along a prescribed weight perturbation">
    </picture>
  </a>
</p>

**Fig. 5. Growth above the optimum.** In (a) the endpoints are limits of the open branch. The maximum $S\approx0.317164$ occurs at $b\approx0.271838$, distinct from the coupling maximizing the gap between the two orders of optimization. In (b) $\tau=28$, $a=1$, and [the coefficient](DualPrimal.lean#L8582) is $7/23$. The upper curve is $7/23+7d/13$. The [table](sharp.csv) gives the limiting slope at zero and the secants for positive displacements. $b$ is the coupling parameter. Panel (b) divides the excess by the offset distance.

For the first panel substitute $b=2z/(4+z^2)$. The [derivative](DualPrimal.lean#L8789) of $S$ with respect to $z$ has the opposite sign to

```math
\begin{aligned}
 P(z)={}&z^8+8z^5+35z^4\\[4pt]
      &+32z^3+40z^2-16z-16 .
\end{aligned}
```

The [unique maximum](DualPrimal.lean#L8850) occurs at the positive root. The [rational enclosures](DualPrimal.lean#L8894) verify both rounded coordinates. The [source notes](ScalingSources.md#sharp-growth-of-the-fixed-quotient) discuss directional derivatives and sharp minima.

## Contact at a positive displacement

The one-sided jump tests also retain a quadratic term. With the linear coefficient $S$ fixed as above, the [assembled estimate](DualPrimal.lean#L9032) for $a\ge z$ is

```math
\begin{aligned}
 \kappa(s,t)-\kappa_{\ast}
    &\ge S d + T d^2,\\[6pt]
 T&=m\,\frac{z^2}{\Delta}.
\end{aligned}
```

For $e<0$, the coefficient $T$ is [the largest possible](DualPrimal.lean#L9053) with this linear term. The proof uses a finite perturbation of a single offset. Set

```math
\begin{aligned}
 d_{\ast}&=\frac{-e\Delta}{z(1-bz)},\\[7pt]
 (s,t)&=(z-d_{\ast},z).
\end{aligned}
```

The step [stays in the box](DualPrimal.lean#L8977). The difference between the proposed normalized ceiling times $D_b$ and $Q_{s,t}$ is a [nonnegative multiple](DualPrimal.lean#L8992) of $(x-zy)^2$. The jump $(z,1)$ gives equality. This argument for optimality of the second coefficient uses $e<0$.

<p align="center">
  <a href="contact.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/contact-mobile.svg">
      <img src="contact.svg" width="1080" alt="Physical excess and the gap above the quadratic bound for a perturbation of one diagonal offset">
    </picture>
  </a>
</p>

**Fig. 6. A second point of contact.** Take $\tau=208/9$, $b=3/10$ and $a=1$. Then $z=2/3$, $e=-7/47$ and $T=26/141$. Besides the minimum at $d=0$, the bound is attained at $d=7/24$, where $(s,t)=(3/8,2/3)$. The [greatest eigenvalue](DualPrimal.lean#L9091) there is $65/32$ and its increase is $91/864$. The [481 displacements](contact.csv) follow the path $s=z-d$, $t=z$. Panel (b) resolves the difference on $0\le d\le 2/5$. The excess in (b) is measured above the bound.

## Sharp curvature at the reference stiffness

The finite contact argument uses negative tilt. At $\tau=28$ the tilt is positive. Here $b=4/17$, $m=7/17$, $z=1/2$ and $e=7/23$. For $a>1/2$, the [largest quadratic coefficient](DualPrimal.lean#L9189) with the sharp linear term fixed is

```math
\begin{aligned}
 T_{\ast}
    &=m\,\frac{z^2+e^2}{\Delta}
      =\frac{5075}{36501},\\[8pt]
 \kappa(s,t)
    &\ge\frac74+\frac7{23}d+T_{\ast}d^2 .
\end{aligned}
```

The [inequality is strict](DualPrimal.lean#L9179) at every positive distance. The coefficient exceeds $7/69$, the one obtained by keeping the original test direction fixed, by a factor of $725/529$.

**A moving direction.** Suppose the first coordinate realizes $d$. If $s=z+d$, the axis $(1,0)$ suffices. For $s=z-d$ use the jump $(z+ed,1)$. Put $q=T_{\ast}/m$ and evaluate both forms on that jump. Direct [expansion](DualPrimal.lean#L9122) gives

```math
\begin{aligned}
 &Q_{s,t} - \left(\frac{17}4+\frac{17}{23}d+qd^2\right)D_b\\[7pt]
 &= (t-z-ed)^2\\[5pt]
 &\qquad+\frac{112d^3(10577d+15318)}{19309029}.
\end{aligned}
```

The last term is positive for $d>0$. [Exchanging coordinates](DualPrimal.lean#L9146) covers the case in which the second offset moves farther.

**Sharpness.** Take the ray $(s,t)=(z-d,z+ed)$ for $0<d\le\min(1/2,a-z)$. For a general jump put $u=x-zy$. After subtracting the same multiple of $D_b$, the residual equals

```math
\begin{aligned}
 &-\frac{40}{23}du^2
 +\frac{24176}{36501}d^2u^2\\[6pt]
 &\qquad +\frac{9992}{12167}d^2uy .
\end{aligned}
```

Use $2duy\le u^2+d^2y^2$ and $D_b\ge(13/17)y^2$ to bound this expression [from above](DualPrimal.lean#L9159) by $17d^3D_b/13$. Returning to the assembled eigenvalue gives

```math
\begin{aligned}
 K(d)&=\frac{\kappa(s,t)-7/4-(7/23)d}{d^2},\\[8pt]
 0&\lt K(d)-T_{\ast}\le\frac7{13}d .
\end{aligned}
```

A larger coefficient would violate this inequality at sufficiently small positive $d$.

<p align="center">
  <a href="tilt.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/tilt-mobile.svg">
      <img src="tilt.svg" width="1080" alt="The curvature ratio tends to 5075/36501 from above. The gap on the tangent ray is bounded by a linear function of the displacement.">
    </picture>
  </a>
</p>

**Fig. 7. Curvature on the tangent ray.** Both panels use $h=1/4$. Panel (a) compares the curvature ratio $K(d)$ with the fixed-direction and moving-direction lower bounds. The open circle marks its limit at zero. Panel (b) resolves the excess over the sharp coefficient down to $d=2^{-40}$. The [436 rows](tilt.csv) include the limiting value. The numerical calculation rationalizes the root of the two-dimensional pencil to avoid subtracting nearly equal eigenvalues. The excess in (b) is measured above the limiting ratio.

## Reproduction

The [Lean file](DualPrimal.lean) contains the two local forms, the assembled operator, the order of optimization, the limiting arguments and the growth bounds. The [direct dependencies](Proofs.md) come from the proof terms. With the pinned Lean environment and Python dependencies in the [repository instructions](../../README.md#reproduce-the-results), run the following from the repository root.

```sh
lake env python References/Interfaces/replay.py
python References/Interfaces/scaling.py
python References/Interfaces/check_scaling.py --plates
```

The [numerical study](scaling.py) and [independent checks](check_scaling.py) use the recorded trace matrices. Floating-point eigenvalues test the implementation and plotted samples. The mathematical inequalities are statements over the reals. The [literature comparison](ScalingSources.md) identifies related results and their hypotheses. The constants in this chapter refer to the given trace family.
