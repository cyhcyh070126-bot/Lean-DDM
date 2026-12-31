# Bounded diagonal averaging on a two-subdomain interface

[Trace matrices](Contrast.md#two-diagonal-weights) · [Proof dependencies](Proofs.md) · [Source comparisons](ScalingSources.md#bounded-weights-and-the-order-of-optimization) · [Vector figures](scaling.pdf?raw=1)

In this example, fitting two weights to a single interface jump gives the optimal fixed spectral bound exactly when the allowed half-width is at most $1/8$. Beyond that threshold the fixed bound stays at $7/4$, while the worst fitted value falls to $28/17$ at half-width $4/17$. Even after both values stabilize, jumps close to an axis remain sensitive to the weight bounds.

The [extension to variable primal stiffness](Phases.md) keeps both dual blocks fixed. It locates both thresholds for every member of the family and determines the largest ratio between the corresponding values.

## The trace problem

Consider balancing domain decomposition by constraints (BDDC) with two dual coordinates and one common primal coordinate. The local real [positive definite forms](DualPrimal.lean#L3894) have matrices

```math
\begin{aligned}
 B&=\begin{pmatrix}
 1/2&1/4&1\\[4pt]
 1/4&1/2&1\\[4pt]
 1&1&14
 \end{pmatrix},\\[9pt]
 A&=\mathrm{diag}(1,1,28)-B.
\end{aligned}
```

Write $A[u]=u^\top A u$ and likewise for $B$. The local traces $u$ and $u-d$ differ by a jump $d=(x,y,0)$. In all extrema over $d$, exclude the zero jump. A pair $w=(s_1,s_2)$ defines the correction $Wd=(s_1x,s_2y,0)$. The common trace after averaging is $u-Wd$. The entries of $w$ multiply the right trace, and their complements multiply the left trace. Both entries lie in the same closed interval.

```math
\begin{aligned}
 I_h&=[1/2-h,1/2+h],\\[5pt]
 w&\in I_h^2,\qquad h\ge0.
\end{aligned}
```

For $h\le1/2$ each coordinate is a convex combination. Larger intervals permit signed weights. Define the minimum input energy $J$, the complementary energy $Q$ and their quotient $R$ by

```math
\begin{aligned}
 J(d)&=\min_u\{A[u]+B[u-d]\},\\[6pt]
 Q(w,d)&=A[Wd]+B[Wd-d],\\[6pt]
 R(w,d)&=\frac{Q(w,d)}{J(d)}.
\end{aligned}
```

[Minimizing over all three coordinates](DualPrimal.lean#L3918), including the common primal value, and [expanding the correction](DualPrimal.lean#L4105) give

```math
\begin{aligned}
112J &= 17(x^2+y^2)-8xy,\\[6pt]
112Q &= 21(x^2+y^2)\\[4pt]
 &\quad+7\big((4s_1-2)x-y\big)^2\\[4pt]
 &\quad+7\big((4s_2-2)y-x\big)^2.
\end{aligned}
```

For a fixed pair, the [assembled energy criterion](DualPrimal.lean#L4963) identifies $Q\le cJ$ on every jump with an energy bound for the complementary projection on the partially assembled space. The [spectral calculation](DualPrimal.lean#L5085) gives smallest eigenvalue one and largest eigenvalue $\max_d R(w,d)$ for the preconditioned operator.

## Two thresholds

Let $C(h)$ be the smallest spectral condition number attainable with one fixed pair. Let $m_h(d)$ be the minimum quotient when the weights can depend on $d$. Then $V(h)$ is the largest of these fitted values.

```math
\begin{aligned}
 C(h)&=\min_{w\in I_h^2}\max_d R(w,d),\\[7pt]
 m_h(d)&=\min_{w\in I_h^2}R(w,d),\\[7pt]
 V(h)&=\max_d m_h(d).
\end{aligned}
```

The Lean proofs establish attainment for the [fixed optimum](DualPrimal.lean#L4828) and the [worst fitted value](DualPrimal.lean#L4790). The inequality $V(h)\le C(h)$ holds because any fixed pair remains available for each jump. Only $C(h)$ describes the best fixed linear preconditioner in this class. For the distinction between prescribed test jumps and weights recomputed during iteration, see the [comparison with Čertíková et al.](ScalingSources.md#averaging-a-prescribed-jump).

<p align="center">
  <a href="bounded.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/bounded-mobile.svg">
      <img src="bounded.svg" width="1080" alt="The fixed and fitted values separate at one eighth. An interval of ratios maximizes the fit at that threshold. The worst fitted ratio falls to zero at four seventeenths.">
    </picture>
  </a>
</p>

**Fig. 1. Spectral bound and worst fitted direction.** Panel (a) compares $C$ and $V$. In (b), the vertical segment at $h=1/8$ represents a continuum of maximizing component ratios. At $h=4/17$ the fitted maximum moves to the coordinate axes. The [table](bounded.csv) records the smallest and largest maximizing ratios at 1,089 half-widths. $h$ is the half-width of the weight interval and $r$ is the component ratio.

Set $a=4h$ and $r=\frac{\min(|x|,|y|)}{\max(|x|,|y|)}$. Introduce

```math
\begin{aligned}
 B_0(a)&=7[3+(1-a)^2]/13,\\[5pt]
 D(r)&=17(1+r^2)-8r.
\end{aligned}
```

The [threshold theorem](DualPrimal.lean#L4734) and the [equality conditions](DualPrimal.lean#L4838) give the following classification. Maximizers for the fit require $xy\ge0$, and either coordinate order is allowed. The interior value $z$ and ratio $r_\star$ are derived below.

| Half-width | Fixed $C(h)$ | Fitted $V(h)$ | Maximizing ratios for the fit |
|---|---:|---:|---|
| $0\le h<1/8$ | $B_0(a)$ | $B_0(a)$ | $1$ |
| $h=1/8$ | $7/4$ | $7/4$ | $[1/2,1]$ |
| $1/8<h<4/17$ | $7/4$ | $z$ | $r_\star$ |
| $h\ge4/17$ | $7/4$ | $28/17$ | $0$ |

**One pair for all jumps.** For $a\le1/2$, minimizing the quotient for the equal jump $(1,1,0)$ forces both entries to the upper endpoint. At that pair, the [difference of the two quadratic forms](DualPrimal.lean#L4260) satisfies

```math
\begin{aligned}
 B_0(a)J-Q&=\gamma(a)(x-y)^2,\\[7pt]
 \gamma(a)&=\frac{(8-a)(1-2a)}{104}.
\end{aligned}
```

The coefficient is nonnegative, and the equal jump gives equality even if the weights are fitted separately. For $a<1/2$ every jump with $x\ne y$ has strictly smaller quotient at this pair, so its fitted value is also strictly smaller. At $a=1/2$ the quotient becomes [constant on every jump](DualPrimal.lean#L5915). For all wider intervals the [unrestricted lower bound](Contrast.md#two-diagonal-weights) applies, and its optimizer is feasible. Thus the [unique optimal fixed pair](DualPrimal.lean#L5001) satisfies

```math
 s_1=s_2=\tfrac12+\min(h,\tfrac18).
```

**One pair for each jump.** Write $`v_+=\max(0,v)`$. Minimizing each square in $112Q$ over $|4s_i-2|\le a$ amounts to [projection onto an interval](DualPrimal.lean#L4119). This also handles a zero component. For fixed component magnitudes the fitted numerator is independent of the signs. The [denominator is smallest](DualPrimal.lean#L4185) when $xy\ge0$. Dividing by the larger squared magnitude gives

```math
\begin{aligned}
 P_a(r)&=7[(r-a)_+^2+(1-ar)_+^2],\\[6pt]
 N_a(r)&=21(1+r^2)+P_a(r),\\[6pt]
 V(h)&=\max_{0\le r\le1}\frac{N_a(r)}{D(r)}.
\end{aligned}
```

The denominator is [strictly positive](DualPrimal.lean#L4162). For $0\le a\le1$ the two pieces of $N_a$ are

```math
\begin{aligned}
 F(r)&=28-14ar+(21+7a^2)r^2,\\[5pt]
 G(r)&=F(r)+7(r-a)^2,\\[5pt]
 N_a(r)&=\begin{cases}
 F(r)&0\le r\le a,\\[4pt]
 G(r)&a\le r\le1.
 \end{cases}
\end{aligned}
```

The [outer comparison](DualPrimal.lean#L4380) factors $G(r)D(a)-G(a)D(r)$ as

```math
 28(a-8)(2a-1)(r-a)(1-ar).
```

At $a=1/2$ all ratios in $[1/2,1]$ therefore [tie](DualPrimal.lean#L4844). Indeed $7D/4-F=7(r-1/2)^2$ on the inner piece. For $1/2<a<1$ the outer quotient is strictly smaller at $r>a$ than at $a$.

**Interior maximum.** Suppose $1/2<a<16/17$. Seek $z$ such that $zD-F$ has a double zero at $r_\star\in(0,a)$. Matching coefficients gives

```math
\begin{aligned}
 K&=17z-21-7a^2,\\[5pt]
 Kr_\star&=4z-7a,\\[5pt]
 17z-28&=(4z-7a)r_\star.
\end{aligned}
```

Eliminating $z$ gives the polynomial

```math
\begin{aligned}
 p(r)&=(4-17r)(28-7ar)\\[4pt]
 &\quad+\big[(21+7a^2)r-7a\big](17-4r).
\end{aligned}
```

Its values $p(0)=112-119a$ and $p(a)=-14(8-a)(1-a^2)(2a-1)$ have opposite signs. An [interior root](DualPrimal.lean#L4484) gives $z=(28-7ar_\star)/(17-4r_\star)$. Then $4z-7a=(112-119a)/(17-4r_\star)>0$, so $K>0$. The [square identity](DualPrimal.lean#L4518)

```math
 zD(r)-F(r)=K(r-r_\star)^2
```

and the outer comparison establish global maximality and uniqueness of the ratio. With $L=119+17a^2-8a$, eliminating $r_\star$ instead gives the [quadratic equation](DualPrimal.lean#L4526)

```math
 39z^2-Lz+84+21a^2=0.
```

Since $7(78z-L)=KD(r_\star)>0$, the [larger root](DualPrimal.lean#L4534) is required.

```math
\begin{aligned}
 \Delta&=L^2-156(84+21a^2),\\[5pt]
 z&=\frac{L+\sqrt{\Delta}}{78},\\[7pt]
 r_\star&=\frac{4z-7a}{K}.
\end{aligned}
```

For example, $h=3/16$ permits entries from $5/16$ to $11/16$. The optimal fixed value is $1.75$. The [fitted value](bounded.csv) is approximately $1.68220702$ at ratio $0.40404925$.

**Second threshold.** At $a=16/17$ the linear term cancels in

```math
 17F(r)-28D(r)=119(a^2-1)r^2.
```

The right side is negative for $r>0$. The outer comparison excludes every remaining positive ratio. Enlarging the interval preserves strict inequality off the axes and leaves the axis value unchanged. Thus [only the axes maximize the fit](DualPrimal.lean#L4850) from $h=4/17$ onward. The gap $C-V$ [grows strictly](DualPrimal.lean#L5143) from $h=1/8$ to $4/17$ and then [stays at its maximum](DualPrimal.lean#L4716) of $7/68$.

## The cost of restricting a fit

Let $m_\infty(d)$ be the minimum over all real diagonal pairs. Compare the two fits on the **same** jump before taking a supremum.

```math
\begin{aligned}
 E_h(d)&=m_h(d)-m_\infty(d),\\[5pt]
 S(h)&=\sup_d E_h(d).
\end{aligned}
```

If $xy\ne0$, both squared residuals in $Q$ can be set to zero without bounds. If one component vanishes, one residual is unavoidable. Thus the [unrestricted minimum](DualPrimal.lean#L5188) is

```math
 m_\infty(d)=
 \begin{cases}
 \dfrac{21(x^2+y^2)}{112J(d)}&xy\ne0,\\[9pt]
 28/17&xy=0.
 \end{cases}
```

The excess vanishes on the axes at every width. Off the axes the [criterion for zero excess](DualPrimal.lean#L5272) is $4hr\ge1$. For $0<r\le1$ the [aligned excess](DualPrimal.lean#L5253) is

```math
 E_h(1,r,0)=\frac{P_a(r)}{D(r)}.
```

Changing from equal to opposite signs [increases the denominator](DualPrimal.lean#L4185) and leaves the [excess numerator unchanged](DualPrimal.lean#L5236). For $h>0$ and $r>0$, the [Soft TSVD filter](ScalingSources.md#continuity-at-a-vanishing-jump-component) of Dittmer et al. gives an [equivalent expression](DualPrimal.lean#L5903) under the substitution $\alpha=1/(64h^2)$.

```math
\begin{aligned}
 F_\alpha(u)&=\min(1,4hu),\quad u\ge0,\\[5pt]
 P_a(r)&=7r^2[1-F_\alpha(1/r)]^2\\[4pt]
 &\quad+7[1-F_\alpha(r)]^2.
\end{aligned}
```

The correspondence concerns the scalar residuals. The trace forms determine the energy denominator and the value when a component vanishes.

<p align="center">
  <a href="excess.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/excess-mobile.svg">
      <img src="excess.svg" width="1080" alt="The excess approaches seven seventeenths near an axis but vanishes on the axis. Each fixed ratio reaches zero while the supremum stays positive.">
    </picture>
  </a>
</p>

**Fig. 2. Pointwise and worst-direction costs.** In (a), width means $h$. The open point marks the right limit as the ratio tends to zero, and the filled point gives the value on the axis. In (b), horizontal positions are proportional to $\sqrt h$ with ticks labeled by $h$. The colored markers indicate the first zero for each plotted ratio. The diamond and black dot mark changes of formula for $S$. The [table](excess.csv) includes a separate attainment flag. $r$ is the component ratio and $h$ the weight half-width. Panel (b) uses square-root spacing.

Let $b=(17-\sqrt{273})/4$. The [least upper bound](DualPrimal.lean#L5560) and [maximizing directions](DualPrimal.lean#L5588) are given by the following table. The first change occurs at half-width $b/4$ and the second at $1/17$.

```math
\begin{aligned}
 U(a)&=7(1-a)^2/13,\\[5pt]
 T(a)&=7(17-8a+17a^2)/273.
\end{aligned}
```

| Scaled half-width | $S(h)$ | Maximizing ratios with $xy>0$ |
|---|---:|---|
| $0\le a<b$ | $U(a)$ | $1$ |
| $a=b$ | $U(b)$ | $[b,1]$ |
| $b<a<4/17$ | $T(a)$ | $(4-17a)/(17-4a)$ |
| $a\ge4/17$ | $7/17$ | None |

To see where the first change occurs, put $q(a)=4-34a+4a^2$. For $a\le r\le1$ the [two-square identity](DualPrimal.lean#L5350) gives

```math
 U(a)D(r)-P_a(r)=\frac7{13}q(a)(1-r)^2.
```

For $0\le a\le b$ the right side is nonnegative. Extending both squares to $r<a$ strictly increases the numerator there, so this range contributes no additional maximizer. At $a=b$ the factor $q$ vanishes and every ratio from $b$ to one ties.

For $b<a<4/17$ and $a\le r\le1$, the [outer comparison](DualPrimal.lean#L5382) gives

```math
\begin{aligned}
 &P_a(r)D(a)-P_a(a)D(r)\\[6pt]
 &\qquad=14q(a)(r-a)(1-ar).
\end{aligned}
```

Hence the maximum on that piece occurs at $a$. For $0<r\le a$ the [single-square identity](DualPrimal.lean#L5376) factors the difference $T(a)D(r)-P_a(r)$ as

```math
 \frac7{273}\big[(17-4a)r-(4-17a)\big]^2.
```

Its zero lies strictly between zero and $a$. At $a=4/17$ the zero reaches the excluded endpoint. Increasing the width thereafter cannot increase the excess. But for every finite $h$ the [right limit and axis value](DualPrimal.lean#L5634) satisfy

```math
\begin{aligned}
 \lim_{r\downarrow0} E_h(1,r,0)&=\frac7{17},\\[5pt]
 E_h(1,0,0)&=0.
\end{aligned}
```

This proves sharpness without attainment for $h\ge1/17$. For example, at $h=1/2$ the two worst fitted values, [with](DualPrimal.lean#L5149) and [without](DualPrimal.lean#L3993) bounds, both equal $28/17$. Their difference is zero, yet the supremum of the differences on individual jumps is $7/17$.

## Directions near an axis

Every fixed jump eventually has zero excess. The convergence is [nonuniform](DualPrimal.lean#L5628), since every finite interval leaves a jump with excess above one third. The following estimate identifies the region responsible for this behavior.

For $h\ge1/4$ and $0<\delta\le1$, restrict the jumps to $r\ge\delta$. The [sharp bound on this cone](DualPrimal.lean#L5689) is attained at $(1,\delta,0)$.

```math
 \max_{r(d)\ge\delta} E_h(d)
 =\frac{7(1-4h\delta)_+^2}{D(\delta)}.
```

Indeed, the first square of $P_a$ vanishes because $a\ge1$. For $\delta\le r\le1/a$, expand $D(r)$ as

```math
\begin{aligned}
 D(r)&=17(1-ar)^2\\[4pt]
 &\quad+(34a-8)r(1-ar)\\[4pt]
 &\quad+(17a^2-8a+17)r^2 .
\end{aligned}
```

For $r<1/a$, division by $(1-ar)^2$ gives an increasing quadratic in $r/(1-ar)$ on the nonnegative half-line. The excess is zero for $r\ge1/a$. The [cross-multiplied proof](DualPrimal.lean#L5670) includes equality at the endpoint.

**Rescaling.** The positive excess is confined to $0<r<1/(4h)$. For $h\ge1/4$ and aligned jumps put $t=4hr$ and consider $0\le t\le1$. Write

```math
\begin{aligned}
 G_h(t)&=E_h(1,t/(4h),0),\\[5pt]
 g(t)&=\begin{cases}
 7(1-t)^2/17 & t>0,\\[4pt]
 0 & t=0,
 \end{cases}\\[7pt]
 H_h(t)&=h\big(G_h(t)-g(t)\big).
\end{aligned}
```

For $t>0$ the [exact profile](DualPrimal.lean#L5716) is $G_h(t)=7(1-t)^2/D(r)$ with $r=t/(4h)$. At $t=0$ both profiles vanish. Subtracting gives an [identity valid on the closed interval](DualPrimal.lean#L5737).

```math
 H_h(t)=\frac{7t(1-t)^2(8-17r)}{68D(r)}.
```

The sign of $8-17r$ shows that $G_h\ge g$ on the whole interval [exactly when](DualPrimal.lean#L5747) $h\ge17/32$.

<p align="center">
  <a href="layer.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/layer-mobile.svg">
      <img src="layer.svg" width="1080" alt="Rescaled profiles approach the same limiting curve away from the isolated zero value. The limiting correction peaks at one third.">
    </picture>
  </a>
</p>

**Fig. 3. Rescaled error.** Panel (a) compares $G_h$ with $g$ and enlarges $0.18\le t\le0.20$. The point at zero retains the exact axis value. Panel (b) compares $H_h$ with its limiting correction $c$. The dotted curve reaches its maximum at $t=1/3$. The abscissa $t$ is the component ratio multiplied by four times the weight half-width. [Values at 601 rescaled ratios](layer.csv)

**Uniform remainder.** Define $c(t)=14t(1-t)^2/289$. The [difference](DualPrimal.lean#L5770) $c(t)-H_h(t)$ is

```math
 \frac{7t(1-t)^2r(225+136r)}{1156D(r)}.
```

For $h\ge1$ we have $r\le1/4$, $225+136r\le259$ and $17D(r)=273+(17r-4)^2$, so $D(r)\ge16$. Using $r=t/(4h)$ and $t^2(1-t)^2\le1/16$ gives $0\le c(t)-H_h(t)\le1/(500h)$ and the [uniform expansion](DualPrimal.lean#L5830)

```math
\begin{aligned}
 G_h(t)&=g(t)+\frac{c(t)}h+e_h(t),\\[7pt]
 -\frac1{500h^2}&\le e_h(t)\le0.
\end{aligned}
```

The [factorization](DualPrimal.lean#L5780)

```math
 4-27t(1-t)^2=(4-3t)(3t-1)^2
```

gives the unique maximum $c(1/3)=56/7803$. Testing at this ratio and taking the supremum over $0\le t\le1$ yield a [two-sided estimate](DualPrimal.lean#L5844). With $M_h=h\sup_t |G_h(t)-g(t)|$, it reads

```math
 \frac{56}{7803}-\frac1{500h}
 \le M_h\le\frac{56}{7803}.
```

Consequently the [leading coefficient is sharp](DualPrimal.lean#L5859).

```math
 \lim_{h\to\infty} M_h
 =\lim_{h\to\infty} H_h(1/3)
 =\frac{56}{7803}.
```

**Numerical checks.** The [assembly and fitting code](scaling.py#L386) evaluates fixed spectra and solves the constrained and unrestricted least-squares problems on the original trace forms. The [independent checks](check_scaling.py) compare the plotted data with the formulas. To avoid cancellation when the profiles nearly coincide, the plotted scaled discrepancy uses the rational expression for $H_h$. See the [reproduction commands](Contrast.md#reproduction) for the kernel replay and vector figures.

## Peak location at finite width

The maximum of $c$ occurs at one third. The maximum of $H_h$ occurs strictly to its left for every finite $h\ge1$. The location is unique, increases strictly with $h$, and admits two explicit displacement coefficients.

<p align="center">
  <a href="finite.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/finite-mobile.svg">
      <img src="finite.svg" width="1080" alt="The maximizing coordinate increases toward one third. Its scaled distance from one third tends to twenty-five over eight hundred sixteen from above.">
    </picture>
  </a>
</p>

**Fig. 4. Moving peak.** The dots indicate successive doublings of $h$. Panel (a) gives the maximizing coordinate $t_h$ of $H_h$ on $[0,1]$. Panel (b) plots $s_h=h(1/3-t_h)$. Both axes for the half-width are logarithmic. The curves use the first 321 of the [513 computed widths](finite.csv). The table extends to 256. $h$ is the half-width of the weight interval.

**Global comparison.** Set $k=1/(4h)$, $r=kt$ and retain the earlier denominator $D$. For a fixed $h$ define

```math
\begin{aligned}
 P(t)&=t(1-t)^2(8-17kt),\\[5pt]
 H_h(t)&=\frac{7P(t)}{68D(kt)},\\[7pt]
 A_0(r)&=(8-17r)D(r),\\[5pt]
 B_0(r)&=225+272r-289r^2.
\end{aligned}
```

Here $A_0$ and $B_0$ are scalar polynomials. The equation for $u=t_h$ is $F(u)=0$ with

```math
\begin{aligned}
 F(t)&=(1-3t)A_0(kt)\\[4pt]
 &\quad-kt(1-t)B_0(kt).
\end{aligned}
```

There is a [root between zero and one third](DualPrimal.lean#L5960) because $F(0)>0$ and $F(1/3)<0$. At any such root the [cross product](DualPrimal.lean#L5985) factors exactly.

```math
\begin{aligned}
 &P(u)D(kt)-P(t)D(ku)\\[5pt]
 &\qquad=(t-u)^2 L(u,t),\\[7pt]
 L(u,t)&=17k^2P(u)+D(ku)W(u,t),\\[5pt]
  W(u,t)&=16-8(t+2u)+17kY,\\[5pt]
 Y&=(t+u-1)^2+2u^2-2u.
\end{aligned}
```

For $0\le t\le1$ the first part of $W$ is at least $8/3$ and the bracket is at least $-1/2$. Since $0<k\le1/4$, the [remaining factor is positive](DualPrimal.lean#L5991). The comparison proves [uniqueness on the entire interval](DualPrimal.lean#L6035), including both endpoints.

To compare two widths, let $j>h\ge1$ and suppose $v=t_j\le u=t_h$. Then $v/(4j)<u/(4h)$. On $[0,1/4]$ the polynomial $A_0$ decreases strictly and $B_0$ increases strictly. The left side of the equality $(1-3t)A_0(kt)=kt(1-t)B_0(kt)$ therefore increases from $u$ to $v$. Its right side decreases because $t(1-t)$ increases on $[0,1/3]$ and $k$ decreases. This contradiction gives [strict movement to the right](DualPrimal.lean#L6138).

**Size of the displacement.** Write $u=t_h$ and $r=ku$. Rearranging the root equation gives the [exact displacement](DualPrimal.lean#L6064) and its first limit.

```math
\begin{aligned}
 s_h&=\frac{u(1-u)B_0(r)}{12 A_0(r)},\\[6pt]
 0&<1/3-u\le1/h,\\[6pt]
 \lim_{h\to\infty}s_h&=\frac{25}{816}.
\end{aligned}
```

The bound forces $u\to1/3$ while $r\to0$. Substitution gives the [first coefficient](DualPrimal.lean#L6090). The [exact remainder](DualPrimal.lean#L6175) follows by expanding the same polynomial equation.

```math
\begin{aligned}
 &3264h(s_h-25/816)\\[5pt]
 &\quad=4s_h(642u-75)\\[3pt]
 &\qquad+u^3(272-289r).
\end{aligned}
```

On this interval $12A_0(r)\ge576$ and $B_0(r)\le293$. Thus $s_h\le293/2304<1/6$, so $u>1/6$. Both terms on the right are positive. The [scaled displacement exceeds its limit](DualPrimal.lean#L6183) for every finite $h\ge1$. Passing to the limit on the right yields the [second coefficient](DualPrimal.lean#L6207).

```math
 \lim_{h\to\infty}h(s_h-25/816)
 =\frac{49771}{5992704}.
```

At $h=1$, the peak is at $0.295385666404$. At $h=256$ the scaled shift is $0.030669690478$ and the second scaled remainder is approximately $0.00830351$, compared with the limit $0.00830527$. Each row uses 64 rational bisections. The checks compare the peak with both neighboring test coordinates at distance $0.01$. This sampling illustrates the global comparison proved above.

**Relation to earlier work.** The weighted filter residual in [Dittmer et al., Appendix 2, proof of Theorem 4.2](https://d-nb.info/1205538410/34#page=13) contains the scalar factor underlying the cubic. Squaring their residual for exponent $1/2$ and dividing by the cutoff gives $t(1-t)^2$ below the cutoff after normalization. The extra rational factor comes from the present energy quotient. The local sensitivity formula in [Diehl, Theorem 5.5](https://cdn.syscop.de/publications/Diehl2016.pdf#page=41) gives a separate way to compute a first derivative at inverse width zero. The comparison above treats the full interval $h\ge1$ directly. The numerical constants depend on these trace forms and this choice of normalization.
