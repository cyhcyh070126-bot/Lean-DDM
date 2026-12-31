# Corners of the optimal trace score

[Probe design](ProbeDesign.md) · [Linear interface step](LinearStep.md) · [Source comparisons](ScalingSources.md#corners-of-the-directional-frontier) · [Proof index](Proofs.md)

For $r$ displacement probes in $\mathbb R^n$, let $F(d)$ be the greatest trace score $G$ attainable with directional score $D\ge d$. Both scores are squared quantities. A [corner](DualPrimal.lean#L15497) is an interior floor $d$ at which the graph of $F$ has two distinct supporting lines from above. The number of such floors is [at most](DualPrimal.lean#L16972) $n-1$ for any positive $n,r$ and strengths $s_i\ge1$. The bound is [attained](DualPrimal.lean#L17517) for **every** prescribed $r\ge n$.

The proof has two parts. First, the slopes of the supporting lines determine the multipliers of a scalar allocation problem. Then a finite comparison finds all levels at which more than one multiplier is possible. An active constraint can change without causing a corner.

## The finite test

Assume that a positive directional score is feasible. Use the [leverage profile](ProbeDesign.md#redistribution-of-leverage)

```math
\begin{aligned}
 \ell_i&=\min(1,s_i/q),&\sum_i\ell_i&=n,\\[6pt]
 h_i&=\frac{\ell_i}{s_i-\ell_i},& q&>1.
\end{aligned}
```

Write $h_0=\min_i h_i$ for the smallest weight, irrespective of indexing. For each distinct attained weight $k<\max_i h_i$ calculate

```math
\begin{aligned}
 A_k&=1+\frac1k,\qquad
 \theta_0=\frac{A_k}{1+h_0},\\[6pt]
 H_k&=\sum_{h_i>k}\ell_i h_i,\qquad
 K_k=\sum_{h_i>k}\frac{\ell_i}{h_i},\\[6pt]
 d_k^{-1}&=\sum_i\ell_i\max(1+h_i,A_k h_i).
\end{aligned}
```

Keep the candidate $d_k$ exactly when

```math
 \boxed{\theta_0^2 H_k<1+K_k.}
```

The [equivalence](DualPrimal.lean#L16989) excludes equality. Repeated weights contribute all their leverage to the sums but give only one candidate. The levels [increase strictly](DualPrimal.lean#L15852) with the key $k$. The passing keys form a [terminal segment](DualPrimal.lean#L17005) of the ordered candidates. Once a key passes, every larger nonmaximal key passes. In particular a table of suffix sums suffices. The argument also covers the empty list of candidates.

For $\ell_i<1$ one has $h_i=1/(q-1)$, the largest possible weight. Every nonmaximal key therefore uses at least one unit of leverage. Some positive leverage remains at the maximum. Since $\sum_i\ell_i=n$ is integral, there are at most $n-1$ [nonmaximal keys](DualPrimal.lean#L16667). The [dimension bound](DualPrimal.lean#L16972) also covers singular profiles, for which no positive floor is feasible.

## Supporting lines

For an optimal pair $(x,t)$ write $L=\sum_i\ell_i/x_i+t$, $y=1/t$, and $N=n^2$. The budget is $\sum_i\ell_i x_i=1$ and the two lower bounds are $x_i\ge yh_i$ and $x_i\ge f_i=d(1+h_i)$. Use a [certificate](ProbeDesign.md#equality-and-stability) with budget multiplier $\mu$ and weights $\gamma_i$. Define

```math
\begin{aligned}
 c_i&=1+\gamma_i h_i,\qquad
 \lambda_i=\mu-\frac{c_i}{x_i^2},\\[6pt]
 B&=\sum_i\ell_i\lambda_i(1+h_i).
\end{aligned}
```

Here $\lambda_i\ge0$ and $\lambda_i(x_i-f_i)=0$. Multiplying by $\ell_i x_i$ and summing gives [the price identity](DualPrimal.lean#L15541) $dB=\mu-L$. To compare with a competitor $(z,v)$ at floor $e$, write $M=\sum_i\ell_i/z_i+v$ and $a=L/M$. The [sum of squares](DualPrimal.lean#L15572) satisfies

```math
\begin{aligned}
 0&\le\sum_i\frac{\ell_i c_i(z_i-a x_i)^2}{z_i x_i^2}\\[6pt]
  &\le L-B(e-d)-a L.
\end{aligned}
```

Indeed the first term after expansion is at most $\mu-eB$, the middle term is $-2aL$ and the last is at most $a^2M$. Thus every certificate gives a [supporting line](DualPrimal.lean#L15602)

```math
\begin{aligned}
 F(e)&\le F(d)+\beta(e-d),\\[6pt]
 F(d)&=\frac{N}{L},\qquad \beta=-\frac{NB}{L^2}.
\end{aligned}
```

The existence of a certificate at each feasible floor gives [concavity](DualPrimal.lean#L15631). At $d>0$, distinct values of $\mu$ give distinct slopes.

## From a supporting line to a multiplier

Let $\beta$ be any supporting slope at an interior $d$. To recover its multiplier fix the floor and temporarily drop the budget. Take positive $z_i,w$ with $z_i\ge f_i$ and $z_i\ge wh_i$. If $b=\sum_i\ell_i z_i$, dividing $z,w$ by $b$ gives a feasible pair at $d/b$. The [rescaled inequality](DualPrimal.lean#L16474) reads

```math
 \frac{N}{\sum_i\ell_i/z_i+1/w}
 \le b F(d)+\beta d(1-b).
```

Perturb $(x,y)$ by $\varepsilon(v,a)$ for $\varepsilon>0$. On floor rows require $v_i\ge0$, and wherever $x_i=yh_i$ require $v_i\ge ah_i$. All other inequalities remain valid for sufficiently small $\varepsilon$. The [difference quotient](DualPrimal.lean#L16541) gives

```math
\begin{aligned}
 \sum_i\frac{\ell_i v_i}{x_i^2}+\frac a{y^2}
 &\le\mu\sum_i\ell_i v_i,\\[6pt]
 \mu&=\frac{(F(d)-d\beta)L^2}{N}.
\end{aligned}
```

Increase one coordinate at a time. Then $1/x_i^2\le\mu$, with equality on rows that can also decrease. Consequently $u=1/\sqrt{\mu}$ gives the [clipping rule](DualPrimal.lean#L16783)

```math
 x_i=\max(u,yh_i,f_i).
```

Put $\theta=y/u$ and $C_i(\theta)=\max(0,\theta^2h_i-1/h_i)$. To raise $y$ at unit speed, increase each tight row at speed $h_i$. To lower $y$, decrease the rows with $yh_i>f_i$ at speed $h_i$. These two tests give the [weak](DualPrimal.lean#L16816) and [strict](DualPrimal.lean#L16845) sums

```math
 \sum_{yh_i>f_i}\ell_i C_i(\theta)
 \le1\le
 \sum_{yh_i\ge f_i}\ell_i C_i(\theta).
```

Interpolating the weights on tied rows [recovers a certificate](DualPrimal.lean#L16909). This proves the converse for every supporting line, even if several rows meet their bounds simultaneously.

## Why the test is strict

The [optimal scales and surcharge](ProbeDesign.md#equality-and-stability) are unique. A row strictly above both bounds fixes $\mu$ outright. If two multipliers exist, the [necessary conditions](DualPrimal.lean#L16317) therefore force every row onto at least one bound and at least one row onto both. For a tied weight $k$ we have $y=A_k d$. The budget now gives $d=d_k$. Interior feasibility forces some $h_i>k$.

At this level $u\le d(1+h_0)$, so $\theta\ge\theta_0\ge1/k$. The strict sum is exactly $\theta^2H_k-K_k$ and increases strictly. If it reaches one at the smallest possible parameter, at most that one parameter can work. If it starts below one, it reaches one at a larger parameter at which the tied rows contribute strictly positive additional capacity to the weak sum. A short interval of parameters then works. This [one-variable comparison](DualPrimal.lean#L16399) and the [two-line criterion](DualPrimal.lean#L16931) give the finite test.

For example, with $s=(3/2,4/3)$, $h=(2,3)$ and $d=2/15$, the [whole interval](DualPrimal.lean#L15076) $\sqrt{11/30}\le\theta\le2/3$ supports the [same solution](DualPrimal.lean#L15136) $x=(2/5,3/5)$, $t=5$. Its score is $24/55$. The two endpoint multipliers $\mu=25\theta^2$ give slopes $0$ and $-84/121$.

## A construction for any number of probes

Write $m=n-1$, $p=r-m$, $H=1/p$ and

```math
 \theta=p+\frac1{4n},\qquad
 \delta=\frac{H-1/\theta}{n}.
```

Use indices $i=0,\ldots,r-1$. Set $a_i=\min(i,m)$ and take

```math
\begin{aligned}
 h_i&=H-(m-a_i)\delta,\\[6pt]
 \ell_i&=\begin{cases}1&i\lt m,\\[4pt]H&i\ge m,\end{cases}\\[6pt]
 s_i&=\ell_i(1+1/h_i).
\end{aligned}
```

Then $q=p+1$ gives [this profile](DualPrimal.lean#L17389) and all strengths exceed one. The last $p$ rows together use one unit of leverage. Every weight lies between $1/\theta$ and $1/p$, so $\theta\ge\theta_0$ at every candidate. The [strict sum](DualPrimal.lean#L17431) is at most

```math
 n(\theta^2/p-p)=\frac12+\frac1{16np}
 \le\frac9{16}<1.
```

All $m$ keys pass. In terms of $j=m-i$, the [interior levels](DualPrimal.lean#L17581) for $1\le j<n$ are

```math
\begin{aligned}
 C&=n(1+H)-\frac{\delta n(n-1)}{2},\\[6pt]
 d_j^{-1}&=C+\frac{\delta j(j+1)}{2(H-j\delta)}.
\end{aligned}
```

At $j=0$ this gives the [largest feasible floor](DualPrimal.lean#L17587). When $n=1$ there are no interior levels.

## Optimal squared lengths

Take $s=(2,103/91,100/91)$, $p=103d/12$ and denote the three squared lengths by $a,b,c$. Their lower bounds are $24p/103,p,400p/309$. These exhaust the budget at $d=36/781$. A higher floor is [infeasible](DualPrimal.lean#L14545). The [four formulas](DualPrimal.lean#L14527) agree at their common endpoints.

| Range of $p$ | Optimal squared lengths | Maximum trace score |
|---|---|---|
| $0\le p\le6/17$ | $(3,6,8)/17$ | $81/289$ |
| $6/17\le p\le15/41$ | $(1-7p/3,p,4p/3)$ | $27p(3-7p)/(84-187p)$ |
| $15/41\le p\le309/829$ | $(3(1-p)/13,p,10(1-p)/13)$ | $81p(1-p)/(9+160p)$ |
| $309/829\le p\le309/781$ | $(1-709p/309,p,400p/309)$ | $108p(309-709p)/(35535-77827p)$ |

The [third loss](DualPrimal.lean#L14583) always gives the worst score $9/(1/a+1/b+100/(9c))$. It ties the second loss until $p=15/41$, where the [third multiplier](DualPrimal.lean#L14578) reaches one. Each difference between neighboring formulas contains a [squared factor](DualPrimal.lean#L14552) vanishing at the transition. Thus each switch preserves the first derivative.

<p align="center">
  <a href="switches.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/switches-mobile.svg">
      <img src="switches.svg" width="1080" alt="The optimal score stays at 81/289 until the first threshold, then falls to about 0.25664. The second scenario's multiplier drops from 36/91 to zero while the third rises from 55/91 to one.">
    </picture>
  </a>
</p>

**Fig. 1. Three changes of active constraints.** In order, the second scale reaches its floor, the second loss ceases to be worst, and the third scale reaches its floor. The vertical lines mark $d=72/1751$, $180/4223$ and $36/829$. The [data](switches.csv) give all three scores at 193 designs over $1/25\le d\le36/781$.

## Five corners in six dimensions

Now take $h_i=23+i$ and $s_i=1+1/h_i$ for $1\le i\le6$. Here $\ell_i=1$. The [six-branch solution](DualPrimal.lean#L17302) has $x_i=\max(d(1+h_i),yh_i)$. When the first $m$ rows are at their floors, set

```math
\begin{aligned}
 A&=\sum_{i\le m}\frac1{1+h_i},\\[5pt]
 B&=\sum_{i\le m}(1+h_i),\\[6pt]
 H&=\sum_{i>m}h_i,\\[5pt]
 C&=1+\sum_{i>m}\frac1{h_i}.
\end{aligned}
```

For $0\le m\le5$ the budget gives $y=(1-Bd)/H$. On the interior of each branch,

```math
\begin{aligned}
 L(d)&=\frac{A}{d}+\frac{CH}{1-Bd},\\[6pt]
 F(d)&=\frac{36}{L(d)},\\[6pt]
 F'(d)&=\frac{36}{L(d)^2}
 \left(\frac{A}{d^2}-\frac{BCH}{(1-Bd)^2}\right).
\end{aligned}
```

On the first branch $L=CH$ including $d=0$. At a corner adjacent branches give identical lengths with different multipliers $\mu=CH/(1-Bd)^2$. The [five levels](DualPrimal.lean#L17042) lie in a narrow interval below the [ceiling](DualPrimal.lean#L17049) $1/165$.

<p align="center">
  <a href="corners.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/corners-mobile.svg">
      <img src="corners.svg" width="1080" alt="The relative loss in trace score has five corners. The first slope jump is about 0.052 and the fifth is about 0.827 in percentage points per unit of normalized gain.">
    </picture>
  </a>
</p>

**Fig. 2. Relative loss and its one-sided slopes.** Let $\xi=43725(d-8/1325)$ and $R=100(1-F(d)/F(8/1325))$. The first corner lies at $\xi=0$ and the ceiling at $\xi=1$. Panel (b) plots the derivative of $R$ with respect to $\xi$ on a square-root scale. Labeled values give the actual derivative. The relative loss reaches approximately 0.25004% at the ceiling. The right panel plots the slope of the relative loss.

| Exact floor | Normalized floor | Left slope | Right slope |
|---|---:|---:|---:|
| $8/1325$ | 0.000000 | 0.000000 | 0.052195 |
| $5/827$ | 0.359129 | 0.052242 | 0.132248 |
| $13/2148$ | 0.629888 | 0.132349 | 0.267793 |
| $9/1486$ | 0.821669 | 0.267966 | 0.541773 |
| $28/4621$ | 0.942653 | 0.542073 | 1.368983 |

The Lean statements characterize supporting lines and values. The plot uses the quotient rule on the rational branches. The [exact table](corners.csv) stores both sides of each corner separately. The [figure checks](check_scaling.py) compare the derivatives with the supporting slopes at all 246 rows. The [independent tests](check_critical.py) compare the finite test with multiplier intervals and evaluate designs over rational data.
