# Varying budgets and adaptive relaxation

[One-step gains](Exchange.md#optimal-constant-relaxation) · [Weighted switching](Switching.md) · [Figure](varied-exchanges.svg) · [Data](varied-exchanges.csv) · [Source comparisons](ScalingSources.md#varying-budgets-and-feedback)

Choosing each relaxation weight from the current budget alone gives the best worst-case guarantee over any finite horizon. Seeing the full reaction matrix before choosing the weight cannot improve this guarantee.

## Finite schedules

Fix a real inner product space of finite dimension at least two and an orthonormal basis $(e_i)$. The two linear subdomain reactions $I-A_j$ and $I$ share the same equilibrium throughout the iteration. Fix a sequence of nonnegative budgets. At each exchange $j$ impose

```math
\begin{aligned}
 \langle u,A_j u\rangle &\le \lVert u\rVert^2 \quad\text{for all }u,\\[6pt]
 \sum_i\lVert A_j e_i\rVert^2 &\le B_j,\qquad B_j\ge0.
\end{aligned}
```

The error evolves by $x_{j+1}=T_{r_j}(A_j)x_j$ with $T_r(A)=(1-2r)I+rA$ and $0<r\le1/2$. Let $G_B(r)$ denote the [sharp one-step gain](Exchange.md#optimal-constant-relaxation), $v_B$ its minimizing weight, and $g_B=G_B(v_B)$.

For any prescribed sequence of weights, [the largest final norm](DualPrimal.lean#L22642) from a specified input is

```math
 \max_{A_0,\ldots,A_{n-1}}\lVert x_n\rVert =
 \lVert x_0\rVert\prod_{j=0}^{n-1}G_{B_j}(r_j).
```

The empty product is one. The [upper bound](DualPrimal.lean#L22625) follows by multiplying the one-step estimates. For attainment, take a maximizing input and output for each step. Scale them by the ratio of the incoming norm to the maximizing input norm. An [orthogonal reflection](DualPrimal.lean#L22379) sends the scaled input to the actual error. Conjugate the discrepancy by the same reflection. Work is preserved, and [Parseval applied twice](DualPrimal.lean#L22336) shows that the squared column sum is independent of the orthonormal basis. Thus each step attains its bound in the incoming direction. A zero error stays zero.

## Observing the current matrix

A [deterministic policy](DualPrimal.lean#L22601) may use the exchange index, every past input and matrix, the current input and the full current matrix. The policy can also be chosen for the given budget sequence and horizon. With any fixed $x_0\ne0$, the [least guaranteed ratio](DualPrimal.lean#L22686) is

```math
 \min_\pi\sup_{A_0,\ldots,A_{n-1}}
 \frac{\lVert x_n\rVert}{\lVert x_0\rVert}
 =\prod_{j=0}^{n-1}g_{B_j}.
```

The predetermined weights $r_j=v_{B_j}$ give the upper bound. The lower bound uses a single matrix at each incoming state that works for **every** response. Given an input $u$ and a budget $B$, put $v=v_B$ and $g=g_B$. There exists an [admissible discrepancy](DualPrimal.lean#L22547) satisfying the following inequality for every $0<r\le1/2$.

```math
 \lVert T_r(A)u\rVert^2
 \ge \bigl(g^2+(r-v)^2\bigr)\lVert u\rVert^2.
```

The matrix can depend on $u$ and $B$. Reveal it before the policy responds, then [repeat at the resulting error](DualPrimal.lean#L22665). Every response produces a factor of at least $g$ in norm. This proves the minimax formula without assuming that an arbitrary feedback policy attains its supremum.

## Why one matrix suffices

Write $z=T_v(A)u$. Choose a [maximizing pair](DualPrimal.lean#L22492) at weight $v$ so that $\lVert z\rVert=g\lVert u\rVert$ and, for every admissible $r$,

```math
 (r-v)\langle z,z-u\rangle\ge0.
```

For $B\le1$, the [equal-coordinate witness](Exchange.md#why-two-coordinates-suffice) has $z=gu$ and $v=1/2$, which gives the sign. For $B>1$, set $t=1/v-2$, $q=\sqrt{4t(t+1)+B}/2-t$ and $h=\sqrt{(2t+1)(2q-1)}$. The [planar construction](DualPrimal.lean#L22440) uses

```math
\begin{gathered}
 A=\begin{pmatrix}1-q&q-h\\ q+h&1-q\end{pmatrix},\\[8pt]
 (x,y)=(t+q+h,t+1-q).
\end{gathered}
```

Here $u=(x,y)$, $z=g(y,x)$ and $x>0$. As in the [one-step proof](Exchange.md#why-two-coordinates-suffice), the work of $I-A$ on $(a,b)$ is $q(a-b)^2$ and the squared cost is $B$. With $L=t+2$ the coordinates satisfy

```math
\begin{gathered}
 x^2+y^2=2(t+q)x,\\[6pt]
 \frac{g(x^2+y^2)-2xy}{x}=\frac{B+4q-2L}{L}.
\end{gathered}
```

At the endpoint $v=1/2$, the numerator on the right is $B+2\sqrt B-4\le0$. At an interior optimum, put $d=\sqrt{4-12v+(B+8)v^2}=2v(t+q)$. The [stationarity identity](DualPrimal.lean#L20070) $6-(B+8)v-2d=0$ gives [the vanishing factor](DualPrimal.lean#L22407) $B+4q-2t-4=0$. Hence the sign condition holds for every response. Scaling and orthogonal conjugation preserve it.

For $y_r=T_r(A)u$ we have $y_r-z=(r-v)(z-u)/v$. The sign condition implies $\langle z,y_r-z\rangle\ge0$. Expanding the square gives

```math
\begin{aligned}
 \lVert y_r\rVert^2
 &\ge \lVert z\rVert^2+\lVert y_r-z\rVert^2\\[6pt]
 &=g^2\lVert u\rVert^2\\[3pt]
 &\quad+(r-v)^2\lVert (2I-A)u\rVert^2.
\end{aligned}
```

The work inequality gives $\langle u,(2I-A)u\rangle\ge\lVert u\rVert^2$, so $\lVert(2I-A)u\rVert\ge\lVert u\rVert$. This proves the quadratic penalty.

## Sharp quadratic loss

For $u\ne0$, the [largest coefficient](DualPrimal.lean#L23203) that any one admissible discrepancy can guarantee simultaneously for all responses in $0<r\le1/2$ is

```math
\begin{gathered}
 c_B=\frac{1-g^2}{v^2},\\[6pt]
 \lVert y_r\rVert^2\ge \left(g^2+c_B(r-v)^2\right)\lVert u\rVert^2.
\end{gathered}
```

The supporting discrepancy above attains this coefficient. Indeed, [expanding](DualPrimal.lean#L23162) $y_r=u+(r/v)(z-u)$ gives

```math
\begin{aligned}
 &v^2\lVert y_r\rVert^2-
 v^2\bigl(g^2+c_B(r-v)^2\bigr)\lVert u\rVert^2\\[6pt]
 &\qquad=2r(r-v)\langle z,z-u\rangle\ge0.
\end{aligned}
```

Conversely, $y_r\to u$ as $r\downarrow0$ for any fixed matrix. The [limiting inequality](DualPrimal.lean#L23180) requires $g^2+cv^2\le1$. The argument uses arbitrarily small positive responses. It does not require the policy to select zero.

## Alternating budgets

In the [first panel](varied-exchanges.svg), budgets $1$ and $16$ alternate, starting at $1$. Each curve gives the largest norm relative to the initial norm on a logarithmic vertical scale. Half and quarter relaxation give factors of $1$ and $3(\sqrt{10}-1)/8$ per pair. Choosing $1/2$ and $(3-\sqrt3)/12$ gives $(5\sqrt3-3)/12$ per pair. After twelve exchanges the three ratios are $1$, approximately $0.28422$ and approximately $0.01101$.

The second panel uses $B=16$. Take the planar matrix and unit input that maximize the gain at $v=(3-\sqrt3)/12$. Hold both fixed while varying $r$. The excess squared gain over the minimum is $(8\sqrt3-4)(r-v)^2$, which attains the sharp coefficient $c_{16}=8\sqrt3-4$. The dashed curve shows the weaker unit penalty $(r-v)^2$. The point at zero is the continuous extension. The [independent check](check_scaling.py) verifies all three histories, the singular values of the steps, and the stationary point and curvature for the same matrix at 101 response weights.

## Relation to the literature

The [comparisons with Wirth, Definition 2.1, and Kozyakin, equation (18)](ScalingSources.md#varying-budgets-and-feedback) concern exact growth in a Barabanov norm for a fixed family. Here orthogonal conjugation gives attainment in the same Euclidean norm for each successive family. The information pattern resembles [the matrix multiplication games of Asarin et al., Section 3.2](ScalingSources.md#varying-budgets-and-feedback). Their payoff concerns asymptotic growth. Here the payoff is a terminal norm, and the response is a scalar relaxation.

The proof requires separate isotropic budgets and a common fixed point. Unequal column weights can change the cost under orthogonal conjugation. A shared total budget would couple the stages.
