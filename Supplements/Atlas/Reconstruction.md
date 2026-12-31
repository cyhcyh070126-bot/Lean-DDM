# Field reconstruction from interface residuals

[Operator and stencil](Transfer.md#3-an-arbitrary-overlap-on-a-one-dimensional-grid) · [Lean proofs](TraceRecovery.lean) · [Exact data](reconstruction.csv) · [Literature](TransferSources.md#estimating-a-reconstructed-field) · [Verification log](verification.txt)

On a one-dimensional grid, two numbers determine the squared error of an entire **reconstructed** field. An interior change to a separately supplied field can escape the same interface check. The distinction matters when a solver predicts both interface values and a volume field.

<p align="center"><a href="../../Experiments/Figures/README.md#7-reconstructing-the-global-field"><picture><source media="(max-width: 680px)" srcset="../../Experiments/Figures/fields-mobile.svg"><img src="../../Experiments/Figures/fields.svg" width="1080" alt="Eight-node ramp problem. Inexact and exact traces produce different reconstructions. A unit defect on the first interior node leaves the trace unchanged in both panels."></picture></a></p>

**Fig. 1. An eight-node test.** Take unit stiffness, $f_j=j/9$, homogeneous end values and $k=3$. Dotted lines mark nodes 3 and 6. Nodes 4 and 5 belong to both patches. Each patch receives one of the two trial values as an artificial boundary condition. The assembled field retains the first four rows from the left and the last four from the right. The orange diamond replaces just the first interior value by that value plus one. The abscissa $i$ indexes the nodes.

| Input $y$ | Reduced residual $g$ | Predicted squared error of the reconstruction | Direct comparison with the global solve | Squared error after the interior change |
| --- | --- | ---: | ---: | ---: |
| $(2,8)$ | $(7/2,-4)$ | $65/6$ | $65/6$ | $77/6$ |
| $(4,5)$ | $(0,0)$ | $0$ | $0$ | $1$ |

In panel (a), $y$ is the **input** to the two solves. Their retained output at the transfer nodes is $(11/2,4)$, so output minus input gives $(7/2,-4)$. In panel (b), the input is the exact trace. The unit change does not affect the trace of the field or the trace of its preconditioned residual.

## 1. From local Dirichlet data to the assembled residual

Use the [two-patch Poisson model](OverlapMap.lean#L62) with $2m$ interior nodes, $1\le k\le m$ and $L=2m+1-k$. Write $A=M^{-1}K=I-ER$, $B=I-RE$ and $r=M^{-1}f$. Here $M^{-1}$ denotes the restricted local inverse action. $R$ selects the two transfer entries. On each retained half, $E$ multiplies the opposite boundary value by $j/L$, with $j$ counted from the exterior boundary.

Fix any solution $Ax=r$ and any trial pair $y$. No restriction on the support of $r$ is needed. The two local solves with input $y$ assemble to

```math
\begin{gathered} z(y)=r+Ey,\\[7pt]
g=Rr-By=Rz(y)-y . \end{gathered}
```

Here $g$ is a displacement mismatch. It is distinct from the force residual $f-Kz$ and from $R(r-Az)=REg$. By substitution,

```math
\begin{gathered} r-Az(y)=Eg,\\[7pt]
x-z(y)=E(Rx-y),\\[7pt]
g=B(Rx-y). \end{gathered}
```

These are [`residual`](TraceRecovery.lean#L23) and [`exact_split`](TraceRecovery.lean#L55). Define $J=\sum_{j=1}^m j^2=m(m+1)(2m+1)/6$. Summing the squares of the two affine extensions gives

```math
\begin{gathered} \|Ec\|_2^2=\frac{J}{L^2}\|c\|_2^2,\\[7pt]
\|r-Az(y)\|_2^2=\frac{J}{L^2}\|g\|_2^2 . \end{gathered}
```

The sums use every retained interior coordinate once. Lean includes the zero exterior row. The coefficient $J/L^2$ is positive. Thus any two trial pairs are ranked in the same order by reduced residual and full residual **on the affine family $z(y)$**. This [comparison](TraceRecovery.lean#L48) coexists with the [different first GMRES steps](Transfer.md#3-an-arbitrary-overlap-on-a-one-dimensional-grid) because the full Krylov trial set there is a different family.

## 2. An exact error formula

Put $d=Rx-y$. Because $RE$ swaps coordinates and multiplies by $k/L$,

```math
\begin{aligned} g_1+g_2&=\frac{L-k}{L}(d_1+d_2),\\[7pt]
g_1-g_2&=\frac{L+k}{L}(d_1-d_2). \end{aligned}
```

Both factors are positive. Expanding the two squares and using the extension identity proves [`exact_error`](TraceRecovery.lean#L113),

```math
\boxed{\begin{gathered}
\|x-z(y)\|_2^2=\Phi(g)\\[7pt]
=\frac{J}{2}\left[\frac{(g_1+g_2)^2}{(L-k)^2}+\frac{(g_1-g_2)^2}{(L+k)^2}\right].
\end{gathered}}
```

Only $g$, $m$ and $k$ enter the right-hand side. An exact stopping test for nodal tolerance $\varepsilon\ge0$ is $\Phi(g)\le\varepsilon^2$. Discarding the direction of $g$ gives

```math
\begin{aligned}
\frac{J}{(L+k)^2}\|g\|_2^2&\le\|x-z(y)\|_2^2\\[7pt]
&\le\frac{J}{(L-k)^2}\|g\|_2^2. \end{aligned}
```

The [enclosure](TraceRecovery.lean#L71) is sharp. Antisymmetric residuals attain the lower endpoint and symmetric residuals the upper one. [Every residual pair is realizable](TraceRecovery.lean#L145) for fixed $r$. The proof invokes the two-step polynomial solution of $By=Rr-g$. For a fixed absolute trace tolerance, refinement can amplify the squared nodal error. With two shared nodes $L-k=3$, the upper coefficient grows cubically in $m$. With half the nodes shared $L-k=m+1$, it grows linearly. These rates follow directly from the displayed coefficients.

## 3. A field returned by a different solver

Let $v$ be arbitrary. Split $x-v=(x-z(y))+(z(y)-v)$. Young's inequality, applied to each retained coordinate, gives for every $t>0$

```math
\begin{aligned} \|x-v\|_2^2&\le (1+t)\Phi(g)\\[7pt]
&\quad+(1+1/t)\|z(y)-v\|_2^2. \end{aligned}
```

The second term measures the difference between the submitted field and the patch solves. For $y=Rv$, set $p=r-Av$. Then $g=Rp$ and $z(y)-v=p$. This gives the [observable bound](TraceRecovery.lean#L152)

```math
\begin{aligned} \|x-v\|_2^2&\le (1+t)\Phi(Rp)\\[7pt] &\quad+(1+1/t)\|p\|_2^2. \end{aligned}
```

[`invisible`](TraceRecovery.lean#L165) constructs a unit spike at a retained non-transfer node for every admissible cut when $m\ge2$. For zero data its restricted preconditioned residual is zero and the nodal squared error is one. Linearity permits adding this spike to any exact solution. Checking the full residual or recomputing the local fields has a cost. No surrogate accuracy, cost saving, or convergence of the process that produces $y$ or $v$ is assumed.

## 4. Reproducing the comparison

~~~sh
lake build
lake env python Supplements/Atlas/check_transfer.py
python Supplements/Atlas/reconstruction.py
python -m pip install -r Experiments/Figures/requirements.txt
python Experiments/Figures/fields.py
~~~

The [rational test](reconstruction.py) solves the full tridiagonal problem and two smaller problems with imposed boundary data. It uses constant, ramp and alternating physical loads on 155 grid and cut combinations. Four offsets from the reference trace yield 1,860 reconstructions. The reference solution defines the test inputs and checks the error. The formula itself uses the reduced residual. An additional unit perturbation per case tests the field bounds at three positive weights. The [CSV](reconstruction.csv) stores exact fractions.

**Scope.** This chapter measures algebraic error relative to a discrete solution in the unweighted Euclidean norm of the retained coefficients. It supplies no bound on continuum discretization error, energy error, stress or traction. Variable stiffness, nonmatching meshes, inexact residual evaluations and nonlinear materials require new estimates. The first-step limit in the [GMRES study](Transfer.md#3-an-arbitrary-overlap-on-a-one-dimensional-grid) still assumes a trace-supported preconditioned initial residual.
