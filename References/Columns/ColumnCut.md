# Optimal cuts for graded chains and nonlinear grids

The question is which copy of each overlapping unknown to keep. Both patch solves, their exchange surfaces and the input set stay fixed. We measure the maximum nodal error after **two synchronous updates**. The cut changes which values enter the reconstructed field.

[Lean module](ColumnCut.lean) · [71 named theorems](Proofs.md) · [Proof structure](../../docs/Blueprint/ColumnCut.md) · [Seven vector plates](columns.pdf) · [Source notes](Sources.md)

## A chain with unequal resistances

On nodes $0,\ldots,N$ let $r_e>0$ be the resistance of the edge from $e$ to $e+1$. Write $X_0=0$ and $X_i=\sum_{e<i}r_e$. An edge of length $h_e$ with constant positive axial conductance coefficient $\kappa_e$ has $r_e=h_e/\kappa_e$ for unit area. Geometry and material enter through the same coordinate. The two subdomains meet the other solution at $b$ and $a$, with $0<b<a<N$.

Subtract the reference solution. A one-dimensional conservative, source-free error equation has constant flux on each patch. The signed difference convention here gives

```math
\begin{gathered}
\frac{u_{j+1}-u_j}{X_{j+1}-X_j}=s\\[7pt]
\Longrightarrow\quad u_i=u_l+\frac{X_i-X_l}{X_h-X_l}(u_h-u_l),\\[7pt]
l\le i\le h. \end{gathered}
```

[Extension](ColumnCut.lean#L601) proves the implication by summation. [Realization](ColumnCut.lean#L594) checks the flux of the affine candidate. With fixed exterior values, keep the left output through node $m$ and the right output from $m+1$ onward. Write $D=X_N$, $p=X_b$, $r=D-X_a$ and $C=X_a(D-p)$. For $b\le m<a$, one parallel update gives

```math
(T_m u)_i =
\begin{cases}
\frac{X_i}{X_a}u_a & i\le m,\\[0.6em]
\frac{D-X_i}{D-p}u_b & i>m.
\end{cases}
```

At the second update, each subdomain uses the trace returned by the other. Substituting the values at $a$ and $b$ gives the [two-step identity](ColumnCut.lean#L629)

```math
(T_m^2 u)_i =
\begin{cases}
rX_i u_b/C & i\le m,\\[0.6em]
p(D-X_i)u_a/C & i>m.
\end{cases}
```

The largest coefficient on the left occurs at $m$ and the largest on the right at $m+1$. Only the two input traces enter the result. Setting both to one attains the larger coefficient. The exterior endpoint inputs can be zero since neither is read.

For inputs bounded by one on the grid, the [sharp bound](ColumnCut.lean#L650) gives the induced maximum norm after two updates.

```math
G(m)=\frac{\max\{rX_m,\;p(D-X_{m+1})\}}{C}.
```

Let $Y$ denote the resistance at which the two contributions balance. Then

```math
Y=\frac{pD}{p+r}.
```

The minimizing cuts are precisely the intervals that contain $Y$, including their endpoints.

```math
m\ \text{is optimal}
\quad\Longleftrightarrow\quad
X_m\le Y\le X_{m+1}.
```

Moving the cut from $m$ to $m+1$ exchanges responsibility for exactly one node. At that node compare $rX_{m+1}$ with $p(D-X_{m+1})$. The first increases with the index, the second decreases. Below $Y$ the move strictly improves the gain. Above $Y$ it strictly worsens it. Equality gives a tie. Since $X_b<Y<X_a$, at least one legal bracket exists. See [existence](ColumnCut.lean#L697), [both directions](ColumnCut.lean#L714) and [attainment and global optimality](ColumnCut.lean#L775). Taking $X_i=i$ gives the [integer division rule](../TwoPass.md#a-direct-integer-formula).

<p align="center">
  <a href="graded.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/graded-mobile.svg">
      <img src="graded.svg" width="1080" alt="Graded chain and gains at every legal cut">
    </picture>
  </a>
</p>

**Fig. 1.** For $N=12$, $b=3$ and $a=9$, the vector $X$ of cumulative resistances is

```math
\begin{aligned}
X=\bigl(&0,1,2,3,8,10,12,\\[7pt]
&14,15,16,17,18,19\bigr).
\end{aligned}
```

The target $19/2$ is between $X_4$ and $X_5$. Cut 4 gives $27/256$. Applying the uniform index rule gives cuts 5 and 6, with actual gains $30/256$ and $36/256$. The lower row of panel (a) illustrates the latter. [Exact arithmetic](verify.py) checks the example.

## A general column rule

Let $I$ be a finite nonempty set of nodes with integer column labels $c_i$. A straight cut assigns each node to one patch. Let $P$ read only the trace in column $a$ and $Q$ read only the trace in column $b$. Neither local map depends on the cut. No linearity is needed. The first sweep selects the solution on each side of the cut.

```math
(S_m u)_i=
\begin{cases}
P(u)_i & c_i\le m,\\[0.6em]
Q(u)_i & c_i>m.
\end{cases}
```

Column $a$ always comes from the right and column $b$ from the left. The [two-sweep identity](ColumnCut.lean#L126) therefore has the form

```math
(S_m^2 u)_i=
\begin{cases}
P(Q(u))_i & c_i\le m,\\[0.6em]
Q(P(u))_i & c_i>m.
\end{cases}
```

Fix a reference field $z$ and a nonempty box $\ell\le u\le h$. For either composition $F$, write $F_i(u)$ for the output at node $i$. Suppose the following supremum is finite for each node and each order of composition.

```math
E_i(F)=\sup_{\ell\le u\le h}\bigl|F_i(u)-z_i\bigr|.
```

The two terms in the sweep identity give the costs of retaining the left or the right solution at node $i$.

```math
L_i=E_i(P\circ Q),\quad R_i=E_i(Q\circ P).
```

The [upper-bound equivalence](ColumnCut.lean#L500) shows that the worst full-field error is the maximum of the retained site costs. For each legal cut the two exchange columns guarantee nonempty sides on the rectangular grids used here. The Lean definition takes a single maximum of the joined vector and also covers empty sides.

```math
G(m)=\max\left\{\max_{c_i\le m}L_i,\ \max_{c_i>m}R_i\right\}.
```

Mark node $i$ if it lies before column $a$ and its right cost strictly exceeds every left cost up to and including that column. One minimizer is

```math
\begin{gathered}
M_i=\max_{c_j\le c_i}L_j,\\[7pt]
B=\lbrace c_i:c_i\lt a,\ R_i\gt M_i\rbrace,\\[9pt]
\boxed{k=\max\bigl(\lbrace b\rbrace\cup B\bigr)}.
\end{gathered}
```

An implementation can compute a maximum for each column and then a running maximum. Once the costs are known, this takes one pass through the nodes and one through the ordered columns. The cost of computing the two families of suprema is separate.

**Proof.** Suppose a competing cut $m$ keeps every cost at most $v$. If $k>m$, a marked node at $k$ was kept on the right by $m$. Its right cost is at most $v$, so every left cost through $k$ is below $v$. If $k<m$, any newly retained right cost above $v$ would mark its own column, since all left costs through that column are at most $v$. This contradicts maximality of $k$. The unchanged sites keep their bounds. See [transfer](ColumnCut.lean#L42), [minimum](ColumnCut.lean#L84) and [bounded nonlinear maps](ColumnCut.lean#L532).

At $v=G(k)$ a legal $m$ is optimal exactly when

```math
\begin{aligned}
R_i\gt v &\Longrightarrow c_i\le m,\\[6pt]
L_i\gt v &\Longrightarrow m\lt c_i
\end{aligned}
\quad (i\in I).
```

Thus the optimal columns form an integer interval. [Lean equivalence](ColumnCut.lean#L91) gives both implications. No ordering assumption on the spatial profiles is needed.

As a finite regression test, [exhaustive search](check_selector.py) compares the full set of minimizers with the two rules above. It checks 179,604 choices of a chain and exchange pair on three to eight edges of resistance 1, 2 or 5. It also checks 242,757 cost tables with costs drawn from 0, 1 and 2 on five layouts, including repeated and missing column labels. These counts describe the test inputs. The proofs apply beyond the enumerated cases.

## Two-dimensional and nonlinear local equations

For a local field $v$ on a finite graph let

```math
\begin{gathered} \mathcal A_i(v)=d_i v_i+\rho_i(v_i)+\sum_j w_{ij}(v_i-v_j),\\[7pt]
\mathcal A_i(v)=f_i+\sum_j W_{ij}u_j. \end{gathered}
```

The sufficient conditions used in Lean are explicit.

- All $d_i,w_{ij},W_{ij}$ are nonnegative. Every vertex either has $d_i>0$ or has an outgoing positive edge to a vertex of strictly smaller natural-number rank. A boundary contribution counts toward $d_i$.
- Each reaction $\rho_i$ is nondecreasing. Continuity is also required in the existence argument. [Cubic monotonicity](ColumnCut.lean#L290) covers $\rho_i(t)=\gamma_i t^3$ with $\gamma_i\ge0$.
- Each nonzero input weight reads the required exchange column. The [load lemma](ColumnCut.lean#L302) permits a fixed source $f$. Local solves must use the same source for each input.
- [Existence between barriers](ColumnCut.lean#L335) requires a subsolution and supersolution. The [homogeneous construction](ColumnCut.lean#L386) supplies them for every input if $f=0$, $\rho_i(0)=0$, and $\sum_j W_{ij}\le d_i$. In this case the constant barriers are $\pm\max_j|u_j|$.

The [grounding criterion](../../docs/Coverage.md#grounding-a-discrete-patch) derives a least rank from directed paths. For the linear stencil it is equivalent to both comparison and bijectivity. The [patch theorem](ColumnCut.lean#L1364) supplies the subdomain responses for the constrained cut.

**Comparison and existence.** If $\mathcal A(v)\le\mathcal A(w)$ and $v-w$ has positive maximum, choose a maximizer of smallest rank. The diagonal contribution is strictly positive or one positive edge reaches a smaller difference. The remaining contributions are nonnegative. This contradicts the residual inequality. [Comparison](ColumnCut.lean#L238) gives [uniqueness](ColumnCut.lean#L269). For existence, maximize the sum of coordinates over the compact set of subsolutions between the two barriers. A slack coordinate could be raised slightly by continuity. The upper barrier rules out slack at a coordinate already on the barrier. Increasing one component cannot increase any other residual. This gives a contradiction to maximality.

Comparison makes each solution map order preserving. For either $F=P\circ Q$ or $F=Q\circ P$, evaluation at the two corners bounds every admissible output.

```math
F_i(\ell)\le F_i(u)\le F_i(h).
```

Since the box contains both corners, the larger endpoint deviation gives the exact nodal cost.

```math
E_i(F)=\max\!\{z_i-F_i(\ell),F_i(h)-z_i\}.
```

[The bound](ColumnCut.lean#L146) and [attainment](ColumnCut.lean#L177) give an actual maximum. [The rectangular theorem](ColumnCut.lean#L421) accepts exact local maps and monotone trace loads. [The combined theorem](ColumnCut.lean#L443) constructs the maps under the homogeneous assumptions and proves the minimum over all legal straight cuts. Both dimensions are arbitrary positive integers. The theorem includes unequal edge weights.

The corner shortcut can fail with signed couplings. For $F(x,y)=x-y$ both equal-sign corners of $[-1,1]^2$ give zero while $(1,-1)$ gives 2. See [the checked example](ColumnCut.lean#L475). The bounded-map theorem still applies with true sitewise suprema. Finding those suprema can be a separate optimization problem.

## Straight and row-dependent cuts

The [constrained version](Corridor.md) bounds movement across rows, handles any positive number of simultaneous updates and quantifies the effect of errors in the two score tables.

We tested an interior grid of 15 columns and 9 rows. The outside boundary is zero. Exchange columns remain at 3 and 13. A straight cut is an integer from 3 through 12. For row $j$ let $G_j(m)$ be the maximum retained cost in that row. Without a penalty or constraint coupling adjacent cuts, choosing each row independently gives

```math
\begin{gathered} \min_{(m_j)}\max_j G_j(m_j)\\[7pt]
=\max_j\min_m G_j(m)\\[7pt]
\le \min_m\max_j G_j(m). \end{gathered}
```

Every assignment has cost at least the middle expression. Independent row minimizers attain it. [The staircase theorem](ColumnCut.lean#L555) proves the corresponding minimum for the joined **cost table**. To use it for two solves, note that every legal row cut keeps the same input trace on each exchange column. This is the same pointwise substitution used in the straight-cut proof. The Lean staircase statement takes the cost table as input. The row selections need not be the only globally optimal staircase.

<p align="center">
  <a href="straight.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/straight-mobile.svg">
      <img src="straight.svg" width="1080" alt="Worst nodal errors with one common scale and a black boundary between the two retained fields">
    </picture>
  </a>
</p>

**Fig. 2.** $i$ and $j$ index columns and rows. Colors give the absolute two-step error divided by the input radius. From bottom to top, the independently optimal columns are $(10,10,10,10,9,7,7,7,7)$. For the linear case and unit input radius the outward-rounded intervals are

| Choice | Worst absolute error |
|---|---|
| Optimal straight cut 9 | $[0.0552041200,0.0552041299]$ |
| Independent row cuts | $[0.0468281172,0.0468281271]$ |

The reduction lies between **15.17% and 15.18%**. This is a selected heterogeneous example. We explored several relative conductance contrasts before choosing 8 to illustrate the difference. These numbers do not estimate typical performance. No continuity constraint, interface-length penalty or computational cost enters the objective.

<p align="center">
  <a href="limits.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/limits-mobile.svg">
      <img src="limits.svg" width="1080" alt="Left and right maxima and the straight cuts satisfying six tolerances">
    </picture>
  </a>
</p>

**Fig. 3.** At tolerance 0.050 no straight cut succeeds, although the staircase does. At 0.056 only column 9 succeeds. At 0.061 columns 9 and 10 both succeed. The ring in the left panel indicates the larger peak at the minimizing cut. The cut follows column $m$. The peak gain is the largest normalized two-step error.

## A nonlinear change of optimal column

Keep the graph fixed. Write $t>0$ for the input radius and take $z=0$ and $\ell=-t\mathbf1$, $h=t\mathbf1$. Use the same reaction in the two patches,

```math
\begin{gathered} \rho_{i,j}(s)=\gamma\,\mathbf{1}_{i\le6}\,s^3,\\[7pt]
G_t(m)=\frac{1}{t}\sup_{\|u\|_\infty\le t}\|S_m^2u\|_\infty .
\end{gathered}
```

The positive scaling by $1/t$ leaves the minimizers unchanged at fixed $t$. With $\gamma=1$ the maximizing error per unit input depends on amplitude. The unnormalized error can grow while this ratio decreases.

<p align="center">
  <a href="reacting.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/reacting-mobile.svg">
      <img src="reacting.svg" width="1080" alt="Three normalized nonlinear error fields on the same color scale">
    </picture>
  </a>
</p><p><strong>Fig. 4.</strong> The color scale divides error by input radius. The best straight cut changes with amplitude at fixed geometry.</p>

| Radius | Unique straight cut | Enclosure of the minimum normalized gain |
|---:|---:|---:|
| 1 | 9 | $[0.04365222,0.04365224]$ |
| 4 | 10 | $[0.02325955,0.02325957]$ |
| 16 | 11 | $[0.00845298,0.00845299]$ |

<p align="center">
  <a href="amplitude.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/amplitude-mobile.svg">
      <img src="amplitude.svg" width="1080" alt="Normalized gains and exact decisions for eleven separate input radii">
    </picture>
  </a>
</p>

**Fig. 5.** Panel (b) classifies the sampled radii. The mesh is fixed, yet the unique minimizing cut varies with the radius. A rule based on geometry alone must therefore fail on at least one of these samples. The conclusion concerns the cubic reaction on this weighted graph. The locations of transitions between samples and the behavior of other material laws lie outside this comparison. $m$ is the last column retained from the left solution and $t$ the input radius.

## Discretization and independent checks

Interior coordinates are $1\le i\le15$, $1\le j\le9$. The left patch solves columns 1 through 12, the right patch columns 4 through 15. Use a common field by padding inactive nodes with independent equations $v_i=0$. For the Lean realization one can take `Fin 17 × Fin 9`, with row label $j$ represented by $j-1$ and padded columns 0 and 16. Columns outside the active patch have no effect on the retained values.

- The vertical conductance is one. On edge $(i,j)$ to $(i+1,j)$ the horizontal conductance is $s_j d_{ij}/r_i$. Here $s=(1,1,2,3,4,5,4,2,1)$ and the 16 edge resistances, starting at index zero, are $(1,1,3,1,1,2,1,1,1,2,1,1,3,1,1,1)$.
- The multiplier $d_{ij}$ is 8 when $i<8$ and $j<5$, or when $i\ge8$ and $j>5$. Otherwise it is 1. This edge multiplier is distinct from the diagonal leak $d_i$ of the abstract graph.
- All omitted neighbors contribute their weight to the diagonal leak. Only exchange neighbors contribute to $W$. The rank can be the horizontal distance to the lower-index patch endpoint. A node next to the endpoint already has a positive leak. Padded equations have unit leak.
- The zero solution is the reference for this homogeneous test. Both operators are odd by uniqueness, so reflecting the upper-corner solve gives the lower-corner solve.

[Newton iteration](solve.py) produces approximate positive-corner values for each patch on each sweep. The stored [witnesses](witnesses.json) are integers with scale $10^{13}$. They are proposals whose correctness is tested by [an independent rational residual calculation](verify.py). At row $j$, set

```math
\begin{aligned} v^\pm_{ij}&=\widehat v_{ij}\pm 10^{-10}\big[j(10-j)\\[7pt]
&\qquad+25(s-1)\big],\\[7pt] s&\in\{1,2\}. \end{aligned}
```

Here $s$ denotes the sweep number. The checker evaluates the lower residual with the lower incoming trace and the upper residual with the upper trace. It verifies strict opposite signs component by component. [The enclosure lemma](ColumnCut.lean#L462) explains why ordered input and residual inequalities enclose the true solution. The second sweep uses the first sweep's **enclosed** traces. All intervals at the positive corner are strictly positive.

There are 12 cases, 432 local components per case counting both sweeps and both patches, and two residual tests per component. All **10,368** inequalities use exact fractions. For each straight or row-specific minimization the winning upper endpoint lies strictly below every competing lower endpoint. The [120 straight-cut intervals](gains.csv) store rational endpoints for all ten cuts at every test setting. Plotted values use the interval midpoints or their upper endpoints. Individual numerical witnesses are checked in Python. The mathematical comparison and optimization theorems are checked in Lean.

## Independent full-matrix calculation

For the linear case, [matrix.py](matrix.py) assembles the 135 by 135 global stiffness matrix $K$ from horizontal and vertical edge energies. It uses neither the patch stencil routine nor the Newton solver. Let $R_s$ restrict to patch $s$, and let the diagonal matrix $D_m$ select the sites assigned to the left. The two full-field error maps and the assembled update are

```math
\begin{gathered}
E_s=I-R_s^{\mathsf{T}}(R_s K R_s^{\mathsf{T}})^{-1}R_s K,\\[4pt]
T_m=D_m E_L+(I-D_m)E_R,\\[7pt]
\lVert T_m^2\rVert_\infty=\max_i\sum_j |(T_m^2)_{ij}|.
\end{gathered}
```

With `python References/Columns/matrix.py` and NumPy, each of the ten computed norms lies inside its rational interval. Choosing the best column in each row, rebuilding the diagonal selector and squaring the resulting update gives a peak of 0.04682812218. The floating-point matrix test cross-checks the implementation. The rational inequalities determine the certified decisions.

## Proof map and reproduction

<p align="center">
  <a href="proof.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/proof-mobile.svg">
      <img src="proof.svg" width="1080" alt="Selected direct proof references for the interval, finite table and nonlinear graph theorems">
    </picture>
  </a>
</p>

**Fig. 6.** The three panels show 31 direct proof references within the indicated groups. The [source-linked inventory](Proofs.md) includes all 100 direct references between 71 named theorems. [The full export](column_graph.csv) also records definitions, type inputs and imported constants. In the [rotating overview](../../Visualization/proof-graph.html?raw=1), select **Nonlinear cuts** to open `ColumnCut.grounded_cut` or search `ColumnCut.` for all 71 named theorems. The module contributes 248 declarations and 928 direct references between distinct declarations.

From the repository root with the [pinned environment](../../README.md#reproduce-the-results), run

```sh
lake env python References/Columns/replay.py
python References/Columns/verify.py
```

The first command compiles a fresh source copy, rejects extra axioms, runs `leanchecker` and compares the exported proof dependencies. The second needs only Python 3.10 or newer with assertions enabled. The figure and numerical regression tests run with `python References/Columns/check.py`. Both the proof replay and the exact numerical checks are included in `lake env python References/check_parallel.py`. To regenerate numerical proposals and vector plates in a working copy, use

```sh
python References/Columns/solve.py
python References/Columns/verify.py --write
python References/Columns/movement.py --write
python References/Columns/draw.py
```

The plots use the project’s Times New Roman settings. The recorded build used Python 3.13.9, NumPy 2.3.5 and Matplotlib 3.10.6. Last-place Newton digits can vary with the linear algebra library. Recheck residual inequalities for regenerated values. [File hashes](SHA256SUMS) identify the release inputs and graphics.
