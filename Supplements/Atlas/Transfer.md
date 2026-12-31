# GMRES on the full and reduced interface systems

[Proof paths](Paths.md) · [Four-node derivation](KrylovTrace.md) · [Exact comparison](overlap.csv) · [Literature notes](TransferSources.md) · [Verification](verification.txt)

Two minimizations can range over corresponding spaces and choose different corrections. The difference can grow under refinement, even when both systems are solved in at most three unrestarted iterations. The [reconstruction study](Reconstruction.md) then asks how well a given trace determines the full solution.

| Topic | Result | Lean source |
| --- | --- | --- |
| Restriction of Krylov spaces | A parametrization, with possible redundancy | [RestrictedBasis](RestrictedBasis.lean) |
| Coincidence of the minimizers | A necessary and sufficient test and a tolerance for approximate agreement | [TraceMetric](TraceMetric.lean) |
| Iteration count | Explicit polynomials, with a four-node example attaining both bounds | [TraceRank](TraceRank.lean) |
| Overlap in the reduced operator | Local solves, restricted assembly, arbitrary transfer location | [OverlapMap](OverlapMap.lean) |
| Choice of the step | Two exact quadratics and their unique minimizers | [OverlapFit](OverlapFit.lean) |
| Refinement limit | Sharp directional bounds and limits uniform in the transfer index | [OverlapBounds](OverlapBounds.lean) |
| Error bound for a trial trace | [Exact nodal error and a hidden interior defect](Reconstruction.md) | [TraceRecovery](TraceRecovery.lean) |

## 1. Restriction preserves a span

Write $A=M^{-1}K$ for a left-preconditioned operator, $R$ for restriction, $P$ for zero injection and $B=RAP$. Throughout, the transfer hypothesis is $RA=BR$. At initial residual $r$, the identity $R\mathcal K_j(A,r)=\mathcal K_j(B,Rr)$ follows by applying $R$ to each generator. The residual here and below is **preconditioned**.

In the [proof of Theorem 3, equation (23)](https://doi.org/10.1007/s11075-022-01255-5), the authors describe the columns of the restricted full Arnoldi basis as orthonormal. This does not follow from the span identity. Consider the [four-node system](KrylovTrace.md#exact-restricted-additive-schwarz-on-four-unknowns), now with physical load $f=(2/5,4/5,-2/5,0)^T$ and zero initial iterate. The local solves give

```math
\begin{aligned} r&=M^{-1}f=(3/5,4/5,0,0)^T,\\[7pt]
\|r\|_2^2&=1,\\[7pt] \|Rr\|_2^2&=9/25. \end{aligned}
```

Thus $r$ itself is the first full Arnoldi vector and $Rr$ has length $3/5$. Both first Arnoldi steps avoid breakdown. `restricted_column` checks these properties and the span identity at every order. The load in the original four-node comparison has zero omitted entries at the first step and would miss this issue.

**Repair.** If $Q$ parametrizes the full space and $H(t)=r-AQ(t)$, then minimizing any score of $RH(t)$ over parameters is equivalent to minimizing the same score of $Rr-Bv$ over the reduced space at $v=RQ(t)$. Every competitor has a preimage. The parametrization need not have independent columns. This is `parametric_iff`. Substituting the Arnoldi residual representation recovers the minimization argument. The example challenges one sentence in the proof. It is consistent with the formula in the theorem.

## 2. An exact test for agreement

Work in real inner product spaces. Let $v$ minimize the full squared residual in $\mathcal K_j(A,r)$, $e=r-Av$, and $W=A\mathcal K_j(A,r)$. Suppose the retained and omitted maps $R,C$ satisfy

$$
\langle x,y\rangle=\langle Rx,Ry\rangle+\langle Cx,Cy\rangle.
$$

For any $\delta\geq 0$, `TraceMetric.transfer` gives the equivalence

```math
\begin{gathered}
\|Re\|^2\leq\|Rr-Bz\|^2+\delta^2\\[7pt]
\text{for every }z\in\mathcal K_j(B,Rr)\\[7pt]
\Longleftrightarrow\\[7pt]
|\langle Ce,Cw\rangle|\leq\delta\|Rw\|\\[7pt]
\text{for every }w\in W.
\end{gathered}
```

For $\delta=0$ this tests exact optimality. For $\delta>0$ it bounds the excess of the **squared** residual, with no division by a potentially vanishing $`\|Rw\|`$.

**Proof.** Full optimality gives $e\perp W$. Hence $\langle Re,Rw\rangle=-\langle Ce,Cw\rangle$. For every nonzero trial image $y=Rw$, optimize the residual along $ty$. Its maximal squared improvement is $`|\langle Re,y\rangle|^2/\|y\|^2`$. For $y=0$ the improvement is zero. Conversely the stated inequality bounds the improvement along every direction by completing the square. The proof uses `gap_iff`, `omitted`, `near_iff` and the earlier `KrylovTrace.restriction`.

**An operator test for fixed $W$.** If $W$ has an orthogonal projection and $J$ is an adjoint of $R$, every $e\perp W$ has $Re\perp RW$ exactly when $JR(W)\subseteq W$. This is `all_errors`. It follows by testing $\langle e,JRw\rangle$ and using $W^{\perp\perp}=W$. Holding $W$ fixed matters because a Krylov space can depend on the load. The test does not assume that the full and reduced objective functions differ by a positive affine transformation.

## 3. An arbitrary overlap on a one-dimensional grid

Take $2m$ interior nodes, $m\geq2$, unit element stiffness, homogeneous exterior data and a transfer index $1\leq k\leq m$. Write $L=2m+1-k$. The left patch has interior nodes $1,\ldots,L-1$. Its mirror has interior nodes $k+1,\ldots,2m$. Retain the first $m$ rows of the left solve and the last $m$ of the right. The patches share $2(m-k)$ interior nodes. At $k=m$ the two algebraic blocks have disjoint interiors. This limiting case still uses restricted block solves with the same stencil.

In local coordinates, solving with the three-point stencil subtracts the line $j x_L/L$ from the original field on the left. The other patch subtracts its mirror. `side` and `assemble` derive this result from the earlier uniqueness proof. If $E$ extends two transfer values onto the retained rows by these slopes and $R$ picks the two trace entries, then

```math
\begin{aligned} A&=I-ER,\quad B=I-RE,\\[7pt] RE&=\frac{k}{L}
\begin{pmatrix}0&1\\1&0\end{pmatrix}. \end{aligned}
```

The Lean fields use two sequences indexed from the two exterior boundaries. The physical norms below sum only the retained rows. The zero boundary row adds nothing. `lifting` produces a homogeneous-boundary field realizing each trace-supported preconditioned load. The results start from the discrete stiffness stencil.

### The first minimization

Choose any nonzero pair $b=(u,v)$ and put $r=Pb$. The load restriction applies to $r$ rather than the original physical force vector. Write the trial step as $a=Lt$ and define

```math
\begin{aligned} S&=u^2+v^2,\\[7pt]
H&=\sum_{j=1}^{m}j^2-k^2,\\[0.95em]
G&=LS-2kuv,\\[7pt]
D&=(Lu-kv)^2+(Lv-ku)^2. \end{aligned}
```

The two trace entries contribute $S-2Gt+Dt^2$. Each retained off-trace row contributes a term $j^2 S t^2$ for its pair of orientations. The resulting objectives and minimizers are

| | Squared residual | Optimal physical step |
| --- | --- | --- |
| Full | $S-2Gt+(D+HS)t^2$ | $a_F=LG/(D+HS)$ |
| Interface | $S-2Gt+Dt^2$ | $a_R=LG/D$ |

The proofs `bulk_split`, `positive` and `minimizers` show how the omitted rows change the curvature. The common numerator is positive. The step ratio has sharp endpoints,

```math
\boxed{\begin{gathered}
\frac{(L-k)^2}{(L-k)^2+H}\\[7pt]
{}\leq\rho=\frac{a_F}{a_R}=\frac{D}{D+HS}\\[7pt]
{}\leq\frac{(L+k)^2}{(L+k)^2+H}. \end{gathered}}
```

Equal-sign equal loads attain the lower endpoint. Opposite equal loads attain the upper one. See `endpoints` and `attained`. Thus with two shared nodes the earlier $m^{-3}$ behavior belongs to the symmetric loading. Its antisymmetric counterpart has order $m^{-1}$. These orders follow by substituting $L-k=3$, $L+k=2m+1$ and $m^3/8\le H\le m^3$. The Lean statements give the explicit inequalities.

### Uniformity under mesh refinement

Because $L+k\leq3m$ and $H\ge m^3/8$, the ratio is bounded by $72/m$ independently of overlap and of the nonzero load pair. Cauchy–Schwarz gives $G^2\le DS$. Consequently,

```math
\begin{gathered} 0\le 1-\frac{\|r-a_FAr\|_2^2}{\|r\|_2^2}\\[7pt]
=\frac{G^2}{(D+HS)S}\le \rho\le \frac{72}{m}. \end{gathered}
```

The upper bound is useful asymptotically. For small grids use the sharp endpoints. `any_schedule` proves that for **every** admissible sequence of transfer indices and load pairs the step ratio tends to zero while the optimal full squared residual divided by the initial squared residual tends to one. The test loads remain supported on two transfer nodes. This restriction precludes an inference for arbitrary full loads or smooth continuum data.

### Two overlap schedules

<p align="center"><a href="../../Experiments/Figures/README.md#6-first-step-of-restricted-schwarz-gmres"><picture><source media="(max-width: 680px)" srcset="../../Experiments/Figures/transfer-mobile.svg"><img src="../../Experiments/Figures/transfer.svg" width="1080" alt="Patch geometry and the first GMRES coefficient ratio under two choices of overlap"></picture></a></p>

**Fig. 1.** Gray bands show the shared interiors on a 16-node grid. The diamond pairs mark the two transfer locations. Panel (a) keeps two nodes shared. Panel (b) keeps half of all interior nodes shared. The vertical axes have different logarithmic ranges. The markers come from independent patch solves. The curves use the formula above.

At 1,024 interior nodes in (a), the symmetric pair gives $9/44609288$ and the antisymmetric pair gives $1050625/45659904$. Changing the sign of a single trace entry multiplies the step ratio by more than 100,000. The ratio compares two **coefficients** at the first iteration. It does not measure the error in the reconstructed field.

## 4. Why the first step does not determine termination

Let $J=ER$, $T=RE$ and $\theta=(k/L)^2<1$. Then $T^2=\theta I$ and $J^3=\theta J$. Two exact corrections are

$$
x=r+\frac{Jr+J^2r}{1-\theta},\qquad
y=\frac{b+Tb}{1-\theta}.
$$

Substitution gives $Ax=r$ and $By=b$. These corrections belong to the full and reduced Krylov spaces of orders three and two, respectively. The argument applies to arbitrary right-hand sides in the specified operator model. The four-node load in Section 1 needs both bounds. `TraceRank.sharp` proves that the smaller spaces fail and `OverlapMap.reach` proves the general upper bounds.

These are trial-space results in exact arithmetic. An unrestarted residual minimizer can therefore attain zero by these orders. A poor first step can coexist with finite termination. This proof gives no bound on roundoff, restart performance, nonlinear materials or learned operators.

## 5. Reproduce the results

Run from the root after building the pinned core. The [dedicated check](check_transfer.py) extracts the four-node source, compiles seven further Lean modules, replays each with `leanchecker` and compares the audited terms with the combined project tables. Python 3.11 or later suffices for the [exact arithmetic tests](overlap.py).

```sh
lake build
lake env python Supplements/Atlas/check_transfer.py
python Supplements/Atlas/overlap.py
python Supplements/Atlas/paths.py
python Supplements/Atlas/reconstruction.py
```

Two independent tridiagonal eliminations per operator application give 775 comparisons on 155 geometries with five loads per geometry. Every transfer index is checked for $2\le m\le16$. Four transfer indices are checked for each of five larger grids up to $2m=1024$. The checks include the adjoint-free omitted-row identity, attainable full and reduced solutions, both first-step minimizers and the sharp bounds. Read the [exact fractions](overlap.csv) alongside the [verification log](verification.txt).
