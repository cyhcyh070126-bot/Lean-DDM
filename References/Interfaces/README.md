# Complementary projections in BDDC and FETI-DP

[Weighted products](Switching.md) distinguish transient amplification from instability and bound the cost of changing measurement axes. [Varying budgets](Vary.md) give an exact finite-horizon gain even when each relaxation can respond to the observed matrix. [Redundant measurements](Frame.md) give separate contraction and spectral thresholds after one probe loses part of its response.

[Changing reactions](Exchange.md) compares a fixed interface step with a sequence of steps sharing the same fixed point. [Weighted measurements](Spectral.md#weighted-measurements-in-higher-dimensions) reduce the two failure thresholds to the two least expensive directions. [Optimal probe energies](Allocation.md) applies both thresholds to a square measurement block after one partial loss.

[Vertex BDDC on reflected meshes](Mesh.md) · [Lean statements](DualPrimal.lean) · [Proof dependencies](Proofs.md) · [Plate pair](interfaces.pdf?raw=1) · [Exact calculations](check.py) · [Source comparison](#source-comparison)

[Partial loss of a probe](ProbeDesign.md) changes both the trace fit and the least observed direction. The [finite corner test](Corners.md) locates the changes in slope. A [linear interface iteration](LinearStep.md) converts the directional score to a sharp gain bound. [Reciprocity and positive semidefiniteness](LinearStep.md#positive-semidefinite-reactions) change that bound. With [nonnegative work alone](Oblique.md), two perpendicular probes give a sharp planar threshold. [Varying the relaxation](Spectral.md) separates the loss of single-step contraction from the loss of spectral stability. With one measured column the [least-norm completion](Completion.md) follows from a cubic equation. [Nested solves](NestedErrors.md) can hide compensating local errors.

[Simultaneous tests](BlockTests.md) use one matrix for several inputs. For a real symmetric traceless approximation to the identity, a full coordinate frame is necessary in the sense that every smaller collection admits an exact fit. The [positive-tilt calculation](Phases.md#sharp-curvature-at-the-reference-stiffness) gives the best quadratic term in the reference BDDC model.

[Scalar and matrix averaging](Contrast.md) extends the proportional example to heterogeneous materials, an exact stationary jump and a lower bound on the performance of scalar rules using only diagonal blocks. [Source comparisons](ScalingSources.md) · [Vector plates](scaling.pdf?raw=1)

[Bounded diagonal averaging](Bounded.md) gives the exact transition from a fixed preconditioner to a fit chosen after observing the jump. The [near-axis calculation](Bounded.md#directions-near-an-axis) explains how the cost of restricting the fit can vanish on every fixed ray while its supremum stays positive. The final [peak calculation](Bounded.md#peak-location-at-finite-width) determines two terms in the displacement of the maximizer.

[Primal stiffness and diagonal averaging](Phases.md) varies the shared diagonal entry, derives the sharp ratio $8-4\sqrt3$ and identifies when a single jump loses information. The [choice of direction](Phases.md#selection-of-the-worst-jump) has a singular limit at a common tie. The [growth bounds](Phases.md#sensitivity-of-a-fixed-operator) control the displacement of a fixed pair of weights from the optimum.

The two preconditioned operators act on different spaces. For complementary projections, every real root other than one has the same algebraic multiplicity in both characteristic polynomials. At one the difference of the algebraic multiplicities is exactly the difference of the dimensions. This last equality determines which space can have the larger unit eigenspace.

For a nonlinear response, start with the [learned-reaction study](Coupling/README.md). It follows an interior displacement prediction through the weak form, force transfer, interface iteration and physical correction. For changing linear responses the [critical multiplier](Coupling/Weights.md) quantifies the effect of a transverse measurement on arbitrary products. [Direct nonlinear proof references](ForceProofs.md) · [Reproduction](Coupling/Data.md)

## Setting

Let $V$ be a finite-dimensional real inner product space with the energy product. Let $U$ and $W$ denote the assembled and multiplier spaces, respectively. All adjoints below use the indicated inner products. Introduce the maps

```math
\begin{aligned}
T&:U\to V, & L&:V\to U,\\[6pt]
S&:W\to V, & M&:V\to W.
\end{aligned}
```

Assume $LT=I_U$ and $MS=I_W$. The two idempotents $P=TL$ and $Q=SM$ need not be orthogonal. To compare the spectra, impose $P+Q=I_V$. The primal and dual operators are

```math
\begin{aligned}
K_p &= LL^{\ast}T^{\ast}T,\\[6pt]
K_d &= S^{\ast}SMM^{\ast}.
\end{aligned}
```

In the notation of [Mandel and Sousedík, equations (3)–(9) and (26)–(27)](https://arxiv.org/pdf/0708.4031v1#page=3), take $T=R$, $L=E$, $S=B_D^{\mathsf T}$ and $M=B$. If $V$ has energy matrix $A$ and $U,W$ use Euclidean coordinates, the two matrices are

```math
\begin{aligned}
K_p &=(LA^{-1}L^{\mathsf T})(T^{\mathsf T}AT),\\[6pt]
K_d &=(S^{\mathsf T}AS)(MA^{-1}M^{\mathsf T}).
\end{aligned}
```

The energy product on $V$ must be positive definite. This formulation presupposes independent constraints or a multiplier space restricted to the range of the jump map. It does not handle a redundant multiplier system with zero modes.

## Bounds and multiplicities

**Energy bounds.** If $K_p u=\lambda u$ and $u\ne0$, then $x=Tu$ is nonzero, $Px=x$ and $PP^{\ast}x=\lambda x$. The [exact excess](DualPrimal.lean#L46) is

```math
(\lambda-1)\lVert x\rVert^2
=\lVert P^{\ast}x-x\rVert^2.
```

The operator norm bound on $PP^{\ast}$ gives the other inequality. The [primal](DualPrimal.lean#L154) and [dual](DualPrimal.lean#L327) estimates use their respective left inverses separately. For a complementary pair with both reduced spaces nonzero, the [two norm bounds agree](DualPrimal.lean#L390).

```math
\begin{aligned}
1\le\lambda_p&\le\lVert P\rVert^2,\\[6pt]
1\le\lambda_d&\le\lVert Q\rVert^2.
\end{aligned}
```

For the norm equality, write $z=u+v$ with $u=Pz$ and $v=Qz$. Apply $Q$ to $\lVert v\rVert^2 u+\lVert u\rVert^2 v$. The squared norm of this input equals $\lVert u\rVert^2\lVert v\rVert^2\lVert u+v\rVert^2$. Cancellation gives $\lVert Pz\rVert\le\lVert Q\rVert\lVert z\rVert$ for nonzero components. The cases of a vanishing component use $\lVert Q\rVert\ge1$. Interchange the projections to conclude.

**Transfer at a nonunit root.** First compare $K_p$ with $MM^{\ast}S^{\ast}S$, the adjoint of $K_d$. On the lifted eigenspaces of $PP^{\ast}$ and $QQ^{\ast}$, the [transfer and return](DualPrimal.lean#L100) satisfy

```math
\begin{aligned}
y&=QP^{\ast}x,\\[6pt]
QQ^{\ast}y&=\lambda y,\\[6pt]
PQ^{\ast}y&=\lambda(\lambda-1)x.
\end{aligned}
```

For $\lambda\ne0,1$ this gives inverse linear maps after scaling the return map. Zero is excluded by the lower bound. The [pullback of the energy product](DualPrimal.lean#L207) makes the shifted primal operator symmetric, so [generalized eigenspaces coincide with eigenspaces](DualPrimal.lean#L236). The same proof applies to the second pair. Reversing the two dual factors takes the adjoint, preserving the nullity of each real shift. Lean therefore proves [equality of algebraic multiplicities](DualPrimal.lean#L311) for every real $\lambda\ne1$.

**The unit root.** Write $m_p,m_d$ for the algebraic multiplicities at one. The transfer above vanishes on the unit eigenspace. Instead, [identify the primal space at one](DualPrimal.lean#L258) with the kernel of $S^{\ast}T$. The corresponding kernel on the other side is that of $T^{\ast}S$. These maps have the same rank. Rank–nullity gives the [dimension balance](DualPrimal.lean#L318)

```math
m_p+\dim W=m_d+\dim U.
```

Thus $m_d\le m_p$ holds precisely when $\dim W\le\dim U$. This statement uses the two left inverses and complementarity. No hypothesis about the ordering of dimensions enters the equality.

## Three copies of a shared scalar

Consider three local copies of one scalar, $V=\mathbb R^3$, with identity energy matrix, $U=\mathbb R$ and $W=\mathbb R^2$. Choose

```math
\begin{aligned}
T&=\begin{pmatrix}1\\1\\1\end{pmatrix}, &L&=\tfrac13 T^{\mathsf T}.
\end{aligned}
```

The jump map and its right inverse are

```math
\begin{aligned}
M&=\begin{pmatrix}1&-1&0\\0&1&-1\end{pmatrix},\\[10pt]
S&=M^{\mathsf T}(MM^{\mathsf T})^{-1}.
\end{aligned}
```

Then $LT=1$, $MS=I_2$, and $TL+SM=I_3$. The constraints are independent. The primal operator is $[1]$ and the dual operator is $I_2$. The two unit multiplicities are one and two. This [exact matrix check](check.py) shows why a one-sided inequality requires a dimension restriction under the abstract assumptions. It makes no assertion about a particular geometric coarse space. The general dimension identity is a Lean theorem. The three-copy matrices are evaluated in SymPy.

## A pair of local interface matrices

<p align="center">
  <a href="spectra.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/spectra-mobile.svg">
      <img src="spectra.svg" width="1080" alt="Eigenvalues as the stiffness ratio varies and as the dual lift departs from complementarity">
    </picture>
  </a>
</p>

**Fig. 1.** The two local matrices act on two private copies of trace unknowns and one shared primal unknown. They are fixed test matrices, independent of the grid experiment below. Assemble the first block on coordinates $(1,2,5)$ and the second on $(3,4,5)$. The parameter $t$ weights the dual lift.

```math
\begin{aligned}
A_1&=\begin{pmatrix}4&-1&-1\\-1&5&-2\\-1&-2&5\end{pmatrix},\\[12pt]
A_2&=\kappa\begin{pmatrix}6&-2&-1\\-2&4&-1\\-1&-1&4\end{pmatrix}.
\end{aligned}
```

For a vector $(x,y,c)$ with two-component traces $x,y$, set $L(x,y,c)=((x+y)/2,c)$ and $M(x,y,c)=x-y$. Use $T(x,c)=(x,x,c)$ and $S_t v=((1-t)v,-tv,0)$. Every tested lift satisfies $MS_t=I$. Complementarity holds exactly at $t=1/2$.

In (a), at each integer stiffness ratio from 1 through 32 the primal characteristic polynomial equals $(z-1)$ times the dual polynomial. The two nonunit roots are drawn once. In (b), the stiffness ratio is eight and the averaging map stays fixed. At the matched lift the dual eigenvalues are 1.93504 and 3.55390. At $t=1$ they are 6.55911 and 13.13299. The [coefficient table](samples.csv) records exact trace, determinant and polynomial difference for 64 distinct pairs. The two sweeps share one pair. Lines join samples. The script compares polynomials over the rationals before taking square roots for the plot.

## Grounding on a patch

<p align="center">
  <a href="grounding.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/grounding-mobile.svg">
      <img src="grounding.svg" width="1080" alt="Graph distance to pinned vertices on a grounded patch and with a disconnected twelve-site block">
    </picture>
  </a>
</p>

**Fig. 2.** In the [linear comparison criterion](../Columns/ColumnCut.lean#L1325), a positive off-diagonal weight defines a directed edge. A positive diagonal leak identifies a pin. Both original patches contain 108 active sites. In (a), the marked path from column 6, row 5 reaches a pin in four steps. The counts at distances zero through four are 38, 30, 22, 14 and 4. In (b), remove the edges across the perimeter of columns 5–8 and rows 4–6 in both directions without adding leakage. The indicator of the 12 isolated sites has zero residual. The [stencil test](check.py) checks the null vector using exact arithmetic. See the [full reachability argument](../../docs/Coverage.md#grounding-a-discrete-patch). $i$ and $j$ index columns and rows of the grid.

## Source comparison

| Reference | Scope of the comparison |
| --- | --- |
| [Azimzadeh and Forsyth, Theorem 3.5](https://arxiv.org/pdf/1510.03928v4#page=6) and [Azimzadeh, Theorem 2.24](https://arxiv.org/pdf/1701.06951v4#page=10) | Weakly chained diagonal dominance. The Lean proof uses nonnegative weights and diagonal leakage and constructs the rank from a shortest walk. The linear equivalence does not imply necessity for increasing nonlinear reactions. |
| [Mandel and Sousedík, Lemmas 4.1–4.2 and Theorems 4.1–4.2](https://arxiv.org/pdf/0708.4031v1#page=8) | The algebraic bounds and nonunit spectral correspondence are the targets. Part (b) of Theorem 4.2 also orders the unit multiplicities. The dimension balance states the precise condition for that ordering in the abstract model. |
| [Sousedík and Mandel, Theorem 6.7](https://arxiv.org/pdf/0802.4328v3#page=17) | This comparison concerns BDD and FETI-1. It also excludes zero on the dual side. Those methods require a separate proof. |
| [Mandel, Sousedík and Dohrmann, Theorems 14–15](https://arxiv.org/pdf/0712.3977v2#page=11) | Equivalence of implementations and bounds in terms of mesh parameters require additional structure. The [reflected mesh calculation](Mesh.md#spectrum-and-refinement) uses proportional Schur forms to obtain an exact estimate. |

## Reproduction

From the repository root after installing the [pinned toolchain](../../README.md#reproduce-the-results), run

```sh
lake env python References/Columns/replay.py
lake env python References/Interfaces/replay.py
python References/Interfaces/check.py
python References/Interfaces/check_planar.py
python References/Interfaces/draw.py
```

The matrix check uses SymPy 1.14.0. Figure generation uses Matplotlib 3.10.6 and Times New Roman. The replay scripts compile the Lean files, run `leanchecker` and compare declaration dependencies with the stored exports. The [dependency table](spectral_graph.csv) includes the generated proofs used to construct the transfer equivalence.
