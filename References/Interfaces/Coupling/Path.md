# Order of equilibrium errors under a force perturbation

Fix the two reaction laws at a given load. A controlled replacement of the FE reaction by the learned one gives

```math
R_a=(1-a)R+aM,\qquad 0\le a\le1.
```

At each trace this multiplies the **assembled discrepancy** $M-R$ by the same number $a$. The network weights stay fixed. A mixing fraction of 0.6 therefore says nothing about the effect of reducing the training loss by 40%.

Let $B$ be a fixed injective linear map from forces to trace increments. Write

```math
\begin{aligned}
F &= I-BR, \qquad G=I-BM,\\[5pt]
G_a&=(1-a)F+aG.
\end{aligned}
```

A zero of $R_a$ is a fixed point $x_a$ of $G_a$. For two self-maps of a nonempty closed subset of a Hilbert space with Lipschitz bounds $k,g<1$, assume the mixtures preserve the set. Every mixture has a unique fixed point there. The path is continuous. Write $z=x_0$ and $E(a)=\lVert x_a-z\rVert$.

## A criterion for a single threshold

For real Hilbert spaces with at least two orthogonal unit vectors, the following conditions are **necessary and sufficient for nondecreasing error uniformly over the indicated global maps**.

| Class of endpoint maps | Criterion | Proof |
|---|---|---|
| Arbitrary contractions | $k^2+\max(k,g)^2\le1$ | [`ForcePath.ordered_iff`](../ForceLoop.lean#L28571) |
| Affine $F$ and arbitrary $G$ | $k^2+g^2\le1$ | [`ForcePath.affine_ordered_iff`](../ForceLoop.lean#L28590) |

The sufficient direction only uses Lipschitz bounds where the comparison takes place. A particular pair outside the indicated region can still be ordered. In one dimension the order holds for every pair of contractions by [`ForcePath.scalar_order`](../ForceLoop.lean#L28842). If $G(z)=z$, every root is the same.

To see how the criterion arises take $0<a<b\le1$. Compare two displacements per unit change of amplitude,

```math
u=\frac{x_a-z}{a},\qquad
v=\frac{x_b-x_a}{b-a}.
```

Both lie near $d=G(x_a)-F(x_a)$. The fixed point equations give

```math
\begin{aligned}
\lVert u-d\rVert&\le k\lVert u\rVert,\\[4pt]
\lVert v-d\rVert&\le q_b\lVert v\rVert,\\[4pt]
q_b&=(1-b)k+bg.
\end{aligned}
```

The triangle inequality and Cauchy–Schwarz give [`ForcePath.cone`](../ForceLoop.lean#L28129),

```math
2\langle u,v\rangle\ge
(1-k^2-q_b^2)
(\lVert u\rVert^2+\lVert v\rVert^2).
```

When the right side is nonnegative, expansion of the square yields

```math
E(b)^2\ge E(a)^2+\lVert x_b-x_a\rVert^2.
```

For affine $F$ with linear part $A$, write $u=(1-b)v+bw$. Subtract the two fixed point identities to get

```math
(I-A)w=v-\frac{G(x_b)-G(x_a)}{b-a}.
```

The same comparison now applies to $w,v$ with constants $k,g$. See [`ForcePath.affine_displacement`](../ForceLoop.lean#L28224). Strict increase follows in either class when $G(z)\ne z$. A repeated point would be fixed by both endpoints. With $0\le r\le E(1)$ there is a unique $c$ such that

```math
E(c)=r,\qquad E(a)\le r\iff a\le c .
```

This includes equality at either endpoint. When $r>E(1)$ the entire path qualifies. See [`ForcePath.branch`](../ForceLoop.lean#L28634), [`ForcePath.branch_continuous`](../ForceLoop.lean#L28708), [`ForcePath.distinct`](../ForceLoop.lean#L28738) and [`ForcePath.exact_cut`](../ForceLoop.lean#L28790).

<p align="center">
  <a href="figures/coupling.pdf#page=22" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/ordering-mobile.svg">
      <img src="figures/ordering.svg" width="1080" alt="Order of roots under a force perturbation">
    </picture>
  </a>
</p>

**Fig. 1. Limits of the order theorem.** The light region in (a) works for both classes. The additional blue region uses affinity of the physical map. The circular and vertical boundaries belong to their respective admissible sets when both factors are below one. The dot marks the bounds used on the shear meshes. The diamond gives the piecewise affine example in (b). The two factors in (a) bound the FE and learned maps on the same interval.

For sharpness when $k^2+g^2>1$, take orthogonal unit vectors $e,f$ and put

```math
p=\frac{k}{\sqrt{1-k^2}},\qquad
s=\frac{g}{\sqrt{1-g^2}}.
```

The vectors $u=e+pf$ and $v=e-sf$ have negative inner product. Rank-one maps $A,D$ send $u$ to $pf$ and $v$ to $-sf$, respectively, and vanish on the corresponding orthogonal complements. With $F=A$ and $G(x)=e+a(A-D)u+Dx$, the two roots are $au$ at $a$ and $au+(1-a)v$ at one. For $a$ sufficiently close to one the latter lies closer to zero. See [`ForcePath.affine_failure`](../ForceLoop.lean#L28403).

For general physical maps the additional restriction $2k^2\le1$ is sharp even for constant $G$ by [`ForcePath.nonlinear_failure`](../ForceLoop.lean#L28540). The [plotted example](data/hinged_path.csv) takes $c=1/16$ and $G=(1,2c)$. Use $F(x,y)=(0,\min(h_1,h_2))$ with

```math
\begin{aligned}
h_1&=\frac{2(x+2y)}5,\\[7pt]
h_2&=2c-\frac{2(x-c-2(y-2c))}{4.5}.
\end{aligned}
```

Its Lipschitz constant is $\sqrt{0.8}/0.9<1$. The mixed roots at $c$ and $1/10$ are $(1/16,1/8)$ and $(1/10,1/20)$. Their norms lie above and below $1/8$, respectively. The path starts at zero and ends outside that ball. Thus the acceptable fractions can form a disconnected set even when every mixture has exactly one root.

## Continuous paths for the fitted shear models

For the [shear problem](Shear.md), take $B=I/2$ to compare roots. This changes the map used in the proof. The [solver histories](data/shear_histories.csv) use the actual exterior compliance. Both choices have the same zeros.

The checker starts from a stored FE trial $\bar u$ with trace $\bar x$ and residual bound $h=\lVert H(\bar u)\rVert$. Use a ball about the exact $z$ of radius

```math
r=\frac{15}{8}\lVert M(\bar x)\rVert.
```

A lifted tangent estimate bounds the secant of the full law between any two equilibrated extensions in this ball. Both free residuals vanish. In the sector inequality the free displacement contributes only a nonnegative cost, so the condensed map retains the sector $[1,3]$. The physical half step therefore has bound $k=1/2$. The learned Jacobian enclosure gives $g=13/20$ on the ball about $\bar x$ enlarged by $h$. The drift at $z$ is bounded by

```math
\lVert G(z)-z\rVert
\le\frac{\lVert M(\bar x)\rVert}{2}+(1+g)h .
```

In each case this is strictly less than $(1-g)r$. Both endpoints preserve the ball, and $k^2+g^2=0.6725$ with $k\le g$. See [`Condensed.Patch.Lift.family`](../ForceLoop.lean#L29070), [`Condensed.Patch.computed_blend`](../ForceLoop.lean#L29209) and [`Condensed.Patch.mixed_balance`](../ForceLoop.lean#L29227). The [interval verification](verify_path.py) reassembles the operators from the two grids.

<p align="center">
  <a href="figures/coupling.pdf#page=4" title="Open the vector plate">
    <picture>
      <source media="(max-width: 620px)" type="image/svg+xml" srcset="figures/path-mobile.svg">
      <img src="figures/path.svg" width="1080" alt="Six crossings of a displacement target">
    </picture>
  </a>
</p>

**Fig. 2. Equilibrium shift with increasing reaction error.** Panel (a) plots 41 samples of each branch. The shaded envelope extends to the largest trace error among the 54 branches that stay inside the target. Order and the endpoint tests cover the spaces between samples. Each point in (b) gives $100c\lVert M(z)\rVert/\lVert f\rVert$ at the exact 1% crossing. The ordinates in both panels are percentages. Each crossing refers to one fixed discrepancy function. The critical fraction is the first crossing of the target as the learned contribution increases.

| Model | Load | Interval for the critical fraction | Relative force error at the crossing (%) |
|---:|---:|---|---|
| 1 | 3 | 0.5417390381–0.5417390384 | 1.04223436–1.04223437 |
| 1 | 4 | 0.5526098122–0.5526098125 | 1.08700718–1.08700719 |
| 3 | 4 | 0.9668126322–0.9668126325 | 1.08504747–1.08504748 |
| 5 | 3 | 0.9605149261–0.9605149264 | 1.02896977–1.02896978 |
| 9 | 4 | 0.7963776007–0.7963776010 | 1.18529697–1.18529698 |
| 11 | 4 | 0.7444178099–0.7444178102 | 1.09293677–1.09293678 |

**Finite residuals.** To compare the exact root at one fraction and an accepted return at another, bound the trial fixed point defect by $p$ and the returned defect by $t$. Include $h$ for the approximate center and reserve a further distance

```math
\frac{p+t}{1-\max(k,g)} .
```

The physical part of a trial includes an allowance for the [unequilibrated free field](Correction.md). With $t=0$ this gives the intervals in the table. With $t=10^{-8}\lVert f\rVert/2$ the result leaves a wider undecided band. In model 1, load 3, any qualifying return inside the checked ball at $a\le0.5417360382$ meets the trace target. For $a\ge0.5417420383$ no trace can meet both tests, since the ball covers the target. See [`ForcePath.below`](../ForceLoop.lean#L29141), [`ForcePath.above`](../ForceLoop.lean#L29162) and the [integer bounds](data/path_bounds.csv). These are compatibility statements. An iteration can still fail to enter the verified region.

[Study overview](README.md) · [Sources](Reading.md) · [Lean proof index](../ForceProofs.md) · [All plates](figures/coupling.pdf)
