# From field increments to a trace estimate

[Source audit](ClaimAudit.md) · [Lean replay](FieldStop.lean) · [Main library](../DDM/Projection.lean)

## Question and conventions

[Overlapping Algorithm 1, lines 8–15](https://arxiv.org/pdf/2504.11383v4#page=11) transfers displacement. [Non-overlapping Algorithm 1, lines 8–17](https://arxiv.org/pdf/2606.08796v2#page=10) passes displacement to the inner solve and returns traction after mixing stresses. Both compare a sum of two displacement increments in the respective volume norms against a tolerance. The two exchange laws differ. Neither stopping line supplies a bound on the difference from a fixed point.

We test what that scalar observation can certify in a deliberately small model. Work at one fixed load. Let $x$ be the previous scalar trace, $y$ the new one and $z$ the exact discrete target. Write $d_1,d_2$ for the two nonnegative volume increments and $D=d_1+d_2$. In the overlapping case one must identify an actual sampled trace. In the non-overlapping case the trace here is displacement. A traction estimate would need an extra stability bound.

## 1. The missing scale

Let the first displacement difference be continuous and affine on an interval element of length $h>0$, with endpoint differences $a=y-x$ and $b$. Its contribution to the squared volume norm follows by integrating the square of $(1-t)a+tb$ with $t$ running from zero to one.

```math
\begin{aligned} m_h(a,b)&=h\int_0^1((1-t)a+tb)^2\,dt\\[7pt]
&=\frac{h}{3}(a^2+ab+b^2)\\[7pt]
&=\frac{h}{4}a^2+\frac{h}{12}(a+2b)^2. \end{aligned}
```

The factor $2/\sqrt h$ agrees with the degree-one case of Warburton and Hesthaven, [Theorem 2, equation (1)](https://scispace.com/pdf/on-the-constants-in-hp-finite-element-trace-inverse-46k2h7i3ud.pdf#page=5) in the [published study of inverse trace inequalities](https://www.sciencedirect.com/science/article/pii/S0045782503002949). The polynomial version here is a direct verification of this special case. This comparison used the displayed text of the theorem and is separate from the locally fingerprinted editions.

The integral is evaluated here by hand using the moments $1,1/2,1/3$. The Lean check starts with the exact mass polynomial. If $m_h(a,b)\le d_1^2$, then $`\sqrt h\,|y-x|\le 2D`$. The constant two is sharp for the one-element restriction since $b=-a/2$ attains equality. Matching the trace and controlling this mass are explicit hypotheses. Weak transfer, a change of mesh or a learned field with unenforced boundary values can invalidate them.

## 2. From an update to an error

Suppose $0\le q<1$ and $`|y-z|\le q|x-z|+\delta`$ with $\delta\ge 0$. For instance, an exact update fixing $z$ may contract toward it with factor $q$ and the computed update may differ by at most $\delta$. The triangle inequality gives $`|x-z|\le |y-x|+|y-z|`$. Substituting and rearranging gives the estimate for the **new** trace

```math
|y-z|\le\frac{2qD/\sqrt h+\delta}{1-q}.
```

A field estimate requires more information. Let $u$ solve the exact variational equation, $w$ the conforming Galerkin equation in $W$ and $g$ be the computed field. Assume a bounded coercive real bilinear form with constants $M,\alpha$, $\alpha>0$, and a lift estimate $`\|w-g\|\le L|y-z|+\eta`$ with $L\ge 0$. For any $v\in W$, apply [Galerkin orthogonality and the quasi-optimal bound](../DDM/Projection.lean#L30) and then the triangle inequality.

```math
\begin{aligned} \|u-g\|&\le\frac{M}{\alpha}\|u-v\|\\[7pt]
&\quad+ L\frac{2qD/\sqrt h+\delta}{1-q}+\eta. \end{aligned}
```

Here $\eta$ permits an interior reconstruction error. A solver has to justify the constants in its own norms. Céa's [1964 paper, Chapter I, Theorem 3.2, pp. 357–359](https://numdam.org/item/AIF_1964__14_2_345_0.pdf#page=14) proves strong convergence with hypotheses K0–K2. The fixed-space inequality used here has its own proof. We do not identify it with that numbered result.

## 3. A counterexample to a uniform stopping inference

Take the exact update $T(x)=x/2$ with $z=0$. Consider two interval elements of length $h$ meeting at one node. On each element interpolate the trace linearly to zero at the outer endpoint. A step from two to one has increments with endpoint differences $(-1,0)$. Each mass is $h/3$. For every tolerance $\varepsilon>0$ and cap $H>0$, take $t=\min(\varepsilon/4,\sqrt{H/3})$ and $h=3t^2$. Then $0<h\le H$, $D=2t<\varepsilon$, yet $`|y-z|=1`$. These basis functions can also be extended by zero on a fixed interval with additional elements. The example disproves a mesh-independent implication from the volume test alone. It does not assert that these fields are the equilibrium solutions of either published benchmark.

## What Lean checks

| Declaration | Role |
|---|---|
| `split`, `sharp` | Complete the square and verify the extremizing endpoint value. |
| `observe` | Use a lower bound on one mass and nonnegativity of both observations. |
| `current` | Bound the new trace without assuming the computed update fixes the exact target. |
| `total` | Invoke `DDM.Projection.cea` and add the lift error. The form need not be symmetric. |
| `small_mass` | For every positive tolerance and cap, construct positive length, nonnegative observations and the step with unit remaining error. |

The Lean statements use the additive inequalities directly. Nonnegative error budgets are their intended interpretation. Their signs need no separate premise for these implications. The integrals, the association of a solver array with the mass polynomial and the extension to a fixed larger mesh are explanatory mathematics outside the formal check.

Run `lake env python References/check_field.py` after `lake build`. The [direct dependency export](field_graph.csv) includes the mass definition, its generated helper and six explicit theorems. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The export is separate from the release graph. For the different question of splitting a goal functional into iteration and discretization contributions, see [Chaudhry, Estep and Tavener, Theorems 1–4](https://arxiv.org/pdf/1907.01139v4#page=4).
