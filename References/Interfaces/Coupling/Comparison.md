# Comparing two interface displacement maps

A fit at one state measures an offset. The error at equilibrium also depends on the response to changes in the interface trace. Both quantities must refer to the same load, reference solution, norm and displacement scale. The following comparison uses the displacement returned by the entire subdomain exchange, after force transfer and the exterior solve.

## Two responses with the same Lipschitz bound

<p align="center">
  <a href="figures/coupling.pdf#page=27">
    <picture>
      <source media="(max-width: 620px)" srcset="figures/comparison-mobile.svg">
      <img src="figures/comparison.svg" width="1080" alt="Two affine maps intersect the identity at 0.02 and 0.03. Starting from zero, the first oscillates and the second increases monotonically.">
    </picture>
  </a>
</p>

**Fig. 1. An exact scalar example.** The FE solution is zero. In panel (a) the intercept is the error after one exchange from that solution. The intersection with the identity gives the equilibrium. Panel (b) follows ten full updates from zero. The displacement scale is one. $T(x)$ is the displacement returned for input $x$, and $k$ is the interface update index.

```math
\begin{aligned}
T_A(x)&=0.030-0.5x,\\[6pt]
T_B(x)&=0.015+0.5x.
\end{aligned}
```

The fixed points are $x_A=0.020$ and $x_B=0.030$. The first response opposes its offset. The second reinforces it. Halving the offset reduces the worst upper bound from 0.060 to 0.030, yet the actual equilibrium error increases by 50%. Both iterations converge.

[Lean example](../ForceLoop.lean#L29789) · [Exact arithmetic](comparison.py) · [Plotted values](data/comparison.csv) · [Vector plate](figures/coupling.pdf#page=27)

## Sharp bounds at a finite stop

Translate the common FE solution to the origin in a nontrivial real Hilbert space. On the closed ball of radius $r$ write

```math
\begin{aligned}
T_A(x)&=a+F(x), & A&=\lVert a\rVert,\\[5pt]
T_B(x)&=b+G(x), & B&=\lVert b\rVert .
\end{aligned}
```

Both centered maps vanish at zero. Their Lipschitz constants are bounded by $p,q\in[0,1)$, respectively. Assume $A\le(1-p)r$ and $B\le(1-q)r$. Each map then preserves the ball and has a [unique fixed point](../ForceLoop.lean#L29588). A [derivative bound](../ForceLoop.lean#L29594) in the induced operator norm on the entire ball suffices by the mean value inequality. A spectral radius at a single state gives no such bound.

Accept an in-ball return $x$ of model A if $\lVert T_A(x)-x\rVert\le u$, with $u\ge0$. Use the same test for model B with tolerance $v\ge0$. These are unrelaxed displacement residuals. A force residual, a damped step length or a training error requires a separate conversion.

For A the [triangle inequalities](../ForceLoop.lean#L29603) give the sharp endpoints

```math
\begin{aligned}
\lVert x\rVert&\ge\frac{\max\{A-u,0\}}{1+p},\\[7pt]
\lVert x\rVert&\le\min\left\{r,\frac{A+u}{1-p}\right\}.
\end{aligned}
```

Indeed, $A\le u+(1+p)\lVert x\rVert$ and $(1-p)\lVert x\rVert\le A+u$. Take a unit vector along the offset, or any unit vector if it vanishes. On that ray $F(x)=-px$ attains the [lower endpoint](../ForceLoop.lean#L29682) and $F(x)=px$ the [upper endpoint](../ForceLoop.lean#L29695). The same argument applies to B.

## Strict ranking

Model B has smaller displacement error for **every** independent pair of admissible responses and **every** accepted pair of returns if and only if

```math
(1+p)(B+v)<(1-q)(A-u).
```

Compare the upper endpoint for B with the lower endpoint for A. The latter is at most $r$, so clipping the former at $r$ cannot create a strict advantage. Equality allows a tie. Failure of this test allows a counterexample within the class but does not rank any particular pair of fitted maps.

[Finite comparison](../ForceLoop.lean#L29709) · [Test for a given pair](../ForceLoop.lean#L29616) · [Exact equilibria](../ForceLoop.lean#L29637)

At zero stopping tolerances and $A>0$, the equivalent [slope](../ForceLoop.lean#L29730) and [offset](../ForceLoop.lean#L29749) tests within the stated class are

```math
\begin{gathered}
q<1-\frac{(1+p)B}{A},
\\[6pt]
B<\frac{1-q}{1+p}\,A.
\end{gathered}
```

No nonnegative slope bound passes a nonpositive cutoff. If $A=0$ [strict improvement is impossible](../ForceLoop.lean#L29743). If $B=0<A$, every admissible $q$ passes. With $A=0.030$ and $p=q=0.5$ the cutoff is $B=0.010$. At equality the two opposite slopes give the same error of 0.020. Comparing only the two [worst upper bounds](../ForceLoop.lean#L29755) gives the weaker test $(1-p)B<(1-q)A$.

## Choosing a stopping tolerance

For a displacement target $0\le\varepsilon<r$, every accepted B return meets the target exactly when

```math
0\le v\le (1-q)\varepsilon-B .
```

A negative right side leaves no uniformly safe tolerance. A zero right side requires an exact solve. If $\varepsilon\ge r$, every in-ball return qualifies. For the plotted B map with $r=1$ and $\varepsilon=0.040$, the largest uniform tolerance is 0.005. The bound sets an accuracy budget without assuming a cost model.

[Accuracy](../ForceLoop.lean#L29762) · [Admissible interval](../ForceLoop.lean#L29775) · [Feasibility](../ForceLoop.lean#L29782)

## Sources and reproduction

The existence argument uses [Banach's contraction principle](https://doi.org/10.4064/fm-3-1-133-181). [Birken, Theorem 1, equation (4)](https://arxiv.org/pdf/1309.7766v2#page=4) gives a related upper bound for a constant perturbation of a contractive iteration. Here the two-sided comparison follows from explicit extremizers for an independent pair of maps. The example is a controlled calculation.

Run `python References/Interfaces/Coupling/comparison.py` at the repository root to verify the CSV against rational iterates. Run `lake env python References/Interfaces/check_force.py` to compile the chapter, replay it and compare the declaration and dependency exports.
