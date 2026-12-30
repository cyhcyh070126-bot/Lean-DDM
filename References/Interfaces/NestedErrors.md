# Signed errors in nested interface solves

[One-step gain](LinearStep.md) · [Original passage and scope](ScalingSources.md#relaxation-and-errors-in-nested-solves) · [Proof dependencies](Proofs.md) · [Exact data](nested.csv)

An error in a local Dirichlet reaction can be offset by an error in the exterior Neumann solve. In that case the perturbed and unperturbed sequences can coincide at every step even when neither local error tends to zero.

## The pointwise converse

Consider the iteration in [Birken, arXiv:1309.7766v2, equation (15)](https://arxiv.org/pdf/1309.7766v2#page=6),

```math
\begin{aligned}
 x_*&=S(F(x_*)),\\[5pt]
 x_{k+1}&=S(F(x_k)+a_k)+b_k.
\end{aligned}
```

Here $F:X\to Y$ and $S:Y\to X$ are Lipschitz with constants $p,q\ge0$ and $pq<1$. The perturbations $a_k,b_k$ correspond to the inner and outer calls. As in the preprint, assume that the iterates are well defined and converge. The [last assertion of Theorem 4, following (17)](https://arxiv.org/pdf/1309.7766v2#page=7) includes the implication that an exact limit requires both perturbations to vanish. Read as an assertion about an individual trajectory, this implication admits a scalar counterexample.

On $\mathbb R$ take $F(x)=x/2$ and $S(y)=-y/2$. These are the reaction and the signed compliance of two scalar subdomains of stiffness $1/2$ and $2$, respectively. Both [Lipschitz constants](DualPrimal.lean#L18604) equal $1/2$. The exact solution is zero. With $a_k=1$ and $b_k=1/2$,

```math
 \begin{aligned}
 S(F(x)+1)+1/2&=-x/4\\[4pt]
 &=S(F(x)).
 \end{aligned}
```

The [counterexample](DualPrimal.lean#L18643) works for every initial value. The perturbed sequence is $x_k=(-1/4)^k x_0$, yet the two perturbations are strictly positive constants. For arbitrary constant $a,b$ the [fixed point and path](DualPrimal.lean#L18616) are

```math
\begin{aligned}
 z&=\frac{4b-2a}{5},\\[6pt]
 x_k&=z+(-1/4)^k(x_0-z).
\end{aligned}
```

Consequently the [exact condition](DualPrimal.lean#L18632) is $b=a/2$. For $a=1$ and $b=1/2$, (17) gives $0\le4/3$. The estimate remains valid. A positive upper bound cannot rule out zero error.

The [comparison of later statements](ScalingSources.md#relaxation-and-errors-in-nested-solves) separates necessity from an estimate. The same example applies to the general nested iteration in Andersson (2025, Theorem 2). In contrast, Luneau and Deteix (2025, Theorem 2.1) bound the distance between the limits of two convergent trajectories. For uniform error bounds $\delta_1,\delta_2$ that estimate gives

```math
 \lVert \widehat x_*-x_*\rVert
 \le\frac{q\delta_1+\delta_2}{1-pq}.
```

Here the distance is zero and the right side is $4/3$.

The observation about Birken refers to the specified preprint revision and to actual additive errors. A guarantee over **all** errors allowed by two tolerance bounds has different quantifiers. No inference about the wording of the journal article is needed.

## Signed cancellation

<p align="center">
  <a href="nested.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/nested-mobile.svg">
      <img src="nested.svg" width="1080" alt="Outer errors of zero, one half and one give signed limits of minus 0.4, zero and 0.4. The bound on absolute error is positive throughout.">
    </picture>
  </a>
</p>

**Fig. 1. The same inner perturbation in three runs.** The exact fixed point is zero. Panel (a) starts at $x_0=1$ with inner error one and outer error $\delta$. The labels on the right give the limits. In (b) the solid line is the signed limit $4(\delta-1/2)/5$. The dashed line is the bound $4(\delta+1/2)/3$ on its magnitude from (17). When $\delta=1/2$ the signed defect vanishes at every step, although the bound is $4/3$. The abscissa $k$ counts iterations in (a).

The [table](nested.csv) stores eight transitions per outer error $\delta=j/40$ for $0\le j\le40$. Each row records the unperturbed inner value, its shifted value, the outer response before adding $\delta$ and the next iterate. The [generator](scaling.py) evaluates both maps with rational arithmetic. The [checker](check_scaling.py) reconstructs each row from the fixed point and powers of $-1/4$ and verifies the plotted coordinates.

## A criterion for a single trajectory

Let $X,Y$ be normed additive commutative groups. Define the signed error after composing both calls by

```math
\begin{aligned}
 r_k&=x_{k+1}-S(F(x_k))\\[5pt]
 &=S(F(x_k)+a_k)+b_k\\[3pt]
 &\quad-S(F(x_k)).
\end{aligned}
```

If $x_k\to z$, continuity gives the [limit](DualPrimal.lean#L18542) $r_k\to z-S(F(z))$. The contraction has [at most one fixed point](DualPrimal.lean#L18532). Thus for an existing fixed point $`x_*`$ the [equivalence](DualPrimal.lean#L18553) is

```math
 z=x_*\quad\Longleftrightarrow\quad r_k\to0.
```

[Separate decay](DualPrimal.lean#L18571) still suffices. If the two errors satisfy $\lVert a_k\rVert+\lVert b_k\rVert\le C\lVert r_k\rVert$ for some fixed $C\ge0$, it is [also necessary](DualPrimal.lean#L18584). Such a lower bound on the combined effect rules out cancellation. It does not follow from upper Lipschitz estimates alone.

For strict contractions on a complete metric space, the corresponding stability criterion is classical. See [Berinde (2002), Theorem 1(v)](ScalingSources.md#relaxation-and-errors-in-nested-solves). The related [single-map result](../../Supplements/SolverBridge/VanishingDefect.lean#L41) applies to the composition $S\circ F$ and the defect of the observed iterates. It also gives convergence from vanishing defect without first assuming that the trajectory has a limit.

## Two trajectories with opposite outer errors

There is a second way to distinguish the errors. Run two sequences with the same $a_k$ and opposite $b_k$,

```math
\begin{aligned}
 x_{k+1}&=S(F(x_k)+a_k)+b_k,\\[6pt]
 y_{k+1}&=S(F(y_k)+a_k)-b_k.
\end{aligned}
```

Assume $X$ is a real normed space and that $S$ admits a uniform inverse estimate on its image,

```math
 \lVert v-w\rVert\le C\lVert S(v)-S(w)\rVert.
```

The subtraction removes the common inner perturbation from the Lipschitz bound. The [outer error bound](DualPrimal.lean#L18661) is

```math
\begin{aligned}
 2\lVert b_k\rVert
 &\le\lVert x_{k+1}-y_{k+1}\rVert\\[4pt]
 &\quad+q\lVert F(x_k)-F(y_k)\rVert.
\end{aligned}
```

For the [second bound](DualPrimal.lean#L18675), insert $`F(x_*)`$ and use the inverse estimate with $C\ge0$.

```math
\begin{aligned}
 \lVert a_k\rVert&\le p\lVert x_k-x_*\rVert\\[5pt]
 &\quad+C\bigl(\lVert x_{k+1}-x_*\rVert\\[3pt]
 &\qquad+\lVert b_k\rVert\bigr).
\end{aligned}
```

If both trajectories converge to $`x_*`$, the first bound forces [outer decay](DualPrimal.lean#L18691) and then the second forces [inner decay](DualPrimal.lean#L18718). Conversely, if both sequences have limits, separate decay makes both limits exact. The [paired criterion](DualPrimal.lean#L18733) therefore recovers necessity under explicit additional hypotheses.

For the example above, a run with $b=1/2$ converges to zero. Reversing only the outer perturbation gives $b=-1/2$ and limit $-4/5$. This test requires control of the perturbations. Repeating a black-box solve with another random seed need not give opposite errors.
