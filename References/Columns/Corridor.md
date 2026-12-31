# Schwarz reconstruction with a bound on the movement of the cut

## Problem

At each site $i$ let $c_i$ be the column and $r_i$ the row. The two solvers read columns $a$ and $b$, with $b<a$. Retain the left value if $c_i\le t_{r_i}$ and the right value otherwise. The integer cuts satisfy

```math
\begin{aligned}
 b&\le t_p\lt a,\\[5pt]
 t_p&\le t_q+D(p,q).
\end{aligned}
```

Here $D$ takes nonnegative integer values, vanishes on the diagonal and satisfies the triangle inequality. It may be asymmetric. A zero budget imposes a straight cut. The choice $D(p,q)=s|p-q|$ permits at most $s$ columns of movement per row. A budget at least $a-b-1$ between distinct rows leaves the rows independent.

## Optimality and the least boundary

Denote the two potential errors at site $i$ by $L_i,R_i$. For a proposed ceiling $v$, every $R_i>v$ forces the cut in its row to reach at least $c_i$. Propagate these lower bounds to every row. The least candidate is

```math
\begin{aligned}
 E_q(v)&=\lbrace c_i-D(r_i,q)\mid R_i>v\rbrace,\\[6pt]
 t_q(v)&=\max\bigl(\lbrace b\rbrace\cup E_q(v)\bigr).
\end{aligned}
```

Truncating a negative difference to zero has no effect because $b\ge0$. The triangle inequality propagates this envelope consistently. A bound is impossible if it excludes a compulsory value or forces two incompatible choices. Let $\mathcal P$ consist of all ordered pairs $(i,j)$ with $c_j+D(r_i,r_j)\le c_i$. The exact optimum is the largest number in the union of the following finite sets.

```math
\begin{aligned}
 &\lbrace L_j\mid c_j\le b\rbrace,\\[5pt]
 &\lbrace R_i\mid a\le c_i\rbrace,\\[5pt]
 &\lbrace \min(R_i,L_j)\mid (i,j)\in\mathcal P\rbrace.
\end{aligned}
```

The diagonal supplies at least one term on a nonempty grid. To prove necessity, whenever the cut reaches $i$ it also reaches $j$ in such a pair. Either the right cost at $i$ or the left cost at $j$ must be paid. For sufficiency insert the lower envelope at the proposed bound. Any wrongly selected left value would violate a compulsory cost or a pair constraint. Each excluded right value has already forced its own row. This also gives the pointwise least minimizing cut.

To see why the maximum suffices, call it $w$ and let $v\ge w$. Every forced site satisfies $c_i<a$, since any site at or beyond $a$ has $R_i\le w$. Thus $t_q(v)<a$. For each forced site, the triangle inequality gives

```math
D(r_i,q)-D(r_i,p)\le D(p,q).
```

Add $c_i-D(r_i,q)$ to both sides. Taking the maximum over the forced sites and the common lower bound $b$ proves the row constraint. The diagonal identity gives $t_{r_i}(v)\ge c_i$ at each forced site. If a site $j$ with $L_j>v$ were nevertheless taken from the left, then $c_j>b$. Finiteness would give a forced site $i$ with $c_j+D(r_i,r_j)\le c_i$. The corresponding minimum would exceed $v$. This contradicts the definition of $w$. Conversely, if any admissible boundary meets $v$, its row values dominate all the propagated lower bounds. In particular $t(w)$ is the pointwise least optimizer.

The [Lean definition](ColumnCut.lean#L840) uses a nonempty double maximum. When $c_i\ge a$ or $c_j\le b$ it uses the corresponding compulsory cost, which dominates the pair minimum. Every compulsory cost occurs on the diagonal. The fallback for a nonconflicting pair is the diagonal minimum at $i$. Thus the double maximum equals the displayed union maximum, even if one of its first two sets is empty.

The [lower bound](ColumnCut.lean#L848), [attaining construction](ColumnCut.lean#L880) and [least optimizer](ColumnCut.lean#L921) give an [if and only if test](ColumnCut.lean#L1170). [Relaxing any directed budget](ColumnCut.lean#L1179) can only decrease the optimal value. For an ordered sequence of rows the [adjacent-step lemma](ColumnCut.lean#L1076) sums the two one-step inequalities in opposite directions. The converse follows by choosing adjacent rows. On a finite interval one can extend the cut constantly beyond the two ends.

## Finite horizons

A legal cut passes column $a$ from the right response and column $b$ from the left. Induct on the number of simultaneous updates. Earlier cuts then disappear from the two candidate fields at the final update. Use sitewise suprema of the resulting alternating compositions over the initial box. They need only be bounded above. The proof for general maps concerns least upper bounds. For order-preserving maps the two endpoint fields give an attained maximum.

Write $A_0=B_0=I$ and define the candidate fields by

```math
\begin{aligned}
 A_{n+1}&=P\circ B_n,\\[5pt]
 B_{n+1}&=Q\circ A_n.
\end{aligned}
```

After $n\ge1$ simultaneous updates the [actual field](ColumnCut.lean#L965) takes $A_n(u)$ through the last cut and $B_n(u)$ thereafter. Choose $L_i$ and $R_i$ as the suprema of the absolute deviations of these two fields at $i$. A finite maximum of sitewise suprema equals the supremum of the maximum. The [terminal error test](ColumnCut.lean#L1015) proves this by identifying the same set of upper bounds. The [schedule theorem](ColumnCut.lean#L1047) minimizes over sequences chosen independently of the initial field, with feasible boundaries at every update. A constant sequence equal to the optimizing terminal boundary is sufficient. A schedule chosen after observing the input has different quantifiers.

For [monotone responses](ColumnCut.lean#L986), each site lies between the two endpoints. The larger endpoint deviation is [attained](ColumnCut.lean#L993) and equals the [site radius](ColumnCut.lean#L1093). Selecting a site that maximizes the retained radius gives the [attained worst error](ColumnCut.lean#L1099). There is no requirement that one endpoint maximize every site simultaneously.

The objective is a final maximum error over sites. This model charges no cost for boundary length and makes no assertion about runtimes, spectra, asynchronous updates or asymptotic convergence.

## Inexact error estimates

For a fixed admissible cut, increasing every site score by at most a common allowance increases its peak by at most that allowance. Compare optimal cuts in the two directions. If computed scores overestimate by at most $u$ and underestimate by at most $v$, the cut optimized on those scores loses at most $u+v$ relative to the exact optimum. Certified upper scores need only one allowance. This is a bound for the choice of cut, conditional on sitewise error control. It says nothing about the training accuracy of a surrogate.

Two consequences are testable without a PDE solve. Relaxing any directed budget enlarges the admissible set, so the optimum cannot increase. To test the factor two for uniform absolute error, put one site in column one with cuts zero and one. Use exact left and right losses zero and two, both predicted as one. The least predicted optimizer takes the right side. Its excess loss equals twice the unit estimation error. This example concerns abstract score tables.

More explicitly, let $J$ be the exact peak loss and $\widehat J$ the estimated loss. Write $\widehat t$ for the least estimated minimizer and $t^\star$ for an exact minimizer. Applying the [fixed-cut estimate](ColumnCut.lean#L1136) twice gives

```math
\begin{aligned}
 J(\widehat t)&\le\widehat J(\widehat t)+v\\[5pt]
 &\le\widehat J(t^\star)+v\\[5pt]
 &\le J(t^\star)+u+v.
\end{aligned}
```

See [the perturbation theorem](ColumnCut.lean#L1148) and [the sharp example](ColumnCut.lean#L1189). For componentwise upper bounds one may take $v=0$. Using an estimated interface residual as a sitewise bound without a further estimate would invalidate this argument.

## Required movement on the test grid

<p align="center">
  <a href="movement.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/movement-mobile.svg">
      <img src="movement.svg" width="1080" alt="Three linear gains and eleven minimum movement budgets">
    </picture>
  </a>
</p>

**Fig. 1.** The [original grid and residual enclosures](ColumnCut.md#discretization-and-independent-checks) supply two-sided rational bounds on each retained value. The test uses two updates, zero reference and input radius $r$. Gains are errors divided by $r$. The allowance $s$ is the largest permitted change in the last retained column between adjacent rows. Panel (a) reports the largest two-step gain. Panel (b) varies the input radius $t$.

| Linear test at unit radius | Lower bound | Upper bound | A feasible boundary for the upper bound |
|---|---:|---:|---|
| Straight | 0.0552041200 | 0.0552041299 | 9 9 9 9 9 9 9 9 9 |
| One column | 0.0532225011 | 0.0532225110 | 7 8 9 9 9 8 7 6 5 |
| Two columns | 0.0468281172 | 0.0468281271 | 6 8 9 10 9 7 7 6 5 |

The columns in this table are outward rounded. Different paths can give the same peak. A minimizer for the upper score table need not be the least exact minimizer.

For each of 12 problems and ten integer allowances, [movement.py](movement.py) evaluates the pair formula at the lower and upper score tables. It independently computes the same two optima by a recurrence. If $C_p(m)$ is the score in row $p$ at cut $m$, initialize $F_1(m)=C_1(m)$ and use

```math
\begin{aligned}
 H_p(m)&=\min_{\lvert m-n\rvert\le s} F_{p-1}(n),\\[6pt]
 F_p(m)&=\max\bigl(C_p(m), H_p(m)\bigr).
\end{aligned}
```

The minimum over the final row is the least feasible peak. Both calculations use the same certified inputs. The 240 comparisons test the optimization step independently of the formula, while [matrix.py](matrix.py) checks the linear field construction separately.

**How equality is certified.** Rounded agreement of two gains cannot prove equality. The independent-row optimum has a certified lower bound. For a candidate path, every retained component shared with that optimum is bounded by the true free optimum by definition. Every newly retained component is tested against the lower bound using its own upper enclosure. If all pass, the path attains the free optimum. Otherwise the program requires strict separation of the two optimum intervals or stops with an unresolved comparison.

| Reaction | Sampled input radii | Minimum step reaching the free optimum |
|---|---|---:|
| Linear | 1 | 2 |
| Cubic | 1/16, 1/8, 1/4, 1/2, 1 | 2 |
| Cubic | 2, 4, 8 | 1 |
| Cubic | 16, 32, 64 | 0 |

The [rational table](movement.csv) reports all cases. These samples do not establish monotonicity in radius or locate the continuous transition points. The monotonicity theorem concerns an increase in the **allowed movement** for fixed scores.

## Evidence and prior work

- [Chaouqui, Gander, Kumbhar and Vanzan, Theorem 4.1](https://arxiv.org/pdf/2103.16999v1#page=10) relates nonlinear RAS and its interface form under a compatibility condition. Here the trace condition is explicit and imposed on two fixed exchange columns.
- [Urs Lang, Proposition 3.1, proof on p. 6](https://people.math.ethz.ch/~lang/rect_notes.pdf#page=6) gives the scalar McShane–Whitney extension by an infimum. Changing the sign gives the corresponding supremum construction. Mathlib provides [LipschitzOnWith.extend_real](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Lipschitz.lean). Here the datum is a set of one-sided integer bounds and the budget may be asymmetric. The Lean proof uses finite suprema directly.
- [MIT 6.046J, Lecture 11, pp. 5–6](https://ocw.mit.edu/courses/6-046j-design-and-analysis-of-algorithms-spring-2015/312f4a419009b58f8147b75975db4347_MIT6_046JS15_lec11.pdf#page=5) gives the shortest-path formulation of difference constraints. Our hypothesis takes the directed triangle inequalities as given. A reduction from arbitrary sparse constraints to their shortest-path closure is outside this proof.

The literature motivates the construction. Priority for this particular combination of results has not been established. Lean checks the general statements and the single-site example. Python checks the grid-specific arithmetic. The grid data are not imported as Lean theorems.

## Reproduction

From the repository root, with the pinned Lean toolchain and Mathlib cache, run

```sh
lake env python References/Columns/replay.py
python References/Columns/movement.py
python References/Columns/check.py
```

[Direct proof references](Proofs.md) · [All seven plates](columns.pdf?raw=1) · [Research coverage](../../docs/Coverage.md)
