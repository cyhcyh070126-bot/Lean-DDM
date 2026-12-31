# Hypotheses and scope of the formal results

[Home](../../README.md) · [Rectangle](Rectangle.md) · [Two materials](Layers.md) · [Statement index](../../References/ClassicIndex.md)

## A comparison with phase-field fracture

The snapshot of Lean-PF at commit 804130e and this library use Lean 4.36.0 and Mathlib fc4f59e. See its [toolchain](https://github.com/dazhizhao/Lean-PF/blob/804130edccf52b5306d0762dbcb2d9b6fa5af4ae/lean-toolchain), [dependency lock](https://github.com/dazhizhao/Lean-PF/blob/804130edccf52b5306d0762dbcb2d9b6fa5af4ae/lake-manifest.json) and our [snapshot](../../Verification/snapshot.json). We inspected the external source and published records without independently rebuilding Lean-PF.

In the [Wu 2018 case study](https://github.com/dazhizhao/Lean-PF/blob/804130edccf52b5306d0762dbcb2d9b6fa5af4ae/README.md#L50-L71), $z$ is the remaining integrity at the center of a band, $H$ the normalized mesh spacing, and $W_n$ the reconstructed normalized opening. For $z_n\to0^+$, [joint_slope_iff](https://github.com/dazhizhao/Lean-PF/blob/804130edccf52b5306d0762dbcb2d9b6fa5af4ae/LeanPF/Wu2018/Joint.lean#L86-L113) establishes
```math
\begin{gathered} \big(W_n(z_n)\to1\ \land\ W_n'(z_n)\to-1\big)\\[7pt] \Longleftrightarrow\quad H_n^2/z_n^3\to0. \end{gathered}
```
The derivative is taken with respect to $z$ on a fixed mesh before evaluating along the sequence. The reconstruction and limiting path matter. In domain decomposition the corresponding issue is whether the constant relating an observable to the target error stays bounded as the geometry varies.

| Observable | Quantity of interest | Test |
|---|---|---|
| Opening in the Lean-PF example | Joint accuracy of opening and slope | Relative scale of mesh width and remaining integrity |
| Successive Schwarz inputs | Maximum error of both fields | [Counterexample](../../DDM/Thin.lean#L89) and [certified stopping](../../DDM/Stopping.lean#L49) |
| Equal subinterval lengths | Convergence across dissimilar materials | [Stiffness ratio and relaxation range](../../DDM/Layers.lean#L123) |

## Existence assumptions

[H2](../../DDM/Alternating.lean) starts from two sequences of local solutions and bounds their increments. Its conclusion gives continuous limits agreeing throughout the overlap. H2 alone cannot initialize those solves, and uniform convergence alone does not permit twice differentiating the limit.

[Dirichlet.well_posed](../../DDM/Dirichlet.lean#L85) constructs a unique solution for four compatible continuous traces by analysis, approximation and comparison. [Rectangle.end_to_end](../../DDM/Rectangle.lean#L96) takes only geometry, exterior values and an admissible starting trace. It proves that an orbit exists and that every admissible orbit converges to the unique global solution. The construction uses mathematical choice. It supplies no executable PDE solver.

[Dirichlet.uniform_limit](../../DDM/Dirichlet.lean#L102) separately solves for the limiting traces. Boundary stability identifies that solution with the limit. [Rectangle.harmonic_glue](../../DDM/Rectangle.lean#L124) applies this to H2. Our [definition](../../DDM/Maximum.lean#L13-L21) uses continuity on the closed box and opposite pure second derivatives along the axes at each interior point. Boundary second derivatives are unnecessary.

## Reproducing a false stop

Take $d=10^{-5}$ and $n=5$ in the [exact sine orbit](../../DDM/Thin.lean#L45). The reference solution vanishes. For $R=[\sinh(1-d)/\sinh(1+d)]^2$ the incoming amplitude $R^n$ attains the largest field error, while the update has magnitude $R^n(1-R)$.

```python
from math import sinh
d, n = 1e-5, 5
R = (sinh(1-d) / sinh(1+d)) ** 2
q = ((1-d) / (1+d)) ** 2
E = R**n
D = E * (1-R)
print(D, E, D/(1-q))
assert D < 1e-4 < E
```

The numbers are approximately $5.2506\times10^{-5}$, $0.999737$ and $1.31268$. The last is a conservative upper bound. An upper bound above the target leaves the decision inconclusive. The explicit solution independently determines the actual error. These decimals are floating-point evaluations. The formal counterexample quantifies over arbitrary positive tolerances and fixed sweep indices.

## Quantifiers in the iteration criterion

[Budget.uniform_iff](../../DDM/Budget.lean#L88) concerns every sequence of half-widths $0<d_j<1$ tending to zero and every sequence of nonnegative integer indices $m_j$. Let $\mathcal R_j$ contain exactly the admissible data and exact runs with initial trace error at most one for half-width $d_j$. The order of the quantifiers matters.
```math
\begin{gathered} \forall\varepsilon>0,\\[7pt] \exists J,\quad \forall j\ge J,\\[7pt]
\forall R\in\mathcal R_j,\\[7pt] E_{m_j}(R)<\varepsilon. \end{gathered}
```
Here $E$ is the larger uniform field error. The index $J$ can depend on the tolerance and on both sequences. It must work across all admissible data. The exact criterion is $m_jd_j\to+\infty$. For $d_j=1/(j+2)$, choosing $m_j=j+2$ fails this requirement. Taking $m_j=(j+2)^2$ succeeds. Quadratic growth is only one example. With an already exact trace no update is needed.

[Layers.uniform_iff](../../DDM/Layers.lean#L123) has different quantifiers. For each fixed starting trace, both fields converge uniformly in space. The required number of iterations may depend on that starting trace.

## Extracted dependencies

Trace type and body references backwards through the [kernel graph](../../Verification/dependency_graph.json), including generated auxiliaries. The entries below include transitive prerequisites.

| Result | Examples of actual prerequisites | Interpretation |
|---|---|---|
| Rectangle.end_to_end | Dirichlet.well_posed, Rectangle.generate, Strips.both | Global solvability is established independently of the alternating limit. |
| Rectangle.harmonic_glue | Dirichlet.uniform_limit, Alternating.glue | A separate route strengthens H2. |
| Stopping.accept | Stopping.certificate, Strips.both | The test concerns a given orbit and exact solution. Their existence is established separately. |
| Thin.false_stop | Thin.orbit, Thin.converges | The counterexample solves the equations and converges on each fixed geometry. |
| Budget.uniform_iff | Budget.necessary, Thin.orbit, Strips.both | The explicit orbit proves necessity. Existence for general inputs follows separately from end_to_end. |
| Layers.uniform_iff | Layers.fixed_iff, Layers.trace_iff | [Layers.solution](../../DDM/Layers.lean#L65) independently identifies the explicit limit with the unique physical solution. |

## Transfer to other models

A maximum on a continuum edge can exceed all sampled values. A discrete model needs a transfer analysis or bounds for sampling and discretization errors. A learned local solve can violate exact harmonicity or the exchange equations. The continuous geometric factor cannot certify such a solver without additional estimates.

At the reviewed revision, Lean-PF’s [mapping](https://github.com/dazhizhao/Lean-PF/blob/804130edccf52b5306d0762dbcb2d9b6fa5af4ae/verification/formalization.json) contains 68 groups with 60 marked VERIFIED, four ANALYTICAL and four NUMERICAL. Its [graph](https://github.com/dazhizhao/Lean-PF/blob/804130edccf52b5306d0762dbcb2d9b6fa5af4ae/verification/proof_graph.json) reports 2,124 nodes and 6,990 edges directed from a declaration to the constants it uses. Our [graph conventions](../GRAPH_SPEC.md) orient edges from prerequisite to dependent and distinguish type from body references. Auxiliary declarations and statement granularity affect counts. Neither count establishes scientific coverage or priority.

The [reading guide](../../References/Classical.md) distinguishes classical ingredients from the deductions formalized here. No mathematical priority claim is made.
