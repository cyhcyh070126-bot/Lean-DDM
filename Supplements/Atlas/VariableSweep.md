# Convergence of variable inexact Schwarz sweeps

[Lean source](VariableSweep.lean) · [Classical subspace correction](../Recovery/Sources.md#xz) · [Fixed-map analysis](../SolverBridge/VanishingDefect.lean)

An error introduced at the first local solve passes through every later correction in the sweep. An error in the final solve reaches the output directly. This distinction determines the error that must vanish.

## The variable-sweep theorem

Let $V$ be a real Hilbert space with fixed closed, orthogonally projectable subspaces $W_i$. At iteration $n$ visit a finite list $(i_1,\ldots,i_m)$, allowing repetitions and changes of order or length. Write $J_r$ for the bounded linear error propagator at visit $r$, suppressing $n$. Repeated visits to the same space within one sweep use the same propagator. The additive errors $e_{n,r}$ can differ at each visit.

For a current error $x_n$ relative to the target, define $y_0=x_n$, $y_r=J_r y_{r-1}+e_{n,r}$ and $x_{n+1}=y_m$. The empty product is the identity. Induction on the visit list gives `expansion`.

```math
\begin{gathered} S_n=J_m\cdots J_1,\\[7pt]
D_n=\sum_{r=1}^m J_m\cdots J_{r+1}e_{n,r},\\[7pt]
x_{n+1}=S_nx_n+D_n. \end{gathered}
```

The Lean statement uses two assumptions from `DDM.InexactXZ` in the [classical source](../../README.md).

1. `Valid` supplies $`K_r=J_r^*`$ and $J_r x-x\in W_{i_r}$. For the orthogonal projector $P_r$ onto that space, each map satisfies $`\|J_r x-(I-P_r)x\|^2\leq\theta_r\|P_r x\|^2`$ with $0\leq\theta_r<1$.
2. `Budget` supplies **one finite $C\geq1$ for all sweeps**. For each $u$ one can choose $z_r\in W_{i_r}$ and states $u_1=u$, $u_{m+1}=0$ such that

```math
\begin{gathered} u_r=(I-K_rJ_r)z_r+K_ru_{r+1},\\[7pt]
\sum_{r=1}^m(\|z_r\|^2-\|J_rz_r\|^2)\leq C\|u\|^2. \end{gathered}
```

By `InexactXZ.norm_iff` the budget bounds $`\|S_n\|`$ by $q=\sqrt{1-1/C}<1$. Under these hypotheses `limit_iff` proves

$$
\boxed{\quad x_n\to0\quad\Longleftrightarrow\quad D_n\to0.\quad}
$$

**Proof.** Necessity follows from $`\|D_n\|\leq\|x_{n+1}\|+q\|x_n\|`$. For sufficiency use $`\|x_{n+1}\|\leq q\|x_n\|+\|D_n\|`$. Fix $\varepsilon>0$ and take $k$ so that $`\|D_j\|\leq(1-q)\varepsilon/2`$ for $j\geq k$. Then $`\|x_{k+r}\|\leq q^r\|x_k\|+\varepsilon/2`$ and the first term eventually falls below $\varepsilon/2$. Lean uses `VanishingDefect.tail_zero`. For exact projections, `projection_iff` obtains $C=1+c$ from the classical `XZ.Admissible` condition with common $c$.

The criterion concerns the signed **vector** $D_n$. For two visits, errors $v$ and $-J_2v$ cancel exactly (`two_visits`). Independently bounding the two norms can miss that cancellation. Computing $D_n$ from a learned solver requires additional information about its reference response.

## Why a different contraction constant at every step can fail

On $V=\mathbb R$ use a single full-space correction with weight $1/(n+1)$. Each individual sweep is strictly contractive, even though the supremum of the factors is one. Starting at $x_0=1$, apply

$$
x_{n+1}=\frac{n}{n+1}x_n+d_n.
$$

| Additive error | State for $n\geq1$ | Limit |
| --- | --- | --- |
| $d_n=1/(n+1)$ | $1$ | $1$ |
| $d_n=(-1)^n/(n+1)$ | $(1-(-1)^n)/(2n)$ | $0$ |

Multiplication by $n+1$ and telescoping give $n x_n=\sum_{i=0}^{n-1}(i+1)d_i$. Thus convergence to any specified $z$ is equivalent to convergence of this weighted sum divided by $n$ to $z$. The two errors have identical magnitudes and both vanish. The first trajectory also proves that no common budget can hold. This example refutes the replacement of a common bound by pointwise strict contraction. Some schedules without a common bound still converge.

Lean checks `scalar_valid`, `scalar_strict`, `scalar_run`, `scalar_vanish`, `no_common_cost`, `scalar_balance`, `scalar_test`, `alternating` and `same_size`. The alternating formula uses `alt` inside the proof of `alternating`.

## Relation to the literature

- [Xu, 1992](../Recovery/Sources.md#xu) and [Xu and Zikatanov, 2002](../Recovery/Sources.md#xz) supply the successive correction and energy estimates behind the budget.
- [Hu, Xu and Zikatanov, Algorithm 2 and Theorem 1](https://arxiv.org/pdf/1810.04504#page=5) specify the ordered product. [Theorem 4](https://arxiv.org/pdf/1810.04504#page=11) averages squared norms over random permutations. The result here holds for every realized sequence satisfying the common bound. No expectation or probability law enters the proof.
- [Birken, Theorem 2](../SolverBridge/Sources.md#bi58) treats a fixed contraction. Here the reference product may change between sweeps. Additive errors are realized vectors, with no statistical independence assumption.

These are mathematical comparisons. No priority claim is made. This theorem alone supplies neither a mesh-independent budget for an arbitrary finite element family nor an observable error bound for a trained operator.
