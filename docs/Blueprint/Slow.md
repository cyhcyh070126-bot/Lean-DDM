# An orbit slower than any prescribed null sequence

[Strong limit](ClassicalExtensions.md) · [Exact rate criterion](XZ.md) · [Badea, Grivaux and Müller, Theorem 4.1, pp. 14–15](https://arxiv.org/pdf/1006.2047#page=14)

Fix a repeated finite sweep $T$ of exact orthogonal error corrections in a real Hilbert space. Suppose the sum of the correction spaces is dense and proper. Given any real sequence $a_n\to0$, seek a **single** initial error $x$ with

```math
\begin{gathered} T^nx\to0,\quad \|T^nx\|>a_n\\[7pt] \text{for every }n\ge0. \end{gathered}
```

This is the norm lower bound in the zero common fixed space case. It does not bound the size of $x$ optimally or assert the stronger inner product or essential spectrum conclusions in the paper.

## Why one slow vector exists

Repeating a finite list does not enlarge its sum. The strict contraction criterion therefore gives $`\|T^n\|=1`$ at every horizon, including zero. Density supplies strong convergence. Choosing a different vector for each horizon would leave the main quantifier unresolved.

For any operator $A$ of norm one and radius $r>0$, rescale an almost norming vector to obtain $z$ of norm $r$ with $`\|Az\|>3r/4`$. For any $y$ at least one of $y+z,y-z$ has image norm above $3r/4$, by applying the triangle inequality to the difference. Neither compactness nor attainment of the norm is needed.

Choose $C>0$ with $a_n<C/4$ for all $n$. Put $r_k=C/4^k$. Choose $N_k\ge k$ so that $a_n<r_{k+1}/4$ whenever $n>N_k$. Starting at zero, apply the signed perturbation with $A=T^{N_k}$ and radius $r_k$. The resulting sequence is Cauchy. Its limit $x$ differs from the point just chosen at stage $k$ by at most $r_k/3$. Nonexpansiveness preserves this control at the observation time. Thus $`\|T^{N_k}x\|>r_k/4`$.

For any $n$, use the first $k$ with $n\le N_k$. If $k=0$ use the global bound. Otherwise $N_{k-1}<n$ supplies $a_n<r_k/4$. The norm along the orbit is nonincreasing, which fills every gap between the observation times. This last step uses the order of the observations, even if the chosen horizons are not strictly increasing.

## Concrete two-space example

In $`\ell^2(\mathbb N\times\{0,1\};\mathbb R)`$ write $e_n,f_n$ for the two basis vectors at index $n$. Choose the closed correction spaces

```math
\begin{aligned} U&=\{x:\langle f_n,x\rangle=0\ \forall n\},\\[7pt]
W&=\{x:\langle e_n-nf_n,x\rangle=0\ \forall n\}. \end{aligned}
```

Each $e_n$ belongs to $U$ and $ne_n+f_n$ belongs to $W$. Thus their sum contains every basis vector and is dense. If the sum were all of the space, [bounded decomposition](../../DDM/ClosedSum.lean) would allow $f_n=u+v$ with $u\in U$, $v\in W$ and $`\|v\|\le C`$ independently of $n$. Taking the $f_n$ coordinate forces $\langle f_n,v\rangle=1$. The defining equation of $W$ then gives $\langle e_n,v\rangle=n$. This contradicts Cauchy–Schwarz when $n>C$.

[Bauschke, Borwein and Lewis (1997), Example 5.7.18, p. 32](https://people.orie.cornell.edu/aslewis/publications/97-method.ps) also use tilted coordinate planes. Normalizing the direction in our second space gives coefficients $n/\sqrt{n^2+1}$ and $1/\sqrt{n^2+1}$ in its coordinate plane. Our sweep projects onto the complements of the correction spaces.

The pair is fixed before the sequence $a_n$ is supplied. Combining the construction with the first result gives arbitrarily slow strong convergence on one and the same pair. The infinite index set matters. In finite dimension, dense sums are closed and hence equal the whole space.
