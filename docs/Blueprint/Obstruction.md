# Checking a failed decomposition in a published argument

[Slow convergence](Slow.md) · [Bauschke, Deutsch and Hundal, §4](https://arxiv.org/pdf/0710.2387#page=12)

The [author-hosted PostScript](https://people.orie.cornell.edu/aslewis/publications/97-method.ps) has 38 pages. We checked the Step 3 display on p. 32 directly. The [publication record](https://bauschke.ca/conference-proceedings) gives 1997, while the PostScript header gives 1996. The authors of the later correction report two issues in a proof of Theorem 5.7.16 by Bauschke, Borwein and Lewis (1997). They establish the rate dichotomy by another route. We examine the second issue, especially equations (4.7) and (4.13) of the correction. The distinction matters. A false intermediate equality invalidates that argument without settling the theorem itself.

## Subspaces

Let $(u_j)$ be the standard basis of real square-summable sequences, with index zero unused. For $n\ge1$ put

```math
\begin{aligned} p_n&=nu_{2n}+u_{2n-1},\\[7pt] q_n&=nu_{2n}+u_{2n+1}. \end{aligned}
```

Write $A,B$ for the closed spans of the respective families, and $E,F$ for the closed spans of the even-indexed families $p_{2n},q_{2n}$. The generators differ from the normalized ones by nonzero factors. In Lean the arguments to the four generating functions start at zero. The first left generator is $p_1$.

A vector in $A\cap B$ has zeroth and first coordinates zero. At each $n$ its coordinate $2n$ equals both $n$ times coordinate $2n-1$ and $n$ times coordinate $2n+1$. This propagates the zero to all coordinates. Each linear relation holds on the indicated closed span because a vanishing inner product with every generator extends by continuity.

The sum $A+B$ is not closed. Indeed $p_n-q_n$ has norm at most two. If the sum were closed, the bounded lifting theorem would supply a uniformly bounded left component in such a splitting. Trivial intersection forces this component to equal $p_n$, whose norm is at least $n$ by testing against $u_{2n}$. This checks the relevant nonclosed regime.

## Decisive witness

Take $x=p_3=3u_6+u_5$. It belongs to $A$ and is orthogonal to every $p_{2n}$. Yet $\langle q_2,x\rangle=1$ and $q_2\in F$. If $x=e+v$ with $e\in E$ and $v\in A\cap E^\perp\cap F^\perp$, then $e=x-v$ belongs to $E\cap E^\perp$ and must vanish. This would force $x\in F^\perp$. Hence the equality

```math
A=E+(A\cap E^\perp\cap F^\perp)
```

fails. This is the obstruction reported in the correction. We do not require its auxiliary description of the whole orthogonal complement. The independent slow-orbit proof uses the operator norm and a sequence of perturbations.

## Checking Step 2 as well

On p. 31 the 1997 argument requires pairs of vectors with a prescribed lower bound $\alpha_j<1$ on each inner product. The bounds can vary arbitrarily and approach one. To avoid fixing a single schedule of bounds we use a subsequence of the even generators. This check is separate from verifying equation (4.13) for the original even spans.

At index $k\ge0$ let $s=2k+2$ and divide $p_s,q_s$ by $\sqrt{s^2+1}$. Both resulting vectors are unit vectors and their inner product is $s^2/(s^2+1)$. Distinct pairs have disjoint supports. For each $j$ choose $k_j$ strictly increasing with $k_j>1/(1-\alpha_j)$. This gives more than the requested inner product. The new $E,F$ are the closed spans of the selected normalized sequences.

Take $s=2k_0+2$ and $x=p_{s+1}$. It is orthogonal to every selected left generator and has positive inner product $1/\sqrt{s^2+1}$ with the first selected right generator. The same obstruction holds for these new spans. Thus the Step 2 inequalities, unit norms and orthogonality across pairs still do not justify the Step 3 decomposition. This conclusion concerns an implication between proof steps. The rate theorem is a separate statement.
