# Energy reduction and the Xu–Zikatanov identity

[Classical track](ClassicalExtensions.md) · [Earlier estimates](Many.md) · [Source guide](../../References/Classical.md)

Let $P_i$ be the orthogonal projections onto a finite ordered list of closed subspaces of a real Hilbert space, in order of application. Put $Q_i=I-P_i$, $T=Q_m\cdots Q_1$ and $`D(x)=\|x\|^2-\|Tx\|^2`$. The target is the exact local solve case of the [Xu–Zikatanov identity](https://doi.org/10.1090/S0894-0347-02-00398-3). We use the tail convention in [Zhang, §4.3.2, Corollary 4.21, (4.21)–(4.22)](https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=130).

For a splitting $u=\sum_i v_i$ with $v_i$ in the corresponding correction space, set

```math
d(v)=\sum_{i=1}^m\left\|P_i\sum_{j>i}v_j\right\|^2.
```

Represent a splitting recursively by its current remainder $u$, the next remainder $w$, and the remaining cost. Require $u-w$ in the first space and charge $`\|P_1w\|^2`$. The empty list accepts only zero with zero cost. Repeated visits have independent components.

## An inequality and a construction attaining equality

The target inequality for every split is

```math
2\langle x,u\rangle\le D(x)+\|u\|^2+d(v).
```

Write $P=P_1$ and $Q=I-P$. The induction on the tail uses $Qx,w$. The new gap in the inequality is $`\|Px-Pu\|^2`$, since $Qw=Qu$. Define the loss operator $M$ recursively by $M_\varnothing=0$ and $M=P+Q M_{\mathrm{tail}} Q$. Then $\langle Mx,x\rangle=D(x)$. For $u=Mx$, take $w=M_{\mathrm{tail}}Qx$. The first component $u-w=P(x-w)$ is admissible. The gap vanishes at every stage. Thus this constructed split costs exactly $`D(x)-\|Mx\|^2`$.

## From pointwise to uniform control

Suppose every vector splits, with no uniform constant supplied. The inequality applied to $x$ and $-x$ bounds each scalar product on the set $D(x)\le1$. Uniform boundedness applied to the family of inner-product functionals gives a common bound on $`\|x\|`$ on that set. Scaling gives coercivity, including the zero-loss case. Conversely coercivity makes $M$ onto by Lax–Milgram, hence every vector splits.

For $c\ge0$ put $K=1+c$. If each $u$ has a split with $`d(v)\le c\|u\|^2`$, substitute $Kx$ and $u=x$ into the inequality to obtain $`\|x\|^2\le K D(x)`$. Conversely solve $Mx=u$. From $`\|x\|^2\le K D(x)`$ and $D(x)=\langle u,x\rangle$ obtain $`D(x)\le K\|u\|^2`$. Use the equality construction. This proves equivalence at every threshold, including the best one.

## Sharp constant

Define $c_0$ as the least nonnegative constant allowing such a split for every $u$. Once every vector splits, the minimum for each $u$ is attained by the construction above. Therefore the least constant is the supremum of these minima for unit vectors in a nontrivial space. The least-constant formulation also covers the zero space. Passing to the operator norm gives

```math
\|T\|^2=1-\frac{1}{1+c_0}.
```

The proof does not require a vector attaining the operator norm. It does require exact orthogonal corrections. General local solvers in the 2002 paper require additional analysis.

## Pointwise decay versus a uniform rate

Compare the same ordered sweep with Halperin's strong limit. Its complementary fixed space is the orthogonal complement of the algebraic sum, so strong convergence to zero for every input requires exactly density. Strict operator-norm contraction requires equality of the sum with the whole space. In the dense proper case, each input converges but the norm of a single sweep is one. The [slow-orbit argument](Slow.md) realizes the distinction in a concrete infinite-dimensional pair and gives an all-step lower bound.
