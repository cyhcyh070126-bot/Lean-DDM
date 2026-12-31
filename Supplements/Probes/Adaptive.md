# Minimax bounds for adaptive reaction queries

[Chapter](README.md) · [Compliance theorem](GameOptimal.lean#L59) · [Energy theorem](GameEnergy.lean#L99) · [Sources K01–K11](Sources.md#conjugate-gradients-and-inverse-quadratic-forms) · [Direct proof paths](Paths.md)

Each displacement may depend on every reaction observed so far. For the full proportional stiffness interval in sufficiently high dimension, the weighted center strategy attains the worst-case bounds below. No deterministic adaptive strategy improves them.

## The two guarantees

Let $B$ be a known positive definite symmetric form on a finite-dimensional real space $V$. Fix $q>1$, $B\preceq A\preceq q^2B$, a known load $f=Ba$ and a budget of $n$ full reactions. Set

```math
t=\frac{q-1}{q+1},\qquad \Delta_0=(1-q^{-2})f(a).
```

At each node, a [deterministic plan](GameTree.lean#L12) chooses any vector $w$ and receives the whole dual vector $Aw$. Future choices can use all earlier responses. Queries may repeat and zero is allowed, so a shorter strategy can be padded. There is no restriction to a Krylov subspace. The endpoints, load and fixed parameters may be used freely. Computation and solves with known forms are not charged to the query count.

| Objective after $n$ queries | Sufficient dimension | Smallest uniform guarantee |
|---|---:|---:|
| Diameter of compliance on systems with identical responses | $2n+1$ | $t^{2n}\Delta_0$ |
| Squared energy error of a trace computed from the responses | $2n+2$ | $t^{2n+1}\Delta_0$ |

For the first row, a plan must bound the difference $f(G^{-1}f)-f(H^{-1}f)$ for every pair in the prior producing the same responses. Both orders of the pair occur. This is the full width. For the second row, a plan and a reconstruction $F$ must bound the loss $A[F(\mathrm{record}(A))-A^{-1}f]$ for every admissible $A$. The reconstruction takes only the [list of observed reactions](GameEnergy.lean#L13). The Lean statements are equivalences for every real tolerance. Each row describes a separate optimization. The center strategy attains both guarantees.

These are sufficient dimensions for the proofs. We make no necessity claim about the cutoffs. The conclusions include zero queries and zero load. They do not address statistical risk or a smaller set of realizable materials.

## Upper bounds

Start from $L=B$, $U=q^2B$. At every step compute the current center $c=(L^{-1}f+qU^{-1}f)/(1+q)$ and measure $Ac$. Retain the [exact posterior endpoints](README.md#exact-conditioning). Every nonempty branch has new width at most $t^2$ times its old width by the [center inequality](Contraction.lean#L47). The initial cap remains valid. At the end return the center of the last interval. The [energy inequality](README.md#upper-bound-by-a-sum-of-squares) bounds its loss by $t$ times the final width.

[Game.upper_strategy](GameTree.lean#L48) constructs a plan by induction on the query budget. [Game.upper_recovery](GameEnergy.lean#L30) also constructs the output map. Both provide an arbitrary continuation on inconsistent data to keep the plan total. No admissible system enters such a branch.

## Lower bound against arbitrary choices

An equality case for a single update does not imply sharpness for several updates. The proof constructs a pair of systems for each entire strategy. It needs an interval class preserved when the problem is reduced by one query.

### A family closed under reduction

Normalize the load to $g=Bd$ with $B[d]=1$. Use the interval with endpoints

```math
\begin{aligned} L[x]&=B[x]+(\ell-1)g(x)^2,\\[7pt]
U[x]&=q^2B[x]+(u-q^2)g(x)^2 . \end{aligned}
```

Its compliance width for $g$ is $s(\ell,u)=1/\ell-1/u$. At the root $(\ell,u)=(1,q^2)$. At every lower level use $(\alpha,\beta)=((q+1)/2,q(q+1)/2)$. The proof [rescales the load](GameOptimal.lean#L29) after constructing the adversarial pair. This is legitimate even when the original strategy uses the prescribed load, because the lower bound ranges over every strategy.

For any first query $w$, set $W=\ker(Bd)\cap\ker(Bw)$ and let $J$ include $W$ into $V$. Write $B_W=J^\top B J$. Choose the $B$-orthogonal projection $R$ into $W$, so $RJ=I$ and $Rd=Rw=0$. The dimension decreases by at most two. Choose $e$ of unit $B_W$ norm and put $j=B_W e$. The remaining form

```math
C=B-g\otimes g-R^\top B_W R
```

is positive semidefinite and annihilates both $d$ and the range of $J$. See [the splitting argument](GameSpace.lean#L54) and [the dimension bound](GameSpace.lean#L86).

### Two completions that agree at the first query

For a child system $D$ in the lower-level interval on $W$ with load $j$, set

```math
\begin{aligned} \mathcal A(D)[x]&=C[x]\\[7pt] &\quad+m\big(g(x)+h\,j(Rx)\big)^2\\[7pt] &\quad+D[Rx]. \end{aligned}
```

The choices are

| Stage | $m$ | $h$ |
|---|---:|---:|
| Root | $q$ | $(q-1)/\sqrt{2q}$ |
| All later stages | $(q+1)^2/4$ | $t$ |

The proof uses $h^2$ and chooses the positive square root at the root. The [scalar identities](GameStep.lean#L21) are

```math
\begin{gathered} (m-\ell)(\alpha-1)=m\ell h^2,\\[7pt]
(u-m)(q^2-\beta)=mu h^2,\\[7pt]
h^2 s(\alpha,\beta)=t^2s(\ell,u). \end{gathered}
```

The first two make the scalar comparison forms perfect squares. For example, multiply the lower gap on $X=g(x)$ and $Y=j(Rx)$ by $m-\ell$. It reduces to $((m-\ell)X+mhY)^2$. The upper comparison uses $((u-m)X-mhY)^2$ and the extra positive term $(q^2-1)C[x]$. The [lift preserves the bounds](GameLift.lean#L31).

Since $Rw=0$, every lifted system gives the same first response. A later query $v$ requires only the single child response $D(Rv)$, which is returned by $R^\top$ and added to the known component. This [simulation of the remaining tree](GameTree.lean#L35) allows each continuation to depend arbitrarily on the previous data.

### Separation in compliance

If $Dy=j$, the [lifted equilibrium](GameLift.lean#L63) for load $g$ is

```math
x=(m^{-1}+h^2j(y))d-hJy .
```

Thus the difference between the parent compliances is $h^2$ times the child difference. With no queries left choose the two endpoints. At each preceding level the third scalar identity supplies the factor $t^2$. [Induction](GameLower.lean#L61) produces an ordered pair $G\preceq H$ with precisely the same transcript and separation $t^{2n}\Delta_0$. This proves the compliance lower bound. No probability distribution on the unknown system is used.

### The last direction and the displacement error

With one additional dimension, choose a unit direction in the kernel of the final load. The two idle endpoints have energies $1$ and $q^2$ in that direction. Under inclusion $J$ the common term of the extension vanishes along it. [Each lift preserves the two energies](GameSlack.lean#L36) and the load still annihilates the direction. The final pair therefore saturates the spectral cap.

All systems between $G$ and $H$ produce [the same transcript](GameEnergy.lean#L17). At any queried vector the two columns agree, and positivity forces every intermediate column to agree. Hence a reconstruction must return the same trace on that interval. The [minimax energy theorem](EnergyMinimax.lean#L29) supplies a completion in the interval with loss at least $t$ times its width. This proves the [energy lower bound](GameEnergy.lean#L71).

## An exact example

For $q=2$, $B=I$ and $f=e_1$, the [reproduction script](../../Experiments/ReactionBounds/stress.py) embeds a tridiagonal chain and an unused direction in dimension $2n+2$. At each step it verifies the common reaction at the current center and the attained width. It constructs an intermediate matrix realizing the squared loss at the final center. The following fractions use exact arithmetic, including the square root in the final completion.

| Queries | Initial width | Remaining width | Worst squared loss |
|---:|---:|---:|---:|
| 1 | 3/4 | 1/12 | 1/36 |
| 2 | 3/4 | 1/108 | 1/324 |
| 3 | 3/4 | 1/972 | 1/2916 |
| 6 | 3/4 | 1/708588 | 1/2125764 |

These examples check the center strategy. The quantifier over arbitrary plans is in the Lean proof. The [material experiment](../../Experiments/ReactionBounds/README.md) uses a different, restricted family and nonproportional bounds. Its observed width can fall much faster.

## Relation to existing work

The reciprocal approximation formula in K02 already explains the compliance factor for Krylov measurements. The lower bound uses an unobserved subspace as in information-based complexity. The construction keeps the load fixed, carries an interval through the reduction and produces two ordered systems giving identical columns. See [K04–K11](Sources.md#conjugate-gradients-and-inverse-quadratic-forms) for differences in output, information and normalization. This derivation and its Lean checks do not establish publication priority.
