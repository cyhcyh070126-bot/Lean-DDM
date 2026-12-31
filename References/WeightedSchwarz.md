# Overlap without symmetry

[Bru, Pedroche and Szyld (2004)](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=2) · [Additive result](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=7) · [Multiplicative result](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=10)

## The comparison vector

Use a nonempty finite set of sites and a real square matrix $A$. The comparison matrix $M$ has diagonal entries $`|a_{ii}|`$ and off-diagonal entries $`-|a_{ij}|`$. Suppose $MB=I$ with entrywise nonnegative $B$. Then $w=B\mathbf{1}$ is nonnegative and $Mw=\mathbf{1}$. In particular, each diagonal product is positive and $w_i>0$. Take the largest weighted row ratio,

```math
\mu=\max_i \frac{\sum_{j\ne i}|a_{ij}|w_j}{|a_{ii}|w_i}<1.
```

This gives (3) of the paper directly. The argument below also accepts any supplied positive weights and uniform row bound $0\le\mu<1$ satisfying the same inequalities.

## Solve a patch

Write $x$ for the incoming error. A local correction leaves the outside entries unchanged. Its output $y$ satisfies $(Ay)_i=0$ on the selected patch. We also consider outputs satisfying the following sufficient residual bound, with $R$ an incoming upper bound on the weighted maximum error and $0\le\epsilon<1-\mu$.

```math
|(Ay)_i|\le \epsilon |a_{ii}| w_i R.
```

Let $`M_y=\max_i |y_i|/w_i`$. Each updated row obeys $`|y_i|/w_i\le\mu M_y+\epsilon R`$. If $M_y>R$, a maximum must occur on the patch and the last inequality contradicts $\mu+\epsilon<1$. Thus the maximum stays at most $R$, and all updated entries are bounded by $(\mu+\epsilon)Rw_i$. For existence, replace the outside rows by rows of the identity. With zero right side the maximum argument forces the kernel to vanish. The finite square system is therefore bijective.

## Assemble a sweep

In the additive update let $m_i$ be the number of blocks containing site $i$. Take $\theta>0$ and $1\le m_i\le q$ with $\theta q\le1$. At site $i$ the old error has weight $1-\theta m_i$, and each of the $m_i$ local outputs has weight $\theta$. The maximum contracts by at most $1-\theta(1-\mu-\epsilon)$. In a multiplicative pass the last update of each component gives the factor $\mu+\epsilon$ provided the list covers all sites. The same incoming envelope $R$ bounds every intermediate iterate.

With $\epsilon=0$ the estimates recover convergence for the exact coordinate blocks of [equations (8)–(11)](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=4). The inexact extension imposes a residual test on each selected row. The [inexact matrix hypotheses (32)–(33)](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=8) in the paper have a different form. We do not assume equivalence. The envelope may require knowledge of the error or an independent bound.

## Failure of contraction at equality

If the upper row ratio is attained in every row with the same sign pattern, take $`Aw=(1-\mu)\mathrm{diag}(|a_{ii}|)w`$. On a patch solve for the new error with right side $`(1-\mu)|a_{ii}|x_i`$ on selected rows and prescribed old values elsewhere. This fixed local rule meets the residual allowance for every envelope at $\epsilon=1-\mu$. By uniqueness it fixes $w$ on every patch, so every additive blend and every successive traversal fixes $w$ too.

A two-site example has unit diagonal and off-diagonal entries $-\mu$, with $0\le\mu<1$ and $w=(1,1)$. This is an obstruction at the endpoint for this class of residual tests. A nonzero allowance at the endpoint need not obstruct a particular solver.

## From corrections to the formal iteration

Let $u$ solve $Au=b$, write $z$ for the old approximation and $t$ for a local update. The standard correction $c=t-z$ vanishes outside the patch. On the patch,

```math
\begin{gathered} (Ac)_i=b_i-(Az)_i\\[7pt]
\Longleftrightarrow\quad (At)_i=b_i\\[7pt]
\Longleftrightarrow\quad (A(t-u))_i=0 . \end{gathered}
```

[Translation](HSchwarz.lean#L19) checks the last equivalence with unchanged exterior entries. The [assembled patch system](HSchwarz.lean#L25) uses identity rows off the patch. If $x=z-u$ and $y_j=t_j-u$, then the weighted additive update at site $i$ is

```math
\begin{aligned} x_i^+&=x_i+\theta\sum_{j\in J_i}(y_{j,i}-x_i)\\[7pt]
&=(1-\theta m_i)x_i+\theta\sum_{j\in J_i}y_{j,i},\\[7pt]
m_i&=\#J_i . \end{aligned}
```

The Lean definition `blend` starts at the expanded formula. The componentwise residual hypothesis is uniform over all incoming errors and valid envelopes. For a fixed solver it suffices to check the tight envelope, since increasing $R$ weakens the inequality. No symmetry or positivity of the original entries is required.

## What Lean verifies

| Step | Declaration and assumptions |
|---|---|
| Weights | [scaling](WeightedRows.lean#L38) constructs the weights and a uniform ratio from a nonnegative right inverse of the comparison matrix. |
| Local equation | [shrink](SchwarzPatch.lean#L25) bounds all selected rows. [unique](SchwarzPatch.lean#L61) proves bijectivity for every patch, including the whole system. |
| Sweep | [multiplicative](WeightedSweep.lean#L36) permits repeated visits. [additive](WeightedSweep.lean#L46) checks damping at each site. |
| Limit | [powers and limit](SchwarzRate.lean#L15) propagate a geometric bound and prove convergence to zero. The next two theorems apply them to fixed admissible patch maps. |
| H-matrix conclusion | [full](HSchwarz.lean#L42) constructs exact patch maps, proves global and patch bijectivity, and obtains both limits for every initial error. Each site has a finite nonempty set of incident patches. The sequential list covers all sites. |
| Endpoint | [obstruction](SchwarzEndpoint.lean#L62) supplies a stationary positive mode. [sharp](SchwarzEndpoint.lean#L74) constructs a two-site witness for every allowed row ratio. |

The two-site residual allowance uses $w=(1,1)$, a valid weight vector rather than the particular normalization obtained by applying the inverse comparison matrix to the ones vector. The endpoint rule prescribes a right side using the incoming error. It is a mathematical test of the estimate. Computing that right side in a solver would require additional information.

The weighted maximum argument follows the approach in [Frommer, Schwandt and Szyld, Lemma 2.1](https://etna.ricam.oeaw.ac.at/vol.5.1997/pp48-61.dir/pp48-61.pdf#page=4). The [reading notes](Archive/Reading.md) distinguish it from delayed asynchronous updates. The endpoint example carries no claim of priority. Use the [direct proof export](weighted_graph.csv) or run `lake env python References/check_weighted.py` after building the core.
