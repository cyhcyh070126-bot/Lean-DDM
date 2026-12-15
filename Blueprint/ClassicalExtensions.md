# From exact subspace corrections to quantitative tests

[Classical reading guide](../References/Classical.md) · [Theorem register](../THEOREMS.md) · [Verification](../Verification/README.md)

## Closed sums and stable splittings

Consider closed linear subspaces $A,B$ of a real Hilbert space. Write $J=A\cap B$. The target is the three-way equivalence in [Ciaramella and Gander, Part III, Theorem 2.6, p. 220](https://etna.ricam.oeaw.ac.at/vol.49.2018/pp210-243.dir/pp210-243.pdf#page=11). Closedness of $A+B$ is equivalent both to closedness of $A^\perp+B^\perp$ and to a uniform bound for decompositions of elements of $A+B$.

If the sum is closed, addition from the product with max norm onto the sum is a bounded surjection of Banach spaces. The open mapping theorem provides a decomposition with $\max(\|a\|,\|b\|)\le C\|x\|$. To reverse this, choose the unique first component in $A\cap J^\perp$ by subtracting its projection onto $J$. Its norm can only decrease. Thus addition on this reduced product has an inverse norm bound of $1+C$ on its range. Completeness makes the range closed.

For the dual implication take $y\in A^\perp$ perpendicular to $A^\perp\cap B^\perp$. Closedness places $y$ in $A+B$. Choose a bounded split $y=a+b$. For any $z\in B^\perp$,

```math
\|y\|^2=\langle y+z,b\rangle\le C\|y+z\|\,\|y\|.
```

Use the same reduced-product argument and then take double complements. If the sum is dense as well as closed, it fills the ambient space. A bound on the maximum yields a sum-of-squares bound $2C^2$ and thus quantitative additive and multiplicative estimates.

## Finite cyclic products

[Halperin (1962), Theorem 1, pp. 96–99](https://acta.bibl.u-szeged.hu/13958/1/math_023_fasc_001_002_096-099.pdf) concerns strong convergence for each starting vector. Fix a finite ordered list of orthogonal projections and let $T$ be one sweep. Each projection spends the square of its displacement in squared norm. Thus

```math
\|x-Tx\|^2\le m(\|x\|^2-\|Tx\|^2).
```

The decreasing energies have a limit. Consecutive iterates approach one another, hence powers of $T$ converge to zero on the range of $I-T$. Nonexpansiveness extends this result to its closure. The orthogonal complement of the range consists exactly of common fixed points. Orthogonally split the initial vector to obtain the limit. For Schwarz corrections use the orthogonal complements of the correction spaces. Repeated entries and the empty list are harmless. This gives no universal geometric rate.

## Local harmonic limits and sampled stopping

To handle a point strictly inside the domain, choose a closed square inside the open rectangle. Translate it to the reference box and apply the already proved uniform limit theorem there. Translate the separate second derivatives back. This requires no convergence at the outer boundary.

For a finite sample set covering the trace within radius $h$ and a known Lipschitz constant $K$ of the change, bound the full change by its sampled maximum plus $Kh$. Combine with the exact stopping inequality. Check whether omitting the slope term is safe by constructing a continuous change invisible to the sample set.

## Material uncertainty

For $0<\mu_-\le\mu\le\mu_+$ the two-material D–N error multiplier is $1-\omega(1+\mu)$. Its worst absolute value on the interval is attained at an endpoint. Equating the two opposite endpoint values gives

```math
\omega_*=\frac{2}{2+\mu_-+\mu_+},\qquad
r_*=\frac{\mu_+-\mu_-}{2+\mu_-+\mu_+}.
```

Every real alternative weight has a worst case at least this large. To check that the endpoint bounds are physically attainable within the model, use two unit intervals and conductivities $\mu$ and one. Initialize one unit away from the exact interface value. Reuse the continuous transmission identities, including actual solvability.
