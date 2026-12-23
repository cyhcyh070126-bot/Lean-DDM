# Reachability and energy projections

## Comparison on a patch

Start with nonnegative weights and a nonnegative diagonal leak. A positive edge points from the equation index to its neighbor. Use paths of exactly $n$ steps ending at a vertex with positive leak. The minimum such $n$ gives a rank for the network comparison theorem. In the reverse direction use induction on the rank. If a vertex cannot reach a pin, the indicator of all such vertices has nonpositive linear residual. Testing comparison against zero rules out this case. Comparison implies injectivity. Bijectivity supplies a solution for the unit load, which forces reachability by the minimum argument on unreachable vertices. Increasing reactions enter only the sufficient direction.

For Dirichlet transfer, verify the trace support and row mass of the load. Combine existence, monotonicity and trace locality with the finite-horizon minimax result. These steps separate properties of the stencil from choices made during reconstruction.

## Complementary projections

Work on finite-dimensional real inner product spaces. Use the energy inner product on the partially assembled space $V$. Take a linear injection $T$ with a left inverse $L$. Set $P=TL$ and $K=L L^{\ast} T^{\ast} T$. Lifting by $T$ identifies the eigenspace of $K$ at a nonzero eigenvalue with that of $P P^{\ast}$ on $V$. A lifted eigenvector $x$ satisfies $Px=x$. Taking inner products gives the lower bound one and the squared energy norm of $P$ gives the upper bound.

For a second splitting with projection $Q=I-P$, transfer $x$ to $Q P^{\ast}x$. Returning with $P Q^{\ast}$ multiplies $x$ by $\lambda(\lambda-1)$. For $\lambda$ different from zero and one, the two transfers therefore identify the eigenspaces with their multiplicities. A separate argument is necessary at one. The application to preconditioners must identify the energy inner product, both left inverses and their complementarity.

## Primary statements

- P. Azimzadeh, [Theorem 2.24](https://arxiv.org/pdf/1701.06951v4#page=10). Check the weak diagonal dominance and sign hypotheses when passing from a matrix to a weighted patch.
- J. Mandel and B. Sousedík, [Lemma 4.1 and Theorems 4.1–4.2](https://arxiv.org/pdf/0708.4031v1#page=6). The Lean result covers the finite-dimensional algebra. Mesh estimates require geometric hypotheses.

[Proof review](../References/Interfaces/README.md) · [Remaining obligations](../docs/Coverage.md)
