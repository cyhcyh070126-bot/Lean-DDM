# Uniform operator bounds from finite probe sets

[Hilbert-space proof](ProbeCaps.lean) · [Measurable event](ProbeSets.lean) · [Fixed-map probability](PowerTests.md) · [Scalar Robin returns](ModeBudget.md)

## A deterministic criterion

Take unit inputs $x_0,\ldots,x_m$ in a real Hilbert space. Use a positive number $c$. Define

```math
\begin{gathered} M_m(A)=\max_{0\le j\le m}\lVert Ax_j\rVert,\\[7pt]
C(c)\iff\ \forall\,\lVert u\rVert=1,\\[7pt]
\max_{0\le j\le m}|\langle u,x_j\rangle|\ge c . \end{gathered}
```

Then $C(c)$ is equivalent to $c\lVert A\rVert\le M_m(A)$ **for every bounded linear endomorphism** $A$. Thus a certified set of directions gives the same inequality for a map selected using those directions. For sufficiency, take any unit vector $y$. If $`A^*y`$ is nonzero, normalize it and use the covering hypothesis. Moving the adjoint to the other side of the inner product gives

```math
c\lVert A^*y\rVert\le |\langle y,Ax_j\rangle|\le M_m(A).
```

The zero case is immediate. The norm of the adjoint equals the norm of the operator. For necessity test the rank-one orthogonal projection $A v=\langle u,v\rangle u$ for each unit $u$. This gives exactly the directional correlation. If every sample is orthogonal to some $u$, any multiple of this projection has zero measured response.

## What the coverage requires

An ordinary Euclidean $d$-net of the sphere certifies $c=1-d^2/2$ when $0\le d<\sqrt{2}$. Indeed, $\lVert u-x\rVert^2=2-2\langle u,x\rangle$. This can be conservative because the absolute correlation also credits the opposite direction. The triangle inequality alone gives the weaker $1-d$ for $d<1$ and remains valid for general normed spaces. See [Vershynin, first edition, Lemma 4.4.1, p. 89](https://www.math.uci.edu/~rvershyn/papers/HDP-book/HDP-1.pdf#page=97) for the Euclidean matrix version of the triangle-inequality argument.

## Use in an interface iteration

The test $M_m(A)<c$ gives strict contraction in the chosen norm for a linear error propagator. Testing $A=T^k$ instead only certifies a block of $k$ steps. For noisy measurements use a known uniform additive error allowance on the sampled norms. An arbitrary nonlinear network can change between the probes. A local Jacobian estimate at one state alone cannot supply a bound throughout a nonlinear trajectory.

## From random draws to a common event

Before drawing any samples, fix $J$ measurable sets $U_j$ on the sphere. Require that for each unit direction $u$ there is a $j$ such that **every** $v\in U_j$ satisfies $`|\langle u,v\rangle|\ge c`$. For example, take balls of radius $d/2$ around a fixed $d/2$-net and use the preceding identity. Suppose each of $N=m+1$ independent draws has probability at least $q$ of falling in each set. Their distributions may differ. With probability at least

```math
1-J(1-q)^N
```

the common event that **all sets are hit** holds. To prove this, multiply the miss probabilities for one set by independence, then sum the failure bounds over the sets. The events for different sets may be dependent. On that same measurable event, $c\lVert A\rVert\le M_m(A)$ for all $A$ at once. It follows that the test may be used after fitting a linear map to the samples. The estimate can be vacuous when the sets are too many or too small.

The absolute correlation is the geometry in [Wang, Berger and Jungers, Definition 1 and Lemma 2, pp. 4–5](https://arxiv.org/pdf/2103.10823v2#page=4). Their theorem concerns switched systems with modes and a Lyapunov metric. We study a single norm, take the sets and probability bound as inputs and prove the simultaneous linear-operator conclusion. See also [Hare and Jarry-Bolduc, Definition 6](https://arxiv.org/pdf/2004.03507v1#page=3) and [Audet, Hare and Jarry-Bolduc, Definitions 5–6](https://arxiv.org/pdf/2401.09609v2#page=4). In finite dimensions our threshold is a lower bound on the cosine measure of the directions together with their negatives. Restricting directions to a proper subspace changes the guarantee.
