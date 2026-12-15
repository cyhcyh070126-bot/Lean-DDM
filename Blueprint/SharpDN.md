# Exact Dirichlet–Neumann weights for matrix interfaces

[Condensation](Derivation.md) · [Perturbed iterations](MatrixEnergy.md) · [Two materials](Layers.md)

Use [the preconditioned iteration on p. 546 of the domain decomposition chapter](https://www.dmsa.unipd.it/~berga/Teaching/NMDE/quarteroni.pdf#page=557). For the scalar minimax formula compare [Zhang, Remark 2.10](https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=47). We derive the matrix bounds in the local energy, without simultaneous diagonalization.

Let the receiving Schur block $N$ be real symmetric positive definite and the other block $D$ be symmetric positive semidefinite on a finite nonempty index set. Put $A=N+D$, $Q_B(x)=x^\top Bx$. The exact interface step and its error satisfy

```math
x^+=x-\omega N^{-1}(Ax-f),\qquad N e^+=(N-\omega A)e.
```

The quotient $Q_A/Q_N$ is continuous on the unit sphere and invariant under nonzero rescaling. Its extrema $1\le a\le b$ bound the quotient on the entire space. At the upper endpoint the positive semidefinite matrix $bN-A$ has zero quadratic form on a maximizing vector. This vector is a true generalized eigenvector. The same reasoning applies at the lower endpoint.

For a desired factor $r\ge0$, a quadratic form test is exact. Suppose $|Q_N(z)-\omega Q_A(z)|\le rQ_N(z)$ for all $z$. With $y=e^+$, polarization on $y\pm t e$ gives

```math
4tQ_N(y)\le 2r\bigl(Q_N(y)+t^2Q_N(e)\bigr).
```

Take $t=r$ if positive and $t=1$ if zero. Conversely Cauchy–Schwarz in the $N$ energy gives the quadratic bound from the one-step norm estimate. The resulting worst multiplier is the larger absolute endpoint value. For nonnegative weights it equals $\max(1-\omega a,\omega b-1)$. For negative weights the low endpoint already gives a value above one.

The optimal weight is $2/(a+b)$ with factor $(b-a)/(b+a)$. Strict contraction implies geometric energy decay. Outside $0<\omega<2/b$ the upper endpoint mode prevents convergence from every initial trace. Use the actual balance equation to transfer the homogeneous error argument to arbitrary loads. The argument does not require the two matrices to commute. A singular receiving block requires another formulation.
