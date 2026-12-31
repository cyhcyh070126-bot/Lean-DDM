# Exact Dirichlet–Neumann weights for matrix interfaces

[Condensation](Derivation.md) · [Perturbed iterations](MatrixEnergy.md) · [Two materials](Layers.md)

Use [the preconditioned iteration on p. 546 of the domain decomposition chapter](https://www.dmsa.unipd.it/~berga/Teaching/NMDE/quarteroni.pdf#page=557). For the scalar minimax formula compare [Zhang, Remark 2.10](https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=47). We derive the matrix bounds in the local energy, without simultaneous diagonalization.

Let the receiving Schur block $N$ be real symmetric positive definite and the other block $D$ be symmetric positive semidefinite on a finite nonempty index set. Put $A=N+D$, $Q_B(x)=x^\top Bx$. The exact interface step and its error satisfy

```math
\begin{aligned} x^+&=x-\omega N^{-1}(Ax-f),\\[7pt] N e^+&=(N-\omega A)e. \end{aligned}
```

The quotient $Q_A/Q_N$ is continuous on the unit sphere and invariant under nonzero rescaling. Its extrema $1\le a\le b$ bound the quotient on the entire space. At the upper endpoint the positive semidefinite matrix $bN-A$ has zero quadratic form on a maximizing vector. This vector is a true generalized eigenvector. The same reasoning applies at the lower endpoint.

For a desired factor $r\ge0$, a quadratic form test is exact. Suppose $|Q_N(z)-\omega Q_A(z)|\le rQ_N(z)$ for all $z$. With $y=e^+$, polarization on $y\pm t e$ gives

```math
4tQ_N(y)\le 2r\bigl(Q_N(y)+t^2Q_N(e)\bigr).
```

Take $t=r$ if positive and $t=1$ if zero. Conversely Cauchy–Schwarz in the $N$ energy gives the quadratic bound from the one-step norm estimate. The resulting worst multiplier is the larger absolute endpoint value. For nonnegative weights it equals $\max(1-\omega a,\omega b-1)$. For negative weights the low endpoint already gives a value above one.

The optimal weight is $2/(a+b)$ with factor $(b-a)/(b+a)$. Strict contraction implies geometric energy decay. Outside $0<\omega<2/b$ the upper endpoint mode prevents convergence from every initial trace. Use the actual balance equation to transfer the homogeneous error argument to arbitrary loads. The argument does not require the two matrices to commute. A singular receiving block requires another formulation.

## A monotonicity claim to test

The optimal weight need not decrease the Euclidean error at every step. Consider zero loads and the following blocks.

```math
\begin{aligned} N&=\begin{pmatrix}2&1\\1&1\end{pmatrix},\\[7pt]
D&=\begin{pmatrix}4&4\\4&4\end{pmatrix},\\[7pt]
Q_N(s,t)&=s^2+(s+t)^2,\\[7pt] Q_D(s,t)&=4(s+t)^2. \end{aligned}
```

The blocks do not commute. The ratios attain one along $(1,-1)$ and five along $(0,1)$. At the optimal weight $1/3$ the true update maps $(1,0)$ to $(2/3,-4/3)$. Thus the ordinary squared norm increases from one to $20/9$. The receiving energy falls from two to $8/9$ and the iteration converges for every starting trace. The question here concerns monotonicity in a specified norm. The counterexample is consistent with the convergence theorem.
