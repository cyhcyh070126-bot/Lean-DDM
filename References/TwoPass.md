# Is the convergence factor for one step or two?

[Gander, Loisel and Szyld (2012)](https://epubs.siam.org/doi/10.1137/100796194) · [Published PDF, Theorem 3.2](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9)

The [definition on printed page 656](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=5) uses the spectral radius of the iteration matrix. In Theorem 3.2 the proof studies the powers of $T^2$. The distinction affects any rate reported per parallel restricted additive Schwarz (RAS) update. We check both readings of (3.16) below.

## Reduction to two interface maps

Let $E,F$ be the two spaces of retained unknowns, $U,V$ the two interface spaces. Work over the complex numbers, or complexify the finite real matrices. With the notation of [equations (3.4)–(3.8)](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=7), write

```math
\begin{aligned}
A&=\widetilde B_3^{(1)},&
C&=(I+D_1 B_{33})^{-1}[D_1,\,-A_{34}],\\ B&=\widetilde B_1^{(2)},&
D&=(I+D_2 B_{11})^{-1}[-A_{21},\,D_2].
\end{aligned}
```

Here $A:U\to E$, $B:V\to F$, $C:F\to U$ and $D:E\to V$. Our $A$ denotes a lift. The global linear system will be denoted by $H$. The interface factors in (3.16) are exactly $CB$ and $DA$ in this notation. For any four such maps, let

```math
T(x,y)=(ACy,BDx),\qquad P=\lVert CB\rVert\lVert DA\rVert .
```

Take a nonzero eigenvalue $\lambda$ and an eigenvector $(x,y)$. Set $u=Cy$ and $v=Dx$. Then $\lambda u=CBv$ and $\lambda v=DAu$. Neither interface vector vanishes, since otherwise both retained components vanish. Multiply the two norm inequalities and cancel their positive norms. This gives

```math
|\lambda|^2\le P,\qquad
\rho(T)\le\sqrt{P}.
```

The zero eigenvalue satisfies the same bound. In finite dimensions $\rho(T^2)=\rho(T)^2$ by spectral mapping. Thus $P$ controls a pair of parallel steps. Either bound gives the same sufficient convergence test $P<1$. The rate per parallel step matters for predicting the iteration count.

## Four interior points with homogeneous end values

Let $H$ be the tridiagonal matrix with diagonal 2 and adjacent entries $-1$ on four interior unknowns. Use the overlapping triples $(1,2,3)$ and $(2,3,4)$ in (2.5), keep entries $(1,2)$ and $(3,4)$ as in (2.9), and take $D_1=D_2=0$. The local matrix $J$ has the same stencil on three sites. Its inverse has columns

```math
J^{-1}=\frac14
\begin{pmatrix}3&2&1\\2&4&2\\1&2&3\end{pmatrix}.
```

For the restricted residual $`(He)_{1:3}`$, subtracting the local solution from $`e_{1:3}`$ leaves $J^{-1}(0,0,e_4)^\top$. On the right it leaves $J^{-1}(e_1,0,0)^\top$. Retaining two entries from each gives

```math
Te=(e_4/4,e_4/2,e_1/2,e_1/4)^\top .
```

Here $C$ selects the last point of the right pair, $D$ the first point of the left pair. The lifts are $A=(1/4,1/2)^\top$ and $B=(1/2,1/4)^\top$. Both interface factors equal multiplication by $1/4$. Thus the product of their norms is $1/16$. Yet $T(1,2,2,1)^\top=(1,2,2,1)^\top/4$. The upper bound is attained, so

```math
\rho(T)=1/4>1/16=P,\qquad \rho(T^2)=1/16.
```

This rules out a general one-update bound by the product in (3.16). The estimate in the proof works for a pair of updates. The example makes no claim about the authors' intent, parameter selection or speedups elsewhere in the paper.

## Proof dependencies

[The one-step calculation](TwoPass.lean#L56) uses the nonzero eigenvector estimate. [The two-step calculation](TwoPass.lean#L104) directly bounds every eigenvalue of the square. For $T^2 z=\mu z$ and $z=(x,y)$, either $Cy$ or $Dx$ is a nonzero eigenvector of the appropriate compressed product, unless $\mu=0$. This avoids a choice of complex square root. The general Lean proofs start from the four maps. The identification with the displayed blocks is by substitution.

For the Poisson problem, [the inverse check](PoissonFour.lean#L20) verifies both orders of the three-site solve. [Assembly](PoissonFour.lean#L48) verifies the map from the full residual. [The mode](PoissonFour.lean#L67) verifies every power along one initial condition. [One update](PoissonFour.lean#L88) and [a pair](PoissonFour.lean#L92) compare the two actual spectral radii with the product. The [direct dependencies](parallel_graph.csv) record the two lower bounds separately.

The example is a check of the rate convention in this specific edition. We did not locate a publisher correction in a search by title, DOI and theorem number. That search cannot exclude an earlier discussion or another version.
