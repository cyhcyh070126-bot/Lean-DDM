# Reaction errors at a stationary interface

[Classical methods](Classic.md) · [Source index](../../References/Classical.md) · [Numerical example](../../Experiments/README.md)

## 1. From weak solution to approximation

On a real Hilbert space let $a$ be continuous with bound $M$ and coercive with constant $\alpha>0$. Represent the load by a vector. Lax–Milgram gives the unique weak solution. Given a Galerkin solution $u_h$, subtract the equations to obtain $a(e,v_h)=0$ for $e=u-u_h$. For any competitor $w_h$,
```math
\alpha\|e\|^2\le a(e,e)=a(e,u-w_h)\le M\|e\|\|u-w_h\|.
```
Separate the zero case before dividing. This proves the [abstract Céa estimate](../../DDM/Projection.lean). Mesh approximation rates require additional information about the trial space.

## 2. From interior unknowns to interface reactions

For a real symmetric positive definite block system write

```math
K\binom{u}{v}=\begin{pmatrix}A&B\\B^\top&H\end{pmatrix}\binom{u}{v}=\binom{f}{g}.
```

Testing $(u,0)$ shows $A\succ0$. The first row gives $u=A^{-1}(f-Bv)$. Substitution and reconstruction give equivalence with

$$S=H-B^\top A^{-1}B,\qquad b=g-B^\top A^{-1}f,\qquad Sv=b.$$

For the unloaded energy,

$$Q_K(u,v)=Q_A(u+A^{-1}Bv)+Q_S(v).$$

The harmonic extension $-A^{-1}Bv$ is the unique minimizer at fixed $v$. With nonzero $v$ its energy is positive, hence $S\succ0$. The condensed outward reaction is $Sv-b$. See [Schur](../../DDM/Schur.lean) and [Interface](../../DDM/Interface.lean).

## 3. How two subdomains balance

With a common trace $x$, use outward reactions $Nx-b$ and $Dx-c$. The physical residual and a relaxed step with defect $\delta$ are

$$F(x)=(N+D)x-(b+c),\qquad x^+=x-\omega N^{-1}(F(x)+\delta).$$

For invertible $N$ and $\omega\ne0$, stagnation is equivalent to $F(x)=-\delta$. Only a zero defect at that point enforces true balance.

For scalar stiffnesses $D,N>0$ write $K=D+N$, $z=f/K$ and $e=x-z$. Without a defect,

$$e_{k+1}=q e_k,\qquad q=1-\omega K/N,\qquad e_k=q^k e_0.$$

For nonzero initial error, convergence holds exactly when $0<\omega<2N/K$. Taking $\omega=N/K$ solves the trace in one update. With $D=3,N=f=1,\omega=1/4$ a constant defect $1/5$ sends every input to $1/5$ while the exact root is $1/4$. The residual then equals $-1/5$. A defect $8(x-1/4)$ instead preserves the root and doubles the magnitude of the error. [Exact examples](../../DDM/Bar.lean).

## 4. Perturbations of the interface iteration

Write $G_b(x)=qx+c-gb(x)$ with $L$-Lipschitz error $b$. For all inputs,

$$|G_b(x)-G_b(y)|\le(|q|+|g|L)|x-y|.$$

A linear bias with an adverse slope attains the worst sign. For D–N, $g=\omega/N>0$. Solving $|1-gK|+gL<1$ gives the exact uniform contraction conditions

$$L\lt K,\qquad \omega(K+L)\lt 2N.$$

The best worst-case gain is $1/K$ when $L<K$. Separately require $b(z)=0$ to preserve the true root. With a contraction factor $r$ and a nonzero defect at $z$, the bound is

$$|x_n-z|\le r^n|x_0-z|+|g b(z)|\frac{1-r^n}{1-r}.$$

A bounded time-dependent perturbation can produce a two-cycle. See [Error](../../DDM/Error.lean), [Robust](../../DDM/Robust.lean) and [Sensitivity](Sensitivity.md).

## 5. Overlap changes the exchanged quantity

Transfer a Dirichlet error by $\alpha x+b(x)$ and return it through an exact factor $\beta>0$, with $\alpha\ge0$. The sharp condition becomes $\beta(\alpha+L)<1$. For the symmetric unit interval with full overlap width $0<\delta<1$,

$$L<1/\beta-\alpha=\frac{4\delta}{1-\delta^2}.$$

This concerns a perturbation in the first transfer. The D–N condition measures reaction error and uses different units. See [Coupling](../../DDM/Coupling.lean).

## 6. Coupled modes

For $T$ linear and $g,L\ge0$ the sharp uniform test over all Lipschitz perturbations becomes $`\|Tv\|+gL\|v\|\le r\|v\|`$ for every $v$. [The vector proof](Extensions.md) tests each direction with a matching radial perturbation. Independent modal estimates alone cannot exclude coupling between modes.

## 7. Acceptance and fallback

Strong monotonicity with constant $\alpha>0$, $F(z)=0$ and Cauchy–Schwarz give $`\|x-z\|\le\|F(x)\|/\alpha`$. If each selected proposal or fallback reduces squared residual by a factor at most $0\le\rho<1$, then
```math
\alpha^2\|x_n-z\|^2\le\rho^n\|F(x_0)\|^2.
```
[Guard](../../DDM/Guard.lean) and [Pair](../../DDM/Pair.lean) give a general rule and an explicit two-coordinate example. For an SPD interface operator $A=N+D\succeq N$, the identity $r=A(x-z)$ yields $Q_A(x-z)\le r^\top N^{-1}r$. A correction-relative acceptance condition is analyzed in [MatrixEnergy](MatrixEnergy.md) and [Refresh](Refresh.md).

## 8. What acceleration can repair

With a nonzero residual difference, scalar one-column IQN equals the residual secant. For successive fixed-point inputs this is Aitken’s $\Delta^2$. An affine observed map of slope other than one is solved in one step, but a constant offset survives as the negative of the physical residual. Near-zero residual differences amplify errors in the inferred inverse slope. For several columns the exact identity is $r(y^+)=\ell+A\ell-\delta-d$. [The multisecant calculation](Extensions.md) separates fitting error, current bias and history mismatch.

## Applying the checks

At a fixed mesh and load, assemble both outward reactions in common trace coordinates. Integrate predicted stresses against interface shape functions before comparing with nodal forces. Record true imbalance, accepted corrections, refreshes and wall time separately. The acceptance test applies separately to each extrapolated Aitken or IQN candidate. These estimates do not bound pointwise peak stresses or cover general nonlinear, moving or nonmatching interfaces.
