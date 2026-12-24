# Certifying a cached reaction increment

[Formal proof](../../DDM/Refresh.lean) · [Experiment](../../Experiments/README.md)

Let $N\succ0$, $D\succeq0$ and $r_D(x)=Dx-c$. Store the exact reaction $r_D(a)$ at a reference point $a$. A proposal $h$ approximates $D(x-a)$. In the experiment $h=\widehat r_D(x)-\widehat r_D(a)$. Assume a fixed linear approximation $P$ with the offline guarantee

$$Q_N(N^{-1}(P-D)y)\le\beta^2 Q_N(y)\quad\text{for all }y.$$

Define

```math
\begin{gathered}v=N^{-1}(Nx-b+r_D(a)+h),\\[0.7em]
s=N^{-1}[h-P(x-a)],\\[0.7em]
B=2[Q_N(s)+\beta^2Q_N(x-a)].\end{gathered}
```

When $B\le\eta^2 Q_N(v)$, update $x^+=x-\omega v$ and retain the cache. Otherwise evaluate the exact reaction, set $a^+=x$ and use the exact step. The acceptance decision needs only the cache, proposal, linear approximation and offline bound. Separate diagnostics may still require a true reaction.

## Proof of safety

Write $\delta=h-D(x-a)$ and $t=N^{-1}\delta=s+N^{-1}(P-D)(x-a)$. Expanding $Q_N(s-u)\ge0$ gives $Q_N(s+u)\le2[Q_N(s)+Q_N(u)]$. Consequently $Q_N(t)\le B$. Both branches satisfy the [matrix guard](MatrixEnergy.md). Induction preserves cache validity and gives convergence under the same step condition. Proposal accuracy affects how often the fallback runs.

## Sufficient offline tests

With $E=P-D$, consider
```math
M=\begin{pmatrix}N&E\\ E^\top&\beta^2N\end{pmatrix}.
```
If $M\succeq0$, evaluate its quadratic form at $(-N^{-1}Ey,y)$ to get the offline bound. An exact Gram factorization $M=G^\top G$ also suffices. Symmetry of $P$ is unnecessary.

The small experiment takes $P=J_{\widehat r_D}(0)$ and adds a margin to a singular value estimate. Python checks the stored binary64 matrices by rational elimination. The formal results concern the real inequalities. They do not establish rounding guarantees or a cheap way to obtain $P,\beta$ at scale.
