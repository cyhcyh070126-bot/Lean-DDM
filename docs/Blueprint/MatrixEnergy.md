# Testing an approximate interface correction

[Lean proof](../../DDM/MatrixEnergy.lean) · [Cached alternative](Refresh.md)

## Model

Use a common set of trace coordinates, $N\succ0$, $D\succeq0$, $A=N+D$, $Az=b+c$ and $Q_M(x)=x^\top Mx$. Assume $N\preceq A\preceq\Lambda N$, $\Lambda\ge1$. Write $e=x-z$. The reaction error $\delta$ produces a trial correction $v=N^{-1}(Ae+\delta)$, an error $t=N^{-1}\delta$ and an exact correction $w=v-t$.

For $0\le\eta<1$, accept $x^+=x-\omega v$ when

$$Q_N(t)\le\eta^2 Q_N(v),\qquad 0<\omega\Lambda<2(1-\eta).$$

The denominator in this relative test uses the received correction. It requires a true reaction or a certified bound on the defect. If the test fails, use the exact correction with $\delta=0$. Testing a decrease in the actual residual is a separate rule.

## Proof

1. Expand $Q_N(t\pm\eta v)\ge0$ to get $|\langle v,Nt\rangle|\le\eta Q_N(v)$. For $\eta=0$, positive definiteness gives $t=0$.
2. The identity $Nw=Ae$ and $N\preceq A$ give $Q_A(e)\le Q_N(w)$ by completing a square. Thus $Q_A(e)\le(1+\eta)^2 Q_N(v)$.
3. Expand the updated energy. Use $\langle v,Ae\rangle\ge(1-\eta)Q_N(v)$ and $Q_A(v)\le\Lambda Q_N(v)$ to obtain
```math
\begin{gathered} Q_A(e^+)\\[7pt] \le\left(1-\frac{\omega[2(1-\eta)-\omega\Lambda]}{(1+\eta)^2}\right)Q_A(e). \end{gathered}
```
The factor belongs to $[0,1)$. An accepted candidate and the exact fallback obey the same bound. Induction proves convergence to the unique equilibrium for arbitrary state-dependent proposals.

## Sharp endpoint for this class

Choose any $N\succ0$, $D=(\Lambda-1)N$, zero load and a nonzero initial state. Set $k=\Lambda/(1-\eta)$ and $\delta=\eta k Nx$. Then $v=kx$, $t=\eta v$, and every step passes at equality. The update is $(1-\omega k)x$. When $\omega\Lambda\ge2(1-\eta)$ the energy cannot tend to zero. This establishes the strict step threshold over the class, leaving the optimality of the displayed rate open. The family includes $\Lambda=1$ and $D=0$.

## Changing the relative reference

Expand both sides of
```math
\begin{gathered} Q_N(t-\eta^2v)-\eta^2Q_N(w)\\[7pt] =(1-\eta^2)[Q_N(t)-\eta^2Q_N(v)]. \end{gathered}
```
The test is equivalent to $Q_N((1-\eta^2)v-w)\le\eta^2Q_N(w)$. This scaling permits comparison with relative true-gradient models. For $\omega\Lambda=1-\eta^2$, substitute $`2\langle v,\!Nw\rangle=Q_N(v)+Q_N(w)-Q_N(t)`$ in the expansion to obtain
```math
\begin{aligned} Q_A(e^+)&\le Q_A(e)-\omega Q_N(w)\\[7pt] &\le(1-\omega)Q_A(e). \end{aligned}
```
No optimality across arbitrary spectra or losses is claimed.
