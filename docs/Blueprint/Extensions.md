# Projection, acceleration and operator perturbations

## Two-space splitting

Suppose $x=u+v$, with $u,v$ in the ranges of orthogonal projections $P,Q$ and $`\|u\|^2+\|v\|^2\le C\|x\|^2`$, $C\ge1$. Orthogonality gives $\langle x,u\rangle=\langle Px,u\rangle$. Expanding the squares of $CPx-u$ and $CQx-v$ gives $`\|x\|^2\le C(\|Px\|^2+\|Qx\|^2)`$. The averaged step $x^+=x-\frac12(Px+Qx)$ is the midpoint of the corrected vectors. The parallelogram identity yields $`\|x^+\|^2\le(1-1/(2C))\|x\|^2`$. See [Stable.lean](../../DDM/Stable.lean) and [the finite family argument](Many.md).

## Multiple IQN–ILS history columns

Let $r(y)=Ay-b$, $\hat r=r(y)+\delta$, and let $U,V$ hold input and observed residual differences. Output differences form $W=U+V$. Set $\ell=\hat r+Vc$ and $d=Vc-A(Uc)$. Substitution into $y^+=y+\hat r+Wc$ gives
```math
\begin{gathered}r(y^+)=\ell+A\ell-\delta-d,\\[0.7em]
\|r(y^+)\|\le(1+M)\|\ell\|+\|\delta\|+\|d\|,\\[7pt]\|Av\|\le M\|v\|.\end{gathered}
```
No column independence is required. When zero remainder is attainable every least-squares minimizer attains it. In that case exact balance holds iff $\delta+d=0$. See [Multisecant.lean](../../DDM/Multisecant.lean).

## Independent modes and Robin reflection

For $0<a\le b$, gain $g>0$ and normalized slope bound $L\ge0$, the worst endpoint envelope is $`\max\{1-g(a-L),g(b+L)-1\}`$. A strict common contraction exists for the given gain iff $L<a$ and $g(b+L)<2$. When $L<a$, balancing the branches yields $`g_*=2/(a+b)`$ and factor $(b-a+2L)/(a+b)$.

The single reflection $R(p,t)=(p-t)/(p+t)$ decreases in $t$ and increases in $p>0$. Its maximum magnitude over $[a,b]$ is $`\max\{R(p,a),-R(p,b)\}`$. Matching the branches gives $p=\sqrt{ab}$. [Modes.lean](../../DDM/Modes.lean) treats the scalar symbol without an overlap exponential or a PDE Fourier reduction.

## Coupled perturbations

For a linear self-map $T$ of a real normed space let $F_e(x)=Tx-ge(x)$, $g,L\ge0$. A common Lipschitz bound $r$ over all globally $L$-Lipschitz errors is equivalent to
```math
\forall v,\qquad\|Tv\|+gL\|v\|\le r\|v\|.
```
The triangle inequality proves sufficiency. For each fixed $v$ with $Tv\ne0$, choose $`u=Tv/\|Tv\|`$ and $`e(y)=-L\|y\|u`$. The reverse triangle inequality checks admissibility. If $Tv=0$, use $e(y)=Ly$. The adverse map may depend on the direction. Set $T=I-gK$ for an interface test. Consistency at the desired fixed point remains separate. See [Vector.lean](../../DDM/Vector.lean).
