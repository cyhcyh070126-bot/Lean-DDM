# Local contraction and derivative sensitivity

Write $F(x)=Tx-g e(x)$ in error coordinates about the true trace. On a closed ball $`\|x\|\le R`$, assume $e(0)=0$, differentiability with $`\|De(x)\|\le L`$, $g\ge0$ and a uniform inequality
```math
\|Tv\|+gL\|v\|\le r\|v\|,\qquad 0\le r<1.
```
Convexity and the mean value inequality give $`\|e(x)-e(y)\|\le L\|x-y\|`$. Thus $`\|F(x)\|\le r\|x\|`$. The ball is invariant and induction gives $`\|F^n(x_0)\|\le r^n\|x_0\|\to0`$. Sampled Jacobians alone cannot prove a derivative bound throughout the ball.

## Arbitrarily small perturbations

Take the scalar D–N example $D=3,N=f=1,\omega=1/4$. For any $\varepsilon>0$, set

$$b_\varepsilon(x)=\varepsilon\sin\left(\frac{8}{\varepsilon}(x-1/4)\right).$$

Then $|b_\varepsilon|\le\varepsilon$ and $b_\varepsilon(1/4)=0$. But $G(x)=1/4-b_\varepsilon(x)/4$ gives $G'(1/4)=-2$. No open neighborhood of the true solution admits a strict contraction factor. This leaves open the behavior of individual orbits. See [Sensitivity.lean](../../DDM/Sensitivity.lean).
