# Choosing a Robin parameter without spectral pairing

[Landajuela, arXiv:2606.14181v1, Theorem 2](https://arxiv.org/pdf/2606.14181v1#page=5) · [Derivation D.2](https://arxiv.org/pdf/2606.14181v1#page=20) · [Lean](UnpairedRobin.lean)

For one unrelaxed Robin–Neumann update with a common eigenbasis and positive Steklov eigenvalues $f,g$, [equation (5)](https://arxiv.org/pdf/2606.14181v1#page=4) gives the factor

```math
r(p;f,g)=\frac{|p-g|}{p+f},\qquad p>0 .
```

This is less than one exactly when $g-f<2p$. If the two operators have identical eigenvalues mode by mode, the geometric mean of the extreme eigenvalues balances the endpoint reflections. [Appendix D.2](https://arxiv.org/pdf/2606.14181v1#page=21) distinguishes that minimax result from the mismatched case. The further assertion on page 5 that the geometric mean remains inside the contractive band for mismatched spectra requires a qualification.

Take the one-mode spectra $f=1$, $g=16$. The default $p=\sqrt{1\cdot16}=4$ gives $r=12/5$, whereas the strict band starts above $15/2$. The operators are positive and share a basis. This tests only the unrelaxed formula. It says nothing about the observed parameters in the paper's experiments.

## Minimax bound for separate impedance ranges

Suppose $f\ge m>0$ and $0<a\le g\le b$ with no information on the pairing. For fixed $p>0$ the largest possible factor is attained with $f=m$ and one of the two endpoint values for $g$. Its expression and optimum are

```math
\begin{aligned} Q(p)&=\frac{\max(p-a,b-p)}{p+m},\\[7pt]
p_*&=\frac{a+b}{2},\\[7pt] Q(p_*)&=\frac{b-a}{2m+a+b}. \end{aligned}
```

Left of the midpoint the second branch strictly decreases. To the right the first strictly increases. This is a unique minimizer for the entire rectangle of possible scalar pairs. The optimum for a fixed list of realized pairs can be different. The model assumes simultaneous diagonalization for an interpretation in terms of common modes. No assertion is made about an operator norm in an ill-conditioned basis.
