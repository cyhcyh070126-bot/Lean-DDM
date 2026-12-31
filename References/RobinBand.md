# Robin transmission over a band of frequencies

[Proofs](RobinBand.lean) · [Original endpoint lemma](../DDM/Modes.lean#L83) · [Source comparisons](ClaimAudit.md)

## From the paper to the scalar model

For the screened Laplacian on two half-planes, tangential frequency $k$ gives normal decay $t(k)=\sqrt{\eta+k^2}$. The transformed homogeneous equation has the form $u''=t^2u$. Choosing decaying exponentials on the two sides gives a reflection, up to normal orientation, of $(p-t)/(p+t)$ for a common positive Robin parameter $p$. The return trip squares it. In [Gander (2006), Section 4.2.1, equation (4.12)](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=10), overlap $L$ adds the factor $\exp(-2Lt)$. This derivation explains the symbol used below. Lean starts with that symbol. It does not construct the half-plane Fourier transform.

The specific source result is [Theorem 4.4, equation (4.15), p. 708](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=11), the case of zero overlap and a finite frequency band. The equioscillation condition is [equation (4.18), p. 709](https://access.archive-ouverte.unige.ch/access/metadata/00bf6603-970d-4f28-98cb-2cfe9baf687d/download#page=12). Neither the positive-overlap optimum in (4.14) nor unequal parameters are covered by (4.15).

## Exact minimax calculation

Assume $0\le k_0\le k_1$ and $\eta>0$. Write $a=t(k_0)$ and $b=t(k_1)$. Define

```math
\begin{aligned} r(p,t)&=\frac{p-t}{p+t},\\[7pt]
R(p)&=\max\{r(p,a),-r(p,b)\}. \end{aligned}
```

For $p>0$, $r$ decreases with $t$. Its absolute value attains its maximum at an endpoint, including when the band consists of one frequency. Thus the exact largest return factor on the frequency band is $R(p)^2$. In particular the maximum exists without replacing an attained value by an unsupported supremum. The two terms in the maximum are strictly increasing and strictly decreasing in $p$, respectively. Equating them and clearing the positive denominators gives $p^2=ab$. Therefore the unique minimizing positive parameter and optimal factor are

```math
\begin{gathered} p_*=\sqrt{ab}\\[7pt] =\big((\eta+k_0^2)(\eta+k_1^2)\big)^{1/4},\\[7pt]
R(p_*)^2=\left(\frac{\sqrt b-\sqrt a}{\sqrt b+\sqrt a}\right)^2. \end{gathered}
```

### Dependence on the impedance range

Every finite band admits a strict factor. For a requested amplitude $0\le c<1$, simultaneous bounds on both endpoints require

```math
\frac{1-c}{1+c}\,b\le p\le\frac{1+c}{1-c}\,a.
```

This interval eventually disappears as $b$ grows with $a$ fixed. For positive overlap one can instead bound even the unbounded band by $\exp(-2La)<1$. That is a sufficient bound for fixed positive $L$. It deteriorates as the overlap goes to zero.

## What a learned return map would have to satisfy

For each frequency separately let two local return maps have the form $F(x)=r x-f(x)$ and $G(x)=r x-g(x)$. Assume both perturbations have global Lipschitz constant at most $\varepsilon\ge0$. The two-map composition has Lipschitz constant at most $(R(p)+\varepsilon)^2$ on the whole band. This is sharp for the class because at a worst endpoint one can take linear perturbations with signs opposite to the reflection on both passes. Consequently a uniform strict contraction is possible exactly when $`R(p_*)+\varepsilon<1`$. This last step is a deduction under the additional perturbation model.

The quantifiers range over independent scalar modes. A learned operator may couple different frequencies. A Lipschitz bound does not control a constant bias, so convergence to a prescribed target requires a consistency argument.

For distinct error budgets see [the common-parameter criterion and expansion example](ModeBudget.md).
