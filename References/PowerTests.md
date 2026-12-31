# Random probes and powers of the Schwarz iteration matrix

[Two-mode model](ModeBudget.md) · [Single-step stopping tests](FieldStop.md) · [Probability and proof scope](#probability-and-proof-scope)

## Two training objectives

Fix the iteration operator $T$ **before** sampling. For a linear fixed-point iteration $e_{n+1}=Te_n$, unit vectors $x_j$ probe the amplification of the error after $k$ steps. Write

```math
\begin{gathered} a_k=\lVert T^k\rVert^{1/k},\\[7pt]
z_{k,m}=\max_{1\le j\le m}\lVert T^k x_j\rVert^{1/k},\\[7pt]
W_K(z)=\frac{\sum_{k=1}^K z_k\exp(z_k)}{\sum_{k=1}^K\exp(z_k)}.
\end{gathered}
```

[Taghibakhshi et al., NeurIPS 2022, Theorem 1, p. 5, (11)](https://proceedings.neurips.cc/paper_files/paper/2022/file/2f8928efe957139e9c0efc98f173f4be-Paper-Conference.pdf#page=5) consider $z_{K,m}$ in a study of learned interface conditions. [Taghibakhshi et al., ICML 2023, Theorem 3, p. 6, (20)](https://proceedings.mlr.press/v202/taghibakhshi23a/taghibakhshi23a.pdf#page=6) use the softmax average $W_K(z_{\cdot,m})$ in a two-level method. In each case the question is whether a suitable power horizon and enough random probes can approximate the asymptotic growth factor.

Both printed theorem statements give $\delta<1$ and a strict probability lower bound $1-\delta$. Taken literally the choice $\delta=0$ would require a probability greater than one. We use the usual failure-probability range $0<\delta<1$. The first proof also divides by a power norm, which can vanish for a nonzero nilpotent matrix. The limit argument below never divides by a power norm.

## Proof and verification

[Deterministic limit](PowerMean.lean) · [Random draws](DenseDraws.lean) · [Maxima](PowerProbe.lean) · [Joint probability](PowerTest.lean) · [Post-selection test](ProbeCoverage.md)

The historical formula appears on printed p. 11 after Theorem 8 in [Gelfand, *Normierte Ringe* (1941)](https://www.mathnet.ru/eng/sm6046). There it takes the maximum over maximal ideals in the commutative setting. Here we use [Mathlib's norm limit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/GelfandRadius.lean#L60) and its [complex Banach algebra theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/GelfandFormula.lean#L149).

1. For a fixed bounded linear map, the largest observed norm increases to the operator norm along any dense sequence on the unit sphere. The upper bound is the definition of the norm. For the reverse bound, continuity extends the sampled bound to the sphere. Take the positive root of the maximum, including when it is zero.
2. At fixed $K\ge1$ the same sample sequence works for all powers, even though these observations are dependent. Continuity of finite sums, the exponential and division by the strictly positive denominator gives the limit of the weighted average as $m$ grows.
3. The Gelfand limit $r=\lim_{k\to\infty} a_k$ exists. The Cesàro means of $\exp(a_k)$ and $a_k\exp(a_k)$ converge to $\exp(r)$ and $r\exp(r)$ respectively. Their ratio gives $W_K(a)\to r$. This step allows a large transient in any fixed number of early powers.
4. With independent draws on a second-countable sphere and a positive lower bound across draws for the probability of each fixed nonempty open set, each nonempty basic open set is hit almost surely. Apply the second Borel–Cantelli lemma and countable intersection. For each error tolerance first choose $K$ with a strict margin, then take the probability of successful approximation as $m$ tends to infinity.

## Probability and proof scope

For each $\epsilon>0$ and $0<\delta<1$ the result gives an integer $K\ge1$ and a sample threshold such that, for every larger sample size, the two estimates are **simultaneously** within $\epsilon$ of $r$ with probability greater than $1-\delta$. In fact `PowerTest.reliability` proves the iterated statement below. For all sufficiently large $K$, keeping that $K$ fixed,

```math
\begin{gathered}
\lim_{m\to\infty}\Pr\!\left(\begin{gathered}|z_{K,m}-r|\lt\epsilon\\[4pt]\text{and}\\[4pt]|W_K(z_{\cdot,m})-r|\lt\epsilon\end{gathered}\right)\\[7pt]
=1 . \end{gathered}
```

Lean uses zero-based indices $i=K-1$ and $n=m-1$. The independence assumption concerns the draws. Each nonempty open patch has its own strictly positive probability lower bound valid for every draw. This holds for identically distributed draws with full support. Neither the threshold in $m$ nor the event is claimed to be uniform in $K$ or $T$. The ambient scalar field and the precise meaning of the radius matter. The complex spectral radius agrees with the Gelfand limit for a complex Banach algebra. A real linear system can be treated through the norm growth limit without taking the spectrum over the reals.

A finite power horizon selected during training need not satisfy this existential result. A network fitted on the same probes makes $T$ sample-dependent. An independent post-training check of a frozen linear operator and a global certificate for a nonlinear learned response require different arguments.
