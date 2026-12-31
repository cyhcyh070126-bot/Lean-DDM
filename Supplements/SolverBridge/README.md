# Convergence with approximate subdomain solvers

[Lean-DDM](../../README.md) · [Reading guide](Sources.md) · [17 source records](sources.json) · [BibTeX](references.bib) · [Code and results](comparison.py) · [Audit](audit.json) · [Replay log](verification.txt)

In an overlapping iteration the local error perturbs the next trace. At a shared interface the local solver can instead supply a search direction. The first analysis bounds the propagation of the error. The second gives a sufficient condition for a residual decrease.

The first question has a negative answer with only a uniform absolute error bound. For the second, real positive definite interface forms give a sharp threshold on the relative error. Both answers depend on the precise way the outer method uses a local result.

## A period-two orbit on two overlapping patches

[Huang, Zhang, Wu and Cheng](Sources.md#v258) study Schwarz Neural Inference. We examine the finite-dimensional update in [Algorithm 1](https://arxiv.org/pdf/2504.00510v2#page=5) and [equation (7)](https://arxiv.org/pdf/2504.00510v2#page=16), with fixed boundary data and a shared continuous local map. Appendix C, step 3, leaves an additive $2c'$ in the upper bound for the difference between two late iterates. For fixed $c'>0$ that estimate cannot imply the Cauchy property. The example below preserves the bounded-error conclusion while disproving the convergence implication under the stated discrete assumptions. We make no claim about the trajectories of the networks in the experiments, or about Corollary 1, which adds a spectral-radius assumption.

**Geometry.** Solve the zero-load Dirichlet Poisson problem on $[0,4]\times[0,2]$ using unit grid squares cut along the rising diagonal. The three free vertices on the middle row have values $(x,y,z)$. The two patches cover $[0,3]$ and $[1,4]$ in the horizontal direction. Their free interior lists are $(x,y)$ and $(z,y)$ respectively. The right patch uses reflected ordering. The overlap multiplicity is two.

```math
\begin{gathered}K=\begin{pmatrix}4&-1&0\\-1&4&-1\\0&-1&4\end{pmatrix},
\\[0.95em] 4u_1-u_2=0,\quad 4u_2-u_1=t,
\\[0.95em] S(t)=(t/15,4t/15).\end{gathered}
```

[OverlapStencil](OverlapStencil.lean) proves positive definiteness and derives these two local systems from the rows of $K$. An independent [rational P1 assembly](comparison.py) checks the matrix and both local rows directly from the triangles. Geometry and element integration are outside the Lean statement.

**Exact sweep.** For a patch solver $P$ and step $w$, add the two zero-extended corrections. With $w=1/2$ the resulting map is

```math
\begin{aligned} F_P(x,y,z)=\biggl(&\frac{x+P_1(z)}2,\\[7pt] &\frac{P_2(z)+P_2(x)}2,\\[7pt] &\frac{z+P_1(x)}2\biggr). \end{aligned}
```

For $P=S$, the maximum absolute row sum is $8/15$. In the maximum norm the exact map is a contraction and preserves zero.

**Shared replacement.** Given any error budget $c>0$, set $h=c/2$ and $H(t)=\max(0,t)-\max(0,t-h)$. Define

```math
\begin{gathered} \widetilde S(t)\\[7pt] =S(t)+\left(2h-\frac{46}{15}H(t),-\frac4{15}H(t)\right). \end{gathered}
```

The perturbation uses two ReLU terms and a bias. Its maximum norm is at most $2h$ for **every** real datum. The update is stationary and continuous. For every $0\le s\le h$,

$$
F_{\widetilde S}(s,0,s)=(h-s,0,h-s).
$$

From the same zero start as the exact iteration, the even iterates are zero and the odd iterates are $(h,0,h)$. Their distance from the exact trajectory never exceeds $c/2$. A fixed point exists at $(h/2,0,h/2)$, yet the sequence fails the Cauchy test. With $w=1/4$ the entire displayed segment maps to that midpoint in one step. The midpoint remains biased. This damping observation concerns this segment only.

[LearnedCycle.witness](LearnedCycle.lean) packages the quantifiers, error budgets and non-Cauchy conclusion. The proof uses exact real arithmetic. No fitted weights, random noise, or time-dependent adversary are needed.

## Vanishing perturbations

Let $F$ be a contraction with constant $0\le q<1$ on a Banach space. For any sequence $X$, retain the **signed** update error $e_n=X_{n+1}-F(X_n)$. [VanishingDefect.at_point](VanishingDefect.lean) proves

$$
X_n\longrightarrow z
\quad\Longleftrightarrow\quad
e_n\longrightarrow z-F(z).
$$

Continuity gives necessity. For sufficiency, the distance to $z$ is bounded at the next step by $q$ times the current distance plus $\lVert e_n-(z-F(z))\rVert$. Start the geometric estimate at a late index, then let the initial term decay. For any candidate limit $b$ of the errors, the shifted contraction $x\mapsto F(x)+b$ has a unique fixed point. Thus **the iterates have a limit exactly when the signed errors have a limit**. The case $F(z)=z$ recovers the criterion in [Birken, Theorem 2](Sources.md#bi58).

For overlapping subdomains, let $P_j$ list the subdomains contributing at node $j$, and let $\epsilon_{k,j,n}$ be the local error after extension. Then $e_n(j)=w\sum_{k\in P_j}\epsilon_{k,j,n}$. If $w\ge0$, $|P_j|\le T$ and each contribution has magnitude at most $c$, the trajectory $U$ of the exact map from the same start satisfies

$$
\lVert X_n-U_n\rVert_\infty
\le\frac{wTc}{1-q}(1-q^n).
$$

[OverlapMany](OverlapMany.lean) proves this inequality, the exact-limit and arbitrary-limit tests in terms of the assembly, and sufficiency of vanishing local errors. Two contributions $a_n,-a_n$ at a shared node cancel even when neither converges. The factor $T$ here uses the nodal maximum norm. For a different norm an assembly bound has to be justified anew.

## A sharp directional accuracy threshold for nonoverlapping subdomains

Eliminating the two interiors gives $(N+D)z=f$, with $N$ positive definite and $D$ positive semidefinite. Write $Q_N(v)=v^\top Nv$, $T=N^{-1}(N+D)$ and $r=N^{-1}((N+D)x-f)$. Let $a,b$ be the extreme generalized eigenvalues of $(N+D,N)$, so $1\le a\le b$. Set

```math
\begin{gathered} \omega=\frac2{a+b},\\[7pt] B=\omega T,\\[7pt]
\rho=\frac{b-a}{b+a},\\[7pt] Q_N(r-p)\le d\,Q_N(r). \end{gathered}
```

The proposal $p$ can depend on the current iterate. A trial update $x-t\omega p$ has preconditioned residual $r-tBp$. [LineFit.sharp](LineFit.lean) proves the following equivalence for fixed $a,b$ and nonnegative $d$.

> There is a single squared reduction factor $`0\le q_*<1`$ valid for every finite real system with these endpoints and every admissible pair $(r,p)$, allowing a separately chosen scalar $t$ for each pair, if and only if
>
> $$d < 1-\rho^2=\frac{4ab}{(a+b)^2}.$$

This is a worst-case statement about one search direction. For the relative **norm** error the cutoff is $2\sqrt{ab}/(a+b)$. Extra directions can improve a stalled step. This constant agrees with the classical antieigenvalue calculation in [Rao, equations (1.5)–(1.6)](Sources.md#kan58). We claim no priority for the formula.

**Sufficiency.** The [D–N endpoint estimate](../../DDM/SharpDN.lean) gives $Q_N(r-Br)\le\rho^2 Q_N(r)$. Use self-adjointness in the $N$ product and expand $Q_N(r-p-Br)\ge0$. For $m=1-\rho^2-d>0$ this gives

```math
\begin{gathered} 2\langle r,Bp\rangle_N\ge mQ_N(r),\\[7pt] Q_N(Bp)\le16Q_N(r). \end{gathered}
```

The second bound follows by applying $Q_N(y)\le 2Q_N(x)+2Q_N(x-y)$ twice. The trial $t=m/32$ yields $`q_*=1-m^2/64`$. This conservative factor establishes strict progress. Only the cutoff is sharp. The [line minimizer](LineFit.lean) is at least as good and also handles zero search images.

**Necessity.** Take $N=I$, $D=\mathrm{diag}(a-1,b-1)$, $r=(\sqrt b,\sqrt a)$ and $p=\rho(\sqrt b,-\sqrt a)$. The defect attains the cutoff and $Bp$ is orthogonal to $r$. Every step has residual norm at least the initial one. This includes $a=b$, when $p=0$. See [LineBarrier.obstruction](LineBarrier.lean).

## Changing spaces, history and full-field reconstruction

1. [CoupledSearch](CoupledSearch.lean) checks the relative direction error and uses $r$ when the proposal fails. It compares an extra candidate against the fitted line using the true preconditioned residual. A precomputed sequence of arbitrary suggestions is allowed. Computing the check may require an accurate solve with $N$.
2. [SearchSpace](SearchSpace.lean) minimizes over the image of a correction subspace. A closed energy sublevel there is compact, even if a list of generating columns has duplicates. The resulting point dominates the line when the space contains the tested direction. [WindowDN](WindowDN.lean) constructs an exact-arithmetic sequence using a minimizer on the span of that direction and any supplied history set. In practice one can solve a weighted least-squares problem. The theorem does not analyze the roundoff of that solve.
3. [FieldsDN](FieldsDN.lean) starts with two positive definite block matrices. It proves both interior balances, cancellation of interface reactions and convergence of both recovered fields. For exact interior reconstruction, the two full energy errors sum to $Q_{N+D}(x-z)$, bounded by $Q_N(r)$. Nonzero interior residuals require an additional term.
4. [HybridNewton](HybridNewton.lean) treats the separate outer Newton question. For a differentiable return map $G$, constant nonzero relaxation scales $x-G(x)$ and its derivative equally. Both the exact correction equation and the relative inner residual test are invariant. An absolute tolerance can change the accepted set. Differentiating a state-dependent factor also changes the tangent, as the example $x$ versus $x^2$ at $x=1$ shows. This result alone gives no nonlinear convergence rate.

[Saad's Proposition 9.2](Sources.md#saad58) explains the flexible GMRES connection. Minimal residual over a span is the shared step. Our method explicitly includes a checked direction and uses the $N$ norm. Routine GMRES, IQN–ILS, Anderson acceleration, or a neural operator cannot inherit this guarantee without satisfying the hypotheses.

## Refinement and transmission accuracy

For a sequence of square transfer problems with possibly changing finite dimensions, write $s_n=\beta_n^2$ for the squared minimum gain and $d_n=\delta_n^2$ for the observation error budget on the source unit ball. Starting from the [single-observation minimax result](../Recovery/README.md), [VaryingTrace](VaryingTrace.lean) proves

- Existence of one decoder per level, uniformly accurate over all admissible inputs with error tending to zero, is equivalent to eventual positivity of $s_n$ and $d_n/s_n\to0$.
- Recovery for **every** vanishing noise schedule is equivalent to a positive lower bound for $s_n$ on a tail. Without one, a vanishing budget can saturate the optimal squared error at one infinitely often.

For a fixed invertible transfer $P=A^{-1}C$ and one measurement $y$ of the residual $r$, the sufficient relative observation test is

```math
Q_A(Pr-y)\le\beta^2 d\,Q_N(r).
```

[CoupledSearch.via_transfer](CoupledSearch.lean) shows that $p=P^{-1}y$ meets the direction criterion. It requires the source norm to use the receiving Schur matrix $N$. Converting an unrelated mass norm into that norm may introduce mesh-dependent constants. The theorem does not certify a trained model or bound the gain for every geometry.

## Numerical checks

[Recompute the examples](comparison.py) · [All twelve runs](comparison.csv)

The exact-arithmetic checks assemble P1 triangles, evaluate 64 pairs of steps at each of three scales, and test the endpoint obstruction at $a=1,b=9$. Here $r=(3,1)$ and $p=(12/5,-4/5)$. The defect has relative norm $3/5$ and $\mathrm{diag}(1,9)p$ is perpendicular to $r$.

A second experiment solves a homogeneous Dirichlet diffusion problem with a nonzero load on a $(2m+1)\times m$ interior grid. The left conductivity is one. On the right it jumps from 1 to 16 at half height. Normal edge conductances use layer values, vertical jumps use harmonic averages, and vertical interface edges are shared equally. We assemble a monolithic sparse reference and condense the two subdomains separately. The interface right-hand side includes each load once.

We transform by a Cholesky factor of $N$ so that Euclidean least squares has the stated $N$ metric. All runs start at zero and use a relative preconditioned residual tolerance of $10^{-9}$. The direction test uses one quarter of the squared cutoff as $d$. The stress test reverses the direction every fourth step, starting at step three. Other proposals perturb the residual by a cyclic shift. This is a deterministic perturbation test with no training data. The window fit includes four earlier directions, a duplicate column and a zero column. After convergence we reconstruct both interiors, compare with the full sparse solve and verify the energy identity.

| Interior rows | Fixed D–N | Checked line | Checked window | GMRES(5) | Window relative energy error |
|---:|---:|---:|---:|---:|---:|
| 8 | 82 | 76 | 25 | 13 | $`5.71\,10^{-10}`$ |
| 16 | 82 | 80 | 34 | 15 | $`5.48\,10^{-10}`$ |
| 32 | 82 | 80 | 36 | 17 | $`2.58\,10^{-10}`$ |

The counts denote outer updates for the first three methods and inner Krylov steps for restarted GMRES. Their costs differ. The tests give neither a runtime comparison nor a mesh-independent convergence proof. The measured endpoints come from dense eigenvalue calculations without certified rounding bounds.

## Reproduction and scope

Use the pinned Lean 4.36.0 and Mathlib revision at the repository root. First follow the [Recovery replay instructions](../Recovery/README.md#formal-verification-and-reproduction) through the production of both a Localization directory and a Recovery directory. Use the paths printed after `Artifacts`. Do not disable Python assertions.

```sh
lake env python Supplements/SolverBridge/check_bridge.py "RECOVERY_DIR" "LOCALIZATION_DIR"
python Supplements/SolverBridge/comparison.py
```

The first command compiles all 13 modules in a fresh directory, runs `leanchecker -v` on each, prints axioms and compares the declarations, links, statements and source hashes with the [audit](audit.json). It also exports `combined.json` and `combined.graphml` and tests proof paths across modules. If using incremental replays, append any older directories containing required object files. The comparison script uses NumPy 2.3.5 and SciPy 1.16.3. It checks the existing CSV by default.

[Verification record](verification.txt) · [Source and statement links](Sources.md)

The local run used 71 previously checked supplement modules and the pinned core. We replayed 12 modules together, then replayed the multiple-overlap extension and joined the unchanged kernel records. The merged export has 3,078 declarations and 12,583 distinct non-self dependency pairs. This chapter contributes 86 named theorem statements, 40 definitions or abbreviations and 195 kernel records including generated helpers. The axiom sets use only `propext`, `Classical.choice` and `Quot.sound`. The regular GitHub workflow targets the core and existing experiments. Reproduce this supplement with the commands above.

The bounds use the specified transfer maps, norms and residual evaluations. The cost of evaluating a true residual depends on the implementation. The direction test uses the symmetry assumptions stated above.
