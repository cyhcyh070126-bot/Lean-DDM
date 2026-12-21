# Stopping a learned interface iteration with stored reactions

[Lean stopping proof](HistoryGuard.lean#L101) · [Acceptance criterion](IncrementTest.lean#L62) · [Counterexample](IncrementTest.lean#L190) · [Experiment](history.py) · [All runs](history.csv) · [Dependencies](Paths.md)

**Does a more permissive test save reference calls?** At a fixed state and with the same stored data the sharper linear test accepts whenever the two-term test can accept any increment. Over a complete solve it can ask for more reactions. A one-dimensional example proves the distinction. A separate fixed-grid experiment measures the effect of the predictor, test and history length.

## The question

Can the tested solver stop without asking the reference subdomain for its current reaction at every iteration? Consider a fixed, linear, condensed interface problem

$$
(N+D)z=b+c,\quad N=N^T\succ0,\quad D=D^T\succeq0,\quad N+D\preceq\Lambda N.
$$

Here $b,c$ are condensed loads, $N$ is the receiving operator and $D$ is the reference operator being approximated. Write $Q_M(x)=x^T Mx$. Assume an offline bound $Q_N(N^{-1}(P-D)u)\le\beta^2 Q_N(u)$ for all $u$. The [block certificate](../../DDM/Refresh.lean) can verify this inequality. It constrains a fixed linear comparator $P$. The neural prediction can be arbitrary.

## From a stored reaction to a stopping rule

1. Keep pairs $(w_i,y_i)$ with $y_i=D w_i$. For any finite coefficients form $a=\sum_i\theta_i w_i$ and $s=\sum_i\theta_i y_i-c$. Then $s=Da-c$. Subtract the load once, after combining the linear responses. Rank and coefficient signs do not affect this identity.
2. Let $h$ predict the reaction increment from $a$ to $x$. Form $v=N^{-1}(Nx-b+s+h)$. The true defect is $\delta=h-D(x-a)$. Use the two-term estimate from the one-anchor proof to test

$$
B=2\left[Q_N(N^{-1}(h-P(x-a)))+\beta^2 Q_N(x-a)\right]\le\eta^2 Q_N(v).
$$

On rejection replace $v$ by the reference correction and set $\delta=0$. Either branch gives $Q_N(N^{-1}\delta)\le\eta^2Q_N(v)$. The accepted branch uses only stored responses. When $a=x$ and $h=0$ the bound vanishes.

3. Since $N(v-N^{-1}\delta)=(N+D)(x-z)$, the energy estimate yields $E=Q_{N+D}(x-z)\le U$ with $U=(1+\eta)^2Q_N(v)$. Stop **before updating** if $U\le\varepsilon^2$. The returned trace is $x$.
4. For $\Lambda\ge1$, $\eta\ge0$, $\omega>0$ and $\omega\Lambda<2(1-\eta)$ the guarded step $x^+=x-\omega v$ decreases $E$ by at least $\omega(2(1-\eta)-\omega\Lambda) Q_N(v)$. Convergence follows from the existing relative-error estimate. This decrease also forces $U$ to vanish, so every positive tolerance is eventually met. The proof permits changing spans and predictors along the trajectory.

[Exact samples](HistoryGuard.lean#L22) give a [valid direction](HistoryGuard.lean#L37). The [error bound](HistoryGuard.lean#L57) and [decrease estimate](HistoryGuard.lean#L65) lead to [convergence and the first finite stopping index](HistoryGuard.lean#L101).

The estimate concerns the fixed discrete interface energy. Changing the material matrix invalidates old samples unless their actions are verified again. A field predicted off the interface needs its own consistency estimate.

## Which increments can possibly pass?

At a fixed trace and fixed sample combination, put $r=N^{-1}(Nx-b+h_0)$ with $h_0=Da-c+P(x-a)$, $u=N^{-1}(h-P(x-a))$, $B_0=\beta^2 Q_N(x-a)$ and $t=\eta^2<2$. Now $v=r+u$. Completing the square gives

```math
\begin{gathered}(2-t)\big[2(Q_N(u)+B_0)-t Q_N(r+u)\big]\\[2pt]
=Q_N((2-t)u-tr)+2(2-t)B_0-2tQ_N(r).\end{gathered}
```

Since $N$ is invertible, every $u$ is realizable by some increment. In particular $u=tr/(2-t)$ attains the minimum. Existence of any passing increment is therefore equivalent to $(2-t)B_0\le t Q_N(r)$. The linear prediction has the sharper sufficient test $B_0\le t Q_N(r)$ by the offline bound alone. For $t\le 1$, the original two-term test can never admit a learned increment at a state where that sharper linear test fails. The two updates may lead to different subsequent states.

[Feasibility](IncrementTest.lean#L62) and [the implication](IncrementTest.lean#L83) compare the two inequalities. To see that the converse fails, set $N=D=1$, $P=5/4$, $\beta=\eta=1/4$, $a=0$, $x=1$ and $b+c=5/4$. Then $r=1$ and $B_0=1/16$. The linear test passes at equality, yet every $u$ fails the two-term test by [this scalar inequality](IncrementTest.lean#L99). With a valid anchor and offline bound, the [linear step](IncrementTest.lean#L90) is safe. The [resulting iteration](IncrementTest.lean#L121) converges and reaches any positive tolerance under the same relaxation hypotheses.

## Can the sharper test use more calls over a complete solve?

Take $N=D=1$, $b=1$, $c=0$, $\Lambda=2$, $\eta=1/4$, $\omega=1/2$, $\varepsilon=1/10$, $x_0=1$ and $a_0=0$. Choose $g(x)=x+x(1-x)/8$, $P=g'(0)=9/8$, $\beta=1/8$. Both methods update the stored anchor only when they ask for a reference action. The polynomial gives the exact first increment, so the two-term policy moves to $1/2$ and rejects once at the stopping test. The tangent moves to $7/16$, rejects and advances to $1/2$, then rejects again at the stopping test. Lean checks the [matrix hypotheses](IncrementTest.lean#L160) and evaluates the [decision and stopping rules](IncrementTest.lean#L178) on the two paths. The [same theorem](IncrementTest.lean#L190) proves the pointwise implication and all five transitions. The polynomial is a constructed predictor, independent of the trained model below.

| Predictor and test | Trace before test | Anchor | Reference query | Result | Calls so far |
|---|---:|---:|:---:|---|---:|
| Polynomial, two-term | 1 | 0 | No | Advance to $1/2$ | 0 |
| Polynomial, two-term | $1/2$ | 0 | Yes | Stop | 1 |
| Tangent, sharper | 1 | 0 | No | Advance to $7/16$ | 0 |
| Tangent, sharper | $7/16$ | 0 | Yes | Advance to $1/2$ | 1 |
| Tangent, sharper | $1/2$ | $7/16$ | Yes | Stop | 2 |

Both first proposals pass. The difference comes from the traces they produce. At $7/16$ the tangent method needs a reference correction of $-1/8$. Its score $25/1024$ still exceeds $1/100$. The final query matters in both runs.

## A matched FE experiment

The [P1 assembly and training code](../../Experiments/trace_operator.py) generates a scalar two-subdomain diffusion problem on a fixed triangular mesh with seven interface unknowns. Each of ten fits (seeds 617–626) uses 1,536 supervised trace-to-reaction pairs and 3,000 Adam steps. The network $g$ returns a reaction vector directly. Here $P$ is its Jacobian at the zero trace. All three predictor columns therefore use a trained model offline.

Scale the left stiffness, network output and tangent together by $1/2$, $1$ or $2$. Use four interface loads (smooth, oscillatory, point and mixed). Each of the 16 policies runs on the same 120 combinations. The reference policy repeats each physical case across seeds. These 1,920 trajectories share one mesh and only twelve physical problems.

Start at zero and use $\eta=1/4$, $\omega=(1-\eta^2)/\Lambda$. With $f=b+c$ and $S=f^TN^{-1}f$, stop at the first $U\le 10^{-12} S$. Only after returning the trace does the audit compute $z$ and check every step. The largest observed $\sqrt{E/S}$ was below $6.27\times10^{-7}$. This normalization uses the prescribed load. It differs from the [earlier retrospective comparison](../Stopping/README.md).

A call is one evaluation of the already condensed reference action $Dx$ during the iteration, including any final test. The reference policy used **1,170 calls and 1,050 updates**. Each table entry below reports **calls / updates** summed across the same 120 cases.

| Anchor | $g(x)-g(a)$, two-term | $P(x-a)$, two-term | $P(x-a)$, sharper |
|---|---:|---:|---:|
| Zero, no history | 941 / 1,060 | 941 / 1,060 | 940 / 1,060 |
| Last exact input unchanged | 521 / 1,095 | 529 / 1,122 | 529 / 1,123 |
| Project onto last input | 492 / 1,081 | 490 / 1,084 | 460 / 1,119 |
| Project onto last three inputs | 376 / 1,079 | 376 / 1,079 | **356 / 1,095** |
| Project onto last seven inputs | 376 / 1,079 | 376 / 1,079 | **356 / 1,095** |

Projection minimizes $`\|x-W\theta\|_N`$ over stored columns using a Cholesky factor and a least-squares cutoff of $10^{-10}$. The same coefficients multiply the stored actions. With no columns, use zero. Only a reference call adds a column.

- **History.** With neural increments, rescaling the last column alone saved 29 calls. Allowing three columns saved another 116. In that second comparison 88 cases saved one, 14 saved two and 18 tied.
- **Predictor.** With three columns and the same two-term bound, neural and linear increments tied on calls and updates in all 120 pairs. Their final query decisions differed in three cases. With the unchanged last input, the neural rule saved one call in eight pairs relative to the sharper tangent rule. For example, seed 617, unit scale and mixed load took four versus five calls.
- **Acceptance test.** With three columns the sharper tangent test saved 20 calls versus the two-term tangent test and required 16 additional updates overall. One must price both operations to compare runtime.

The offline bounds use known matrices. Rational pivots check inequalities on the represented binary64 inputs. The trajectory checks allow floating-point tolerance, while the Lean statements use real arithmetic. The study excludes setup, training, verification, projection and network evaluation costs from the reference count. It establishes neither a runtime speedup nor reliability for changing operators, nonlinear materials or mesh refinement.

## Related work and scope

- [Patera and Rozza, §4.4.1 (2007 manuscript)](https://personal.math.vt.edu/beattie/MoRTransDomPhen/materials/Rozza/AddnlBkgrMat/Patera_Rozza_bookPartI_BV1.pdf#page=144) separate offline work from evaluating the residual dual norm for a coercive reduced problem. Here the expensive action may be omitted on an accepted step, and an additional bound covers the reaction defect.
- [Binev et al., Theorem 2.8 (2015 preprint)](https://arxiv.org/pdf/1506.04770#page=9) identify a smallest enclosing ball for states compatible with measurements and a subspace error bound. Our samples fix a linear operator on their input span. We do not infer minimax optimality of the chosen projection or of the stopping rule.
- [Delaissé et al., Eq. (69) (2023)](https://link.springer.com/article/10.1007/s11831-023-09907-y) describe IQN-ILS using differences of interface data to approximate an inverse Jacobian. Here the coefficients combine paired values of one fixed forward action. The outer update remains a relaxed correction.

These are related constructions. The exact formulas checked here follow from the definitions of the two tests. Priority has not been established.

## Reproduce

Run from the repository root with the pinned Lean toolchain and Python dependencies. The experiment compares discrete decisions exactly and diagnostics with a tolerance.

~~~sh
lake build
lake env python Supplements/Atlas/check_transfer.py
python Supplements/Atlas/paths.py DDM.IncrementTest.Example.more_calls DDM.IncrementTest.square
python -m pip install -r Experiments/requirements.txt
python Supplements/Atlas/history.py
~~~

The [verification record](verification.txt) and [body paths](Paths.md) cover the proofs. Run the experiment with `--write` only to regenerate [history.csv](history.csv). The five neural policy names are zero, last, span1, span3 and span7. The prefixes linear and sharp select the two tangent columns, with span omitted from numeric suffixes.
