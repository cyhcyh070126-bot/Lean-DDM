# Testing conjectures in domain decomposition

## Information loss in scalar averaging

The [counterexample](../References/Interfaces/DualPrimal.lean#L2934) quantifies the cost of hiding two off-diagonal blocks. The scalar rule may be nonlinear and need not be continuous. Its inputs are identical on the two systems. For each $p\ge1$ the minimax relative factor is $(p+1)^2/(4p)$. The [comparison with prior work](../References/Interfaces/ScalingSources.md) identifies known matrix and projection results. The exact family is recorded here as a research result without a claim of historical priority.

Two distinct limitations can be measured with the same [four-dimensional model](../References/Interfaces/Contrast.md#matrix-weights-on-the-same-data). On the two endpoint problems a scalar selected with full information matches the matrix optimum, but no common scalar does so when $p>1$. For equal strengths, the [full-information optimum](../References/Interfaces/DualPrimal.lean#L3721) over all real scalars still exceeds the matrix optimum by a factor of $(p+1)^2/(4p)$ when $p>1$. The [matrix rule](../References/Interfaces/DualPrimal.lean#L3356) stays fixed. The [two-parameter family](../References/Interfaces/Contrast.md#independent-links) distinguishes loss of information at the endpoints from the restriction to a scalar on the diagonal.

A [second test](../References/Interfaces/Contrast.md#two-diagonal-weights) addresses a different conjecture. Can one maximizing real direction certify the best choice of several independent weights? On a two-dimensional jump space with one primal coordinate the answer is negative. The [exact gap](../References/Interfaces/DualPrimal.lean#L4005) is $7/4-28/17=7/68$. Mixing two tests suffices. Compare the [operator approximation results](../References/Interfaces/ScalingSources.md#more-than-one-test-direction) before interpreting this example.

A candidate theorem needs an explicit class of operators, a norm and an order of quantifiers. Small matrices test the quantifiers cheaply. Floating subdomains expose missing constraints, and nonnormal operators separate transient amplification from asymptotic decay. A small perturbation with a large derivative tests whether the argument needs derivative control.

An unsuccessful proof search leaves the statement open. A counterexample must satisfy the hypotheses, just as a completed proof must cover the proposed algorithm. The record for each conjecture includes the statement, any changes to the hypotheses, the Lean result and its relation to prior work.

## Questions for learned interface maps

Begin with discrete linear elasticity. Study how traction errors bias the global solution, how Jacobian errors affect convergence rates and how local errors propagate across subdomains. Other questions include robust relaxation, overlap versus approximation error, consistency between meshes and training objectives derived from stability conditions. Nonlinear and history-dependent laws require separate analysis.

Compare FEM–FEM and FEM–neural operator runs. Record interface residuals, energy errors, displacement and stress errors, iteration counts and sensitivities. Numerical evidence cannot establish a formal guarantee. In particular, a training error provides no uniform bound on the full input domain by itself.

## Results of testing candidate claims · 2026-12-15

| Candidate claim | Test | Finding |
|---|---|---|
| A small reaction error that vanishes at the solution ensures local contraction. | Start with a linear error of slope eight, then use a small high-frequency sine. See `Sensitivity.no_local_contraction`. | False. Local derivative control gives a separate sufficient condition. |
| Uniformly bounded errors guarantee a single limit. | `Error.alternating` constructs a bounded two-cycle. | False. A finite-step error bound still holds. |
| A zero least-squares residual certifies physical balance. | Test a biased affine residual and a rank-two example with three columns. `Multisecant.balance_iff` separates the current bias from the history bias. | Their sum must be controlled. Physical forces also require the correct residual conversion. |
| A relative error test on the proposed matrix step permits a larger upper relaxation endpoint. | Take proportional $D,N$ and saturate the acceptance inequality. See `MatrixEnergy.obstruction`. | The endpoint cannot be enlarged for the whole class. The witness concerns the acceptance threshold. |
| A cached exact reaction can avoid checking the current exact reaction at every step. | `Refresh.cached_limit` treats a linear approximation under an error bound. One two-dimensional load case required eight refreshes. | Conditional convergence is proved. Computational savings and the relation to existing error control and nonintrusive coupling methods require further study. |

## Classical counterexamples

| Candidate claim | Decisive test | Finding |
|---|---|---|
| A small interface change between successive exact sweeps implies a small solution error. | The [sine mode](../DDM/Thin.lean#L89) has an arbitrarily small update and an error close to one. | Ignoring geometry can cause premature termination. A [geometry-dependent test](../DDM/Stopping.lean#L49) bounds the current error. |
| Diverging iteration counts suffice as the overlap vanishes. | Set $d_j=1/(j+2)$ and $m_j=j+2$ in the [uniform criterion](../DDM/Budget.lean#L88). | Uniform convergence over normalized data requires $m_jd_j\to+\infty$. |
| Equal lengths always allow half relaxation in D–N. | In the [two-material problem](../DDM/Layers.lean#L163), a coefficient ratio of three gives an error factor of $-1$. | The transmission equations give an open interval of admissible weights. |
| Exact zero changes at all points of a fixed regular grid certify convergence. | The [sampled mode](../DDM/Samples.lean) $\sin(my)$ vanishes at every $j\pi/m$ while remaining near one between samples at any prescribed finite sweep with sufficiently small overlap. | A grid coverage bound and an independent slope bound give a sufficient certificate. |
| An energy-optimal D–N step always decreases Euclidean error. | The [noncommuting matrices](../DDM/MetricExample.lean) give squared Euclidean error $1\to20/9$ and receiving energy $2\to8/9$. | A sharp energy factor does not imply one-step monotonicity in every norm. |

The last two statements are candidate strengthenings. These examples do not identify errors in the cited papers.

Lean verifies the model results. The [research audit](Blueprint/ResearchAudit.md) records their scope and available literature. Mathematical priority remains unconfirmed.

## A historical correction

[Theorem 5.7.16, Step 3](https://people.orie.cornell.edu/aslewis/publications/97-method.ps) contains the decomposition criticized in [Bauschke, Deutsch and Hundal, §4](https://arxiv.org/pdf/0710.2387#page=12). The [local checks](Blueprint/Obstruction.md) verify their scaled witness and allow an arbitrary prescribed sequence of lower correlations in Step 2. The [slow-orbit argument](Blueprint/Slow.md) proves the norm conclusion for zero common fixed space independently. The published correction establishes precedence for the failed equality. No novelty claim is made for the choice of subsequence or the alternative proof.

## Checking the linear approximation bound

The [block matrix and Gram factorizations](../DDM/Refresh.lean) give two sufficient conditions. Set $E=P-D$. For positive definite $N$, evaluate the block quadratic form at $(-N^{-1}Ey,y)$ to recover the required bound for every increment $y$. The surrogate $P$ may be nonsymmetric. See [the real-arithmetic derivation](Blueprint/Refresh.md).

In the [two-dimensional example](../Experiments/README.md), Python checks the stored matrix entries in exact rational arithmetic. The next step is to import a concrete rational $LDL^\top$ factorization into Lean, prove the identity and verify that the diagonal entries are nonnegative. Test zero modes and singular positive semidefinite cases. Account separately for the discrepancy between finite element assembly and the stored values.
