# Displacement increments and force imbalance at termination

[Study](study.py) · [All 192 trajectories](runs.csv) · [Original 504 records](../../docs/figures/matched.csv) · [Proof and training protocol](../../docs/Proofs.md#five-training-runs-and-two-stopping-decisions)

The homogeneous reaction on this mesh is linear. We therefore use a linear predictor as a control for the trained network and compare both with the FE–FE iteration under the same loads and update rule.

## Paired controls

We assembled the P1 element gradients separately on a half-domain and on the 4,096 triangles of the full rectangle. The interior nodes use nodal quadrature. Static condensation of the half-domain gives the same 31 × 31 matrix $D$ as the sine expansion to within $2\times10^{-14}$ entrywise. The unpartitioned solve has 1,953 free nodes. Each test compares against its trace. For this stencil the harmonic extension has infinity norm at most one. With exact interior recovery the maximum absolute nodal error therefore equals the maximum trace error.

For each seed from 617 to 621, the branch–trunk model and a linear least-squares fit without an intercept use the **same** 1,536 input and output pairs and 512 test traces. Each seed changes both the data and initialization. The analytical homogeneous reaction supplies the training targets. The original volume load stays exact.

If the training design $X$ has 31 independent columns and $Y=XD^\top$, the least-squares residual can be zero. Any minimizing coefficient matrix $A$ satisfies $X(A-D^\top)=0$, so $A=D^\top$. All five designs have full column rank. The held-out Frobenius error ratios are **1.18–2.87 × 10⁻¹⁵** for least squares and **2.63–2.84%** for DeepONet. The fitted neural maps return nonzero reactions at zero displacement, with Euclidean norms from 0.01095 to 0.01441. The homogeneous FE response and the linear fit vanish there. This test isolates a consistency issue. Other errors can also affect the iteration.

## Load and frequency tests

The original smooth volume load and three interface loads each use multipliers 0.01, 1 and 10. The extra loads have no volume term. We prescribe the target trace $z_j=\sin(k\pi j/32)$, $j=1,\ldots,31$, for $k=1,15,31$ and apply the assembled interface force $2Dz$. A separate global solve checks the resulting trace. This construction probes known discrete modes. The highest mode is close to the mesh resolution limit.

We reuse the same five trained maps throughout. The FE baseline runs once per load. The neural map, the guarded map and least squares each run five times per load. These are 12 load cases and five fits, with 192 trajectories in all. The original-scale smooth case is a replication. The other eleven cases are exploratory. Trajectories that share a model or load are dependent.

| Load | Multiplier | Direct relative FE residual at 64 | FE updates | Guarded updates | Neural proposals accepted per guarded run |
| --- | ---: | ---: | ---: | ---: | ---: |
| original | 0.01 | 124.50–161.00% | 21 | 21 | 0 |
| original | 1 | 5.41–5.70% | 28 | 29 | 5 |
| original | 10 | 25.06–42.99% | 31 | 31–32 | 3 |
| mode1 | 0.01 | 135.73–175.97% | 21 | 21 | 0 |
| mode1 | 1 | 5.85–6.14% | 27 | 29 | 5 |
| mode1 | 10 | 22.79–51.38% | 31 | 31–32 | 3 |
| mode15 | 0.01 | 8.39–10.89% | 25 | 25 | 2 |
| mode15 | 1 | 0.95–1.32% | 31 | 32 | 5 |
| mode15 | 10 | 50.26–58.94% | 35 | 34–35 | 2 |
| mode31 | 0.01 | 4.14–6.46% | 25 | 26 | 2–3 |
| mode31 | 1 | 0.55–0.93% | 32 | 32–33 | 5–6 |
| mode31 | 10 | 60.89–64.92% | 35 | 35 | 2 |

The ranges cover all five fits. Each method starts at zero and uses $\omega=1/4$. The code stops when $B\le 10^{-8}$ or after 64 updates. The reference trace $z$ is available for diagnostics. Write $r=2Dx-g$ and $d=\widehat D(x)-Dx$.

```math
\begin{aligned} B&=\|(2D)^{-1}\|_\infty\,\|r\|_\infty,\\[7pt]
x^+-x&=-\tfrac14 D^{-1}(r+d). \end{aligned}
```

A small step controls the sum $r+d$. At a learned fixed point the FE residual equals $-d$ by [the fixed-point identity](../../DDM/Interface.lean). The [guard](../../DDM/MatrixEnergy.lean#L141) accepts a proposal only if $`\|d\|_{D^{-1}}\le\frac14\|r+d\|_{D^{-1}}`$. It sets $d=0$ otherwise. The [single-step theorem](../../DDM/MatrixEnergy.lean#L156) applies with $\Lambda=2$ and gives a squared energy factor of at most 0.84. We test this contraction numerically. Exact FE evaluation is needed to measure $d$.

- **Direct substitution.** No run out of 60 reached the residual bound by update 64. In 50 runs the absolute Euclidean step first fell below $10^{-8}$ within the budget. At that first hit all 50 still had maximum nodal error above $10^{-3}$. The remaining ten did not meet this step test within the budget. No infinite-time divergence follows.
- **Guard and controls.** All 60 guarded runs, all 60 linear fits and all 12 FE runs reached the bound. In ten guarded runs every proposal was rejected. Across 1,739 guarded updates, 173 used the learned reaction and 1,566 used the fallback. Checking a proposal itself costs an FE reaction. Counting accepted proposals cannot establish a speedup.
- **Norm sensitivity.** At the original amplitude all five direct runs first satisfy the absolute maximum-step test at update 27 and the absolute Euclidean test at 29. The reference-normalized Euclidean test also fires at 27. These tests inspect the same trajectory but compare different quantities to the same number.

## Reproduction

From the repository root, install the numerical dependencies and run

```sh
python -m pip install -r Experiments/Figures/requirements.txt
python -m Experiments.TraceAudit.study
```

The default run fits both models, checks all 504 earlier rows and compares the new trajectories with the [stored table](runs.csv). Use `--write` only to generate a new table. The comparison allows absolute error $3\times10^{-12}$ and relative error $2\times10^{-5}$ for floating outputs. Actions and counts must match. The linear fit has a separate coefficient check at absolute tolerance $4\times10^{-14}$.

`first_step_l2` and `first_step_linf` are the first strict threshold hits in the two absolute norms. The adjacent error columns give the maximum nodal error then. `first_step_relative_l2` divides by $`\|z\|_2`$. Blank entries indicate a threshold not reached by termination. `relative_force` is the final $`\|r\|_2/\|g\|_2`$. Only the neural policies use the acceptance and fallback columns. The fitted operator, geometry and error certificate are specific to this linear mesh. The new probes do not assess nonlinear materials, mesh transfer or continuum error.
