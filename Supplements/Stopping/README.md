# A small update can hide a wrong interface force

[Ten training runs](runs.csv) · [Study](study.py) · [Evidence checks](check.py) · [Source passages](Readings.md) · [Proof paths](../Atlas/Paths.md)

For the unguarded neural reaction, the first relative displacement update below $10^{-6}$ leaves **1.34% to 1.85%** of the applied load out of balance across ten fits. The two policies that check or refresh the reaction stay below $2\times10^{-7}$ in the same comparison. The guarded policy uses the reference reaction for validation and often falls back. These results measure accuracy. They do not demonstrate speedup.

## One threshold, four different outcomes

Use the [two-dimensional scalar diffusion problem](../../Experiments/README.md#problem-and-training). Two triangular meshes, each with 49 interior unknowns, share seven free interface nodes. The exact condensed equation is $(N+D)z=f$. The network maps a seven-component interface displacement to the seven nodal forces on the left. It learns from FE reactions on a fixed grid. The network in this experiment has no volume output.

Choose $k$ to be the first positive step with $`\|x_k-x_{k-1}\|_2/\|z\|_2\le10^{-6}`$. Evaluate the force imbalance $`\|(N+D)x_k-f\|_2/\|f\|_2`$ and displacement error $`\|x_k-z\|_2/\|z\|_2`$ at that step.

| Method | First step below threshold | Relative force imbalance | Relative trace error |
| --- | ---: | ---: | ---: |
| FE-FE | 10 | 9.4496e-08 | 8.5913e-08 |
| FE-NO | 9, 10 | 0.01337 to 0.01845 | 0.013028 to 0.016745 |
| guarded | 10 | 1.0625e-07 to 1.2094e-07 | 9.973e-08 to 1.0825e-07 |
| cached | 10 | 1.5994e-07 to 1.8959e-07 | 1.3992e-07 to 1.7482e-07 |

The threshold is a retrospective diagnostic. It uses the exact reference norm for comparability. The [original driver](../../Experiments/trace_operator.py#L133) continues until its true residual tolerance $10^{-10}$ or the cap of 32 updates. The experiment keeps that rule and every original loop intact. The FE–FE row repeats the same deterministic reference. Each triple of learned variants shares a model within a seed.

- **FE–NO** uses the network reaction directly. In five fits the first crossing occurs at step 9 and in five at step 10. All ten reach the cap with relative true residual above 1%.
- **Guarded** checks the dual norm of the actual reaction defect and substitutes the exact FE step if the test fails. Each complete trajectory takes 13 fallback steps.
- **Cached** uses a stored reference reaction at an anchor, a learned difference and an offline discrepancy bound. It refreshes the anchor seven or eight times per complete trajectory. These counts include steps after the reported crossing.

## Equilibrium equation for the learned iteration

For $\widehat d(x)$ the learned reaction, define $p=(N+D)x-f$ and $\widehat p=Nx+\widehat d(x)-f$. Then

```math
\begin{aligned} \widehat p-p&=\widehat d(x)-Dx,\\[7pt]
x^+-x&=-\omega N^{-1}\widehat p . \end{aligned}
```

A small update measures a scaled, preconditioned balance in the learned equation. Estimating the true balance also requires control of the reaction defect. At the first crossing of seed 617, $`\|\widehat p\|_2/\|f\|_2=6.13\times10^{-8}`$ and $`\|p\|_2/\|f\|_2=0.0144065`$. The relative reaction defect is $0.0144065$ to the same precision. Step 32 changes the learned balance to roundoff scale while the true imbalance persists.

For a quantitative cross-check, recover both interior fields using the **exact FE harmonic extensions** at $x$. Let these fields, with the common trace included, be $u_i(x)$ and write $K_i$ for each stiffness matrix. With symmetric positive definite blocks as in [`DDM.FieldsDN.full_error`](../../Supplements/SolverBridge/FieldsDN.lean#L49), the two energy contributions obey

```math
\begin{gathered} \sum_i\|u_i(x)-u_i(z)\|_{K_i}^2\\[7pt]
=(x-z)^\top(N+D)(x-z)\\[7pt] \le p^\top N^{-1}p. \end{gathered}
```

[The numerical audit](study.py) independently evaluates the left side on both local stiffness matrices and the right side by solving with $N$. At the first crossing for seed 617 they are $0.00101858$ and $0.00248670$ respectively. These are unnormalized squared quantities. The same inequality is checked at every recorded raw step for all ten fits. The Lean theorem covers the conditional linear algebra. The floating-point arrays and training runs are numerical evidence.

## Error bounds under different assumptions

| Measurement | Additional structure | Conclusion |
| --- | --- | --- |
| Boundary increment in a rectangular Schwarz sweep | Exact harmonic solves, geometric contraction $q<1$ in the stated supremum norm | [`DDM.Stopping.certificate`](../../DDM/Stopping.lean#L34) includes $1/(1-q)$. [`DDM.Thin.false_stop`](../../DDM/Thin.lean#L89) makes an arbitrarily small update compatible with order-one error at a prescribed round as the overlap shrinks. |
| Restricted Krylov residual | Intertwining and an orthogonal split into observed and omitted rows | [`DDM.TraceMetric.transfer`](../../Supplements/Atlas/TraceMetric.lean#L99) tests whether a full minimizer also gives near-minimal reduced residual. This is a comparison of objectives. |
| Two displacement mismatches | One-dimensional constant stencil and affine patch reconstruction | [`DDM.TraceRecovery.exact_error`](../../Supplements/Atlas/TraceRecovery.lean#L113) gives exact squared nodal error, even with distributed forcing. |
| The same check on an independently supplied field | An extra measurement of the interior inconsistency | [`DDM.TraceRecovery.field_bound`](../../Supplements/Atlas/TraceRecovery.lean#L152) bounds the field. [`DDM.TraceRecovery.invisible`](../../Supplements/Atlas/TraceRecovery.lean#L165) gives a unit error with zero restricted residual. |
| Accumulated error over a sequence of local solves | A uniform bound on the inexact ordered decomposition cost | [`DDM.VariableSweep.limit_iff`](../../Supplements/Atlas/VariableSweep.lean#L54) requires the transported per-sweep defect to vanish for convergence to zero. |
| Local accuracy of a learned update | A uniform local accuracy bound alone permits oscillation | [`DDM.LearnedCycle.witness`](../../Supplements/SolverBridge/LearnedCycle.lean#L100) constructs a continuous approximation with a bounded non-Cauchy trajectory. |
| Interface update plus constitutive inconsistency | Finite-dimensional harmonic model, positivity, admissibility, relative defect and relaxation hypotheses | [`DDM.ReactionGuard.reliable`](../../Supplements/Reactions/README.md?plain=1#L814) and [`DDM.FieldStop.closed_loop`](../../Supplements/Reactions/README.md?plain=1#L1011) give a different certificate with a stopping guarantee. |

### Direct proof dependencies of the reconstruction result

Every arrow below points from a theorem to a proof that directly uses it. The diagram displays every such edge among the twelve selected declarations. Sources are `KrylovTrace.Family.squares`, `OverlapMap` for `geometry`, `pos` and `intertwine`, and `TraceRecovery` for the remaining eight. Definitions, generated lemmas and other constants are available in the [full dependency table](../Atlas/dependencies.csv).

<p id="chapter-route-72" align="center"><a href="../../Visualization/routes/chapter-route-72.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-72-mobile.svg"><img src="../../Visualization/routes/chapter-route-72.svg" width="1080" alt="Reconstruction of the field from the trace"></picture></a></p><p><strong>Fig. A1.</strong> Reconstruction of the field from the trace.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    T0["squares"]
    T1["geometry"]
    T2["pos"]
    T3["intertwine"]
    T4["norm_ext"]
    T5["modes"]
    T6["exact_split"]
    T7["exact_error"]
    T8["sqRows_add"]
    T9["inexact"]
    T10["field_bound"]
    T11["invisible"]
    T0 --> T4
    T1 --> T5
    T2 --> T5
    T3 --> T6
    T4 --> T7
    T5 --> T7
    T6 --> T7
    T7 --> T9
    T8 --> T9
    T3 --> T10
    T9 --> T10
    T3 --> T11
```</pre></details>

The [checker](check.py) regenerates this diagram from Lean body references and checks the numerical table and source links. This diagram belongs to the one-dimensional model. The fixed-grid neural experiment above uses the separate Schur energy theorem.

## Independent full-grid check

We repeated the [1,920 cached-reaction runs](../Atlas/HistoryGuard.md#a-matched-fe-experiment) with explicit interior finite element solves. The [second implementation](full_grid.py) assembles the 105 free unknowns on the full grid in physical order. It uses the right-angle vertex $m$ of each triangle and the other two vertices $p,q$. For a triangle with constant conductivity $\kappa$ and legs of equal length, the contribution to $u^TKu$ is

$$
\frac{\kappa}{2}\big[(u_p-u_m)^2+(u_q-u_m)^2\big].
$$

The gradient components along the legs are the two differences divided by the leg length. The area cancels its square. Exterior Dirichlet nodes have prescribed value zero. The implementation accumulates these contributions without reading the previously condensed matrices.

For each of the twelve load and conductivity cases, solve $Ku_\star=F$ on the whole domain. Retain the trained predictor, offline bounds, receiving operator and iteration from the [original experiment](../Atlas/history.py). On each reference query, impose the trace, solve the 49 left interior equations, then return the seven assembled reaction entries. After stopping, fix the returned trace and solve for all 98 interior unknowns. An independent right-half solve gives the load scale $S$. Compare the full energy $\sqrt{(u-u_\star)^T K(u-u_\star)/S}$ with the [saved interface error](../Atlas/history.csv).

All 1,920 runs reproduced their update counts, reference counts and final query flags. The 9,229 left interior solves include queries at stopping. The twelve monolithic references and the final interior reconstructions are separate diagnostic work. On the recorded CPU run the largest normalized field error was $6.26049\times10^{-7}$ rounded to six significant figures. The maximum absolute difference from the saved interface norm was $1.12\times10^{-15}$ and the largest relative interior imbalance was $1.56\times10^{-15}$.

This numerical check concerns fields reconstructed by exact local equations up to floating-point error. An independently predicted interior field can violate these equations. The [recovery argument](../Atlas/Reconstruction.md) describes why an additional defect term then matters.

## Reproduction and scope

From the repository root, use Python 3.12 or 3.13.

```sh
python -m pip install -r Experiments/requirements.txt
python Supplements/Stopping/study.py
python Supplements/Stopping/check.py
python Supplements/Stopping/full_grid.py
```

`study.py` trains all ten models. Use `--write` only to regenerate the [CSV](runs.csv). The reference package is NumPy 2.3.5. Seed 617 is also checked against the existing [stored histories](../../Experiments/trace_results.json). The script compares branch counts and crossing indices exactly. Numerical columns use the existing relative and absolute comparison tolerances $2\times10^{-4}$ and $10^{-11}$.

Seeds 617 through 626 change the generated examples, initialization and training batches. Each fit uses 1,536 training and 512 held-out inputs. The CSV repeats a fit's test error across its four rows. Diagnostic columns specific to the raw model are blank for the other methods. Mesh, coefficients, load, architecture and optimizer settings stay fixed. Ranges describe the observed fits. They are neither confidence intervals nor bounds for new loads.

The [comparison with the two FE–NO papers](Readings.md#error-estimates-with-a-learned-interface-response) explains the differences in exchanged variables and norms. This example evaluates a directly learned reaction. The mechanics study computes a traction from a relaxed stress. Extending the certificate requires a common work pairing, a lower stability bound and a separate check on the local fields.
