# A small update can hide a wrong interface force

[Ten training runs](runs.csv) · [Study](study.py) · [Evidence checks](check.py) · [Source passages](Readings.md) · [Proof paths](../Atlas/Paths.md)

For the unguarded neural reaction, the first relative displacement update below $10^{-6}$ leaves **1.34% to 1.85%** of the applied load out of balance across ten fits. The two policies that check or refresh the reaction stay below $2\times10^{-7}$ in the same comparison. The guarded policy uses the reference reaction for validation and often falls back. These results measure accuracy. They do not demonstrate speedup.

## One threshold, four different outcomes

Use the [two-dimensional scalar diffusion problem](../../Experiments/README.md#problem-and-training). Two triangular meshes, each with 49 interior unknowns, share seven free interface nodes. The exact condensed equation is $(N+D)z=f$. The network maps a seven-component interface displacement to the seven nodal forces on the left. It learns from FE reactions on a fixed grid. The network in this experiment has no volume output.

Choose $k$ to be the first positive step with $\|x_k-x_{k-1}\|_2/\|z\|_2\le10^{-6}$. Evaluate the force imbalance $\|(N+D)x_k-f\|_2/\|f\|_2$ and displacement error $\|x_k-z\|_2/\|z\|_2$ at that step.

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

## Which equation did the learned iteration solve?

For $\widehat d(x)$ the learned reaction, define $p=(N+D)x-f$ and $\widehat p=Nx+\widehat d(x)-f$. Then

$$
\widehat p-p=\widehat d(x)-Dx,\qquad
x^+-x=-\omega N^{-1}\widehat p .
$$

A small update measures a scaled, preconditioned balance in the learned equation. Estimating the true balance also requires control of the reaction defect. At the first crossing of seed 617, $\|\widehat p\|_2/\|f\|_2=6.13\times10^{-8}$ and $\|p\|_2/\|f\|_2=0.0144065$. The relative reaction defect is $0.0144065$ to the same precision. Step 32 changes the learned balance to roundoff scale while the true imbalance persists.

For a quantitative cross-check, recover both interior fields using the **exact FE harmonic extensions** at $x$. Let these fields, with the common trace included, be $u_i(x)$ and write $K_i$ for each stiffness matrix. With symmetric positive definite blocks as in [`DDM.FieldsDN.full_error`](../../Supplements/SolverBridge/FieldsDN.lean#L49), the two energy contributions obey

$$
\sum_i \|u_i(x)-u_i(z)\|_{K_i}^2
= (x-z)^\top(N+D)(x-z)\le p^\top N^{-1}p.
$$

[The numerical audit](study.py) independently evaluates the left side on both local stiffness matrices and the right side by solving with $N$. At the first crossing for seed 617 they are $0.00101858$ and $0.00248670$ respectively. These are unnormalized squared quantities. The same inequality is checked at every recorded raw step for all ten fits. The Lean theorem covers the conditional linear algebra. The floating-point arrays and training runs are numerical evidence.

## Which certificate applies?

| Measurement | Additional structure | Conclusion |
| --- | --- | --- |
| Boundary increment in a rectangular Schwarz sweep | Exact harmonic solves, geometric contraction $q<1$ in the stated supremum norm | [`DDM.Stopping.certificate`](../../DDM/Stopping.lean#L34) includes $1/(1-q)$. [`DDM.Thin.false_stop`](../../DDM/Thin.lean#L89) makes an arbitrarily small update compatible with order-one error at a prescribed round as the overlap shrinks. |
| Restricted Krylov residual | Intertwining and an orthogonal split into observed and omitted rows | [`DDM.TraceMetric.transfer`](../../Supplements/Atlas/TraceMetric.lean#L99) tests whether a full minimizer also gives near-minimal reduced residual. This is a comparison of objectives. |
| Two displacement mismatches | One-dimensional constant stencil and affine patch reconstruction | [`DDM.TraceRecovery.exact_error`](../../Supplements/Atlas/TraceRecovery.lean#L113) gives exact squared nodal error, even with distributed forcing. |
| The same check on an independently supplied field | An extra measurement of the interior inconsistency | [`DDM.TraceRecovery.field_bound`](../../Supplements/Atlas/TraceRecovery.lean#L152) bounds the field. [`DDM.TraceRecovery.invisible`](../../Supplements/Atlas/TraceRecovery.lean#L165) gives a unit error with zero restricted residual. |
| Accumulated error over a sequence of local solves | A uniform bound on the inexact ordered decomposition cost | [`DDM.VariableSweep.limit_iff`](../../Supplements/Atlas/VariableSweep.lean#L54) requires the transported per-sweep defect to vanish for convergence to zero. |
| Local accuracy of a learned update | A uniform local accuracy bound alone permits oscillation | [`DDM.LearnedCycle.witness`](../../Supplements/SolverBridge/LearnedCycle.lean#L100) constructs a continuous approximation with a bounded non-Cauchy trajectory. |
| Interface update plus constitutive inconsistency | Finite-dimensional harmonic model, positivity, admissibility, relative defect and relaxation hypotheses | [`DDM.ReactionGuard.reliable`](../../Supplements/Reactions/README.md#L814) and [`DDM.FieldStop.closed_loop`](../../Supplements/Reactions/README.md#L1011) give a different certificate with a stopping guarantee. |

### Direct proof dependencies of the reconstruction result

Every arrow below points from a theorem to a proof that directly uses it. The diagram displays every such edge among the twelve selected declarations. Sources are `KrylovTrace.Family.squares`, `OverlapMap` for `geometry`, `pos` and `intertwine`, and `TraceRecovery` for the remaining eight. Definitions, generated lemmas and other constants are available in the [full dependency table](../Atlas/dependencies.csv).

```mermaid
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
```

The [checker](check.py) regenerates this diagram from Lean body references and checks the numerical table and source links. This diagram belongs to the one-dimensional model. The fixed-grid neural experiment above uses the separate Schur energy theorem.

## Reproduction and scope

From the repository root, use Python 3.12 or 3.13.

```sh
python -m pip install -r Experiments/requirements.txt
python Supplements/Stopping/study.py
python Supplements/Stopping/check.py
```

`study.py` trains all ten models. Use `--write` only to regenerate the [CSV](runs.csv). The reference package is NumPy 2.3.5. Seed 617 is also checked against the existing [stored histories](../../Experiments/trace_results.json). The script compares branch counts and crossing indices exactly. Numerical columns use the existing relative and absolute comparison tolerances $2\times10^{-4}$ and $10^{-11}$.

Seeds 617 through 626 change the generated examples, initialization and training batches. Each fit uses 1,536 training and 512 held-out inputs. The CSV repeats a fit's test error across its four rows. Diagnostic columns specific to the raw model are blank for the other methods. Mesh, coefficients, load, architecture and optimizer settings stay fixed. Ranges describe the observed fits. They are neither confidence intervals nor bounds for new loads.

The [comparison with the two FE–NO papers](Readings.md#what-changes-at-the-learned-interface) explains the differences in exchanged variables and norms. This example evaluates a directly learned reaction. The mechanics study computes a traction from a relaxed stress. Extending the certificate requires a common work pairing, a lower stability bound and a separate check on the local fields.
