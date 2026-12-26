# Mathematical blueprints

[Scalar BDDC averaging](Contrast.md) derives the spectral reduction, the stationary jump and two examples of hidden primal coupling. The [source comparison](../../References/Interfaces/ScalingSources.md) separates the abstract precedents from the scalar information problem.

The [theorem index](../../References/ClassicIndex.md) links each statement to its Lean hypotheses. The [verification map](../../Verification/formalization.json) groups the classical results by source. We abbreviate domain decomposition methods as DDM, Dirichlet–Neumann as D–N and neural operator as NO.

[From published formulas to the interface proofs](Origins.md) compares the two relaxation conventions, the scalar mode optimum and the Robin symbol. It traces the proof steps for 76 core lemmas, including exact examples and a residual test.

The [derivation for partial observations](../../References/Interfaces/ProbeDesign.md) starts with a trace-constrained fit. The [supporting-line argument](../../References/Interfaces/Corners.md#from-a-supporting-line-to-a-multiplier) gives the converse needed to count corners. An [independent rank-one construction](../../References/Interfaces/LinearStep.md#a-necessary-and-sufficient-test) proves sharpness for linear interface steps.

## Classical problems

1. [Interval solvers, transmission and orthogonal projections](Classic.md). Compare a sequential sweep with two parallel exchanges. Follow the projected error when the subspaces need only span a dense sum.
2. [Rectangular Dirichlet data](Rectangle.md). Construct harmonic subproblems, estimate both fields, test a stopping rule and derive an iteration criterion as overlap vanishes.
3. [Two adjoining materials](Layers.md). Use flux balance to determine the trace and derive the exact relaxation interval for two independent source terms.
4. [Statement audit](ResearchAudit.md). Inspect quantifiers, source correspondence and dependencies for individual results.
5. [Extensions of the classical arguments](ClassicalExtensions.md). Inspect bounded splittings, cyclic convergence, harmonic limits, finite observations and material bounds.
6. [Exact Xu–Zikatanov formula](XZ.md). Derive the optimal splitting cost and compare density with full span.
7. [Matrix relaxation](SharpDN.md). Follow an extremal mode to the sharp convergence interval and test the choice of norm.
8. [Slow convergence](Slow.md). Construct one starting vector above any prescribed null sequence and a concrete pair in a sequence space.
9. [A failed decomposition](Obstruction.md). Test a published counterexample and the effect of all preceding inner-product thresholds.

## Algebra and approximate solves

1. [Condensation and transmission](Derivation.md) derives the Schur system from the block equations and explains why a stationary update can violate balance.
2. [Projections, modes and multisecants](Extensions.md) and [finite subspaces](Many.md) distinguish geometric convergence estimates from qualitative limits.
3. [Matrix energy](MatrixEnergy.md), [cached reactions](Refresh.md) and [derivative bounds](Sensitivity.md) state the assumptions needed for different safeguards.
4. [Reproducible experiments](../../Experiments/README.md) test exact rational examples and a trained fixed-grid operator separately.

## Files used by the explorer

[Modules](modules.json) supply titles and entry points. [Review notes](review.json) attach individual formulae and proof ideas. [Sources](sources.json) record correspondence with a publication or library lemma. [Classical groups](classic.json) organize statements by question. [Concepts](concepts.json) encode suggested reading order. Only the [kernel export](../../Verification/kernel.json) determines formal dependencies.
