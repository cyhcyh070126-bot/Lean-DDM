# A guide to the domain decomposition results

## From a trace error to a physical correction

[Weak assembly](../References/Interfaces/Coupling/Shear.md) determines how a field error enters the reaction. [Local estimates](../References/Interfaces/Coupling/Bounds.md) then separate unavoidable bias from the error of an unfinished solve. To bracket the allowed force fraction, first check [order of the path](../References/Interfaces/Coupling/Path.md). To recover an accurate field, [correct the full residual](../References/Interfaces/Coupling/Correction.md) or [refresh the physical reaction](../References/Interfaces/Coupling/Restart.md). The current enclosures treat the load and material state as fixed during iteration. A load path with evolving history would need a state error estimate across increments.

## From interface measurements to a bound on one step

The [changing-reaction calculation](../References/Interfaces/Exchange.md) continues the fixed-matrix analysis through sharp products and optimal constant relaxation. The [weighted reduction](../References/Interfaces/Spectral.md#weighted-measurements-in-higher-dimensions) leads to the [probe allocation problem](../References/Interfaces/Allocation.md). With unequal weights, transposition can violate the budget. [Reflection and a common quadratic energy](../References/Interfaces/Switching.md) give lower and upper bounds on the weight needed to retain the fixed sign-reversal threshold. The [finite-product characterization](../References/Interfaces/Coupling/Weights.md) identifies the exact critical multiplier. At shift two an invariant region gives a strictly smaller sufficient weight than the least common axial quadratic form. For a general shift, a finite expression for the multiplier would require further control of product lengths.

[Finite schedules](../References/Interfaces/Vary.md) allow the controller to see each matrix before choosing its relaxation. The product formula relies on independent stage budgets. A shared total budget would require an allocation across stages. For [redundant probes](../References/Interfaces/Frame.md), the one-loss thresholds apply to tight frames. Two losses introduce the angle between the affected probes, which the largest individual squared length cannot determine.

Start with [simultaneous tests](../References/Interfaces/BlockTests.md) and keep the fitted residual fixed across the columns of a measured block. Loss of part of a column leads to the [trace and directional scores](../References/Interfaces/ProbeDesign.md). The [corner count](../References/Interfaces/Corners.md) measures how often the marginal cost of the directional guarantee changes discontinuously. The [reaction estimate](../References/Interfaces/LinearStep.md) uses that guarantee directly in an interface iteration.

The [reciprocal case](../References/Interfaces/LinearStep.md#positive-semidefinite-reactions) adds a stiffness constraint with scalar nominal maps. The [planar threshold](../References/Interfaces/Oblique.md) retains nonnegative work but drops reciprocity. Its proof separates the two column lengths, then constructs a unit input on which the bound is attained. A higher-dimensional extension would need to justify reduction to a plane under a general measurement covariance. The [nested criterion](../References/Interfaces/NestedErrors.md) treats separately perturbed calls. Two extensions would be noncommuting stiffnesses and simultaneous losses beyond the present budget.

## Interface weights and coarse constraints

The [real block test](../References/Interfaces/BlockTests.md) exhibits a family in which an optimal test needs as many vectors as the dimension of the input. For an interface operator with a smaller active eigenspace, the corresponding question is the least rank of an optimal second moment. One approach is to impose the active weight constraints on that eigenspace and compare the resulting ranks with the [two-jump example](../References/Interfaces/Phases.md#two-jumps-with-common-weights).

At positive tilt the [reference curvature](../References/Interfaces/Phases.md#sharp-curvature-at-the-reference-stiffness) follows from a direction that changes with the offset. Extending the estimate to other stiffnesses requires checking the sign of the cubic remainder. The negative-tilt proof uses contact at a positive displacement instead.

The [two-subdomain spectral reduction](../References/Interfaces/Contrast.md) now identifies both the optimal scalar and the loss of discarding the dual–primal couplings. Two directions follow from this comparison. On geometric meshes, one needs trace estimates controlling the coupling blocks or a mesh family realizing a large loss. With several independent weights, stationarity becomes a system of equations. The intermediate value proof for a single active direction uses one parameter. The [two-weight example](../References/Interfaces/Contrast.md#two-diagonal-weights) requires two real directions. The next issue is how many directions suffice for a larger correction space and whether that number is sharp for geometric meshes.

The [variable primal stiffness](../References/Interfaces/Phases.md) calculation keeps the off-diagonal entries fixed and varies the common primal diagonal. The two critical widths, the worst ratio and the mixed optimal test are explicit. Varying the dual off-diagonal entries independently would remove the exchange symmetry. The next question is whether the worst-case ratio and the minimum number of test directions can then be bounded in terms of the restricted blocks. For more than two dual coordinates the ranks of optimal jump moments give a way to pose the question without choosing test directions in advance.

The [scope tables](Coverage.md) associate each estimate with the assumptions on the subdomain solves. The [proof graph](Foundations.md) follows dependencies between declarations. The sections below connect these two views.

## From local equilibrium to an interface equation

Static condensation eliminates the interior variables of each subdomain. The remaining equation balances interface reactions. In the [two-square example](../References/Interfaces/Mesh.md#assembly-of-the-common-edge), the two discretizations agree by reflection. The local Schur forms are scalar multiples of a common positive definite form. This permits an exact comparison between a fully assembled solve and a solve with only the corner values identified.

## Spectral estimates

The [left-inverse bound](../References/Interfaces/DualPrimal.lean#L154) estimates the preconditioned eigenvalues through an energy projection. The [multiplicity comparison](../References/Interfaces/README.md) identifies the role of the multiplier dimension in the algebra of [Mandel and Sousedík, Lemmas 4.1–4.2](https://arxiv.org/pdf/0708.4031v1#page=6). The [vertex calculation](../References/Interfaces/Mesh.md#spectrum-and-refinement) resolves the two invariant spaces directly. With two shared endpoint values, refinement increases the dimension of the local space and preserves the scalar factor acting on it.

## Overlap and reconstruction

The [Schwarz estimates](../README.md#schwarz-iteration-and-interface-error-estimates) distinguish trace error from error inside the subdomains. In a parallel update, the point at which the local solutions are joined matters. The [chain calculation](../References/Columns/ColumnCut.lean#L714) uses cumulative resistance. The [row-dependent construction](../References/Columns/Corridor.md) imposes a bound on how far the joining point can move between consecutive rows. These choices affect the reconstructed field at a fixed iteration count.

## Reaction measurements

Given a trial trace, the [single-query analysis](../Supplements/Probes/README.md#one-auxiliary-solve) uses one response and a comparison operator. The [adaptive analysis](../Supplements/Probes/Adaptive.md) describes the information supplied by a sequence of queries. In the [Poisson experiment](../README.md#learned-and-exact-reactions-on-the-same-mesh), measuring the FE reaction distinguishes a small update from a small equilibrium defect.

## Evidence

The [theorem register](THEOREMS.md) points to statements and executable checks. The [literature survey](LiteratureSurvey.md) distinguishes primary mathematical statements from numerical protocols. The [figure book](FigureBook.pdf) links each plate to its source and study. The [research log](PROGRESS.md) records dated results and the [verification guide](../Verification/README.md) lists the commands used to reproduce them.
