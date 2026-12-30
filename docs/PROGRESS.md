# Lean-DDM research log

## 2026-12-30 · A loaded interface in antiplane shear

[Source revision](https://github.com/cyhcyh070126-bot/Lean-DDM/commit/e9a5b14dc68f630b9f7c45a24cf635840bbefd53) connects [virtual work and assembly](Mechanics.md) to the condensed reaction and the choice of the Neumann subdomain. The [element calculation](../References/Elasticity.md) uses a conforming eight-triangle mesh. The force on the shared edge is integrated against both nodal shapes. Reversing the internal layers preserves the constant mode but changes the stiffness seen by a displacement difference. At a stiffness contrast of five and relaxation of one half, that mode alternates and grows in one orientation and decays in the other.

The sixteen [mechanics files](../References/check_elasticity.py) passed Lean compilation and independent replay. Their 120 theorem statements are indexed in the [proof inventory](../References/ProofIndex.md). The [rational calculation](../References/strip_test.py) evaluates the forces on both sides and checks the two exact iterates independently of floating point plotting. The receiver test for two positive definite interface forms does not require the two matrices to commute. The contrast formula uses the stated strip geometry.

## 2026-12-27 · Ranking two subdomain responses

[Source revision](https://github.com/cyhcyh070126-bot/Lean-DDM/commit/174902934d35b303ff1e39ecc2d7b4d58d508ca7) adds 18 [theorems](../References/Interfaces/ForceProofs.md#comparing-independently-fitted-interface-maps). The proof compares the smallest admissible error for one map with the largest for the other. The two endpoints are attained, including at zero offset and when the ball truncates the upper bound. [Plate 142](../References/Interfaces/Coupling/Comparison.md) illustrates a reversal of the ranking by offset alone.

The chapter compiled with warnings as errors and passed independent replay. Its 3,919 declarations include 1,821 named theorems with 2,940 direct references between them. The comparison assumes uniform response bounds on a common ball. The scalar calibration uses rational arithmetic and requires no learned weights.

## 2026-12-27 · Equilibrium error, correction and measurement weights

The [Lean sources](https://github.com/cyhcyh070126-bot/Lean-DDM/commit/7fe94e995aced78ab7184e3744ffc35f4767b633) extend the weighted-product analysis and the nonlinear reaction estimates. The two declaration exports contain 3,616 declarations in [DualPrimal](../References/Interfaces/spectral_graph.csv) and 3,894 in [ForceLoop](../References/Interfaces/force_graph.csv). The named theorem counts are 1,735 and 1,803. Replay checked 3,301 and 2,918 direct theorem references respectively. The axiom checks use only propositional extensionality, classical choice and quotient soundness. [Proof paths](Foundations.md) connect the results to their hypotheses.

The [switching threshold](../References/Interfaces/Coupling/Weights.md) separates the critical weight from a common quadratic bound. The [force path](../References/Interfaces/Coupling/Path.md) gives a sharp test for a monotone displacement error over a class of contractions. A [restart](../References/Interfaces/Coupling/Restart.md) can use a measured physical reaction without requiring an exact learned solve.

The [shear tests](../References/Interfaces/Coupling/Data.md) compare 12 fitted maps at five loads each. Six problems exclude simultaneous acceptance at the prescribed tolerances. One physical correction meets the trace and field targets in all 180 returns tested. The [bar](../References/Interfaces/Coupling/Bar.md) isolates errors in force and tangent. [Plates 116–141](FIGURES.md) and [source comparisons](../References/Interfaces/Coupling/Reading.md) document the experiments and their relation to earlier work.

The numerical bounds concern specified meshes, fixed loads and stored maps. Extending the results to changing constitutive histories requires a bound on state transfer between load steps.

## 2026-12-26 · Weighted products and partial loss

The [source revision](https://github.com/cyhcyh070126-bot/Lean-DDM/commit/8223e68c0c8be84f0073d0a8a062d49500f7610a) adds 62 theorems. The interface replay checked 3,001 declarations, including 1,445 named theorems, and found 2,725 direct theorem references. The theorem audit used only propositional extensionality, classical choice and quotient soundness. [Paths 89–99](Foundations.md) follow the proof terms.

[Reflected pairs and changes of metric](../References/Interfaces/Switching.md) distinguish fixed-matrix stability, a finite product estimate and uniform geometric decay. [Feedback](../References/Interfaces/Vary.md) permits a response to the current matrix and gives a sharp quadratic penalty. [Redundant tests](../References/Interfaces/Frame.md) reduce a single damaged measurement to two weights. [Plates 113–115](FIGURES.md) use the same parameters as the worked examples. Intermediate anisotropy, a total budget shared across exchanges and simultaneous probe losses lead to distinct problems.

## 2026-12-26 · Repeated exchanges and optimal measurements

An [alternating pair](../References/Interfaces/Exchange.md) attains the largest norm ratio at every finite horizon. At quarter relaxation the critical squared budget is 12 for varying reactions and 16 for spectral failure of a fixed reaction. The least possible worst gain at budget 12 is about 0.92665. A [reduction to two measured directions](../References/Interfaces/Spectral.md#weighted-measurements-in-higher-dimensions) gives the weighted one-step and spectral thresholds for every real finite-dimensional inner product space of dimension at least two.

For a square block of probes subject to a [single partial loss](../References/Interfaces/Allocation.md), the optimal Gram matrix under the stated bounds is diagonal. A unique crossing gives the maximum contraction margin. Requiring a larger spectral margin gives a strictly decreasing, strictly concave frontier. At the midpoint of the six-probe test the excess above the chord is approximately $9.062\times10^{-10}$. The [figure index](FIGURES.md) lists the five tests as plates 108–112.

The [Lean revision](https://github.com/cyhcyh070126-bot/Lean-DDM/commit/fd027c25d71c1506a7bfa937f398882f05dbba0c) adds 117 named results. Compilation and kernel replay covered 2,883 declarations in the interface module, with 1,383 named theorems and 2,620 direct uses between them. The axiom export contains only subsets of `propext`, `Classical.choice` and `Quot.sound`. Reading paths 79–88 follow the proof terms. The [literature comparison](../References/Interfaces/ScalingSources.md#switching-and-optimal-relaxation) separates the classical transpose argument from evaluation of the constrained gain. The [additional sources](../References/Interfaces/ScalingSources.md#partial-attenuation-and-switched-products) distinguish complete erasure, attenuation and arbitrary switching.

## 2026-12-26 · Relaxation and least-norm reactions

For a fixed real two-dimensional step with nonnegative reaction work and an unchanged fixed point, [the measurement budget](../References/Interfaces/Spectral.md) controls two different quantities. The one-step threshold lies strictly below the spectral threshold for every relaxation between zero and one half. At one half the thresholds coincide. The spectral calculation gives two strict inequalities for selecting a relaxation. With cost four the limits are one quarter for equal weights and one third at second weight 25. [Plates 104, 105 and 107](FIGURES.md) show both thresholds, matrix powers and the admissible relaxation range.

A [one-column interpolation problem](../References/Interfaces/Completion.md) checks the value of the minimum in two editions of the same study. For the column $(1,3)^\top$, the squared minimum is 12 over both real and complex completions. The cited expression gives 19. A cubic equation determines the unique minimizer for every real first column with a positive leading entry. The real result agrees with the later Procrustes analysis of Gillis and Sicilia. [Plate 106](../References/Interfaces/completion.svg) shows the common tangent and the exact cost difference.

The [Lean revision](https://github.com/cyhcyh070126-bot/Lean-DDM/commit/728a248) adds 45 named theorems and lemmas to the interface file. Kernel replay covered 2,700 declarations including 1,266 named theorems with 2,413 direct references among them. Paths 74–78 follow five chains of proof terms. The [comparison table](../References/Interfaces/ScalingSources.md) covers 176 passages in 116 PDF editions. A next question is whether an orthogonal compression onto a plane retains a failing direction for a general probe covariance in higher dimensions.

## 2026-12-26 · Nonnegative work without reciprocity

For a planar step with a common fixed point, [the weighted threshold](../References/Interfaces/Oblique.md) follows from two column lengths and a scalar tangent bound. A constructed unit vector attains the boundary. At weight 25 the least squared cost lies strictly between 15.45988830143 and 15.45988830144. [Plate 103](../References/Interfaces/oblique.svg) compares the threshold with a discrepancy confined to the first coordinate. The single-step comparison concerns a singular value. A four-step calculation distinguishes that event from asymptotic instability.

At revision `a38350e` this increment added 21 named theorems to the [interface file](../References/Interfaces/Proofs.md). The kernel replay gave 1,221 named theorems, 2,648 declarations and 2,354 direct references between those theorems. Paths 72–73 follow the construction and lower bound. The [source comparisons](../References/Interfaces/ScalingSources.md#a-planar-step-without-reciprocity) place the problem alongside matrix fitting, structured perturbations and the classical distance to a hyperbola. A natural extension would replace the two prescribed probes by an arbitrary observation covariance.

## 2026-12-26 · Loss of a displacement test and the interface error

For a fixed total probe energy, [partial attenuation](../References/Interfaces/ProbeDesign.md) leads to two criteria. One measures the least squared loss of a symmetric trace-constrained fit. The other measures the least squared response to a unit displacement. The formal reduction optimizes the former at any feasible lower bound on the latter and identifies all optimal designs. Two clipping levels and a floor determine the scales. An interval of multipliers can describe one optimal allocation.

The [finite test](../References/Interfaces/Corners.md#the-finite-test) locates every interior corner. The sharp upper bound is the dimension minus one, independent of the number of probes. Three smooth changes of formula and five corners in six dimensions give contrasting examples. The [linear step](../References/Interfaces/LinearStep.md) makes the directional criterion necessary and sufficient for a uniform matrix bound, with an explicit rank-one discrepancy attaining equality.

For symmetric positive semidefinite trial reactions, [endpoint tests](../References/Interfaces/LinearStep.md#positive-semidefinite-reactions) give the minimax gain. At fixed relaxation the best trace score among minimizers [jumps at the first threshold](../References/Interfaces/LinearStep.md#optimal-trace-score-at-the-minimax-gain). A strictly positive nonsymmetric example violates the plateau bound. In a [nested reaction solve](../References/Interfaces/NestedErrors.md) a signed cancellation disproves a pointwise necessity implication in Birken’s preprint v2. Opposite outer errors in two convergent trajectories restore necessity under a uniform inverse estimate.

At revision `fae1ca3`, the interface file had gained 545 named theorems for a total of 1,200. The strict Lean run reports the axioms of every named theorem. The kernel replay and the body export give 2,331 direct references between named theorems. The [71 reading routes](Foundations.md) include 16 new paths. [Source comparisons](../References/Interfaces/ScalingSources.md#probe-design-under-partial-loss) separate these calculations from frame erasure, resource allocation, sensitivity analysis, Richardson balancing and inexact iterations. [Interface pages 22–31](../References/Interfaces/scaling.pdf?raw=1) correspond to plates 93–102 of the book. The linear reaction examples use analytic matrices.

A further question is how much of the scalar endpoint calculation survives with noncommuting positive definite stiffness matrices. A second question concerns perturbations that change the load as well as the interface operator. Both alter the present hypotheses.

## 2026-12-26 · Sharp curvature and the number of simultaneous tests

The [reference stiffness](../References/Interfaces/Phases.md#sharp-curvature-at-the-reference-stiffness) gives positive tilt. A moving test direction improves the lower bound for the quadratic coefficient from $7/69$ to $5075/36501$ when $h>1/8$. A tangent ray rules out any larger coefficient with the linear term held at $7/23$. Equality in the new estimate occurs only at zero displacement.

In [real matrix approximation](../References/Interfaces/BlockTests.md) take the identity as target and the symmetric traceless matrices as the approximation space. The fixed value is one. The fitted value is zero for every positive block count below the input dimension and one at full dimension. These calculations give counterexamples to the real-matrix statements of Conjecture 23 and Theorem 24 in the [journal edition](../References/Interfaces/ScalingSources.md#two-real-tests-in-matrix-approximation). The planar generators were published in 2010. The three-dimensional proof works directly with real symmetric residuals of trace three. A separate rank argument in the text explains the failure of a two-point representation. No priority claim is made.

Lean 4.36.0 and `leanchecker` accepted the [32 additional theorems](../References/Interfaces/Proofs.md). The declaration audit allows only `propext`, `Classical.choice` and `Quot.sound`. The interface export has 655 named theorems in 1,433 declarations, 8,290 internal references and 1,281 direct uses between named theorems. The [joint graph](../Visualization/README.md) contains 218 modules, 7,282 declarations, 32,415 direct references and 3,242 source locations. The [55 routes](Foundations.md) use 196 consecutive pairs from proof terms. The [source register](../References/Interfaces/ScalingSources.md) covers 93 passages in 69 PDF editions. [Plates 91 and 92](FIGURES.md) add 873 rows, including the one-sided limit and the coordinate tests. A remaining question is which dimensions of the active eigenspace force a given minimum number of real interface tests.

## 2026-12-26 · Primal stiffness, mixed jump tests and optimal weights (revision 632eee0)

The [two-trace family](../References/Interfaces/Phases.md) varies the common primal diagonal and keeps the two dual blocks fixed. Eliminating the shared value gives two explicit half-width thresholds. The largest ratio of the fixed to the fitted value is $8-4\sqrt{3}$. The same stiffness and widths maximize the difference in physical units. A [family of paths](../References/Interfaces/Phases.md#a-discontinuous-choice-of-direction) realizes every interior component ratio as the unique maximum before the common tie. The scaled approach rate determines the limiting ratio whenever the rate converges.

The [mixed test](../References/Interfaces/Phases.md#two-jumps-with-common-weights) uses at most two real jump directions. A rank-one optimum exists precisely when the two orders of optimization agree. At the reference stiffness and half-width $1/4$, the aligned probability $13/20$ recovers $7/4$. The sharp [linear growth coefficient](../References/Interfaces/Phases.md#sensitivity-of-a-fixed-operator) controls error in the weights. A finite contact realizes the sharp second coefficient on the negative-tilt branch.

Lean 4.36.0 compiled [174 further theorems](../References/Interfaces/Proofs.md). Independent kernel replay accepted the file. The audit of every declaration allows only `propext`, `Classical.choice` and `Quot.sound`. At that revision the interface file had 623 named theorems in 1,374 declarations with 8,103 internal references and 1,241 direct links between named theorems. The [combined graph](../Visualization/README.md) contains 7,223 declarations, 32,228 direct references, 218 modules and 3,210 source positions. The [50 routes](Foundations.md) use 184 consecutive pairs checked against proof terms.

[Plates 85–90](FIGURES.md) add six tables with 2,263 rows. The [figure audit](FigureAudit.md) describes the matrix, direction, probability and displacement checks. That edition of the BDDC volume had nineteen plates. Its [source register](../References/Interfaces/ScalingSources.md) identifies 88 passages across 66 PDF editions. The [next question](ROADMAP.md#interface-weights-and-coarse-constraints) concerns the effect of breaking the exchange symmetry. The current comparison holds for the specified trace family.

## 2026-12-26 · Two bounded weights and the location of the worst jump

The [two-subdomain example](../References/Interfaces/Bounded.md) now includes the actual partially constrained operator. At a half-width of $1/8$ the fixed and fitted extrema still agree. At $4/17$ the difference reaches $7/68$. Comparing the two fits on the same jump gives a separate supremum of $7/17$ from $1/17$ onward. Each fixed direction eventually attains zero excess.

In the [rescaled coordinate](../References/Interfaces/Bounded.md#peak-location-at-finite-width), the unique maximum of the scaled error approaches one third from below. Its first two displacement coefficients are $25/816$ and $49771/5992704$. A polynomial factorization proves strict global optimality over the full interval for every $h\ge1$. The [comparison with earlier work](../References/Interfaces/ScalingSources.md) distinguishes jump-dependent choices, operator approximation and scalar regularization. The register now contains 76 page locations in 60 source editions. These calculations concern the specified pair of matrices.

Lean 4.36.0 and independent kernel replay accepted [152 additional named theorems](../References/Interfaces/Proofs.md) in two increments. The module contains 449 named theorems, 1,069 declarations, 6,170 distinct internal references and 882 direct references among named theorems. The audit checks every declaration against `propext`, `Classical.choice` and `Quot.sound`. The [combined graph](../Visualization/README.md) contains 6,918 declarations, 30,295 distinct references and 3,036 source positions. Its 41 reading paths follow 153 consecutive proof-body references.

[Plates 81–84](FIGURES.md) cover the two thresholds, a nonattained supremum, the shrinking interval near an axis and the moving maximum. The experiments compare 1,089 half-widths for the two orders of optimization, 546 samples per excess curve, 601 rescaled coordinates and 513 finite-width peaks. The 13-page [vector set](../References/Interfaces/scaling.pdf?raw=1) is checked against 17,090 plotted samples. The next comparison varies the dual coupling while preserving the primal constraint.

## 2026-12-25 · Scalar and matrix averaging with hidden couplings

The [interface file](../References/Interfaces/Proofs.md) now contains 297 named theorems, 790 declarations and 546 direct proof references among the named theorems. The 227 additional theorems include sharp trianglewise comparison, optimal scalar averaging on real finite-dimensional trace spaces, a stationary maximizing direction and a [lower bound for any scalar rule on four diagonal blocks](../References/Interfaces/DualPrimal.lean#L2934). The graph has 6,639 declarations, 28,472 distinct direct references and 2,884 source positions. Twelve new routes bring the total to 34.

Lean 4.36.0 compiled the complete interface file with warnings as errors. Independent kernel replay accepted the module. The export checks each axiom set against `propext`, `Classical.choice` and `Quot.sound`. Rebuilding the 52 core modules reproduced the kernel register. The [two-grid and network study](../References/Interfaces/Contrast.md) compares the complete auxiliary solve with the jump spectrum. It includes two exact three-interval calculations. [Plates 72–80](../References/Interfaces/scaling.pdf?raw=1) use those tests and the parameter families.

The [matrix benchmark](../References/Interfaces/Contrast.md#matrix-weights-on-the-same-data) gives the same sharp factor even when an informed competitor can choose any linear correction on the jump space. A single matrix formed from the two dual blocks attains the optimum on both networks. The comparison was checked at 81 coupling shares and on 64 noncommuting pairs with 192 trial corrections.

The [independent coupling calculation](../References/Interfaces/Contrast.md#independent-links) separates the effect of missing data from the restriction to a scalar. The two-branch model gives a closed form for the unique optimum. The experiment compares it with the assembled spectrum for 1,681 pairs of link strengths. The constant ratio for equal weights extends to every SPD completion of the two crossed dual blocks.

The [two-weight example](../References/Interfaces/Contrast.md#two-diagonal-weights) proves that a single real jump cannot in general identify the best diagonal correction. Lean checks positive definiteness, elimination, the unique minimum $7/4$ and the reverse value $28/17$. A three-coordinate matrix computation checks the fixed-pair quotient against assembled spectra. The [direction plot](../References/Interfaces/gap.svg) separates the true values on the axes from the limiting values.

The [figure check](../References/Interfaces/check_scaling.py) matched 5,602 curve samples, 64 matrix cells, 36 mesh cells and 3,362 heatmap cells across the nine vector plates. The graph has 34 reading paths with 119 direct proof-body references along the paths. Browser tests at 390 and 1,280 pixels located the minimax theorem, the common matrix example and the closed form for independent links.

The [literature comparison](../References/Interfaces/ScalingSources.md) links 52 locations in 45 PDFs. The preprint register adds 31 records. The next questions concern geometric realizations of the two trace examples and bounds on the number of tests for more than two weights.

## 2026-12-24 · A mesh family for vertex BDDC

The [two-square calculation](../References/Interfaces/Mesh.md) gives the local stiffness form, the energy-minimizing trace lift and the two endpoint functions. The [preconditioned operator](../References/Interfaces/DualPrimal.lean#L862) preserves their span pointwise. Its action on the complementary space is scalar and independent of the number of intervals along the interface.

The interface chapter adds 38 named results. Its 70 theorem statements passed independent kernel replay. The full graph contains 6,017 declarations and 24,774 direct references in 218 modules. The [matrix study](../References/Interfaces/mesh.py) compares 101 spectral calculations with the formula and follows a prescribed trace through one application. [Figures 67–71](../References/Interfaces/mesh.pdf?raw=1) show the mesh, basis functions, spectrum, reconstructed trace and signed error. The [weight comparison](../References/Interfaces/Mesh.md#weight-resolution-and-nodal-error) separates the minimum over 41 samples from the exact minimum. It uses the same 101 spectral rows and 17 trace values.

## 2026-12-23 · Grounded patches and complementary projections

[ColumnCut](../References/Columns/Proofs.md) now has 71 named Lean results. Eleven new statements connect paths to decreasing ranks, linear invertibility, comparison and the minimax selection of a field after simultaneous solves. The [new interface chapter](../References/Interfaces/Proofs.md) contains 32 named results. In the energy formulation, the two algebraic multiplicities at one differ by the difference in dimensions.

Both modules were compiled with warnings treated as errors and independently replayed. The joint graph has 218 modules, 5,920 declarations and 24,390 direct references. The [numerical record](../References/Interfaces/README.md) distinguishes the exact matrix and stencil checks from the Lean theorems.

## 2026-12-23 · Cut movement between rows

The [reconstruction theorem](../References/Columns/Corridor.md) treats integer cut positions with directed bounds on their differences. It gives the exact minimum, the least minimizing cut, a finite-horizon application to simultaneous updates and a sharp uniform loss bound for inaccurate scores. The [proof index](../References/Columns/Proofs.md) grew from 38 to 60 named results. The independent Lean replay reproduced 186 declarations with 702 distinct direct references in this unit.

The [grid calculation](../References/Columns/movement.csv) compares 120 enclosures against an independent path recurrence at both endpoints. A step of two columns attains the independent-row optimum in the linear example. For the eleven cubic samples the smallest sufficient step ranges from zero to two. These calculations use rational arithmetic outside Lean.

The [stencil check](Coverage.md#grounding-a-discrete-patch) finds 38 pinned vertices on each 108-site active patch and a largest distance of four. The comparison theorem takes a decreasing rank as input. The reachability argument in the review is a mathematical derivation and awaits Lean formalization.

The [source inventory](ModuleIndex.csv) links 217 modules to 5,787 declarations. All 51 core modules were rebuilt, the kernel export matched, and each module passed independent replay. The [coverage review](Coverage.md) records the remaining assumptions. The source inventory uses the stored reports for supplementary units. Counting the records does not constitute a new kernel replay of every supplement.

The [proof graph](../Visualization/README.md) includes the revised references. The [figure index](FIGURES.md) includes the step allowance experiment.

## 2026-12-23 · Figure verification

Across 27 revised SVGs, 85 axis or color bar titles changed. The 869 tick strings and 4,579 plotted path, marker and image records matched the previous exports. The [trace and penalty plates](../References/Figures/README.md#changes-in-scale) retain their original data. No Lean declaration or numerical data table changed.

## 2026-12-23 · Display of the optimal cut criteria

On the GitHub repository page, Chrome showed the TeX source of both optimal cut criteria. GitHub had recognized the formulas but rejected the operator command during rendering. The [uniform and graded formulas](../README.md#optimal-reconstruction-after-two-parallel-updates) now use the same notation for the set of minimizing cuts. After the change, Chrome exposed both cases and the two inequalities as typeset mathematics. The [integer derivation](../References/TwoPass.md#a-direct-integer-formula) specifies the quotient and remainder directly.

The same command occurred in 38 further formulas. The revised chapters use upright function names and characterize least-squares solutions by the attained minimum, which also covers nonunique coefficients. The changes preserve the embedded source code and its line numbers. The [formula check](../Visualization/check_math.cjs) now rejects the command before typesetting. A local MathJax pass and a count of HTML elements alone cannot establish how a browser will display a formula.

The [Newton comparison](../README.md#inexact-interface-solves-and-learned-reactions) now cites [iterates](../References/RestrictedNewton.lean#L56) for the injectivity hypothesis. The specialization [newton_steps](../References/RestrictedNewton.lean#L82) assumes that both derivatives are invertible. The inexact comparison links to the [one-step estimate](../References/NewtonBudget.lean#L17), with the lower bound on the reduced derivative stated explicitly.

## 2026-12-23 · Interface estimates and cited editions

The overview now separates the first pair of parallel updates from later Schwarz sweeps. The numerical section specifies the reference trace, the measured residual and the stopping test for each comparison. The eleven chapters that contain Lean source retain their code and line numbers. Both graph viewers resolve all 2,554 source locations against the [same revision](../Visualization/source-revision.json). The numerical data and formal statements are unchanged.

The 550 registered DOIs matched the recorded metadata. A separate comparison covered the additional BibTeX entry for Dembo, Eisenstat and Steihaug. The [preprint index](../References/preprints.csv) records the versions available for 131 arXiv papers. Across seven inventories the [retrieval record](../References/retrieval.csv) identifies 121 distinct files. Of these, 113 matched the original hashes, six were unavailable at the recorded address and two differed. The [edition notes](LiteratureSurvey.md#editions-and-online-access) identify alternative sources and the passages checked in the changed files. For the relaxation parameter, the notes distinguish the author order in the Dubois and Gander manuscript from that of the 2015 journal article. Future comparisons should establish the correspondence of the remaining manuscript and journal page references before changing any locators.

## 2026-12-22 · Audit of proof links and cut selection

- Recompiled [ColumnCut](../References/Columns/ColumnCut.lean) and ran the independent Lean replay. The export still has 128 declarations and 38 named theorems with 52 direct proof references between them. The axiom check found only `propext`, `Classical.choice` and `Quot.sound`. No mathematical statement or proof changed.
- The two graph viewers linked to a revision that predated this module. All 38 of its line links led to a missing file. Both viewers now share a [source revision](../Visualization/source-revision.json). The [Git check](../Visualization/source_revision.py) matches 156 input files against that tree. Injecting a missing file, a different blob and an outdated digest into the checks produced the expected failures.
- Fixed nine truncated statements and three proof fields that included neighboring fields. In Chromium, selecting each of the 2,554 source points in each viewer returned its expected name, excerpt and GitHub line link. The phone canvas now paints the entire last pixel row on reset. The browser test checks opacity as well as the restored image.
- [Exact enumeration](../References/Columns/check_selector.py) compared the resistance bracket with 461,322 candidate gains in 179,604 chain configurations. Two cuts tied in 6,074 configurations. For 242,757 small cost tables, the marked-column rule returned a minimizer and the interval recovered every tie. The numerical checks supplement the [general proofs](../References/Columns/Proofs.md).
- Rechecked the plotted numbers and the six grid plates against the existing experiments. Added verification of the figure book's table of contents, navigation, captions and link destinations to CI. [Publisher corrections](LiteratureSurvey.md#publisher-corrections) cover two damaged titles, two missing chapter years and one author. The [column source comparison](../References/Columns/Sources.md) now renders the section locator correctly.
- The source audit checks addresses, proof exports and selected passages. It does not settle priority or supply a passage-level review of every bibliographic record. The next mathematical check is whether a proposed finite element assembly satisfies the sign and grounding conditions required for monotone local solves.

## 2026-12-22 · Grid results in the full proof graph

- Recompiled and replayed [ColumnCut](../References/Columns/ColumnCut.lean) with Lean 4.36.0. The export matches 128 declarations and 38 named theorems. The axiom audit found only `propext`, `Classical.choice` and `Quot.sound`. No statement or proof changed in this update.
- Included the module as a root in both viewers and every overview. Its 467 internal references comprise 50 type-only, 156 body-only and 261 shared references. The 52 references between named theorems are a subset. There are still 752 directed pairs of distinct modules. The [18 reading routes](Foundations.md) follow 55 direct body references.
- Checked desktop and phone SVGs at all 40 keyframes and the camera at 1,200 angles per layout. Tested all 29 moving targets and the 38 search results for `ColumnCut.` Rebuilt both stills, the vector PDF, the Schwarz diagram, all eleven films and eight loops. The [sweep animation](../Visualization/media/sweeps.gif) reproduced the same bytes from the same 38 snapshots.
- Checked all six [grid plates](../References/Columns/columns.pdf), 120 straight-cut intervals and the rowwise comparison by independent matrix assembly. Existing numerical experiments retain their original data and scope.
- Added [release checks](../Visualization/README.md#refresh-after-a-lean-change) for unrepresented Lean sources, the input manifest, poster and media digests and the book's plate fingerprint. Render with the pinned exports, commit the source figures, then pin and verify the book before publishing both together. New chapter conventions, changed counts and new theory labels still require review.
- The next mathematical questions remain coupled rows, signed transfer and longer horizons.

## 2026-12-22 · Graded chains and nonlinear column cuts

- [Theory and protocol](../References/Columns/ColumnCut.md) and [sources](../References/Columns/Sources.md). The goal is the full retained field after two parallel solves per patch. The exchange columns and subdomain problems are fixed.
- Lean 4.36.0 compiled the [new module](../References/Columns/ColumnCut.lean) with implicit variables disabled and warnings treated as errors. A fresh compilation plus independent replay used `python References/Columns/replay.py` with the pinned imports. The audit allowed only `propext`, `Classical.choice` and `Quot.sound`. The [new graph](../References/Columns/Proofs.md) has 38 named theorems with 52 direct proof references, among 128 exported declarations. At this checkpoint the rotating overview still had 216 modules. The next update integrated these proofs.
- Proved a sharp resistance-coordinate bracket, selection by finite cost tables, an optimal staircase for fixed costs, and nonlinear rectangular cuts. Under sign, rank and load hypotheses, continuous monotone reactions admit unique local solutions. Monotonicity reduces bounded-input error to the two corners. For general signed couplings the exact site suprema may be difficult to compute.
- [Exact residual tests](../References/Columns/verify.py) check 12 cases, 120 straight-cut scores and 10,368 rational inequalities. The selected linear example improves by 15.17% with independent row cuts. The cubic cases have three distinct winning columns. The [figures](../References/Columns/columns.pdf) compare these examples. They also appear as plates 58 to 63 in the [figure book](FigureBook.pdf). An [independent matrix check](../References/Columns/matrix.py) assembles the 135-unknown global matrix, checks every linear gain and recomputes the staircase norm. Witness validation and rendering are outside the Lean kernel.
- The row experiment compares independent choices and prescribed limits on movement between adjacent rows.

## 2026-12-22 · Optimal cut for parallel Poisson updates

- Formalized the [uniform grid result](../References/TwoPass.md#where-to-join-the-reconstructed-fields). The 23 theorems in [OptimalCut](../References/OptimalCut.lean) cover existence of local corrections, reconstruction from the residual, the cubic identity, the exact two-step operator norm and the set of minimizing integer cuts. The [proof plan](Blueprint/OptimalCut.md) separates the model from the finite tests.
- Compiled on Lean 4.36.0 with implicit parameters disabled by default and warnings treated as errors. Replayed the module with `leanchecker` and repeated `python References/check_parallel.py` in an environment with the pinned dependencies. The [export](../References/cut_graph.csv) contains 77 declarations. The axiom check found only `propext`, `Classical.choice` and `Quot.sound`.
- Compared the RAS construction with [Gander, Loisel and Szyld (2012), pp. 656–657](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=5). Their spectral analysis motivates the comparison. The new module treats a different objective, the first pair of updates measured in the induced maximum norm. We make no claim of priority.
- Added [a diagram of 21 direct references](../References/Figures/cut_proof.svg) and checked both crossing positions in the [cut comparison](../References/Figures/cuts.svg). The combined graph now covers 216 modules, 5,601 declarations, 23,197 direct references and 2,516 source points. The new module depends on Mathlib and has no incoming reference from another project module.
- [Direct division](../References/TwoPass.md#a-direct-integer-formula) gives every optimal cut. The [rounding example](../References/TwoPass.md#a-counterexample-to-rounding) exhibits a 20% increase in worst error. Both are worked Lean proofs in Markdown, excluded from the module counts. The [checker](../References/check_cut_example.py) also compares all 715 cuts on 220 grids, with 39 ties and eight strict rounding failures away from half integers. The [figure book](FigureBook.pdf) contains 57 plates and includes the optimal cut proof on plate 14.
- The theorem uses the uniform one-dimensional stencil and exact solves. Variable coefficients and inexact local corrections require new estimates. A useful next test is whether both peak functions stay monotone in a resistance coordinate.

## 2026-12-22 · Cut selection and collected figures

- Derived the [two-step maximum norm and optimal cut](../References/TwoPass.md#where-to-join-the-reconstructed-fields) for the one-dimensional uniform Poisson stencil. Compared squared-update row sums from exact residual solves with all [715 cuts](../References/Figures/cuts.csv). In 60 of 220 endpoint triples the better central cut gives a larger worst-case peak than the optimum. The maximum ratio in this enumeration is 1.8. The formula has a written proof and finite checks. No new Lean theorem or originality claim accompanies it.
- Added [two cut comparisons](../References/Figures/cuts.svg) and verified 4,210 vertices in the nine analytic figure pairs. The math checker flags a TeX row break at a Markdown line ending after a discrepancy in GitHub rendering.
- Collected all [56 static plates](FigureBook.pdf) in eight sections, including the single-graph still, the historical import map and separate views of the same tube experiment. The book has a linked contents page and 112 source links. The [figure index](FIGURES.md) gives the reproduction steps. The rotations and movies remain separate.

## 2026-12-22 · Combined proof graph and retained fields

- Integrated the 260 companion declarations and 767 eligible references. The [graph](../Visualization/README.md) now contains 215 modules with 21 roots, 5,524 declarations, 22,944 references and 2,493 source points. The 26 labels include four explicit companion examples. Six new roots have no incoming reference from a different project module. The four references to an unindexed generated equation and one recursive self-reference remain traceable in the original export.
- Extended the [proof guide](Foundations.md) to 13 paths and 40 direct body references. The single-graph viewer filters the 144 companion results and links inputs and users. Both viewers link to the source revision containing the companion files.
- Rebuilt the graph stills, SVG rotations, vector PDF, alternate views, offline pages and all 19 animations. Tested both screen layouts and checked all source positions. The P1 field animation uses the original 38 field pairs at higher display resolution.
- The [retained field comparison](../References/Figures/README.md#from-the-exchanged-traces-to-the-whole-field) uses analytic reconstruction and independent local Green functions. The 12-interval figure illustrates the written result. The four-site assembly retains its separate Lean proof.
- These changes affect presentation and verification. The formal statements and training data are unchanged.

## 2026-12-22 · Evidence for individual theorems and the unit of iteration

- Assigned each of the [144 companion theorems](../References/ProofIndex.md) one role in 46 groups. Sixteen PDF editions and the four-piece Schur model provide the comparison points. The checks enforce coverage, uniqueness, page ranges and correspondence with the source module. The interpretation is a human-readable comparison, outside Lean.
- Compared the even iterates of Gander (2006), (2.7)–(2.8), with the [sequential and parallel Poisson recurrences](../References/TwoPass.md#count-the-solves-before-comparing-rates). Related the two retained traces to the full finite-difference matrix for an arbitrary admissible cut.
- Ran exact elimination on all 6,578 columns across 715 configurations. The generic grid argument is written mathematics. The four-site assembly and the continuous trace recurrences have separate Lean proofs. No new Lean declarations in this documentation and testing pass.
- The homogeneous identity uses a uniform grid and fixed coefficients.

## 2026-12-22 · Proof index and analytical figures

- Built the [companion theorem index](../References/ProofIndex.md) from 152 direct proof-body dependencies among 144 theorems. Every entry links to the Lean source line. The weighted map displays 19 selected theorems and 21 of those edges.
- Added four paired plates covering parallel update counts, inexact patches, Newton steps and spectral mismatch. The [seven-page collection](../References/Figures/README.md) includes twelve data tables. Independently checked 4,122 plotted vertices in SVG and PDF and 13 highlighted SVG points. Corrected the vertical range of the successive sweep panel.
- Kept the main atlas and companion graph distinct. A future integration must preserve their different node definitions and the raw dependency exports.

## 2026-12-22 · Unequal Robin–Neumann spectra

- Rechecked the unrelaxed rate and contractive band in [Theorem 2 of arXiv:2606.14181v1](../References/UnpairedRobin.md). Checked the arithmetic of a counterexample to the default-parameter assertion for mismatched spectra.
- Proved the optimal scalar choice over independent impedance ranges. Seven explicit results passed strict compilation, axiom checks and replay. The register now has 144 explicit theorems. The eight follow-up PDFs bring the four comparisons to 63 distinct files.
- Scope is a scalar or common-mode calculation. Analyze the noncommuting case and assess spectral pairing in measured FE responses before using these formulas there.

## 2026-12-22 · Overlap and real H-matrices

- Followed [two DOI leads](../References/Archive/Reading.md) into Theorems 2 and 6 of Bru et al. and the geometry estimate of Dohrmann et al. Rechecked seven further PDF fingerprints, bringing four source comparisons to 62 distinct files.
- Derived the [weighted Schwarz bounds](../References/WeightedSchwarz.md) from a positive scaling. The patch system uses identity rows outside the patch. Proved exact solvability, two convergence statements and stagnation at the endpoint of a separate componentwise residual condition.
- Compiled and independently replayed six new modules, 25 explicit theorems, under the pinned toolchain. The [combined register](../References/Companions.md) lists 137. Exported actual type and body references separately.
- The residual test uses the constants of the given discretization.

## 2026-12-22 · Rates and nonlinear restriction

- Traced the [two interface factors](../References/TwoPass.md) of Gander, Loisel and Szyld (2012). Verified distinct bounds for one and two parallel RAS updates. A four-point Dirichlet example attains both.
- Recovered the [Newton restriction implication](../References/RestrictedNewton.md) of Chaouqui et al. from differentiability and the residual identity. Separated derivative, value and linear solve errors. Proved a sharp factor of two for a common forcing tolerance.
- Compiled and replayed five additional modules under the pinned toolchain with the standard axiom whitelist. The [register](../References/Companions.md) now lists 112 explicit theorems across fifteen files. Preserved the earlier graph as a separate data set.
- Compared the [1998 and 2025 bibliographies](../References/Archive/README.md) against the frozen index. Checked 503 deposits and followed all 71 missing or differing dates. Retained conflicting locators. New DOI leads need edition and theorem checks before use.
- The general RAS estimate assumes a factorization. The nonlinear comparison uses derivative bounds and a positive lower gain for the application.

## 2026-12-22 · Transmission and operator tests

- Reconstructed the finite-band branch of Gander (2006), Theorem 4.4 from the symbol. Proved the shared-parameter criterion for unequal errors and checked a two-mode expansion witness.
- Reworked the power objectives in two learned domain decomposition papers as a joint probability statement. Assumed positive failure probability. Handled zero power norms, dependence across powers and an explicit order of limits.
- Proved the directional coverage equivalence on a real Hilbert space and a measurable event for testing all linear maps at once. Cell geometry and probability lower bounds remain inputs.
- The [eight added modules](../References/Companions.md) contain 60 explicit theorems. Local strict compilation, axiom screening and independent replay passed with Lean 4.36.0. The direct graph also retains generated declarations. The release graph remains separately versioned.
- The [edition notes](../References/EditionNotes.md) compare fourteen additional fingerprinted files. The [figure checks](../References/Figures/check.py) passed on five tables, 2,029 plotted vertices and three vector pages.

## 2026-12-22 · Strict ceiling for the four-piece chain

- The [Schur review](../References/SchurAudit.md) classifies 125 theorem locations into 24 disjoint groups. Eight source editions were checked locally against [the fingerprints](../References/schur_sources.csv). The groups identify relevant passages, local algebra and family-specific constructions separately.
- [SchurCeiling](../References/SchurCeiling.lean) imports the existing `Scaling` module. For positive $s$ a finite nonnegative penalty supporting the uniform coefficient exists exactly when $s<4-\sqrt{40/3}$. The optimal root strictly increases with the penalty. These are consequences for the stated family, with no priority claim.
- Recompiled and independently replayed `Substructures`, `Scaling` and `SchurCeiling` under Lean 4.36.0. Checked the [direct dependencies](../References/schur_graph.csv) and the axiom sets of the new companion. The main theorems use only `Classical.choice`, `propext` and `Quot.sound`. The release graph is unchanged.
- A [separate exact SymPy check](../References/check_chain.py) verifies the penalty coefficient of the characteristic polynomial, its value at the ceiling, and the original rational bracket at unit penalty. This calculation is independent of the Lean derivation.
- The explicit constants depend on the stencil and normalization of this fixed chain.

## 2026-12-22 · From a source passage to a stopping guarantee

- [Source review](../References/ClaimAudit.md) joins the two theorem registers and the earlier Recovery and SolverBridge comparisons. The 2,349 plotted source locations include 14 records other than explicit theorem declarations. There are 34 passage comparisons in this pass, tied to 93 declarations. Of these, 45 older supplementary statements and 11 reaction results had no individual link in the two earlier tables.
- Rechecked the 33 PDF fingerprints in the [edition table](../References/passages.csv) against local files. Read selected passages and compared the stopping lines in four FE–NO editions. Screened 513 normalized titles. The extended vocabulary returned 152 additional candidates. No claim of an exhaustive search or priority follows.
- [New derivation](../References/FieldStop.md) starts from the affine mass polynomial. The trace estimate retains the inverse square root of the mesh length. The current-iterate bound uses the contraction and consistency defect. The total bound invokes `DDM.Projection.cea`. The small-mass example gives a fixed remaining trace error for arbitrarily small positive tolerances.
- Local Lean 4.36.0 replay through `python References/check_field.py` in the pinned environment checked six explicit theorems, one definition and a generated helper. The kernel reported only `Classical.choice`, `Quot.sound` and `propext` for the total bound and the example. The [direct export](../References/field_graph.csv) belongs to the companion. The 193-module visualization is unchanged.
- Local checks included `python References/check_passages.py` with the private PDF map, the evidence check with the Mathlib checkout and 24 original files, the source-point check, 90 proof paths, the recorded numerical checks, plotted values, typography and Markdown math. The two sets of source files overlap. The private maps and PDFs are excluded from the repository.
- The remaining work is to classify unassigned proof locations, particularly the static condensation and refinement arguments, and justify observation and reconstruction constants on actual meshes. The scalar example does not verify a trained network.

## 2026-12-22 · Distinguishing axis labels from data values

- Restored the series colors on the annotated values in the [first exchange](../Experiments/Figures/first_exchange.svg), [force comparison](figures/reaction-check.svg) and related figures. Tick values, axis labels, titles and panel letters remain black.
- The [typography check](../Visualization/check_typography.py) distinguishes tagged data labels from axes and legends. The figures reuse the recorded data. The proofs and model parameters are unchanged.

## 2026-12-22 · Displacement updates and force balance

- The [overview](../README.md) distinguishes the acceptance test for a predicted reaction from the stopping test for the reconstructed field. It gives the hypotheses for the two tests and compares their outcomes on the same Poisson mesh.
- The numerical figures use black axes, tick labels, headings, panel letters and keys. The [export checks](FigureAudit.md#numerical-figure-typography) inspect the SVGs and PDF text. For the 33 existing Matplotlib SVGs we compared path coordinates, element positions and transforms against the prior exports. They agree.
- The [new figure](FIGURES.md#displacement-updates-and-force-balance) uses the existing seed 617 histories. The [coordinate check](../Visualization/check_points.py) compares the four curves with the recorded iterations. The formal statements, training runs and numerical data are unchanged.

## 2026-12-22 · From a fixed point to force balance

- The [overview](../README.md) now follows a specific proof from the interface equation to recovery of the interior solution. The [kernel export](../Verification/kernel.json) records the direct uses of `balance_iff` and `fixed_iff` in `physical_fixed`, and of `physical_fixed` and `condensation` in `schur_fixed`.
- The [comparison at update 27](../README.md#learned-and-exact-reactions-on-the-same-mesh) pairs the prediction error identity with [recorded FE residuals and nodal errors](figures/matched.csv). These are measurements on the specified mesh. No theorem or training run changed in this documentation update.

## 2026-12-22 · Numerical figures

- Regenerated the [numerical figures](FIGURES.md) with a shared text scale and added the [reaction bounds PDF](figures/reaction-bounds.pdf). The updated captions distinguish measured errors, guaranteed upper bounds and the separate sequence of center queries.
- Checked the [SVG coordinates](../Visualization/check_points.py) against the archived reaction experiment and inspected the [numerical figure typography](FigureAudit.md#numerical-figure-typography). All eight common-mesh PNGs matched a second render pixel for pixel. The five PNG and SVG pairs from `Experiments/Figures/render.py` passed the byte comparison.
- The experiment data and Lean declarations are unchanged.

## 2026-12-22 · Formula and reference display

- Checked that the expressions in the Markdown sources reached GitHub's formula elements in order and with the intended inline or display mode. Added the [local typesetting check](FigureAudit.md#formula-rendering) to continuous integration.
- Corrected the [relaxation references](ScientificReview.md#classical-results-and-qualifications). The interface update appears on manuscript page 26 of Dubois and Gander. The optimization theorem follows on page 27.

## 2026-12-22 · Common-mesh figures and formula checks

- Added a [generator and print edition](FIGURES.md#common-mesh-comparisons) for eight figures. Compared the discrete sine calculation with assembled local solves for the original load and checked the 714 sweep records across both loads and all four mesh sizes.
- Refit five predictors and checked the 504 reaction records. The seed 617 guard accepts the first five proposals and uses the exact reaction for the remaining 24 updates.
- Reflowed long expressions while preserving the embedded Lean sources. The [figure checks](FigureAudit.md) distinguish the FE comparison tolerance from a stopping test that can run without a reference solution.

## 2026-12-22 · Reproduction and reader guide

- Preserved the long derivations in [Results](Results.md) and separated the principal theorems, experiments and verification instructions on the landing page. Corrected four outdated script and dependency paths in the proof companion and reconstruction guide.
- Added the [material comparison](FIGURES.md#material-catalogue), a 112-row table and an independent assembly check for all 224 corrected bounds. Labeled the four reaction histories and checked the coordinates of all 82 samples.
- The export check compares the actual curves, dots, label strings and vertical positions of both SVG animations at every keyframe. The comparison uses the offline camera and the audited module graph. It does not verify browser interpolation or physical models.

## 2026-12-22 · Joint proof graph

- Rebuilt the [single graph and both offline viewers](../Visualization/README.md) from the six Atlas and Probes input tables. The [root index](Foundations.md#root-modules) now includes ReactionForms. The highlighted 17-edge module chain still ends at WindowDN.
- Reviewed 22 source labels and tested the camera at 1,200 angles on both desktop and phone. Widened the safety margin of the folded layout after the initial projection entered the label band. Archived comparison recordings retain their original coverage.
- Kept the mathematical statements and dependency exports unchanged. The [reader guide](Results.md) records the control experiments and the scope of each result.

## 2026-12-22 · A limit on identification under refinement

- [Condensed two uniform strips](ReactionReuse.md#under-mesh-refinement) mode by mode and bounded the optimal single-input separation by a quantity decaying inversely with the mesh count. This rules out the fixed noise allowance on sufficiently fine meshes in the stated coordinates.
- Verified two rational matrix identities at even cell counts from 2 to 12. The all-mesh proof is analytic.

## 2026-12-22 · A finite material catalogue

- [Tested 112 trace and material combinations](ReactionReuse.md#finite-catalogue-check) using the same reference and one measured vector per case. The upper bounds certify 3 reference and 112 conditioned corrections. Independent solves find 84 and 112 actual passes.
- [Derived the optimal Euclidean separation](ReactionReuse.md#a-sharp-design-result-for-this-mesh) for these operators from reflection symmetry, an even-subspace gap and rational checks on all 120 pairs. Comparisons D14–D20 in the [source notes](../Supplements/Probes/Sources.md#domain-decomposition-and-learned-subdomains) describe related measurement design and inverse problems.
- The spectral certificate uses exact finite matrices at the specified discretization. Robustness of the stopping rule depends on the assumed measurement errors.

## 2026-12-22 · Reusing the known stiffness after one measured reaction

- Applied [the rank-one inverse formula and residual equation](ReactionReuse.md#reuse-of-the-reference-solve) to the proportional enclosure of the nonmatching FE experiment. The fixed reference and the known load permit one additional solve for both endpoint corrections.
- Verified all seven cases with exact rational arithmetic, independent endpoint solves and the reference solution. All original trials fail the tolerance. The centered bound certifies all replacements including both controls without learning. The simpler correction actually has smaller error for all five learned starts. No inference about speed or superiority of learning follows.
- This is a worked application of the verified estimates. The [reproduction block](ReactionReuse.md#reproduction) is separate from the Lean declaration count. Remaining issues include rounding, near-zero pivots, measured response errors and cost at scale.

## 2026-12-22 · A fixed reference solve

- Compared the [momentum coefficients and initial data](../Supplements/Probes/Sources.md#conjugate-gradients-and-inverse-quadratic-forms) with K12–K17. The coefficients are classical. The exact operator model, supplied load and starting pair are essential to the conclusion. No priority claim.
- Proved [the energy identity and the query implementation](../Supplements/Probes/Momentum.md) in four additional modules. Combined check of 193 modules, 5,264 declarations and 22,177 non-self references. The [45 selected paths](../Supplements/Probes/Paths.md) trace actual proof bodies. All 658 reaction declarations use at most the three standard axioms.
- Nine rational systems, ten steps per system and a wrong-start counterexample check the implementation independently. The method targets guaranteed energy loss. It does not calculate a posterior interval.

## 2026-12-22 · Multiple adaptive measurements

- Proved [exact minimax thresholds](../Supplements/Probes/Adaptive.md) for both compliance and displacement loss with a known fixed load and proportional prior. No span restriction on the deterministic strategy. The extra dimension in the second theorem is a sufficient condition for the construction.
- Compiled eight more modules and replayed each. The combined environment has 189 modules and 21,943 non-self references. All 599 declarations in the reaction chapter use only the three standard axioms or subsets of them. The chapter adds 223 explicit theorems and nine generated proof projections. The [39 selected paths](../Supplements/Probes/Paths.md) use proof bodies.
- Compared with [K02 and K04–K11](../Supplements/Probes/Sources.md#conjugate-gradients-and-inverse-quadratic-forms). The reciprocal approximation rate is classical. Publication priority for the precise statements remains unresolved. Checked six exact chains against both bounds in [stress.py](../Experiments/ReactionBounds/stress.py).
- Retain the original animation as a fixed snapshot.

## 2026-12-22 · Measured reactions and compliance

- Developed the [reaction proofs](../Supplements/Probes/README.md) from positive form shorting, symmetric interpolation and optimal recovery. The [reading notes](../Supplements/Probes/Sources.md) give pinpoint comparisons and distinguish publication records from inspected passages. No priority claim.
- Tested the conjecture that the two endpoint losses suffice. A coupled two-dimensional matrix disproves it. Proved the corrected test after measurement, a minimax estimate, a contraction valid for noncommuting bounds and the optimal one-column query for proportional bounds in dimension at least three.
- Compiled and replayed 27 modules with the pinned Lean toolchain. The [export](../Supplements/Probes/counts.json) adds 186 theorems with source locations and 2,442 directed non-self references. Inspected transitive axioms and selected `#print axioms` reports. Only `propext`, `Quot.sound` and `Classical.choice` occur. Kept the animated snapshot reproducible and extended the [joint check](../Verification/README.md) with the new declarations.
- Independently assembled [nonmatching FE grids](../Experiments/ReactionBounds/README.md), compared the tied full solve with reconstruction and refit five supervised maps. All five frozen predictions failed the chosen tolerance on the changed material. The same happened with the exact nominal solver. One column per trial and two endpoint solves gave certified replacements. Used rational arithmetic after freezing the trials and marked the precision change in the longer trajectory.
- Open questions include material realizability, inexact reactions and multistep optimality outside proportional bounds. See the [next tests](ROADMAP.md#reaction-measurements).

## 2026-12-21 · Matched fields and stopping tests

- Recovered both P1 interiors independently at update 27. The [trace profiles and error maps](figures/trace-fields.svg) use the full 4,096-triangle solution and all 31 free trace nodes. Checked the three histories against the saved records. The [load comparison](figures/trace-loads.svg) retains both groups without a small step by update 64.
- Resampled the P2 tube on both sides of the interface using `section.py`. Rendered the [section](figures/tube-section.svg) and [local reaction diagnostic](figures/tube-balance.svg) with consistent method colors and line styles. These runs normalize the trace defect differently.
- Extended the automated nonlinear table check to include the unconstrained readout. The initial three-column table exposed an assumption of two columns in the old check. The new check compares all three totals, Newton system counts and both sets of 288 matched outcomes.
- [Figure sources and reproduction](FIGURES.md#reproduce-the-numerical-figures) describe the checks for the seven-page collection. Inspected SVG rendering at README width and verified each PDF page. The figures report the same fixed-mesh experiments and do not establish convergence under refinement.

## 2026-12-21 · Mesh rendering and matched nonlinear controls

- Recomputed all 279 overlap pairs and the three plane-strain fits. The contour fills now render in a single high-resolution layer below vector edges, removing false white seams between adjacent filled regions. The plane-strain comparison marks all 15 vertices.
- Refitted the suite C example and compared both hybrids with two Picard steps. The [nonlinear plot](../Supplements/Atlas/nonlinear.svg) uses concentric symbols for coincident histories and reports totals for 96 trajectories per amplitude. The unconstrained network uses two fewer Newton calls at amplitude 0.65 and one fewer at 3.5. The constrained network uses eight fewer at 0.03.
- Ran `python Experiments/Figures/overlap.py --check`, rendered the overlap pair, ran the [elasticity scripts](../Supplements/Reactions/README.md#reproduce-the-results) and `python Supplements/Atlas/plot_lift.py --write`. Checked browser rendering at README width. The solver inputs, raw tables and Lean source blocks are unchanged.

## 2026-12-21 · Source comparisons for the interface estimates

- [Origins of the interface proofs](Blueprint/Origins.md) traces all 76 core statements previously indexed only to a module. Seven compare to published formulas, 56 give local derivations and 13 treat constructed examples. A theorem in a proof of an example counts as one statement.
- Matched the two conventions for the relaxation weight in Section 2.2 of Gander and Section 4 of Dubois and Gander. Checked the independent-mode optimum against Theorem 11 and Zhang Remark 2.10, and the Robin parameter against equation (5.5) of Gander’s historical survey.
- Checked 15 interval cuts at 33 new-trace weights each, plus 36 bands in both DN orientations and 36 Robin bands with rational arithmetic. Swapping the optimal weight lost one-step convergence on 14 cuts, including five without strict decay.
- Ran the embedded coverage check against the statement register and the extracted proof graph. All 77 listed body references to source-located core theorems agree. These mathematical comparisons remain separate from the exported source categories. Lean statements and proof terms are unchanged.
- Chapter-level sourcing remains for the supplementary statements. Evaluate them against the original passages before making stronger source claims.

## 2026-12-21 · Tube equilibrium without a reference solution

- [Diagnostic and executable source](TubeBalance.md) uses the same external P2 inputs but no joined solution. At 12 sampled iterates, the 24 independent Dirichlet solves all reached relative linear residuals below 1e−10. With IQN-ILS, the map defect fell by about 91,300 times while the symmetric imbalance increased between updates 6 and 24. The alternative denominator changes the percentage.
- Ran `python balance.py` using the documented environment. Recomputed the tabulated ratios and rendered a two-panel SVG at common iterations. The [nonlinear comparison](ScientificReview.md#what-the-nonlinear-comparison-isolates) now includes the unconstrained hybrid, final refresh counts and matched-pair outcomes.
- Local checks included `python Verification/check_evidence.py` with the pinned Mathlib tree and private source map, `python Verification/check_results.py`, `python Verification/Scripts/check_readme.py` and `node Verification/Scripts/ui.cjs`. Deliberate changes in 11 in-memory test cases were detected, including a changed type, a false axiom entry, a removed body dependency, a missing erratum and perturbed numerical values.
- The [combined kernel and numerical run](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/50753871081) replayed the modules with the expanded notes. The [subsequent run](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/50755722268) also checks bibliographic data and Mathlib source hashes. The 3D runs use external inputs and remain separate.

## 2026-12-21 · Scientific review and reproducibility

- [Evidence and limitations](ScientificReview.md) compares the model, proof hypotheses and measured quantities. Every core theorem now has a formula, assumptions and proof notes. There are 381 specific source relationships, including 50 direct library uses, and 76 module backgrounds. The supplement crosswalk remains chapter-based.
- Rebuilt the 51 core and 103 supplementary modules. The [combined check](../Verification/Scripts/recheck_atlas.py) compares 4,606 declarations, 18,683 dependency records including 29 self-references, and 2,104 source-located theorem statements. No Lean statement was modified. The earlier abbreviated cache request missed four direct Mathlib imports.
- [Bibliographic verification](../References/doi_registry.csv) reconciles 513 historical records with explicit resolver links, including a corrigendum and an addendum. Added the original Xu article fingerprint. Corrected the Schur identity locator, section markers and three broken source links. The [37 Mathlib locators](../References/mathlib.csv) pin the dependency revision.
- [The matched study](../Experiments/TraceAudit/README.md) compares a linear fit and five network fits, repeats all 504 historical rows, and examines twelve loads. The former statement about update 27 needed a norm. It holds in the maximum norm. The absolute Euclidean step first meets the tolerance at update 29.
- Recomputed 714 Poisson rows, 15 plane-strain runs, eight spring-network cases and the P2 reference and histories using the public mesh and checkpoint revision. The nonlinear analysis pairs outcomes across shared fits and reports losses. New checks distinguish the measured tube imbalance from the displacement test in the original paper.
- Each estimate uses the mesh family, solver assumptions and cost model stated in its source chapter. Verification of the discrete calculation carries no claim of priority or of generalization to other problem families.

## 2026-12-21 · Vector animation and repository layout

- The [README](../README.md) now uses two responsive SVGs. Each projects the same 154 modules, 530 inter-module connections and 2,104 theorem points. The 18 labels track their modules during a 16-second revolution.
- The [reading guide](README.md) locates the proofs, historical sources, experiments and graph exports. The core indexes live in `Verification/`. Earlier log entries retain the directory names used at the time.
- The release checks compare the vector paths with the atlas counts, test the loop endpoints and validate the media hashes. The Lean sources and formal statements are unchanged.

## 2026-12-17 · Animated README preview

- The first image in the [README](../README.md) now plays the single rotating graph with moving labels. The two responsive WebP files each contain 200 frames. Reduced-motion layouts use the existing PNGs.
- The [still image](FIGURES.md#proof-graphs), [vector PDF](figures/proof-graph.pdf), 60 fps movie and interactive viewer are unchanged. The [page check](../Verification/Scripts/check_readme.py) checks image selection and animation frames. The [media check](../Visualization/verify.py) decodes each loop and checks its timing and distinct frames.

## 2026-12-17 · Labels that follow the rotating modules

- Each of the 18 labels follows the vertical displacement of its module. The [film](../Visualization/media/proof-graph.mp4) and [interactive graph](../Visualization/proof-graph.html?raw=1) share the same camera and spacing rules. The click targets move with the text.
- The [camera audit](../Visualization/audit-single.cjs) checks motion, spacing, label identity, endpoints and loop closure over 1,200 angles at both aspect ratios. The [browser tests](../Visualization/test-single.cjs) select each moving label at a different angle on desktop and phone layouts. The two static PNGs and the PDF reproduce byte for byte. The graph data, Lean proofs and numerical results are unchanged.

## 2026-12-17 · Rotating the single graph

- The [film](../Visualization/media/proof-graph.mp4) and [offline viewer](../Visualization/proof-graph.html?raw=1) share the front view of the [vector figure](figures/proof-graph.pdf). The 18 labels keep their positions throughout a full turn. Each points to a module and opens a representative theorem in the viewer.
- The viewer includes searchable source excerpts for 2,104 theorems. The camera audit checks the projected points and label anchors at 1,200 angles in both layouts. Regenerating the PDF and both PNGs gave byte-identical files. No Lean statements or numerical data changed.

## 2026-12-17 · Vector edition of the proof graph

- The overview links to a [single-page PDF](figures/proof-graph.pdf) for zooming and printing. The static PNG previews are unchanged.
- The [exporter](../Visualization/poster_pdf.py) checks for embedded fonts, searchable labels and the absence of raster images. The graph, Lean sources and numerical results are unchanged.

## 2026-12-17 · One graph for all 18 theory labels

- The [overview](../README.md) places 18 labels around a single graph. Each module and each theorem with a source location appears once. The dark path follows 17 existing dependencies from `DDM.Schur` to `WindowDN`. All 14 root modules remain in the graph.
- The [renderer](../Visualization/poster.cjs) checks the path, the module edges, the theorem tips and the label positions on both screen sizes. The [source index](../Visualization/README.md#theory-labels) follows the labels on each side. Proofs, numerical records and films are unchanged.

## 2026-12-17 · Static proof graph on the landing page

- Rendered the opening view at 1920 × 960 for desktop and 960 × 1344 for phones. Both images retain the 18 theory labels. The [gallery](FIGURES.md#proof-graphs) keeps the original animations and rendering instructions.
- The landing page check verifies both PNGs are static. No proof or numerical record changed.

## 2026-12-17 · Numerical comparisons on the project page

- Organized the [numerical experiments](../README.md#numerical-experiments) by problem, reference, transmitted quantity and error measure. The [data guide](FIGURES.md#numerical-records) links the Poisson, learned reaction and P2 tube histories.
- Replayed the NumPy examples in the proof companion, including five 31-node fits. Checked the 279 local solve pairs, ten seven-node fits, 9,072 nonlinear runs and the nonlinear figure. Replayed the three-strip and plane-strain examples from the embedded Python sources.
- Extracted the two plotted P2 runs from the saved tube histories and recomputed the final IQN-ILS trace error and force imbalance from the saved trace and reactions. The three-dimensional solver was not rerun in this documentation update. Lean sources and the graph export are unchanged.

## 2026-12-17 · English theory labels on the rotating graphs

- Added [18 module labels](../Visualization/README.md#theory-labels) to the desktop and phone loops, GIF and 60 fps paired film. Every label has a named theorem in the combined export and a link to its source. The two outside columns stay still as the corresponding nodes rotate.
- The [camera audit](../Visualization/audit-3d.cjs) checks the two layouts at 1,780 frame positions across four exports. The leader lines are visual annotations. The Lean sources, dependency tables and theorem counts are unchanged.

## 2026-12-17 · From local solutions to interface estimates

- Restored the [model and theorem tables](../README.md#the-model) ahead of the numerical tests. The [two-panel comparison](../Experiments/Figures/first_exchange.svg) derives one overlapping and one nonoverlapping return from unit trace errors. Exact rational checks give $4/9$, $-2$ and zero after relaxation in the second problem.
- Separated the [historical record](../References/Classical.md) from [14 root modules and eight guided proofs](Foundations.md). The path builder checks 23 successive uses in Lean bodies. The 3D explorer starts with `Poisson.primitive`. The eight-scene film tour remains available.
- Reprojected both layouts for the 60 fps films and the shorter 25 fps WebP and 20 fps GIF loops. [Reproduction and checks](../Visualization/README.md#reproduce-the-animations) include the display geometry, source locators, frame counts and hashes.
- No Lean statement or proof changed. The 154-module export and all 18,654 direct non-self dependencies remain unchanged.

## 2026-12-17 · A common source for the 3D graph and the proof companion

[Home](../README.md) · [Combined graph](../Visualization/README.md) · [Figures](FIGURES.md) · [Proof companion](Proofs.md)

- Moved the five embedded modules from the project overview to the companion. All five block hashes and source line numbers are unchanged. Updated the replay scripts, the source map and links in the explorer. The declaration and dependency tables are unchanged.
- Rendered both rotating layouts and the labeled films from the same 154 modules. The tree and folded views use identical sets of 530 module connections and 2,104 theorem tips. The new side-by-side film lets readers compare their geometry at the same angle.
- The proof examples and numerical results on the landing page come from earlier entries below. This revision adds no mathematical claims. Recheck the source hashes and 90 paths with `python Supplements/Atlas/paths.py` and the media with `python Animations/verify.py`. See [animation tests](../Visualization/README.md#reproduce-the-animations) for the browser and camera checks.

## 2026-12-17 · Nonlinear fields and the small-load limit

[Problem, proofs and data](../Supplements/Atlas/NonlinearLift.md) · [Field comparison](../Supplements/Atlas/nonlinear.svg) · [Full replay log](../Supplements/Atlas/verification.txt)

- Replaced exact superposition of stored linear responses with a measured interior residual test. Added 13 explicit results on the rational stress law, equilibrium, fallback, contraction and stopping, and five on the small-load regime. Reused the orthogonal energy decomposition and geometric convergence proof.
- The joint export contains 154 modules, 4,606 declarations and 18,654 distinct non-self pairs. All 4,571 earlier records agree. The updated explorer and SVG show 2,104 theorem records with source positions. The films retain their archived snapshot.
- Compared nine policies on 84 physical systems and 9,072 trajectories. The full-grid P1 calculation checked 67,132 accepted states. The maximum normalized field error was below 9.29e-7. All original runs persisted when the two follow-up suites were added.
- Two Picard corrections beat the plain network in aggregate in the first nonlinear suite. Combining a fitted map with a physical correction reduced local calls on a fresh suite, with a loss at low amplitude. A readout without a linear term improved the third suite by only five calls against the unrestricted hybrid. Training cost exceeded the measured online savings for that batch.
- These results concern one mesh, the stated reference operator and one material family.

## 2026-12-17 · Stored reactions and a counterexample to comparing costs one step at a time

[Derivation and sources](../Supplements/Atlas/HistoryGuard.md) · [Proof paths](../Supplements/Atlas/Paths.md) · [Verification](../Supplements/Atlas/verification.txt) · [Paired trajectories](../Supplements/Atlas/history.csv)

- Added 19 explicit theorems across two modules. Exact cached actions support a pre-update energy test with a finite first hit. A completed square characterizes feasibility of the original increment test. Its pointwise comparison with a sharper tangent test does not order the number of calls over a solve. Lean evaluates the two paths of a scalar counterexample.
- The combined audit now covers 152 modules, 4,571 declarations and 18,556 distinct non-self pairs. All 4,516 previous records agree. The 78 selected paths use body references only. The refreshed interactive graph and SVG show 2,086 source-located theorem records. The films retain the previous snapshot.
- [Full-grid replay](../Supplements/Stopping/README.md#independent-full-grid-check) assembled 105 free unknowns from triangle leg contributions and repeated the same policies using 9,229 left interior solves. All 1,920 update counts, call counts and final query flags matched. The largest difference between the reconstructed field energy norm and the stored interface norm after load normalization was 1.12e-15. This is an independent numerical assembly check.
- Expanded the experiment to 16 policies on 120 matched cases. The three-column neural and tangent policies with identical two-term guards tied in call counts and updates in all 120 pairs. The sharper tangent test used 356 instead of 376 calls and 1,095 instead of 1,079 updates. On unchanged single anchors the neural policy saved a call in eight cases. The tangent comes from the trained network.
- Used supervised reaction data, an observable load scale, fixed operators and a post-run reference audit. Call counts exclude offline setup and total solution time.

## 2026-12-17 · Two 3D views of the same proof graph

[Rotating views and offline explorer](../Visualization/README.md#the-same-proofs-in-three-dimensions) · [Geometry checks](../Visualization/audit-3d.cjs)

- Used the 150 modules and 519 cross-module connections from the existing export. The tree and folded layouts have identical source membership and share one dependency clock. Both 36-second movies leave the completed graph in view for six seconds.
- Verified every connection and theorem tip by ID in each layout. The projected control points stay within the graph area at all 1,728 sampled film positions. The 17 labels fit in each view. All nine movies and four GIFs decoded successfully.
- The explorer retains the selected declaration and timeline position across layouts. Desktop navigation and mobile zoom and reset passed three consecutive runs. The camera returns to its exact pose. The pixel test allows one intensity level for antialiasing.
- No Lean source, proof export or theorem count changed. Recheck both layouts when the next export changes the highlighted path or concept anchors.

## 2026-12-17 · White-background proof graph

- Added a [vector figure](../Visualization/schwarz.svg), [five white-background films](../Visualization/README.md) and a short loop to the README. The full graph, portrait and landscape views show the dependency order. The two close-up films use a single concept heading at each of eight stops. The [dark film](../Visualization/media/cinema.mp4) retains the equations.
- Checked the 17 label margins in the SVG and its 2,620 paths, including 17 second strokes on the highlighted path and 17 label leaders. Verified frame counts, timing and decoding, the shared graph, file hashes, and cursor position after zooming in and out. The graph tables, Lean sources and proof locations remain unchanged.

## 2026-12-17 · Schwarz proofs and finite element sweeps in motion

[Film, portrait and offline explorer](../Visualization/README.md) · [Graph inputs and camera stops](../Visualization/manifest.json) · [Overlap comparison](../Visualization/README.md#two-overlap-widths)

- Mapped 18,289 direct references across 4,516 declarations to 519 cross-module connections among 150 modules. Each of the 2,067 theorem tips links to its source. The highlighted path spans 18 modules. The eight scenes visit several branches of the graph at commit 49f7fd49.
- Recomputed 279 pairs of finite element solutions. The animated subset uses 38 pairs at mesh size 1/64, with the same scale and initial perturbation for both overlaps. The first recorded indices below the tolerance are 24 and 12. This comparison concerns one discrete example.
- Checked source positions, the dependency order, offline interaction, desktop and mobile layout, and decoded all four animations. The Lean declarations and theorem count are unchanged. For the next graph export, review the eight captions against the source and update the pinned links before rendering.

## 2026-12-17 · Increment versus true reaction balance

[Ten fits and four methods](../Supplements/Stopping/README.md) · [Exact experiment settings and results](../Supplements/Stopping/runs.csv) · [Reading notes](../Supplements/Stopping/Readings.md)

- Refit the fixed-grid reaction model for seeds 617–626. The first trace change at or below $10^{-6}$ relative to the reference trace leaves 1.34%–1.85% true relative force residual for the raw model. Both policies with reference checks remain below $2\times10^{-7}$ at their crossings. The reference-check counts are reported over complete trajectories.
- The original solver stopping test remains in effect. All 40 records were reproduced locally, including the original seed's four complete histories. Reconstructed FE energy and the reference dual residual score were compared at every unguarded step. An independent workflow checks this study.
- Added a twelve-theorem diagram from the [verified Lean tables](../Supplements/Atlas/dependencies.csv). The checker validates the displayed edges and source links. No theorem count changed. The evidence concerns a single mesh and load. The next comparison needs load and coefficient variation.

## 2026-12-17 · What a trace can certify

[Field comparison](../Supplements/Atlas/Reconstruction.md) · [Proof](../Supplements/Atlas/TraceRecovery.lean) · [Related estimators](../Supplements/Atlas/TransferSources.md#estimating-a-reconstructed-field) · [Reproduction](../Supplements/Atlas/verification.txt)

- Sixteen public theorems quantify the error after reconstruction with distributed right-hand sides. The estimator uses the symmetric and antisymmetric components of the true reduced residual. Arbitrary submitted fields require a consistency term. A unit interior defect illustrates why.
- Recompiled and replayed the fifteen modules in this chapter series. The joint audit now covers 150 modules, 2,067 theorem positions, 4,516 kernel declarations, 18,289 distinct non-self dependency pairs and 66 selected proof paths. All 4,461 previous records match. The isolated eight-module transfer audit matched 328 records and 1,273 dependency rows.
- The rational comparison uses 465 full solves. It checks 1,860 local reconstructions and 1,860 perturbed fields. The two new figures use exact data and a common legend per figure. The earlier [proof run](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49874312871) and [first-step plot run](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49875517501) passed.
- The norm is the unweighted sum of squared coefficient errors on the retained grid before taking a square root. This permits an exact expression for this uniform stencil. The current results imply no convergence guarantee for a learned material model.

## 2026-12-17 · Residual transfer and variable overlap

[Mathematical account](../Supplements/Atlas/Transfer.md) · [Passages](../Supplements/Atlas/TransferSources.md) · [Machine checks](../Supplements/Atlas/verification.txt)

- Six additional modules contribute 46 public theorems and a private scalar lemma. The combined audit has 149 source modules, 2,051 theorem positions, 4,461 declarations and 18,019 distinct non-self pairs. All 4,314 preceding records were preserved. Sixty selected body paths pass cross-checks.
- The restricted Arnoldi column can lose norm without breakdown. The theorem's parametrization survives. Orthogonality on omitted rows characterizes when a full minimizer remains optimal. The tolerance variant bounds squared suboptimality.
- Exact polynomial corrections attain zero in at most three full steps and two reduced steps in the two-trace model. The bounds are attained. For any overlap and nonzero trace-supported preconditioned data the optimal first-step ratio vanishes on refinement, even for nonsymmetric pairs of amplitudes.
- The earlier four-node source now imports the core directly. Seven modules compile and replay without the other supplements. A joint audit imports these objects alongside the previous chapters. The script and dependency checks are part of the workflow. The rational assembly comparison covers 775 cases.
- Limits here refer to a discrete Poisson family with two patches. Data supported throughout the volume, variable coefficients, restarting and finite precision remain separate questions. See [the roadmap](ROADMAP.md).

## 2026-12-17 · Joint replay from Schwarz to reduced solvers

[From Schwarz to learned solvers](../Supplements/Atlas/README.md) · [60 Lean proof paths](../Supplements/Atlas/Paths.md)

The joint import contains 143 modules, 4,314 declarations and 17,377 distinct non-self pairs. Of the theorem constants, 2,004 have source positions. This count includes related lemmas and does not measure mathematical novelty. [Combined declaration index](../Supplements/Atlas/declarations.csv) · [Direct dependencies](../Supplements/Atlas/dependencies.csv) · [Audit](../Supplements/Atlas/verification.txt)

- Recovered five root modules and Schur scaling, 590 previously proved theorem statements. The two original Patches modules used one common name for different results. The grid namespace is disambiguated during extraction with both digests recorded.
- [Changing the order of local solves](../Supplements/Atlas/VariableSweep.md) adds 14 theorems. The inexact XZ estimate and the contraction tail bound imply an exact transmitted-error criterion. Two scalar sequences with equal error magnitudes have different limits.
- [Why full and reduced GMRES disagree](../Supplements/Atlas/KrylovTrace.md) adds 28 theorems. The restriction of every Krylov space agrees in a four-node RAS model. The two residual minimizers differ. For the symmetric patch family the ratio vanishes. Ten additional theorems extend the proof to both oriented stencils through the mirror identities, exact local solves, residual sums and optimal steps. The extension covers the stated symmetric load and a fixed two-node overlap. Exact rational patch solves passed for 130 sizes. See [source comparisons](LiteratureSurvey.md#permutation-order-and-reduced-residuals).
- All eight modules passed strict compilation and independent replay. The combined axiom audit used only propext, Classical.choice and Quot.sound. Earlier checks supplied the remaining objects. The GitHub workflow covers the core and experiments. See the [reproduction steps](../Supplements/Atlas/README.md#rebuild-the-combined-environment).
- Open work includes geometry-dependent uniform bounds, weighted Krylov residual equivalence and a computable transported error for actual learned reactions. See [next questions](ROADMAP.md#spectral-estimates). No priority claim is made.

## Earlier core snapshots

The entries below document successive snapshots on 2026-12-15. Counts refer to the indicated revision. See [the current inventory](../Verification/TheoremInventory.json) for the present formal results.

## Starting point

The project adopted the name Lean-DDM after reviewing eight initial specifications. The [blueprint](Blueprint/README.md) set out the Schur complement, projection and error arguments before graph generation. Older scalar drafts required separate checks. The target was Lean 4.36.0 and Mathlib `fc4f59e` to facilitate comparison with Lean-PF. At this point there was no successful build to report.

## 1. Initial build

- Used Lean 4.36.0 with Mathlib v4.36.0. The cache supplied 2,509 precompiled files for the import closure. Ran `lake update`, `lake exe cache get` with the relevant imports, `lake build` and `lake env lean Verification/Scripts/Audit.lean`. The build and audit returned zero. See [the initial log](../Verification/first-build.txt).
- Ten modules yielded 252 kernel declarations, including 83 named theorems and 45 definitions with source locations. Results covered real matrix condensation, projections, a Céa estimate, one-dimensional overlap and D–N, sharp slope perturbation bounds, residual acceptance, scalar Aitken and one-column IQN. The hypotheses were not tested on a real network.
- The historical route began with Schwarz. Mathematical prerequisites determined the build order. Thirteen Crossref seeds yielded 442 citation records and 238 titled DOI entries. Four identifiers remained unmatched.

## 2. Stable splittings and acceleration

- Added `Stable`, `Multisecant`, `Modes` and `Vector`. The 14 modules contained 104 named theorems, 57 definitions and 140 other declarations. The audit found only subsets of `propext`, `Classical.choice` and `Quot.sound`.
- The build and audit succeeded. An early Windows run of `leanchecker -v DDM` exited abnormally. Switching to individual replays with `Verification/Scripts/replay.py` gave 14 zero exit codes. The build and replay logs are in `Verification/`.
- Derived additive and multiplicative convergence from a stable splitting of two spaces. Proved a true residual decomposition and bound for multicolumn IQN, robust relaxation on a real modal interval and a minimax parameter for one Robin reflection. A radial perturbation along a prescribed direction established necessity in the vector model.
- Adapted MIT LAMM's public drawing code with license, attribution and modification notes. Module positions were chosen manually. Imports and members came from the project. Proof edges needed a separate extraction. Priority remained unassessed.

## 3. First graph and reproducible examples

- `Verification/Scripts/snapshot.py` recorded mathematical revision `bf790ba`. `Verification/Scripts/site.py --check` checked 301 declarations. The 894 typed references gave 607 distinct directed pairs. Three recursive helper references were stored separately. The named subgraph had 161 nodes with 30 individual explanations at this stage.
- `Verification/Scripts/atlas.py` generated a layout with 15 labels, 19 module imports and 161 members and checked the label bounds. The offline explorer separated the proof graph, modules, derivations, literature and coupled example.
- `python Experiments/check.py --check` passed 22,947 synthetic rational cases comprising 16,800 nonoverlap, 1,539 overlap and 4,608 spectral parameter tests. Additional checks covered P1 elimination on both sides, fallback with two degrees of freedom and IQN with redundant columns.
- `node Verification/Scripts/ui.cjs` passed in offline headless Chrome at 1450 × 940 and 390 × 844 with no external requests. The curves used floating-point arithmetic. Real touch devices and other browsers remained untested. The next checks targeted clean Linux builds and discrete operators.

## 4. Matrix bounds and several subspaces

- [Linux CI](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49485622402) reproduced the build, audit, replay, graph and examples for `c7f6df3`. Revision `61bd743` added a matrix iteration with relative acceptance and exact fallback, a threshold counterexample, error conversion, assembly in common coordinates and convergence for any finite number of spaces. See [matrix energy](Blueprint/MatrixEnergy.md) and [several spaces](Blueprint/Many.md).
- The build, axiom audit and replay passed for 17 modules. The 384 declarations included 139 named theorems and 69 definitions. The graph recorded 807 distinct nonrecursive pairs and five separate recursive references. Thirty-eight individual explanations were checked.
- Among 1,875 additional noncommuting matrix tests, 973 proposals were accepted and 902 used fallback. All satisfied the corresponding energy bound. The threshold case alternated between $(1,-2)$ and $(-1,2)$. Relative inexact gradient literature was reviewed without claiming priority.
- Acceptance required the exact reaction or a certified bias bound. Assembly required shared coordinates and a positive definite reference block on the entire interface.

## 5. Sensitivity and a learned response

[Linux CI](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49487692825) passed for the 17-module revision `27bbf26`. Revision `f85b9e5` added a local Jacobian criterion on a closed ball and a counterexample with arbitrarily small output amplitude but no local contraction. All 18 modules built, passed audit and replayed, with 148 named theorems, 71 definitions and 399 kernel declarations. Source locators included Section 4.1 of Xu (1992) and the stable splitting in Toselli and Widlund. The original constants differ from the simplified bounds here.

A branch–trunk model trained from scratch with NumPy 2.3.5 on a fixed seven-component trace. On the two-dimensional scalar P1 problem, the held-out error was 1.656%. Direct coupling ended with a nearly zero update and a 1.441% true residual. Relative acceptance converged in 15 steps with 13 fallbacks, motivating cached reactions. No external mesh or model was used.

## 6. Cached exact reactions

- Derived an incremental reaction bound relative to a linear reference. The candidate uses the stored reaction, current displacement and increment. Lean verified the estimate, cache invariant and closed-loop limit under an offline linear error bound.
- Revision `ac05d85` had 19 modules, 153 named theorems and 81 definitions. Its 428 declarations gave 1,371 classified references, 962 distinct pairs and six separate recursive references. Forty-five entries had individual explanations. The remaining entries linked to code and module notes.
- The build, audit and all 19 replays passed. On the same synthetic load the cached variant took 16 steps and eight refreshes. The refit and a directional finite difference of the final Jacobian were checked separately. All trajectories retained true residual diagnostics. No speedup was measured. See [the experiment](../Experiments/README.md).
- The offline explorer gained four trajectories, selectable metrics and SVG export. `node Verification/Scripts/ui.cjs --export` passed six views at two viewport sizes.

## 7. Certifying the offline bound

- Revision `52168d0` added [block_certified and gram_certified](../DDM/Refresh.lean). For positive definite $N$, evaluating a positive semidefinite block form with blocks $N$, $P-D$ and $\beta^2 N$ at a particular vector gives the error bound. A Gram representation gives another sufficient condition. See [the related literature](LiteratureSurvey.md).
- The 19 modules contained 155 named theorems, 81 definitions and 430 declarations including helpers. The 1,377 classified references gave 968 pairs plus six separately tracked recursive references. Forty-seven entries had individual notes and 15 had direct paper or library correspondence. Earlier entries still needed source work.
- Python used rational elimination on four stored matrices. All $7+7+7+14$ pivots were positive. Refitting reproduced [the four trajectories](../Experiments/trace_results.json). The check did not certify assembly roundoff, real materials or neural arithmetic.
- Regenerated the snapshot, atlas and site with `Verification/Scripts/snapshot.py`, `Verification/Scripts/atlas.py` and `Verification/Scripts/site.py`. The six-view browser and export tests passed at two sizes. [The preceding run](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49490311329) and [Linux CI for 7814598](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49491475986) passed. Windows also passed `python Verification/Scripts/verify.py --lean-bin ../work/toolchain/lean-4.36.0-windows/bin --train` with 19 successful replays and the same three allowed axioms. See [verification](../Verification/README.md).
- The [theory guide](ROADMAP.md) relates the discrete estimates to the [counterexamples](DISCOVERY.md).

## 8. Classical Schwarz, primary sources and projections

- Classical theory took priority over additional neural and finite element work. [Revision 0c2b582](https://github.com/cyhcyh070126-bot/Lean-DDM/commit/0c2b582) added ten modules covering one-dimensional local problems with continuous sources, uniqueness, sequential and parallel transmission, a zero-overlap counterexample, D–N, N–N, dual and Robin iterations, and maximum estimates and gluing for two rectangles of equal height. [Linux CI](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49501880949) passed for the first corresponding graph, `a515e05`.
- Located Theorems 1 and 2 and the corollary on pages 330–332 of the 1958 Babuška scan. [Revision bbbb575](https://github.com/cyhcyh070126-bot/Lean-DDM/commit/bbbb575) added `VonNeumann`. In a real Hilbert space the strong limit is the projection onto the intersection. The error of exact alternating minimization tends to zero for every initial value exactly when the sum of the correction spaces is dense. This uses no quantitative stable splitting. The proof adapts the distance estimate of Bauschke and coauthors (2004) by induction on complete sweeps.
- The classical increment added 126 theorems and 42 definitions, all with individual explanations and sources. The full library reached 30 modules, 281 named theorems, 123 definitions, 229 helpers, 1,625 distinct dependency pairs and six separate recursive references. At this point 215 entries had individual explanations and 183 had source correspondence.
- Maintained [edition fingerprints and page numbers](../References/reading.json), a [reading guide](../References/Classical.md), a [generated index](../References/ClassicIndex.md) and a [formalization map](../Verification/formalization.json). Forty seeds yielded 512 titled records and 1,041 citation fields, including 646 with DOIs. Five identifiers or aliases were unmatched. Checked selected pages and SHA-256 fingerprints of 14 primary documents. The repository stores references and hashes without redistributing the PDFs. Reviewed the public organization of Lean-PF and MIT LAMM without rebuilding either project.
- Wrote the [classical outline](Blueprint/Classic.md) first. Used the pinned Mathlib with the following cache request, then tested each module with `lake env lean DDM/<module>.lean`.

```sh
lake exe cache get Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.SpecificLimits.Normed Mathlib.Tactic.FieldSimp
```

- `lake build` completed 5,720 jobs. `lake env lean Verification/Scripts/Audit.lean` checked 633 declarations against the same allowed axiom set. Each of the 30 module replays returned zero.
- Ran `python Verification/Scripts/references.py ../work --refresh` and regenerated the snapshot, atlas and site. Verified local PDF hashes, Lean line numbers and Markdown links separately. Revision `978363f` included the graph and inventory. The browser tests covered seven views at two sizes, search, navigation between sources and declarations, SVG export and absence of external requests.
- One development check rejected a stale index with 29 modules. After importing, verifying and regenerating the new module, the Windows verification command with `--train` returned zero, including the earlier numerical regression tests. [Linux CI for 978363f](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49504604797) passed the refit, build, audit, replay and graph checks.
- At this stage the rectangle proof assumed a sequence of harmonic solutions. The next tasks were harmonicity of uniform limits, closedness and bounded splitting, and the connection between boundary value problems and abstract projections. The original disk-and-square construction remained open in the project. See the [classical roadmap](ROADMAP.md) and [theorem register](THEOREMS.md).

## 9. From boundary data to convergence, stopping and material contrast

**Choice of problems.** The project focused on the Laplace equation in two overlapping rectangles and a one-dimensional equation in two materials. The [research audit](Blueprint/ResearchAudit.md) compares the public statement of `joint_slope_iff` in Lean-PF. No external build was performed. The earlier H2 result assumed the local solutions and therefore could not construct them from the data.

**Overlap.** Revision `1c51d82` added limits of real parts of entire functions, one-sided extensions, corner interpolation, maximum comparison, a solution on the closed rectangle and an alternating iteration. The new `end_to_end` result starts from geometry, compatible continuous boundary values and a compatible initial trace. Further results cover a stopping criterion, a premature stopping example and the necessary and sufficient condition for uniform convergence on varying geometries. See [the derivation](Blueprint/Rectangle.md) and [Linux CI for f86943a](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49512228047).

**Nonoverlap.** Revision `b3fff22` starts from independent continuous normalized sources and matched weighted flux. It establishes existence and uniqueness of the transmission pair, the exact interval for uniform convergence of both fields from every initial value, an optimal one-step update and a counterexample to half relaxation on equal lengths. See [the derivation and rational example](Blueprint/Layers.md).

**Sources and graph.** The [historical guide](../References/Classical.md) gained sources on separation of variables, a posteriori stopping, heterogeneous diffusion and complex analysis. The classical track reached 20 modules, 49 groups, 190 theorems and 67 definitions, all with formulas, hypotheses, proof notes and source correspondence. The full library contained 39 mathematical modules, 345 named theorems, 148 named definitions and 266 helpers. The graph recorded 2,824 type and body references between 2,070 distinct pairs, with six recursive references stored separately. Reachability was checked. Existence and error estimates retain their actual dependencies.

**Windows checks.** Tested individual files with `lake env lean`, then ran `lake build`, `lake env lean Verification/Scripts/Audit.lean` and `python Verification/Scripts/replay.py`. All 39 modules replayed successfully. Repeating the batch reproduced the checked-in replay log line by line. The axiom closure of each declaration was a subset of `propext`, `Classical.choice` and `Quot.sound`. No placeholders or additional axioms were accepted. Regenerated the snapshot, atlas and site and ran `python Verification/Scripts/site.py --check`. The atlas had 493 leaves and 61 imports. The inventory had 304 individual explanations. `node Verification/Scripts/ui.cjs` passed eight views at two viewport sizes offline, including the stopping example. `python Experiments/check.py --check` passed rational D–N, overlap and modal tests. Reran the Python examples in both mathematical notes.

**Linux checks.** Both jobs passed for [revision ae27be9](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49513452712), including the pinned build, audit, module replay, inventory and refit.

**Limits.** The results require the specified geometry, data and exact local solves. Certifying a whole-edge bound from discrete samples remains a separate interpolation question. Other priorities include the worst-case weight under unknown contrast and locally uniform harmonic limits. The original disk-and-square geometry, general decompositions and the other roadmap branches remain separate tasks. There is no claim to priority or exhaustive coverage.

## 10. English edition

The mathematical sources remain at `b3fff22`. Revision `db4cac9` updated the explorer, declaration titles, source notes and generated indexes in English. [Linux verification](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49517283443) passed both jobs. Revision `9500529` updated the introduction, derivations, experiment guide and literature notes. The [verification run for those guides](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49519255151) passed both jobs on the same mathematical sources, including all 39 module replays. The remaining changes cover the project instructions, roadmap, research log, graph conventions, bibliography, theorem register, conjectures and verification guide.

Compared the English edition with `2fe2795`. All 493 named declarations retained their identifiers, Lean statements and source, axiom closures, source associations and formal neighbors. The graph retained all classified edges, recursive references, topological order and source revision. The offline tests exercised all eight views at desktop and phone widths. Checked 540 local Markdown links across 24 documents, reran the two embedded Python examples and checked all 117 tracked files for language consistency. The earlier Git history is preserved.

## 11. Classical convergence, quantitative rates and a proof correction · 2026-12-15

**Starting point.** Preserved all 39 mathematical files at `1faccc8`. Comparing the old kernel export against the expanded one found identical records for every one of the earlier 759 declarations, including the types, bodies' constant references and axiom closures. All 2,824 prior typed edges remain present.

### Mathematics

| Revision | Checked work | Key distinction |
|---|---|---|
| `f1a83b6` | [Closed sums, cyclic products, harmonic limits, sampled estimates and material uncertainty](Blueprint/ClassicalExtensions.md) | A covering grid and independent regularity bound suffice for a stopping test. A grid alone misses a tailored harmonic mode. |
| `fa00f2b` | [Exact Xu–Zikatanov identity](Blueprint/XZ.md) | Derive coercivity by uniform boundedness, solve the loss equation by Lax–Milgram and construct a minimizing split. |
| `2cf2e9e` | [Sharp matrix transmission](Blueprint/SharpDN.md) and strong versus uniform convergence | Compactness yields extremal energy ratios. A genuine upper mode proves necessity. For a finite sequence of exact corrections, density and full span characterize different properties. |
| `c9833c0` | [Two-coordinate counterexample](../DDM/MetricExample.lean) | The optimal energy step can increase the Euclidean error even though every initial trace converges. |
| `ad4fd21` | [One orbit above a prescribed null sequence](Blueprint/Slow.md) and a concrete pair in a sequence space | Signed perturbations and a geometric tail bound deliver one vector for all times. The example uses one pair for all target sequences. |
| `8b2e89a` | [A failed decomposition](../DDM/Obstruction.lean) | Check the coordinate recurrence, trivial intersection, nonclosed sum and the scaled witness from the 2007 correction. |
| `010bcca` | [Step 2 hypotheses](../DDM/Threshold.lean) | Choose increasingly sparse unit pairs after receiving the entire threshold sequence. The disputed equality can fail even under all three off-diagonal orthogonality tests. |

The [comparison of the 1997 proof with its correction](Blueprint/Obstruction.md) is a test of a specific argument. We attribute the original counterexample to its published authors. The slow convergence proof is independent of the failed step.

### Research trail and implementation choices

- The [classical guide](../References/Classical.md) follows the projection route through Halperin, the 1997 proof, its correction and the later product dichotomy. The sampling and nonoverlap results are scoped to their own models. No novelty claim is made.
- The [reading records](../References/reading.json) now number 66, including 16 Mathlib sources. Preserved fingerprints for 22 PDFs and one PostScript edition. We inspected the source-hosted 1997 argument on pp. 31–32 and the separate correction, printed pp. 10–12. Full bibliographic coverage is open.
- The [identifier audit](../References/Identifiers.md) and `62968c0` resolve five aliases to 513 distinct DOI records without overwriting the original reference strings. The [395 fields without a DOI](../References/Unlinked.md) remain a position-based reading queue. There are 646 DOI-bearing citation records with 644 distinct pairs.
- The [classical mapping](../Verification/formalization.json) now covers 32 modules, 74 groups, 302 theorem entries and 105 definitions. The full library gained 12 modules, 112 named theorems and 38 definitions. Its 51 modules now contain 457 named theorem entries, including the projection-instance proof, and 186 named definitions. The kernel export contains 1,051 declarations, including 408 helpers. Helpers are excluded from the 643 named declarations.
- The proof graph has 2,821 body references and 1,218 type references across 2,945 distinct pairs. Twelve recursive references are separate. The [extraction checks](../Verification/Scripts/check_classical.py) verify the full classified edge set, 43 body-only paths, exact statements of the grouped entries and the citation multiset. See the [proof walkthrough](../Verification/ProofPaths.md) for examples.

### Verification

On Windows, ran `lake env lean` during development, `lake build` and `lake env lean Verification/Scripts/Audit.lean` for the integrated snapshots. The final build completed 6,042 jobs including library dependencies. The final audit covered all 1,051 declarations. Every axiom closure is a subset of `propext`, `Classical.choice` and `Quot.sound`. The [replay log](../Verification/replay.txt) combines the first 44 independent replays with individual `lake env leanchecker -v` runs for the seven further modules, each against its final built code. All 51 exited successfully. The [snapshot](../Verification/snapshot.json) pins the Lean source revision separately from later index and documentation changes.

Regenerated with `python Verification/Scripts/snapshot.py`, `python Verification/Scripts/atlas.py` and `python Verification/Scripts/site.py`. The atlas has 643 named leaves and 90 imports. Ran `python Verification/Scripts/site.py --check`, `python Verification/Scripts/check_classical.py` and `python Experiments/check.py --check`. The rational checks covered 16,800 transmission, 1,539 overlap and 4,608 modal cases. In-memory negative tests rejected an altered strict inequality, a missing proof edge and a lost original DOI.

The offline test `node Verification/Scripts/ui.cjs` passed all eight views at two viewport sizes. After visual review we separated two overlapping concept labels and rerouted long arrows in `0b61337`. The test also checks module bounds, line occlusion, arrow endpoints, source lookups and DOI searches. The [Linux run for the complete formalization](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49533245482) and [the layout revision](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49533671000) passed both jobs.

Rechecked all 23 source-file fingerprints using the local editions. Verified the code snippets for layered transmission, sampling diagnostics, reference classification and the eight proof dependency counts. The walkthrough's links resolve to the named declarations. The downloaded editions stay outside the repository.

### Scope of the comparison

The fixed-grid comparison uses a common trace and reference solution as a regression check. The [theory guide](ROADMAP.md) describes the role of the geometric assumptions.

## 2026-12-15 · Overlapping finite elements and five research figures

Reorganized the [overview](../README.md) around the mathematical claims. The [plotting notes](../Experiments/Figures/README.md) connect the existing Lean declarations to data, scripts and assumptions. [MIT LAMM](https://github.com/lamm-mit/multiscale-fracture-lean) informed the distinction between proofs and numerical checks. [Lean-PF](https://github.com/dazhizhao/Lean-PF/blob/main/experiments/release_atlas/plots.py) informed the layout of figures, labels and scales. Lean-DDM supplies its own numerical fields and curves.

Added the overlapping P1 experiment on a rectangle with prescribed harmonic data. The discrete two-mode recurrence matched the returned trace for 279 pairs of subdomain solves within absolute tolerance $3\times10^{-12}$. For widths $1/16,1/8,1/4,1/2$ the first completed sweep counts to nodal error at most $10^{-8}$ were 48, 25, 13 and 7 on each mesh. The first-mode factor differences fell by approximately four with each refinement. These are measurements for a fixed domain and trace. The derivation for the nodal stencil is written in the figure notes.

Rechecked `python Experiments/check.py --check`, `python Experiments/trace_operator.py --check`, `python Figures/render.py --check`, `python Figures/render.py --test`, `python Verification/Scripts/site.py --check` and `python Verification/Scripts/check_classical.py`. Reviewed all twenty panels at README width. The PNG and SVG exports use the same data. A portable CI step checks numerical agreement, panel headers, shared keys and rendering. Byte comparisons depend on the reference font and rendering environment.

The numerical study distinguishes nodal and interpolation errors. See the [theory guide](ROADMAP.md) for the relation to the discrete estimates.

## 2026-12-17 · Two-way transfer and uncertainty

- [Trace recovery](../Supplements/Recovery/README.md) derives the sharp finite-cycle lower bound, the exact optimal error from a noisy observation and the reduced-patch formula for that error. The program quantifies over all deterministic decoders on the given observation space.
- [Source register](../Supplements/Recovery/Sources.md) compares 52 works with 44 Lean statements. The matched passages include Kolev and Pazner on transfer, Foucart and Liao on optimal recovery, and the two distinct FE–NO exchanges. The IQN–ILS reading pointer now opens the history construction on PDF p. 10.
- [Verification](../Supplements/Recovery/verification.txt) uses the pinned toolchain, existing core and 69 checked supplement dependencies. Both new modules were compiled and individually replayed, with 16 named theorems, 4 definitions and 24 total kernel records. No axiom outside the three standard dependencies appeared. The augmented graph has 2,883 declarations and 11,915 non-self pairs. The core snapshot retains its own scope.
- [Dense recomputation](../Supplements/Recovery/results.json) checks 528 small masks, 16 larger cases and four algebraic controls. The largest one- or two-cycle absolute mode discrepancy was below 5.2e-15. The noise level is a chosen budget, independent of learned-model data.
- For finite square transfer matrices a positive least gain gives an inverse. An additional FE query or load input changes the observations.

## 2026-12-17 · Overlap, directional errors and solver coupling

- [Mathematical arguments](../Supplements/SolverBridge/README.md) start with a positive definite three-node model. For any positive local error budget a shared continuous map gives a two-cycle from zero under the additive overlap update. The exact contraction and the uniform trajectory estimate still hold. A Banach-space proof characterizes convergence by the signed defect, with a separate assembly theorem for arbitrary finite overlap.
- For two Schur forms we proved a sharp worst-case cutoff for a one-direction minimal-residual search. Checked arbitrary candidates and moving subspaces converge under the stated test. Exact interior reconstruction gives full-field convergence and an energy certificate. Other results treat grid-dependent transfer uncertainty and the effect of scaling Newton equations.
- [Seventeen more sources](../Supplements/SolverBridge/Sources.md) include the exact passage in Huang et al., Appendix C, and the antecedents in Birken, Rao, Saad and Chaouqui et al. Root reading counts include overlaps and supplementary scopes. The two chapter bibliographies compiled together with 69 keys. The historical bibliography also contains leads. No priority claim.
- [Strict checks](../Supplements/SolverBridge/verification.txt) cover 13 modules in two batches, 86 named theorems, 195 kernel records and 670 local references. The integrated dependency export has 3,078 declarations and 12,583 non-self pairs. These supplements have a separate replay from the root CI. [Numerical tests](../Supplements/SolverBridge/comparison.py) checked an exact triangle assembly, the two-cycle and 12 full-field comparisons. The directions were manufactured.
- We chose the maximum norm for nodewise overlap and the receiving Schur product for the line search. The latter requires a true residual, which can be costly.
