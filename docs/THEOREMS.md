# Theorem register

## Comparing two learned displacement maps

For independent maps with offsets of lengths $A,B$, contraction bounds $p,q$ and displacement residual tolerances $u,v$, model B has strictly smaller error for every admitted pair exactly when

```math
(1+p)(B+v)<(1-q)(A-u).
```

Both maps are centered at a common FE solution and satisfy the [ball and offset hypotheses](../References/Interfaces/Coupling/Comparison.md#sharp-bounds-at-a-finite-stop). The [finite comparison](../References/Interfaces/ForceLoop.lean#L29709) uses opposite radial slopes to attain both extrema. The [accuracy budget](../References/Interfaces/ForceLoop.lean#L29762) includes a target covering the entire ball.

## Accuracy of a learned subdomain solve

The physical balance $R$ vanishes at the reference trace $z$. The learned balance $M$ includes the same applied load, normal convention and force transfer. All comparisons below fix the load and any internal state.

| Quantity | Hypotheses and conclusion | Proof and example |
|---|---|---|
| Simultaneous acceptance | An upper growth bound for $M$ at $z$ gives an exclusion test. A positive lower growth bound gives an accuracy guarantee for all returns in the tested region. Both estimates admit affine equality cases. | [Residual and trace bounds](../References/Interfaces/Coupling/Bounds.md) |
| Order along a force path | For two contractions of bounds $k,g$ in a real Hilbert space of dimension at least two, uniform order over the class holds exactly if $k^2+\max(k,g)^2\le1$. If the physical map is affine the test becomes $k^2+g^2\le1$. | [Order of the force path](../References/Interfaces/Coupling/Path.md) |
| Reaction estimate | Given one residual in reference energy coordinates and a two-point sector bound, the harmonic test uniquely minimizes the largest compatible error on a nonzero trace space. | [Condensation and correction](../References/Interfaces/Coupling/Correction.md) |
| Refresh interval | With physical radial factor $k$, learned Lipschitz bound $g$ and measurement error at most $\delta$ times the observed norm, the uniform condition for every restart schedule is $(k+\delta)/(1-\delta)+2g<1$. | [Sharp restart estimates](../References/Interfaces/Coupling/Restart.md) |
| Stability of accelerated steps | Examples distinguish a wrong equilibrium from loss of stability. The secant results specify the retained differences and the rules for a degenerate denominator. | [Accelerated iterations](../References/Interfaces/Coupling/Bar.md) and [diagnostics](../References/Interfaces/Coupling/Diagnostics.md) |

For a *changing linear discrepancy* the [finite-product formula](../References/Interfaces/Coupling/Weights.md) gives the least transverse measurement weight for exponential decay at every fixed subcritical budget. A separate minimization concerns a common quadratic form. Both thresholds are asymptotic to $t^3/(4m)$ as the shift $t$ tends to infinity with minimum baseline price $m$ fixed.

[Nonlinear proofs](../References/Interfaces/ForceProofs.md) · [Weighted products](../References/Interfaces/Proofs.md) · [Proof routes](Foundations.md)

## Weighted measurements and changing interface reactions

The [exchange model](../References/Interfaces/Exchange.md) uses the step $(tI+A)/(t+2)$ with $t\ge0$, nonnegative work of $I-A$ and a common fixed point. The measurement basis is orthonormal in a real finite-dimensional space of dimension at least two. The first two rows use the two least positive column weights $a\le b$ in a basis with all weights positive. The product rows use unit weights and squared budget $B\ge0$ at every step.

| Quantity | Sharp statement | Lean |
|---|---|---|
| Single-step failure | Minimum squared cost $a m_t(b/a)$ | [Threshold](../References/Interfaces/DualPrimal.lean#L20663) |
| Fixed spectral failure | Minimum of $(2t+2)^2a$ and $(2t+4)(a+b)$ | [Threshold](../References/Interfaces/DualPrimal.lean#L20634) |
| Products of length $m$ | Sharp squared ratio $L(t,B)^{2m}$ | [Attainment and bound](../References/Interfaces/DualPrimal.lean#L20908) |
| Uniform exponential decay | Equivalent to $B<4(t+1)$ | [Criterion](../References/Interfaces/DualPrimal.lean#L20924) |
| Constant relaxation | Unique minimizer for each positive length, with transition at $6-2\sqrt5$ | [Minimization](../References/Interfaces/DualPrimal.lean#L20104) · [Powers](../References/Interfaces/DualPrimal.lean#L20163) |

For the [square probe experiment](../References/Interfaces/Allocation.md#measurements-and-failure-costs) at quarter relaxation, each scenario attenuates one column. The divisor bounds and the strict gap between the two smallest divisors enter the [crossing theorem](../References/Interfaces/DualPrimal.lean#L21319) and the [optimal design](../References/Interfaces/DualPrimal.lean#L21794). The [spectral endpoint](../References/Interfaces/DualPrimal.lean#L21832), [strict order](../References/Interfaces/DualPrimal.lean#L21926) and [strict chord inequality](../References/Interfaces/DualPrimal.lean#L21912) describe the active part of the frontier.

### Changes of operator, metric and information

All three studies concern a common fixed point and linear discrepancies satisfying the work inequality above. The first uses a distinguished unit-weight direction. The second permits a new isotropic budget at each step. The third replaces the basis by a tight frame.

| Hypotheses | Conclusion | Lean |
|---|---|---|
| All other weights at least $((t+2)(2t+1))^2$ | Uniform geometric decay for arbitrary admissible products exactly below $(2t+2)^2$ | [Equivalence](../References/Interfaces/DualPrimal.lean#L22303) |
| Weights $(1,g)$ with $1\le g<(t+1)^2$ | A nonzero error returns below that budget. All fixed steps are stable at the constructed cost if $(2t+2)^2\le(2t+4)(1+g)$. | [Construction](../References/Interfaces/DualPrimal.lean#L22990) · [Separation](../References/Interfaces/DualPrimal.lean#L23012) |
| Stagewise separation of normalized weights, budgets at most the normalized sign-reversal cost | A finite product with one change-of-energy factor for each pair of adjacent steps | [Product](../References/Interfaces/DualPrimal.lean#L23119) |
| Isotropic stage budgets and prescribed weights | The product of individual gains is attained for every initial vector | [Exact gain](../References/Interfaces/DualPrimal.lean#L22642) |
| Nonzero initial error, deterministic policies observing the current discrepancy | The product of optimal gains is the least guarantee. At one step the greatest simultaneous quadratic penalty is $(1-G^2)/v^2$. | [Minimax](../References/Interfaces/DualPrimal.lean#L22686) · [Coefficient](../References/Interfaces/DualPrimal.lean#L23203) |
| One attenuated probe in a tight frame of bound $b$, least surviving weight $a>0$ | Exact one-step and fixed spectral failure costs use weights $a,b$ | [Thresholds](../References/Interfaces/DualPrimal.lean#L22787) |
| More probes than dimensions, common loss strictly between zero and one | At fixed bound and count, every unequal tight frame has strictly smaller margins than an equal-length tight frame | [Equal energies](../References/Interfaces/DualPrimal.lean#L22849) · [Strict comparison](../References/Interfaces/DualPrimal.lean#L22912) |

## Partial observations and optimal probes

Here $r$ is the number of test columns in dimension $n$, and $s_i\ge1$ determines the lost fraction $1/s_i$ of column energy. The total initial energy is one. The [notation and proof](../References/Interfaces/ProbeDesign.md) distinguish the symmetric fit from the arbitrary linear reaction discrepancy.

| Hypotheses | Conclusion | Lean |
|---|---|---|
| Positive trace score and prescribed directional floor | A scalar budget with lower bounds on every scale is equivalent to feasibility of the two scores. | [Reduction](../References/Interfaces/DualPrimal.lean#L14116) |
| Feasible floor and positive leverage profile | All maximizing designs have the prescribed scales and a Parseval factor of prescribed column lengths. | [Equality](../References/Interfaces/DualPrimal.lean#L15451) |
| Strict floor slack | Exact bisection brackets a supporting parameter with geometric decay of the bracket width. | [Bisection](../References/Interfaces/DualPrimal.lean#L14977) |
| Positive profile, including repeated strengths | A strict tail comparison characterizes [interior corners](../References/Interfaces/Corners.md#the-finite-test). | [Criterion](../References/Interfaces/DualPrimal.lean#L16989) |
| Positive dimensions and arbitrary strengths | The number of corners is at most the dimension minus one. The bound is attained whenever there are at least as many probes as dimensions. | [Bound](../References/Interfaces/DualPrimal.lean#L16972) · [Construction](../References/Interfaces/DualPrimal.lean#L17517) |
| Positive discrepancy allowance and positive exterior gain bound | A directional floor characterizes the [uniform linear step bound](../References/Interfaces/LinearStep.md) over admissible matrix triples. | [Equivalence](../References/Interfaces/DualPrimal.lean#L17744) |

## Reaction constraints and nested errors

| Setting | Statement | Lean |
|---|---|---|
| Isotropic nominal operators, symmetric positive semidefinite trial reaction, positive attainable directional ceiling | The least uniform gain is the maximum of the two endpoint gains. | [Minimax](../References/Interfaces/DualPrimal.lean#L18087) |
| Six strengths and fixed relaxation $1/4$ | The set of gain-minimizing designs is given by a directional floor. The best trace score has a jump at $c=1$ and five interior corners on the plateau in $z=c^2/25$. | [Designs](../References/Interfaces/DualPrimal.lean#L18215) · [Jump](../References/Interfaces/DualPrimal.lean#L18283) · [Corners](../References/Interfaces/DualPrimal.lean#L18391) |
| Same stiffnesses with a common variable relaxation | The Richardson weight minimizes the least attainable uniform gain. Positive work without reciprocity does not imply the fixed-weight bound. | [Relaxation](../References/Interfaces/DualPrimal.lean#L18445) · [Shear](../References/Interfaces/DualPrimal.lean#L18505) |
| Contractive composition, convergent iterates and a fixed point | The signed defect tends to zero exactly when the limit is the fixed point. Two constant errors can cancel. | [Criterion](../References/Interfaces/DualPrimal.lean#L18553) · [Counterexample](../References/Interfaces/DualPrimal.lean#L18643) |
| Two convergent trajectories with equal inner errors and opposite outer errors, uniform inverse estimate | The two limits are exact if and only if the errors separately tend to zero. | [Paired criterion](../References/Interfaces/DualPrimal.lean#L18733) |

## Test directions and matrix approximation

| Hypotheses | Statement | Formal result |
|---|---|---|
| Reference trace pair, $\tau=28$, $h>1/8$, linear coefficient $7/23$ | The greatest quadratic coefficient in offset distance is $5075/36501$. | [Sharpness](../References/Interfaces/DualPrimal.lean#L9189) and [strict growth](../References/Interfaces/DualPrimal.lean#L9179) |
| Real symmetric traceless plane, target $I_2$ | The Euclidean extrema are zero for a fit to one input and one for a fixed operator. | [Plane](../References/Interfaces/DualPrimal.lean#L9398) |
| Real symmetric residual of trace $n$, positive dimensions $n,r$ | The smallest fixed ceiling for normalized blocks is one. | [Fixed operators](../References/Interfaces/DualPrimal.lean#L9482) |
| Same space, $1\le r<n$ | Every input admits a residual with zero loss. | [Annihilator](../References/Interfaces/DualPrimal.lean#L9432) and [optimal guarantee](../References/Interfaces/DualPrimal.lean#L9495) |
| Same space, $r=n$ | The normalized coordinate frame forces unit squared loss. | [Full frame](../References/Interfaces/DualPrimal.lean#L9505) and [three dimensions](../References/Interfaces/DualPrimal.lean#L9524) |

[Details of the residual substitution](../References/Interfaces/BlockTests.md#one-approximation-for-several-vectors) · [Source comparison](../References/Interfaces/ScalingSources.md#two-real-tests-in-matrix-approximation)

## Scalar and matrix weights for BDDC

[Source comparison](../References/Interfaces/ScalingSources.md) · [Blueprint](Blueprint/Contrast.md) · [All interface theorems](../References/Interfaces/Proofs.md)

| Hypotheses | Statement | Formal result |
|---|---|---|
| Two finite-dimensional real SPD trace forms, nonzero proper jump space | The extreme eigenvalues are one and the maximum jump quotient. | [Spectral equivalence](../References/Interfaces/DualPrimal.lean#L2254) |
| Same assumptions | A single maximizing jump gives the unique optimal scalar. Its directional cost bounds the relative loss at every competing weight. | [Scalar saddle point](../References/Interfaces/DualPrimal.lean#L2283) |
| Positive triangle coefficients on two reflected grids, at least two edge intervals, two-sided pointwise comparison | The worst field attains the larger of the two proportional endpoint factors. | [Minimax weight](../References/Interfaces/DualPrimal.lean#L1542) |
| Two grounded systems with identical observed diagonal blocks | The best common scalar costs a factor $(p+1)^2/(4p)$ relative to full information. No scalar rule on these observations has a uniform guarantee. | [Sharp factor](../References/Interfaces/DualPrimal.lean#L2880) and [obstruction](../References/Interfaces/DualPrimal.lean#L2934) |
| Finite-dimensional SPD forms and a nonzero proper jump space | The restricted deluxe correction minimizes the largest eigenvalue over linear corrections on the jump space. | [Matrix minimum](../References/Interfaces/DualPrimal.lean#L3242) |
| The ratio on the jump space lies between $1/p$ and $p$ | Equal weights cost at most $(p+1)^2/(4p)$ times any matrix choice. With two dual and two primal variables this factor is sharp for rules from diagonal blocks to a scalar. | [Upper bound](../References/Interfaces/DualPrimal.lean#L3286) and [matching pair](../References/Interfaces/DualPrimal.lean#L3314) |
| The two grounded systems above | One matrix attains both informed optima. | [Value](../References/Interfaces/DualPrimal.lean#L3341) and [equality of corrections](../References/Interfaces/DualPrimal.lean#L3356) |
| SPD completions of dual blocks with diagonal entries $(p,1)$ and $(1,p)$ on a four-dimensional trace space, $p\ge1$ | The condition number of equal averaging divided by the deluxe value is exactly $(p+1)^2/(4p)$ for every completion. | [Reciprocal modes](../References/Interfaces/DualPrimal.lean#L3482) and [completions](../References/Interfaces/DualPrimal.lean#L3529) |
| Two grounded branches with independent strengths $0\le q,r\le p$ | The condition number is the larger of two scaled quadratics. The unique optimal scalar is one of the individual minima or their interior crossing. | [Spectrum](../References/Interfaces/DualPrimal.lean#L3685) and [optimal scalar](../References/Interfaces/DualPrimal.lean#L3866) |
| Equal strengths in this family | The best informed scalar costs $(p+1)^2/(4p)$ times the matrix optimum. | [Sharp gap](../References/Interfaces/DualPrimal.lean#L3721) and [rational example](../References/Interfaces/DualPrimal.lean#L3730) |
| The two specified three-coordinate SPD forms, one primal coordinate and arbitrary real diagonal corrections | One pair for all jumps gives $7/4$ uniquely at $(5/8,5/8)$. A pair chosen for each real jump gives worst value $28/17$. | [Elimination](../References/Interfaces/DualPrimal.lean#L3918), [uniqueness](../References/Interfaces/DualPrimal.lean#L3960) and [strict gap](../References/Interfaces/DualPrimal.lean#L4005) |
| Same trace pair with two entries in a symmetric interval about $1/2$ | The optimal fixed pair is unique. The gap opens above $1/8$ and reaches $7/68$ at $4/17$. | [Fixed operator](../References/Interfaces/DualPrimal.lean#L5001) · [thresholds](../References/Interfaces/DualPrimal.lean#L4734) · [gap](../References/Interfaces/DualPrimal.lean#L4716) |
| Same jump for the bounded and unrestricted fits | The supremum of the difference is $7/17$ for $h\ge1/17$. It is approached off the axes and vanishes on them. | [Limit](../References/Interfaces/DualPrimal.lean#L5634) · [attainment](../References/Interfaces/DualPrimal.lean#L5560) · [restricted ratios](../References/Interfaces/DualPrimal.lean#L5689) |
| Aligned jumps with rescaled ratio in $[0,1]$ and $h\ge1$ | The first correction has sharp maximum $56/7803$. Its finite-width counterpart peaks strictly to the left of one third. | [Uniform estimate](../References/Interfaces/DualPrimal.lean#L5830) · [motion](../References/Interfaces/DualPrimal.lean#L6138) · [first term](../References/Interfaces/DualPrimal.lean#L6090) · [second term](../References/Interfaces/DualPrimal.lean#L6207) |
| [Local matrices with common primal entry](../References/Interfaces/Phases.md) $\tau/2$, $\tau>16$, real box centered at $1/2$ | The ratio is at most $8-4\sqrt3$. Its maximum and the maximum physical difference occur exactly at $\tau=80/3$ and $h\ge1/4$. | [Definiteness](../References/Interfaces/DualPrimal.lean#L6807) · [operator](../References/Interfaces/DualPrimal.lean#L7347) · [comparison](../References/Interfaces/DualPrimal.lean#L8663) |
| Same family with $0<b<1/2$ | The unique maximizing ratio in the intermediate region has no continuous selection across the tie. At fixed $b=1/4$ the incoming limit is $\sqrt6-2$. | [Root](../References/Interfaces/DualPrimal.lean#L6699) · [selection](../References/Interfaces/DualPrimal.lean#L7476) · [limit](../References/Interfaces/DualPrimal.lean#L7592) |
| Normalized quotient with $0\le b<1$, two real jump coordinates and $a\ge0$ | Two tests suffice. Every optimal second moment has rank two exactly when the minimum and maximum fail to commute. | [Value](../References/Interfaces/DualPrimal.lean#L8082) · [rank](../References/Interfaces/DualPrimal.lean#L8047) · [realization](../References/Interfaces/DualPrimal.lean#L8141) |
| Two normalized jumps $(1,1)$ and $(1,-1)$ with $\tau=28$, $h=1/4$ | At probability $13/20$ of the aligned jump the mean forces $7/4$. It exceeds $28/17$ precisely on $(13/34,143/150)$. | [Maximum](../References/Interfaces/DualPrimal.lean#L8286) · [probabilities](../References/Interfaces/DualPrimal.lean#L8394) |
| $\tau>56/3$ and $4h>z$ in the same family | The sharp linear growth coefficient per unit offset is $2mz(1-z^2)/\Delta$. The largest slope occurs near $b=0.271838$. | [Slope](../References/Interfaces/DualPrimal.lean#L8539) · [maximum](../References/Interfaces/DualPrimal.lean#L8850) · [enclosures](../References/Interfaces/DualPrimal.lean#L8894) |
| $\tau>56/3$, $4h\ge z$ and the [tilt](../References/Interfaces/Phases.md#sensitivity-of-a-fixed-operator) is negative | With the linear term fixed, the quadratic coefficient $mz^2/\Delta$ is sharp. At $\tau=208/9$ equality holds for a displacement of $7/24$. | [Witness](../References/Interfaces/DualPrimal.lean#L9008) · [optimality](../References/Interfaces/DualPrimal.lean#L9053) · [example](../References/Interfaces/DualPrimal.lean#L9091) |

## A vertex preconditioner on reflected grids

The [assembled form](../References/Interfaces/DualPrimal.lean#L814) uses two scalar multiples of one Schur form. The [minimum-energy lift](../References/Interfaces/DualPrimal.lean#L838) defines the coarse basis. The [partial solve](../References/Interfaces/DualPrimal.lean#L593) and [spectral identity](../References/Interfaces/DualPrimal.lean#L862) give the [refinement result](../References/Interfaces/DualPrimal.lean#L868) for every pair of resolutions with at least two intervals on each edge. See the [five figures and numerical checks](../References/Interfaces/Mesh.md).

## Comparison and interface spectra

For nonnegative directed stencils, the [least path rank](../References/Columns/ColumnCut.lean#L1255) gives a comparison proof and [a criterion for bijectivity](../References/Columns/ColumnCut.lean#L1315). The [projection index](../References/Interfaces/Proofs.md) links the energy bounds, transfer, exclusion of Jordan chains and unit multiplicity identity. The [source comparison](../References/Interfaces/README.md#source-comparison) records the assumptions on the multiplier space.

## Optimal cuts on chains and rectangular grids

The [separate proof index](../References/Columns/Proofs.md) covers 71 results, including the [resistance bracket](../References/Columns/ColumnCut.lean#L714), [bounded response theorem](../References/Columns/ColumnCut.lean#L532), [existence and optimality](../References/Columns/ColumnCut.lean#L443) and [independent row cuts](../References/Columns/ColumnCut.lean#L555). See the [mathematical scope](../References/Columns/ColumnCut.md) before applying them.

The [directed budget theorem](../References/Columns/ColumnCut.lean#L921) gives the least minimizing boundary. Its [finite-horizon version](../References/Columns/ColumnCut.lean#L1047) allows a different admissible cut at every step. [Order preservation](../References/Columns/ColumnCut.lean#L1099) gives attainment, and the [perturbation estimate](../References/Columns/ColumnCut.lean#L1148) separates overestimation and underestimation. The [scope review](Coverage.md) groups each theorem by its assumptions and conclusion.

## Fixed reference iteration

The [identity](../Supplements/Probes/MomentumIdentity.lean#L18) yields the [finite-step estimate](../Supplements/Probes/MomentumRun.lean#L52). The [explicit policy](../Supplements/Probes/MomentumPlan.lean#L49) initializes at opposite traces, uses a fixed reference solve and attains the adaptive energy bound. A [scalar counterexample](../Supplements/Probes/Momentum.md#testing-the-initialization) checks the importance of this start.

## Optimal adaptive measurements

For a finite-dimensional real space, fixed load and the full proportional stiffness interval, [compliance width](../Supplements/Probes/GameOptimal.lean#L59) and [squared energy loss](../Supplements/Probes/GameEnergy.lean#L99) have exact minimax thresholds. The dimension hypotheses and response model are part of the [proof](../Supplements/Probes/Adaptive.md).

## Measurements of linear interface reactions

[Derivation](../Supplements/Probes/README.md) · [Full Lean statements](../Supplements/Probes/claims.csv) · [Dependencies](../Supplements/Probes/Paths.md) · [Reading notes](../Supplements/Probes/Sources.md)

| Result | What is quantified |
|---|---|
| [Column update](../Supplements/Probes/ReactionData.lean) | Exact compatibility with an ordered pair of symmetric forms, including singular gaps and dependent columns. |
| [Weighted trace](../Supplements/Probes/README.md#the-minimax-displacement) | A uniform upper bound at a spectral cap. At a saturating direction an adverse completion proves sharpness for the full interval. |
| [Condensation](../Supplements/Probes/README.md#what-survives-static-condensation) | Every intermediate trace form lifts to a full stiffness in the unrestricted positive definite interval. |
| [Many subdomains](../Supplements/Probes/LocalAssembly.lean) | Exact variational test for a trial with independent local intervals and a positive definite assembled lower form. |
| [Stopping](../Supplements/Probes/StoppingBand.lean) | For a measured trial the lower stiffness gives the largest possible loss. |
| [Contraction](../Supplements/Probes/CenterRun.lean) | The same spectral cap bounds the compliance width and squared loss at every center query. |
| [Optimal information](../Supplements/Probes/OneQuery.lean) | Sharp threshold and all optimal deterministic one-column queries for proportional bounds in dimension at least three. |

## A nonlinear trace iteration with inexact fields

[Mathematical development](../Supplements/Atlas/NonlinearLift.md) · [Source-level dependencies](../Supplements/Atlas/Paths.md) · [Verification](../Supplements/Atlas/verification.txt)

| Result | Hypotheses and conclusion |
|---|---|
| [Material law](../Supplements/Atlas/NonlinearLift.lean#L46) | Positive strain scales, nonnegative strength and work-adjoint contractions imply a monotone perturbation with Lipschitz constant $9c/8$. |
| [Decrease](../Supplements/Atlas/NonlinearLift.lean#L111) | An orthogonal trace projection and a relative bound on the interior residual give a decrease inequality controlling the full reference error. |
| [Existence, fallback and first stop](../Supplements/Atlas/NonlinearLift.lean#L261) | In a complete space with $L+\eta(1+L)<1$, the equilibrium is unique. Every trace admits an exact interior solve. Every trajectory satisfying the projected update and measured test converges and has a certified first stopping index. |
| [Prescribed-trace asymptotics](../Supplements/Atlas/SmallLoad.lean#L71) | With no interior load, a positive lower bound on the component scales and $L<1$, the interior correction relative to the harmonic field is at most cubic in trace norm. |
| [Global asymptotics](../Supplements/Atlas/SmallLoad.lean#L85) | At any equilibrium the deviation from the linear response is at most $c/d_0^2$ times the cubed load norm. |

The 18 explicit theorems cover these mathematical statements. The discrete FE identification and the timing comparison are documented separately.

## Cached reactions on a fixed linear interface

[Hypotheses, derivations, sources and experiment](../Supplements/Atlas/HistoryGuard.md) · [Dependencies](../Supplements/Atlas/Paths.md) · [Kernel audit](../Supplements/Atlas/verification.txt)

| Result | What the Lean statement checks |
|---|---|
| [Stored actions](../Supplements/Atlas/HistoryGuard.lean#L22) | Arbitrary finite linear combinations preserve the reaction at a combined trace after one load subtraction. |
| [First stopping index](../Supplements/Atlas/HistoryGuard.lean#L101) | Under a fixed spectral upper bound, certified comparator and admissible relaxation, the interface energy and computed score vanish. The first hit meets the energy tolerance. |
| [Feasibility](../Supplements/Atlas/IncrementTest.lean#L62) | Completing the square gives a necessary and sufficient condition for any passing increment when the squared parameter is less than two. |
| [Pointwise comparison](../Supplements/Atlas/IncrementTest.lean#L83) | For a squared parameter at most one, feasibility implies passage of the sharper linear test. The [scalar converse](../Supplements/Atlas/IncrementTest.lean#L99) fails. |
| [Linear fallback](../Supplements/Atlas/IncrementTest.lean#L121) | A valid cache at every step suffices for convergence, error control and a finite stop with the sharper linear test. |
| [Call count reversal](../Supplements/Atlas/IncrementTest.lean#L190) | For one scalar problem the linear rule passes at least as many proposals at each common state, yet requires two reference calls against one on the two computed paths. |

These results analyze specific policies in this repository. No novelty or end-to-end timing claim is attached to them.

[Full-field recovery](../Supplements/Atlas/Reconstruction.md) gives the exact nodal error after two local Dirichlet solves for arbitrary distributed data in the specified model. [TraceRecovery](../Supplements/Atlas/TraceRecovery.lean) also bounds any separately supplied field and constructs a unit defect with zero restricted residual.

The [residual-transfer chapter](../Supplements/Atlas/Transfer.md) checks a restricted Arnoldi column, gives a quantitative minimizer criterion and proves a first-step limit for varying overlaps. The [operator and load assumptions](../Supplements/Atlas/Transfer.md#3-an-arbitrary-overlap-on-a-one-dimensional-grid) matter in interpreting the limit. See the [current combined index](../Supplements/Atlas/declarations.csv).

[Combined declaration index](../Supplements/Atlas/declarations.csv) · [Direct dependencies](../Supplements/Atlas/dependencies.csv) · [Audit](../Supplements/Atlas/verification.txt)

[From Schwarz to learned solvers](../Supplements/Atlas/README.md) covers the core and supplemental proofs. See [Changing the order of local solves](../Supplements/Atlas/VariableSweep.md) for a convergence criterion and [Why full and reduced GMRES disagree](../Supplements/Atlas/KrylovTrace.md) for the scope of a restriction identity. The earlier register below concerns the original core.

This register preserves the original scope of the project. The formal statements specify which members of each family are covered. Use the [declaration inventory](../Verification/TheoremInventory.json) to check a particular result and the [research log](PROGRESS.md) for its history. Give each individual claim a statement, hypotheses, sources and dependencies before attempting its proof.

| Prefix | Family and targets |
|---|---|
| LA | Matrix products and blocks, positive definite principal submatrices, invertibility, spectral theorem, submultiplicative induced norms, decay of matrix powers for spectral radius below one, spectral equivalence for SPD preconditioners |
| SC | Block elimination and LU, Schur complement, symmetry, positive definiteness and its converse under block hypotheses, block inverse, energy minimization, equivalence of reduced systems, interior recovery, perturbation bounds and assembly |
| FA | Completeness, existence and uniqueness of orthogonal projections, nonexpansiveness, Riesz representation, contraction mapping, Lax–Milgram and equivalent energy norms |
| PDE | Poincaré and Korn inequalities, traces and extension, well-posedness of weak problems, energy minimization and gluing weak solutions under interface continuity and balance with explicit space and geometry assumptions |
| FE | Galerkin orthogonality, Céa's lemma, discrete well-posedness, SPD stiffness, static condensation, discrete harmonic extension and the DtN energy identity |
| AS | Stable decompositions, energy projections, subspace correction error propagation, multiplicative contraction, Xu–Zikatanov identity, additive spectral bounds, condition numbers and PCG convergence |
| OV | Classical alternating Schwarz convergence, overlap estimates, restricted additive Schwarz, coarse corrections and two-level and multilevel estimates |
| NODD | Interface equivalence, DtN and NtD properties, floating nullspaces, D–N error matrix, admissible and optimal weights, N–N, Robin–Robin, dual FETI system and Vertex BDDCl bounds |
| OS | Robin transmission, modal factors, parameter optimization and multiple subdomains |
| IE | Perturbed inverses, inexact recurrences, asymptotic bounds, summable and vanishing errors, contraction of approximate maps, fixed point bias and inexact local corrections |
| ML | Traction bounds, interface Jacobian perturbations, hybrid convergence, multisubdomain error propagation, relaxation, consistency across grids, energy consistency and training losses with verifiable conditions |

## From a block system to an interface iteration

The first target starts with a real symmetric positive definite matrix

```math
K=\begin{pmatrix}A&B\\ B^\top&D\end{pmatrix}.
```

Prove that $A$ is invertible and that $S=D-B^\top A^{-1}B$ is symmetric positive definite. Derive the equivalence

```math
\begin{gathered} K\binom{u}{v}=\binom{f}{g} \iff
Sv=g-B^\top A^{-1}f,\\[7pt]
u=A^{-1}(f-Bv). \end{gathered}
```

Show that $v^\top Sv$ is the minimum of the quadratic form of $K$ over the interior variable $u$ at fixed $v$. Assemble the interface operators and derive the D–N iteration.

Suppose $S_o$ is positive definite and $S_i$ is positive semidefinite, both symmetric. This permits rigid modes in the inner domain. For $(S_o+S_i)u=b$, study

```math
u^+=u+\omega S_o^{-1}\bigl(b-(S_o+S_i)u\bigr).
```

[SharpDN](../DDM/SharpDN.lean) proves convergence from every starting trace exactly for $0<\omega<2/b$ and the optimal constant weight $2/(a+b)$ in the receiving norm. The proof uses the extreme ratios of the total and receiving quadratic forms. A generalized eigenvector at $b$ gives necessity.

## From an inexact solve to a learned response

Let $T$ be a contraction with factor $0\le q<1$ on a complete invariant set in a normed space, with fixed point $`x^*`$. If $x_{k+1}=T(x_k)+e_k$ remains in that set and $`\|e_k\|\le\varepsilon`$, the target estimate is

```math
\|x_k-x^*\|\le q^k\|x_0-x^*\|+\varepsilon\frac{1-q^k}{1-q}.
```

The approximate sequence may fail to converge. A fixed approximate self-map that is itself contractive has a unique fixed point. A uniform discrepancy at most $\varepsilon$ gives a bias bound of $\varepsilon/(1-q)$.

For a learned inner operator $N$ in D–N, set $E=N-S_i$. With $\omega>0$, compatible norms and Lipschitz bound $L_E$, a sufficient contraction estimate for the hybrid map is

```math
q+\omega\|S_o^{-1}\|L_E<1.
```

Verify invariance and completeness separately. Derivative estimates require precise domain, convexity, differentiability and norm assumptions. These perturbation arguments are research targets. Their inclusion here makes no claim about priority or formal completion.

## Classical results and their discrete forms

The [source and code index](../References/ClassicIndex.md) lists 74 verified groups. Two complete derivations are particularly useful.

- **OV-Rectangle**. [Boundary data and alternating solves](Blueprint/Rectangle.md) construct the iteration and prove uniform convergence for continuous, corner-compatible boundary data and a compatible initial trace. An exact mode exhibits premature stopping and supplies the necessary direction as the overlap shrinks. An estimate for arbitrary admissible data proves sufficiency.
- **NO-Flux**. [Two-material transmission](Blueprint/Layers.md) derives $1-\omega(1+k_L(L-c)/(k_R c))$ from continuous subproblems and weighted flux. The proof includes uniqueness of the solution pair, the exact relaxation interval, convergence of both fields and a counterexample to half relaxation.

### Extensions of the classical proofs

| Target | Checked statement | Groups |
|---|---|---|
| FA-ClosedSum | [Closedness of a sum](../DDM/ClosedSum.lean) is equivalent to bounded splittings and to closedness of the sum of orthogonal complements for two closed real Hilbert subspaces. | CS1–2 |
| FA-Cyclic | [Finite cyclic products](../DDM/Cyclic.lean) converge strongly to the projection onto the intersection. No positive angle is required. | CY1–2 |
| OV-Limit | [Local uniform convergence](../DDM/LocalLimit.lean) on closed balls inside a planar open set preserves harmonicity. | LL1 |
| OV-Observation | [Sampled changes](../DDM/Samples.lean) certify error with a slope and cover bound. An exact regular grid can miss an entire mode. | SM1–2 |
| NO-Contrast | A [minimax interface weight](../DDM/Contrast.lean) handles unknown ratios in a compact positive interval. The endpoint cases are realizable. | MU1–2 |
| AS-Exact | The [exact Xu–Zikatanov formula](../DDM/XZ.lean) connects operator norm and optimum splitting cost. Density gives strong convergence. Full span gives strict contraction. | XZ1–4 |
| FA-Slow | [Slow](../DDM/Slow.lean) constructs a single arbitrarily slow orbit for dense proper sum. [Planes](../DDM/Planes.lean) realizes the hypotheses in a fixed sequence space. | SL1–2, PL1–2 |
| FA-Step3 | [Obstruction](../DDM/Obstruction.lean) verifies the failure of an intermediate decomposition. [Threshold](../DDM/Threshold.lean) tests the preceding orthogonality and correlation bounds. | OB1–2, TH1–2 |
| NO-Matrix | [Noncommuting interface blocks](../DDM/SharpDN.lean) admit a sharp relaxation interval. A [rational example](../DDM/MetricExample.lean) separates the two metrics. | RD1–4 |

See the [next acceptance criteria](ROADMAP.md) for open work. The groups identify proved statements in the project, including independent derivations. They do not assert that entire papers have been formalized.
