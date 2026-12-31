# Mathematical results and numerical protocols

## A line load on a layered solid

With square cells and shear moduli in the ratio five to one, half relaxation gives an odd-mode factor $-96/53$ when the compliant layer touches the interface on the receiving side. Exchanging sides gives $96/245$. The [general formula](../References/Elasticity.md#a-family-of-reversed-layers) holds for all positive aspect ratios. The [global field](../References/strip_field.csv) is unchanged. [Derivation](Mechanics.md) · [Plates 143–145](FIGURES.md#antiplane-shear-and-interface-balance)

## Physical error after a learned solve

The [two-map comparison](../References/Interfaces/Coupling/Comparison.md) separates a displacement offset from feedback. The fixed points and the first ten exchanges in [plate 142](../References/Interfaces/Coupling/figures/comparison.svg) can be checked with [rational arithmetic](../References/Interfaces/Coupling/comparison.py).

The [nonlinear shear study](../References/Interfaces/Coupling/Shear.md) fixes the mesh pair and load for each comparison. A supervised fit predicts interior displacements. Weak assembly gives the traction transmitted to the second subdomain. Let $z$ be the physical trace. We test the learned balance against $10^{-8}$ times the load norm and the trace error against $0.01$ times the norm of $z$. The force norm is dual to the trace norm.

| Test | Result |
|---|---|
| Quarter step from zero | Enclosures establish entry and convergence to the learned root on 60 problems. |
| Simultaneous acceptance | On six problems the learned balance exceeds its tolerance everywhere in the target ball. On 54 every accepted return in the verified neighborhood meets the trace target. |
| Interpolation between physical and learned reactions | For each of the six incompatible problems a unique [crossing](../References/Interfaces/Coupling/Path.md) separates exact roots inside and outside the trace target. |
| One physical correction | In the 180 returns from fixed relaxation, Aitken and IQN-ILS the [step interval](../References/Interfaces/Coupling/Correction.md) from 0.66 to 1.06 ensures the 1% trace and full-field targets. |

These counts describe a fixed test set. They estimate no failure probability for another load distribution. The [bar experiment](../References/Interfaces/Coupling/Bar.md) separates persistent force bias, a two-cycle and the sensitivity of a secant history. The [data guide](../References/Interfaces/Coupling/Data.md) distinguishes the numerical enclosures from the [formal statements](THEOREMS.md#accuracy-of-a-learned-subdomain-solve).

The [measurement study](../References/Interfaces/Coupling/Weights.md) fixes a different problem. At shift two with minimum baseline price one, the critical switching weight lies between 12.570137 and 12.570138. The least weight for a common axial quadratic energy lies between 12.980696 and 12.980697. The gap measures the cost of imposing this energy requirement.

## Changes in the reaction and its measurement

[Plates 113–115](FIGURES.md) compare three linear problems with a common equilibrium. Each sampled value illustrates a formula whose parameters are quantified in the [theorem register](THEOREMS.md#changes-of-operator-metric-and-information).

| Study | Controlled quantities | Result |
|---|---|---|
| [Switching](../References/Interfaces/Switching.md) | Quarter step, one light axis, all other weights at least 400 | The threshold for uniform geometric decay is 36. At budget 25 an admissible step raises the squared norm to $17/16$ while reducing the energy to $9/80$ of its initial value. |
| [Relaxation](../References/Interfaces/Vary.md) | Six pairs of budgets 1 and 16 | The least worst-case norm ratio is approximately 0.01101. This holds even if the current discrepancy is visible before the choice of weight. |
| [Redundancy](../References/Interfaces/Frame.md) | Four planar probes, unit total energy, loss of five sixths in one squared response | Equal lengths give one-step and fixed spectral thresholds of approximately 3.73536 and exactly $19/3$. |

The switching comparison separates the first exchange from long products. In the schedule experiment all current matrices are eligible again at the same budget, irrespective of past costs. The frame experiment instead holds a damaged measurement rule fixed while testing the norm or spectrum of a single step.

## Fixed and changing reactions

For the [two-step example](../References/Interfaces/Exchange.md#a-two-step-return), set the squared budget to 12 and the relaxation to one quarter. The same initial vector gives three different outcomes at step twelve.

| Reaction sequence | Relaxation | Final norm divided by initial norm |
|---|---:|---:|
| Fixed matrix in the example | 0.25 | 0.015625 |
| Alternating matrix and transpose | 0.25 | 1 |
| Worst admissible sequence at the optimal constant relaxation | 0.134169 | 0.40086 |

The last row optimizes against the whole admissible class. Each exchange has a separate budget. [Trajectory data](../References/Interfaces/cycle.csv) · [Finite products](../References/Interfaces/exchange-envelope.csv) · [Relaxation choices](../References/Interfaces/optimal-exchange.csv).

Under [partial attenuation](../References/Interfaces/Allocation.md), allocating the energy of six probes to maximize the one-step failure threshold raises it from about 0.09369629 to 0.09371025. The spectral threshold falls from 0.21818182 to 0.21795514. The [brackets](../References/Interfaces/balance_exact.json) and [gap above the chord](../References/Interfaces/probe-chord.csv) use rational arithmetic. These calculations concern a linear interface model with specified measurements.

## Choosing probes for a linear reaction

[Pages 22–28](../References/Interfaces/scaling.pdf?raw=1) compare two scalar measures of a fixed-energy block of interface displacements. In the planar case with strengths $(3,9/7,1)$, optimizing the weakest squared response raises it from $2/7$ to $18/59$ and costs $1/295$ of the best trace score. The [calculation](../References/Interfaces/ProbeDesign.md#a-planar-tradeoff) includes the whole constrained optimum.

A change in the active constraints need not change the slope. The [three-probe formulas](../References/Interfaces/Corners.md#optimal-squared-lengths) have quadratic contact at each of three transitions. With six probes and six modes, [five distinct corners](../References/Interfaces/Corners.md#five-corners-in-six-dimensions) occur before the ceiling $1/165$. The relative cost at the ceiling is approximately 0.25004%. The six-dimensional [linear step](../References/Interfaces/LinearStep.md#six-probes) has worst gain $1/2+\sqrt{165}\varepsilon/4$ at that design.

Run `python References/Interfaces/scaling.py` to recompute the stored tables. The [independent rational checks](../References/Interfaces/check_critical.py) exercise repeated weights, the equality boundary, redundant probes and matrix competitors. Run `python References/Interfaces/check_critical.py` for those tests and `python References/Interfaces/check_scaling.py --plates` for the plots and typeset pages. Theorem statements concern exact real arithmetic. The tables sample the formulas and give explicit witnesses.

## Stiffness constraints and cancellation

In the six-mode [reciprocal problem](../References/Interfaces/LinearStep.md#positive-semidefinite-reactions), the threshold for contraction at weight $1/4$ moves from $2/\sqrt{165}$ to $6/\sqrt{165}$ when the trial reaction must be symmetric positive semidefinite. The sharp gain is constant at $3/4$ between scaled allowances 1 and 5. At the lower endpoint, the [optimal trace score](../References/Interfaces/LinearStep.md#optimal-trace-score-at-the-minimax-gain) rises from a left limit of 0.18401166 to 0.18447291. The plots compare 113 allowance levels for the gain, 336 positive arguments for the secondary criterion and the left limit at the jump.

With [two perpendicular probes](../References/Interfaces/Oblique.md), suppose the reaction has nonnegative work and need not be symmetric. If the squared error in the second column costs 25 times that in the first, the smallest discrepancy that can prevent strict contraction has weighted norm approximately 3.93191. Confining the discrepancy to the first column would give four. The [numerical table](../References/Interfaces/oblique.csv) covers 211 weights and 161 additional samples of the objective. Its [proof](../References/Interfaces/DualPrimal.lean#L19082) treats every real weight of at least one.

For [two inexact calls](../References/Interfaces/NestedErrors.md), 328 rational updates distinguish the signed bias from a bound on its magnitude. Constant errors of 1 and $1/2$ give zero bias although the bound is $4/3$. The [paired experiment](../References/Interfaces/NestedErrors.md#two-trajectories-with-opposite-outer-errors) assumes that the outer error can be reversed without changing the inner perturbation.

## Fixed and fitted test operators

The [number of input vectors](../References/Interfaces/BlockTests.md) affects the worst error obtained after fitting a single linear map. For the identity target in dimension $n$ and real symmetric traceless approximants, the least fixed squared error is one. Every collection of fewer than $n$ inputs admits a common exact fit. The $n$ coordinate vectors scaled by $1/\sqrt n$ force unit error. This provides a test of [two published matrix claims](../References/Interfaces/ScalingSources.md#two-real-tests-in-matrix-approximation). The [data](../References/Interfaces/blocktest.csv) compare exact fits in the plane and coordinate blocks up to dimension eight.

For the [reference BDDC problem](../References/Interfaces/Phases.md#sharp-curvature-at-the-reference-stiffness), a moving test improves the best second coefficient with the linear term held at $7/23$. Its value $5075/36501$ is approached along a [ray of offsets](../References/Interfaces/tilt.csv) as the displacement tends to zero. At every positive displacement the quadratic estimate is strict.

## Optimal scalar weights and loss of coupling information

[Unrestricted weights](../References/Interfaces/Contrast.md) · [Bounded weights](../References/Interfaces/Bounded.md) · [Primal stiffness](../References/Interfaces/Phases.md) · [Nonreciprocal reactions](../References/Interfaces/Oblique.md) · [Relaxation and stability](../References/Interfaces/Spectral.md) · [Matrix completion](../References/Interfaces/Completion.md) · [137 source editions](../References/Interfaces/ScalingSources.md)

On two reflected triangular grids, coefficients with pointwise ratio between $1/4$ and $16$ have the [uniform minimax weight](../References/Interfaces/DualPrimal.lean#L1542) $2/3$. The [two inclusion tests](../References/Interfaces/patches.csv) give optimal weights of 0.88747 and 0.67067 for individual pairs. In the [two-network family](../References/Interfaces/penalty.csv), observing all diagonal blocks leaves the system ambiguous. At conductance ratio 64 the best common weight gives 1072.75390625 against the informed minimum of 65. These numbers refer to spectral condition numbers.

A [common matrix](../References/Interfaces/DualPrimal.lean#L3356) built from just the two dual blocks attains 65 on both networks. The [coupling experiment](../References/Interfaces/corrections.csv) varies the two off-diagonal couplings at a ratio of four. At equal coupling the optimal scalar gives 1.66015625 and the matrix gives 1.0625. The two choices agree in condition number at either endpoint. See the [update and the two spectra](../References/Interfaces/deluxe.svg).

Allowing the two strengths to [vary independently](../References/Interfaces/links.svg) reveals a second restriction. Along the entire equal-strength diagonal, even the best scalar chosen from the full system incurs the [same relative loss](../References/Interfaces/DualPrimal.lean#L3721) as equal weighting. At contrast four this factor is 1.5625. The [exact choice on the square](../References/Interfaces/Contrast.md#independent-links) was checked against [1,681 assembled spectra](../References/Interfaces/links.csv).

For the [three-coordinate trace pair](../References/Interfaces/Contrast.md#two-diagonal-weights), the best fixed diagonal correction requires two real tests. Its worst quotient is $7/4$. If the jump is known before choosing the two entries, the largest minimum is $28/17$. The [181 angles](../References/Interfaces/gap.csv) include the two coordinate axes where the pointwise minimum jumps. The reverse value describes an adaptive choice for a given vector.

The [bounded experiment](../References/Interfaces/Bounded.md) uses the same pair of trace forms. Restricting the correction entries to a common interval centered at $1/2$ separates two thresholds. At a half-width of $1/8$ the fitted and fixed values still agree. At $4/17$ their difference reaches $7/68$. Subtracting the unrestricted minimum for each jump gives a separate supremum, equal to $7/17$ from $1/17$ onward and never attained in that range. The [rescaled profile](../References/Interfaces/Bounded.md#directions-near-an-axis) resolves this loss of uniformity.

For signed corrections with $h\ge1$, the [maximizer](../References/Interfaces/Bounded.md#peak-location-at-finite-width) of the scaled discrepancy moves toward one third from below. Its displacement has first coefficient $25/816$ and second coefficient $49771/5992704$. The [numerical table](../References/Interfaces/finite.csv) gives the maximizing coordinate, its scaled displacement and the peak value. The parameter $h$ in this calculation describes a weight interval. Mesh size plays no role.

Varying the [shared primal stiffness](../References/Interfaces/Phases.md) gives the largest ratio $8-4\sqrt3$ and the largest difference $5(4-2\sqrt3)^2/12$. Both occur at $\tau=80/3$ for any half-width at least $1/4$. A worst direction can change discontinuously at this threshold. A common fit to at most two normalized jumps recovers the fixed optimum, including cases in which every single jump admits a better fit.

At $\tau=28$ and $h=1/4$, the best test of the aligned and opposite jumps assigns probabilities $13/20$ and $7/20$. The [sharp linear coefficient](../References/Interfaces/Phases.md#sensitivity-of-a-fixed-operator) is $7/23$ per unit of offset. For $\tau=208/9$, the [quadratic lower estimate](../References/Interfaces/Phases.md#contact-at-a-positive-displacement) attains equality away from the optimum. The displacement $7/24$ increases the largest eigenvalue by $91/864$.

Run `python References/Interfaces/scaling.py` with the experiment dependencies. It checks both parity crossings in exact arithmetic and solves the partially assembled matrices independently. The [Lean statements](../References/Interfaces/Proofs.md) use real arithmetic.

## Grounded patches and complementary projections

The [stencil experiment](../References/Interfaces/README.md#grounding-on-a-patch) tests two patches with 108 active sites each. Isolating an interior block gives an exact null vector supported on 12 sites. On a separate five-coordinate model the [two characteristic polynomials](../References/Interfaces/samples.csv) differ only by a unit factor at all 32 stiffness ratios for the matched lift. At ratio eight the dual eigenvalues are 1.93504 and 3.55390. Changing the dual weight from one half to one moves them to 6.55911 and 13.13299. The [three-copy case](../References/Interfaces/README.md#three-copies-of-a-shared-scalar) reverses the unit multiplicity ordering by reversing the dimension imbalance.

[Optimal cuts on a graded chain and a two-dimensional graph](../References/Columns/ColumnCut.md) complement the tests below. The study includes a cubic reaction, eleven input radii and a separate [interval certificate table](../References/Columns/gains.csv).

[Overview](../README.md) · [Formal results](#what-is-proved) · [Stopping criterion](#a-posteriori-estimates-for-alternating-schwarz-iteration) · [Experiments](#numerical-experiments) · [Reproduction](#reproduce-the-results) · [Figure index](FIGURES.md)

The estimates below refer to the norms and subdomain problems specified in each derivation. The numerical comparisons report the mesh, load, stopping criterion and normalization for each run.

## Constrained reconstruction

The [movement test](../References/Columns/Corridor.md) reuses the certified grid responses. At unit input radius the linear gains for zero, one and two columns of permitted movement are 0.05520, 0.05322 and 0.04683. Two columns suffice for the free-row optimum. In the cubic test the required movement ranges from zero to two columns across eleven sampled radii. The [table](../References/Columns/movement.csv) records enclosures and one feasible cut per step limit. These are two-update field errors. No convergence rate is inferred.

## The model

[Schwarz’s 1870 argument, pp. 275–280](https://www.e-rara.ch/download/pdf/29398852.pdf#page=6) alternates local Dirichlet solves and shows that their limits agree in the overlap. We start with an interval where each transfer can be computed explicitly. [Historical sources](../References/Classical.md) · [Literature survey](LiteratureSurvey.md)

On an interval $[\ell,r]$ with $\ell<r$, prescribe a continuous source $f:\mathbb{R}\to\mathbb{R}$ and endpoint values $g_\ell,g_r$. The [local solver](../DDM/Poisson.lean#L16) uses the convention $u''=f$, with ordinary derivatives of extensions at the endpoints. The two-dimensional Poisson experiment below uses the opposite sign convention for the Laplacian. Let $m$ be the slope of the affine correction that enforces the endpoint values.

```math
\begin{aligned}
G(x)&=\int_0^x\int_0^s f(t)\,dt\,ds,\\[0.95em]
m&=\frac{g_r-G(r)-g_\ell+G(\ell)}{r-\ell},\\[0.95em]
u(x)&=G(x)+g_\ell-G(\ell)+(x-\ell)m.
\end{aligned}
```

Subtract two solutions with the same source. Their difference is affine. If only the right endpoint changes by $e$, the error at $x$ is $(x-\ell)e/(r-\ell)$. This one calculation explains both panels below.

<p align="center"><a href="../Experiments/Figures/first_exchange.svg"><picture><source media="(max-width: 680px)" srcset="figures/first-exchange-mobile.svg"><img src="../Experiments/Figures/first_exchange.svg" width="1080" alt="Two exact error profiles. Overlapping Schwarz returns four ninths. A Dirichlet–Neumann step returns minus two and relaxation gives zero."></picture></a></p>

**Fig. 1.** **(a) Overlapping Schwarz.** Split $[0,L]$ into $[0,a]$ and $[b,L]$, with $0<b<a<L$. Begin with a trace error $e_n$ at $a$. The left solution passes $(b/a)e_n$ at $b$. The right solution returns the fraction $(L-a)/(L-b)$ of that value at $a$. For $L=2$, $b=4/5$, $a=6/5$, the two transfers take $1$ to $2/3$ and then to $4/9$. $x$ denotes distance along the interval.

```math
\begin{gathered}
q=\frac{b(L-a)}{a(L-b)},\\[0.95em]
e_{n+1}=q e_n,\qquad e_n=q^n e_0.
\end{gathered}
```

**(b) Nonoverlapping Dirichlet–Neumann.** Cut at $c\in(0,L)$. With positive material coefficients $k,j$, the two stiffnesses are $K_L=k/c$ and $K_R=j/(L-c)$. The left field produces a reaction error $K_L e_n$. The right field takes the opposite reaction, so its raw trace error is $-\rho e_n$ with $\rho=K_L/K_R$. With weight $\omega$, the relaxed iteration converges to the exact trace for every initial value if and only if the error multiplier has modulus less than one.

```math
\begin{gathered}
e_{n+1}=[1-\omega(1+\rho)]e_n,\\[0.95em]
\lvert 1-\omega(1+\rho)\rvert<1
\iff 0<\omega<\frac{2}{1+\rho}.
\end{gathered}
```

For $L=2$, $c=1$, $k=2$ and $j=1$, the raw error is $-2$ from a unit input. The weight $1/3$ cancels it in one step. A general interface has several modes and usually requires more than one step.

[Reproduce both panels](../Experiments/Figures/first_exchange.py) · [Interval proof](Foundations.md#1-interval--poisson-to-schwarz) · [Two-material proof](Foundations.md#5-two-materials--dirichletneumann)

## What is proved

The tables give selected statements with their source lines. The [historical account](../References/Classical.md) tracks papers and printed pages. The [eight guided paths](Foundations.md) follow references that actually occur in Lean proof bodies.

### Local solvability and the alternating method

| Lean source | Statement |
|---|---|
| [Poisson](../DDM/Poisson.lean)<br>[`primitive`](../DDM/Poisson.lean#L30), [`dirichlet`](../DDM/Poisson.lean#L115) | Two integrations and an affine correction solve the interval problem. Any two solutions agree on the closed interval. |
| [Poisson](../DDM/Poisson.lean)<br>[`affine_gap`](../DDM/Poisson.lean#L85), [`interpolation`](../DDM/Poisson.lean#L99) | For equal forcing, the endpoint errors determine the entire difference. |
| [Schwarz](../DDM/Schwarz.lean)<br>[`transfer`](../DDM/Schwarz.lean#L43), [`geometric`](../DDM/Schwarz.lean#L51) | The exact signed interval trace error is multiplied by $q$ in one sequential sweep. |
| [Maximum](../DDM/Maximum.lean) and [Strips](../DDM/Strips.lean)<br>[`compare_abs`](../DDM/Maximum.lean#L120), [`from_right`](../DDM/Strips.lean#L22) | A linear barrier on the boundary bounds the absolute harmonic error inside a rectangle. |
| [Alternating](../DDM/Alternating.lean)<br>[`increments`](../DDM/Alternating.lean#L49), [`series`](../DDM/Alternating.lean#L75), [`glue`](../DDM/Alternating.lean#L117) | For a rectangular alternating run, the increments are summable and the two uniform limits agree throughout the overlap. |
| [Dirichlet](../DDM/Dirichlet.lean) and [Rectangle](../DDM/Rectangle.lean)<br>[`well_posed`](../DDM/Dirichlet.lean#L85), [`end_to_end`](../DDM/Rectangle.lean#L96) | Compatible continuous boundary data and a valid initial trace give a run and a unique global harmonic solution. Both local fields converge uniformly to its restrictions. |
| [Disk and square](Proofs.md#schwarz-on-a-disk-and-a-square)<br>[`DiskSquare.contraction`](Proofs.md?plain=1#L3770), [`classical`](Proofs.md?plain=1#L4411) | In the specified centered geometry, reflection yields an upper bound of $1/2$ for a complete exchange. |

### Weak equations, projections and subspace correction

For a bounded coercive bilinear form $a$, the Galerkin error is orthogonal to the test space in the sense of $a$. For the projection results we choose a real energy inner product. An exact local solve removes the orthogonal component $P_i e$ of the current error.

```math
\begin{gathered}
\|e\|^2=\|P_i e\|^2+\|(I-P_i)e\|^2,\\[0.7em]
S=(I-P_m)\cdots(I-P_1).
\end{gathered}
```

| Lean source | Statement |
|---|---|
| [Projection](../DDM/Projection.lean)<br>[`weak_solution`](../DDM/Projection.lean#L20) | Mathlib’s Lax–Milgram theorem gives a unique solution of $a(u,v)=\langle f,v\rangle$ on a real Hilbert space. |
| [Projection](../DDM/Projection.lean)<br>[`galerkin`](../DDM/Projection.lean#L30), [`cea`](../DDM/Projection.lean#L36) | Take $w\in W$ satisfying the restricted equations. For every $v\in W$ the norm of $u-w$ is at most $M/\alpha$ times the norm of $u-v$. Boundedness and positive coercivity suffice without symmetry. |
| [Stable](../DDM/Stable.lean)<br>[`additive_contract`](../DDM/Stable.lean#L39), [`additive_converge`](../DDM/Stable.lean#L46) | For a splitting $x=u+v$ with $\lVert u\rVert^2+\lVert v\rVert^2\le C\lVert x\rVert^2$ available for every $x$ and $C\ge 1$, the half-weighted additive step has squared error factor at most 1 − 1/(2C). |
| [Cyclic](../DDM/Cyclic.lean)<br>[`halperin`](../DDM/Cyclic.lean#L203) | Repetition of a fixed finite projection product gives strong convergence to the limiting projection. |
| [XZ](../DDM/XZ.lean)<br>[`norm_iff`](../DDM/XZ.lean#L276), [`identity`](../DDM/XZ.lean#L333) | For a full algebraic sum in a nontrivial Hilbert space, the ordered splitting cost c∗ gives the exact squared product norm 1 − 1/(1 + c∗). |
| [InexactXZ](Proofs.md#contraction-with-approximate-local-solves) and [VariableSweep](../Supplements/Atlas/VariableSweep.md)<br>[`norm_iff`](Proofs.md?plain=1#L7926), [`limit_iff`](../Supplements/Atlas/VariableSweep.lean#L54) | Under the common inexact cost bound, convergence to zero is equivalent to decay of the transported defect of each sweep. |

[Halperin, 1962](../Supplements/Recovery/Sources.md#h) · [Céa, 1964](../Supplements/Recovery/Sources.md#ce) · [Lions, 1988](../Supplements/Recovery/Sources.md#l1) · [Xu, 1992](../Supplements/Recovery/Sources.md#xu) · [Xu and Zikatanov, 2002](../Supplements/Recovery/Sources.md#xz)

### Interface equations and nonoverlapping methods

Let $K$ be a real symmetric positive definite stiffness matrix. Write $u$ for the interior unknowns and $\lambda$ for the trace. Eliminating $u$ gives an equivalent system. Its second equation involves only the trace.

```math
\begin{gathered}
\begin{pmatrix}A&B\\ B^\top&D\end{pmatrix}
\begin{pmatrix}u\\ \lambda\end{pmatrix}
=\begin{pmatrix}f\\ g\end{pmatrix}\\[0.95em]
\Updownarrow\\[0.95em]
\begin{cases}
u=A^{-1}(f-B\lambda),\\[0.55em]
(D-B^\top A^{-1}B)\lambda=g-B^\top A^{-1}f.
\end{cases}
\end{gathered}
```

| Lean source | Statement |
|---|---|
| [Schur](../DDM/Schur.lean)<br>[`interior_pos`](../DDM/Schur.lean#L31), [`energy_split`](../DDM/Schur.lean#L38), [`positive`](../DDM/Schur.lean#L73) | For a real symmetric positive definite block matrix, both the interior block and the Schur complement are positive definite. At a fixed trace and zero interior load the harmonic extension uniquely minimizes the quadratic energy. |
| [Schur](../DDM/Schur.lean) and [Interface](../DDM/Interface.lean)<br>[`condensation`](../DDM/Schur.lean#L101), [`recovered_reaction`](../DDM/Interface.lean#L16), [`balance_iff`](../DDM/Interface.lean#L26) | Interior recovery gives the condensed reaction. Cancellation of the two outward reactions is equivalent to the assembled trace equation. |
| [Layers](../DDM/Layers.lean)<br>[`one_round`](../DDM/Layers.lean#L95), [`uniform_iff`](../DDM/Layers.lean#L123) | The two-material relaxation interval in panel (b) is necessary and sufficient for uniform convergence of both fields for every starting trace. |
| [Transmission](../DDM/Transmission.lean)<br>[`nn_range`](../DDM/Transmission.lean#L189) | For the unit-coefficient interval, the Neumann–Neumann weight must satisfy $0<\theta<2c(L-c)/L^2$, and this suffices. |
| [Robin](../DDM/Robin.lean)<br>[`round_error`](../DDM/Robin.lean#L105), [`transparent`](../DDM/Robin.lean#L137) | For $p>0$ the two reflection factors multiply. Taking $p$ equal to the reciprocal length of either interval zeros that product. |
| [SharpDN](../DDM/SharpDN.lean)<br>[`optimal`](../DDM/SharpDN.lean#L160), [`dirichlet_neumann`](../DDM/SharpDN.lean#L269) | With a positive definite Neumann-side matrix $N$ and a positive semidefinite Dirichlet-side matrix $D$, let $\alpha,\beta$ bound the generalized spectrum of $(N+D,N)$ sharply. On a nonempty finite trace space, convergence for every initial trace holds exactly for $0<\omega<2/\beta$. The optimal fixed weight in the $N$-energy norm is $2/(\alpha+\beta)$. |

[Singular local matrices](Proofs.md#singular-subdomain-stiffness-matrices) · [FETI projection](Proofs.md#floating-subdomains-and-the-feti-projection) · [BDDC and FETI-DP](Proofs.md#bddc-and-feti-dp-at-eigenvalue-one) · [Restricted GMRES](../Supplements/Atlas/Transfer.md) · [Nonmatching meshes](Proofs.md#nonlinear-coupling-on-nonmatching-meshes)

### Error estimates from one exact reaction

Let $A$ be the unknown positive definite interface stiffness, $f$ the fixed load and $C_A=f^\top A^{-1}f$ the compliance. Assume known bounds $L\preceq A\preceq U\preceq q^2 L$ with $L$ positive definite and $q>1$. Measure the full reaction at the weighted trace $c$. Update both bounds to match the measured column. With $\Delta=C_L-C_U$ and $t=(q-1)/(q+1)$, the [one-step theorem](../Supplements/Probes/Contraction.lean#L47) gives

```math
\begin{gathered} c=\frac{L^{-1}f+qU^{-1}f}{1+q},\\[7pt]
\Delta_{\mathrm{next}}\le t^2\Delta,\\[7pt]
\|c-A^{-1}f\|_A^2\le t\Delta . \end{gathered}
```

The energy bound applies **before** the measurement. For the new trace, use the new endpoints and width. The proof allows noncommuting bounds. For $U=q^2 L$ in dimension at least three, [no deterministic single query guarantees a smaller width](../Supplements/Probes/OneQuery.lean#L81). With nonzero load, [all optimal queries](../Supplements/Probes/OneQuery.lean#L92) are nonzero multiples of $L^{-1}f$. For example, if $U=4L$, the best worst-case fraction of the initial width is $1/9$.

With the same proportional prior, let $n$ be the number of full reactions. The next query can depend on all previous responses. The smallest guaranteed [compliance width](../Supplements/Probes/GameOptimal.lean#L59) is $t^{2n}\Delta$ in dimension at least $2n+1$. The smallest guaranteed [squared energy loss](../Supplements/Probes/GameEnergy.lean#L99) is $t^{2n+1}\Delta$ in dimension at least $2n+2$. The [proof and exact examples](../Supplements/Probes/Adaptive.md) give two stiffnesses that a given strategy cannot distinguish. These results count reaction evaluations. Endpoint solves also incur cost.

The [heavy-ball implementation](../Supplements/Probes/Momentum.md) attains the same minimax energy guarantee with one initial reference solve and one additional reference solve per reaction. It uses the classical Polyak coefficients with $x_{-1}=-B^{-1}f/q$ and $x_0=B^{-1}f/q$, where $B=L$ is the original lower stiffness. Equal starting iterates can violate the sharp bound. The [query plan](../Supplements/Probes/MomentumPlan.lean#L49) gives the reconstruction access only to the responses.

A solver may already have produced a trial $x$. Measuring $Ax$ instead gives [sharp error bounds for that trial](../Supplements/Probes/StoppingBand.lean#L23). These guarantees concern exact reactions and a fixed linear system. [Derivation and counterexample](../Supplements/Probes/README.md) · [Related work](../Supplements/Probes/Sources.md) · [Proof paths](../Supplements/Probes/Paths.md)

## A posteriori estimates for alternating Schwarz iteration

For exact local Dirichlet solves, the change in the exchanged boundary values bounds both subdomain errors. The constant depends on the overlap.

For the Laplace equation on $[0,L]\times[0,H]$, split the rectangle into two strips with horizontal intervals $[0,a]$ and $[b,L]$, where $0<b<a<L$ and $H>0$. Assume compatible continuous boundary data, a compatible continuous initial trace and exact sequential Dirichlet solves. Let $D_n$ bound the absolute change of the incoming trace at $x=a$ **at every height** between sweeps $n$ and $n+1$. A few samples need a separate bound between sensors. Let $E_n$ be the larger of the two maximum field errors. The [stopping theorem](../DDM/Stopping.lean#L34) gives

```math
\begin{gathered}
q=\frac{b(L-a)}{a(L-b)},\\[0.95em]
E_{n+k}\leq\frac{q^k}{1-q}D_n,\quad k\geq 0.
\end{gathered}
```

The test $D_n\leq(1-q)\tau$ guarantees $E_n\leq\tau$. For every fixed sweep number $n$ and every $\varepsilon>0$, [a harmonic example](../DDM/Thin.lean#L89) admits a positive overlap so thin that the entire trace changes by less than $\varepsilon$ while the error at the midpoint exceeds $1-\varepsilon$ at both sweeps. Each chosen run converges. A single raw update threshold cannot guarantee accuracy uniformly over these overlaps.

[Proof and assumptions](Proofs.md#a-stopping-rule-that-accounts-for-overlap) · [Lean dependencies](../Supplements/Atlas/Paths.md#harmonic-functions-and-overlap) · [Two overlap widths in motion](../Visualization/README.md#two-overlap-widths)

<details>
<summary>Discrete harmonic benchmark on three meshes and four overlap widths</summary>

<p align="center"><a href="../Experiments/Figures/overlap.svg"><picture><source media="(max-width: 680px)" srcset="../Experiments/Figures/overlap-mobile.svg"><img src="../Experiments/Figures/overlap.svg" width="1080" alt="Local error fields, decay of the nodal error and refinement of the first-mode factor."></picture></a></p>

**Fig. 2.** For boundary data $xy$ on the rectangle $[0,2]\times[0,1]$, the nodal reference values are known exactly. On all three meshes, physical overlap widths of 1/16, 1/8, 1/4 and 1/2 require **48, 25, 13 and 7** pairs of local solves to reach maximum local nodal error at most 1e−8. The CSV uses zero-based indices. This test measures both local fields before blending. The Poisson experiment below measures the blended field. $n$ counts completed sweeps and $h$ denotes the mesh spacing. The upper panels show the absolute nodal errors after one sweep.

[All 279 pairs](../Experiments/Figures/overlap.csv) · [Discrete mode formula](../Experiments/Figures/README.md#1-a-discrete-solution-independent-of-the-sparse-solver)

</details>

## Numerical experiments

### Vertex constraints on reflected squares

The [mesh theorem](../References/Interfaces/DualPrimal.lean#L862) gives an exact spectral condition number for proportional local Schur forms on reflected square grids. With $a=1$ and $b=16$ the unweighted mean gives $289/64$. The left weight $1/17$ gives unity. The [matrix calculation](../References/Interfaces/mesh.py) compares the Schur complement assembled before elimination with the sum of local complements and checks a second inverse application in a coarse basis.

[Assembly and proof](../References/Interfaces/Mesh.md) · [101 spectral comparisons](../References/Interfaces/refinement.csv) · [17 trace values](../References/Interfaces/correction.csv) · [Weight resolution and signed error](../References/Interfaces/Mesh.md#weight-resolution-and-nodal-error) · [Vector figures](../References/Interfaces/mesh.pdf?raw=1)

[Download seven numerical figures with captions (PDF)](figures/solver-figures.pdf?raw=1) · [Data and plotting code](FIGURES.md#reproduce-the-numerical-figures)

We use the global discrete solution on each mesh as the reference. In the learned coupling tests we also evaluate the original FE equations at the returned interface displacement. These numerical tests use the loads, tolerances and initial data below. The [Lean theorems](#what-is-proved) state the assumptions under which an error estimate holds.

| Experiment | Main observation |
|---|---|
| [Poisson equation](#three-methods-on-one-mesh) | A high-frequency component raises the Robin count from 11 sweeps to 61. |
| [Learned reaction](#learned-reactions-on-the-poisson-mesh) | For seed 617 the update approaches zero while the FE residual stays near 5.45%. |
| [Nonmatching grids](#three-strips-on-nonmatching-grids) | The wrong force transfer shifts the trace by 2.402% even with exact local solves. |
| [Plane strain](#plane-strain-with-predicted-stresses) | With a field check and IQN-ILS, the energy error falls to 5.87e−8 in nine updates for seed 17. |
| [Nonlinear diffusion](#nonlinear-interior-prediction) | The hybrid uses fewer local solves overall but more at the smallest load. |
| [Elastic tube](#a-three-dimensional-tube) | Both iterations meet the fixed-point tolerance with about 2.09% trace error. |
| [Material change](#checking-a-learned-trace-after-a-material-change) | A single target reaction certifies failure of each frozen prediction and gives enough information to correct it. |

### Three methods on one mesh

[Eight-page print edition](figures/poisson-figures.pdf?raw=1) · [Reproduction and checks](FIGURES.md#common-mesh-comparisons)

We solve $-\Delta u=f$ on $[0,2]\times[0,1]$ with zero boundary values and a [manufactured smooth solution](Proofs.md#one-poisson-problem-on-a-common-mesh). The global solution $U_h$ uses 4,096 linear triangles and 1,953 free nodes. The maximum nodal discretization error is $1.20\times10^{-3}$. The much smaller **iteration error** below measures agreement with $U_h$.

<p align="center"><a href="Proofs.md#three-reconstructions-against-one-global-solve"><picture><source media="(max-width: 680px)" srcset="figures/comparison-mobile.png"><img src="figures/comparison.png" width="1080" alt="The three rows compare Schwarz, Dirichlet–Neumann and Robin–Robin. Each shows the full FE field, reconstructed solution and absolute nodal error."></picture></a></p>

**Fig. 3.** Each row starts from zero interface data and ends at the first completed sweep with maximum nodal error at most $10^{-8}$. The right column shows absolute errors in units of $10^{-9}$ on one color scale across methods. The largest errors lie near the internal cuts. The common field scale is for $u$. The error scale is in units of $10^{-9}$.

We use overlap width 1/8 for Schwarz, weight 1/4 for Dirichlet–Neumann (D–N) and impedance 2.5 for Robin–Robin. The error column gives the final nodal error for the original load.

| Method | Sweeps | Error | Sweeps with mode 15 |
|---|---:|---:|---:|
| Schwarz | 24 | 9.27e−9 | 24 |
| D–N | 27 | 8.05e−9 | 27 |
| Robin | 11 | 2.11e−9 | 61 |

For the last column we add $0.001\sin(\pi x/2)\sin(15\pi y)$ to the analytical solution and recompute the load. The chosen Robin parameter leaves 82.4% of mode 15 after one sweep, compared with 1.34% of mode 1. This changes the Robin count from **11 to 61**. The other two counts stay fixed. The cost per sweep differs across methods.

<details>
<summary>See the mesh, the two local fields and the effect of refinement</summary>

<p align="center"><a href="figures/reference.png"><picture><source media="(max-width: 680px)" srcset="figures/reference-mobile.png"><img src="figures/reference.png" width="1080" alt="Overlap, common mesh, global solution and element flux magnitude."></picture></a></p>

**Fig. 4.** The cuts for the overlapping method are at $15/16$ and $17/16$. The two nonoverlapping methods use $x=1$. The spatial coordinates are $x$ and $y$. The scalar field is $u$.

<p align="center"><a href="figures/schwarz.png"><picture><source media="(max-width: 680px)" srcset="figures/schwarz-mobile.png"><img src="figures/schwarz.png" width="1080" alt="Left and right local fields above their blended reconstruction after 1, 4 and 24 sweeps."></picture></a></p>

**Fig. 5.** At sweep 24 the maximum error over the separate local fields is still 1.30e−8. Linear blending in the overlap reduces it to 9.27e−9. The colors give the field $u$ on each patch and on their union.

<p align="center"><a href="figures/stress.png"><picture><source media="(max-width: 680px)" srcset="figures/stress-mobile.png"><img src="figures/stress.png" width="1080" alt="Mesh refinement at fixed physical width and at fixed cell count, plus the decay of three Robin modes."></picture></a></p>

**Fig. 6.** For $1/h=16,32,64,128$, a physical width of 1/8 gives **24 sweeps on every mesh**. Holding the overlap at two cells gives **24, 48, 94 and 188**. A two-cell strip gets narrower each time the mesh is refined. The fixed-width counts apply to this load and tolerance. $M$ counts cells per unit length, $m$ denotes the vertical mode and $k$ counts sweeps.

[Schwarz reconstruction](Proofs.md#overlapping-schwarz-transfers-two-dirichlet-traces) · [Interface reactions](figures/transmission.png) · [Modal decay](figures/rates.png)

</details>

[714 sweep records](figures/poisson.csv) · [Refinement and frequency tests](Proofs.md#dependence-of-sweep-counts-on-the-test-problem) · [Data columns](FIGURES.md#numerical-records)

### Learned reactions on the Poisson mesh

We keep the Poisson mesh, original load, right-hand FE solve and D–N weight fixed. In the finite element–neural operator (FE–NO) coupling, a fixed-grid DeepONet takes **31 interface displacements** and returns **31 nodal reactions** for the homogeneous left problem. The load contribution stays exact. Each of five fits uses 1,536 FE training pairs and 512 held-out traces. Both interiors in the figure come from FE recovery at the predicted trace.

<p align="center"><a href="Proofs.md#a-learned-reaction-on-the-same-poisson-problem"><picture><source media="(max-width: 680px)" srcset="figures/trace-fields-mobile.svg"><img src="figures/trace-fields.svg" width="1080" alt="One global FE solution, three trace error profiles at update 27, and three reconstructions with their absolute nodal errors. The direct FE–NO error is about six orders of magnitude larger."></picture></a></p>

**Fig. 7.** Panel (a) shows the common reference. Panel (b) compares all 31 free interface nodes. The three columns below pair each reconstruction with its absolute nodal error. For seed 617 the maximum nodal errors are **8.05e−9** for FE–FE, **1.33e−2** for direct substitution and **1.04e−8** for the checked method. The last row uses a shared logarithmic scale with a display floor of $10^{-10}$. The profile and maxima use the original nodal values. $y$ measures height along the interface. The lower error scale has a display floor of $10^{-10}$.

For a positive definite receiving block $N$, nonzero relaxation and a reaction defect $\delta$, the [Lean identity](../DDM/Interface.lean#L46) is

```math
x^+=x\quad\Longleftrightarrow\quad
r_N(x)+r_D(x)=-\delta.
```

The [energy estimate](../DDM/MatrixEnergy.lean#L166) gives a way to recover convergence. With $N\succ0$, $D\succeq0$, $N+D\preceq\Lambda N$ and $\Lambda\ge1$, write $r=r_N+r_D$. Require $\eta\ge0$, $\omega>0$ and $\omega\Lambda<2(1-\eta)$. If each step satisfies

```math
\|\delta\|_{N^{-1}}\le\eta\,\|r+\delta\|_{N^{-1}},
```

the squared error in the $N+D$ energy tends to zero at a balanced reference solution. The [proof and numerical check](../Experiments/TraceAudit/README.md) use $\Lambda=2$ and $\eta=\omega=1/4$ on this mesh.

The checked method evaluates the true FE reaction and falls back when the [reaction defect is too large](Proofs.md#a-small-learned-update-can-conceal-a-persistent-residual). In each of the five fits it accepts five predictions and makes 24 FE corrections. The [residual bound](Proofs.md#a-field-error-bound-without-a-reference-solve) first reaches $10^{-8}$ at update 29. Computing the exact reaction for validation costs work.

<details>
<summary>See why a small update can conceal a force imbalance</summary>

<p align="center"><a href="figures/decisions.png"><picture><source media="(max-width: 680px)" srcset="figures/decisions-mobile.png"><img src="figures/decisions.png" width="1080" alt="Direct displacement updates and FE residuals, the five accepted proposals, field errors and residual bounds."></picture></a></p>

**Fig. 8.** For seed 617, the direct displacement update approaches machine precision while the relative FE residual remains **5.45%** at update 64. The iteration has nearly solved the learned interface equation, but the two FE reactions still fail to balance. At update $k$, $\eta$ is the ratio of the prediction defect to the proposed residual norm. The acceptance threshold is $1/4$.

</details>

This homogeneous FE reaction is exactly linear. In all five full-rank designs a linear least-squares fit recovered it to numerical precision. Relative test errors were $1.18\times10^{-15}$ to $2.87\times10^{-15}$ for the linear fits and **2.63%–2.84%** for DeepONet. On [12 loads and five fits](../Experiments/TraceAudit/README.md), 50 of 60 unguarded runs had an absolute Euclidean step below $10^{-8}$ by update 64. All 50 still had maximum nodal errors above $10^{-3}$ at the first such step. All 60 guarded runs reached the residual bound, with **1,566 FE fallbacks in 1,739 updates**. This linear problem gives no evidence of an advantage over the linear fit.

<p align="center"><a href="../Experiments/TraceAudit/README.md#load-and-frequency-tests"><picture><source media="(max-width: 680px)" srcset="figures/trace-loads-mobile.svg"><img src="figures/trace-loads.svg" width="1080" alt="The first small step leaves large errors in 50 cases. Ten cases never cross the threshold. The bar labels give the number of FE fallbacks out of all guarded updates."></picture></a></p>

**Fig. 9.** Each row uses the same five fits. Panel (a) samples the maximum nodal error at the first small step. Panel (b) reports the true relative FE residual at update 64 as a percentage, even if a step was small earlier. Panel (c) shows the number of FE fallbacks divided by the number of guarded updates, pooled over the five fits. The two missing groups in (a) are the largest loads in modes 15 and 31. Update counts sum over five fits. The force imbalance is a percentage of the norm of the interface load.

<details>
<summary>Seven-node diffusion comparison</summary>

A [separate diffusion test](../Supplements/Stopping/README.md) uses seven free interface nodes and ten fits. At the first relative displacement increment at most $10^{-6}$, direct substitution leaves **1.34%–1.85%** relative force imbalance. Checking the reaction or refreshing a stored reaction keeps it below 2e−7. This comparison normalizes increments by the known FE trace norm.

[Seven-node model](../Experiments/README.md#problem-and-training) · [Four policies](../Experiments/Figures/learned.svg) · [Ten fits](../Supplements/Stopping/runs.csv)

</details>

[Five fits and FE baseline](figures/matched.csv) · [Training and stopping rules](Proofs.md#five-training-runs-and-two-stopping-decisions) · [Lean acceptance condition](../DDM/MatrixEnergy.lean#L141)

### Three strips on nonmatching grids

Three nonlinear spring networks have four, five and six boundary levels. Two shared traces each have three displacement coordinates. If $P$ maps a shared displacement to local samples, the integrated nodal force returns through $P^\top$ by virtual work. We compare both load directions against the unreduced 21-unknown system.

<p align="center"><a href="../Supplements/Interfaces/README.md#three-subdomains-with-two-shared-interfaces"><picture><source media="(max-width: 680px)" srcset="../Supplements/Interfaces/grid-mobile.svg"><img src="../Supplements/Interfaces/grid.svg" width="1080" alt="Three strips with different boundary nodes and the trace errors on both interfaces for opposite loads."></picture></a></p>

**Fig. 10.** Even with exact local solves, using the wrong force transfer changes the trace by **2.402%** under $f$ and **3.534%** under $-f$. With the correct transfer but approximate local responses, a residual of 7.43e−7 under $f$ still leaves a combined trace and strain error of 5.47e−2. Selectively recomputing local responses reduces that error to **7.57e−7** in 16 exact evaluations. Recomputing all three strips on each failure takes 18. The lower panels compare the nodal errors under the two opposite loads on the same networks.

[Work identity](../Supplements/Interfaces/README.md#work-and-force-transfer) · [Error and recomputation histories](../Supplements/Interfaces/traces.svg) · [Reproduce](../Supplements/Interfaces/README.md#reproduce-the-results)

### Plane strain with predicted stresses

Two clamped elastic blocks share six free interface displacement components. A supervised model maps those inputs to six interior displacement components and three stress components on each of the eight left triangles. We project the stress prediction onto the equilibrium constraints, assemble nodal forces by virtual work and solve the right block by FE. The reference uses all 16 triangles in one system.

<p align="center"><a href="../Supplements/Reactions/README.md#an-elasticity-experiment-with-two-independent-assemblies"><picture><source media="(max-width: 680px)" srcset="../Supplements/Reactions/fields-mobile.svg"><img src="../Supplements/Reactions/fields.svg" width="1080" alt="Deformed mesh with displacement magnitude for the global solve, face transfer, learned fields and a checked accelerated solve."></picture></a></p>

**Fig. 11.** The figure reports displacement errors in the global energy norm for seed 17. Panel (b) uses exact element stresses but transfers constant face tractions. That transfer misses an alternating nodal mode. Panel (c) stops on a small step. Panel (d) checks the field error bound and uses IQN-ILS to fit interface corrections to recent residuals by least squares. Colors show the magnitude of the nodal displacement. The deformation is drawn at 65% of its computed value.

| Method | Steps | Left FE calls | Energy error |
|---|---:|---:|---:|
| FE–FE | 32 | 33 | 9.22e−7 |
| Step test only | 32 | 0 | 4.39e−3 |
| Check and refresh | 33 | 3 | 6.34e−7 |
| Check, refresh and IQN-ILS | 9 | 3 | 5.87e−8 |

The third and fourth rows refresh the stored reference when a prediction fails the check. The accelerated run accepted seven of nine interface trials. With seeds 37 and 97 the method took ten steps each, also with three left FE calls. Their final energy errors were 1.07e−7 and 3.95e−7. The final field check can require a local response, so the response count can exceed the number of updates.

[What face integration misses](../Supplements/Reactions/README.md#a-trace-mode-that-edge-averaging-misses) · [Stopping histories](../Supplements/Reactions/stopping.svg) · [Three training seeds](../Supplements/Reactions/README.md#errors-at-the-first-stopping-step)

### Nonlinear interior prediction

On two unit squares with 105 free nodal values, the left flux is $\sigma(e)=a(e+ce^3/(1+e^2))$ for each gradient component. The right flux is linear. The network maps **seven trace coordinates to 49 interior corrections**. Each fit uses 1,024 nonlinear FE solves for supervision. The constrained model omits the linear term in the readout. The hybrid applies one Picard correction to the prediction. A failed local residual test triggers a Newton solve at the current trace.

<p align="center"><a href="../Supplements/Atlas/NonlinearLift.md"><picture><source media="(max-width: 680px)" srcset="../Supplements/Atlas/nonlinear-mobile.svg"><img src="../Supplements/Atlas/nonlinear.svg" width="1080" alt="Global and hybrid fields, their nodal difference, cumulative local Newton calls and totals for the three methods at each load amplitude."></picture></a></p>

**Fig. 12.** Panels (a)–(d) show one run at amplitude 0.65. The color scale in (c) gives the absolute error in units of $10^{-8}$. The maximum nodal error against an independent global Newton solve is 5.82e−8. In panel (d) the two hybrid histories coincide at all updates. The concentric circles mark both. Panel (e) and the table give **total local Newton calls** in suite C, with $c=0.45$ and 96 paired runs per amplitude.

| Load amplitude | Two Picard steps | Network + Picard | Constrained network + Picard |
|---|---:|---:|---:|
| 0.03 | **28** | 96 | 88 |
| 0.65 | 484 | **234** | 236 |
| 3.5 | 440 | **237** | 238 |
| All 288 runs per method | 952 | 567 | **562** |

Compared with two Picard steps, the constrained hybrid required **41% fewer calls overall** and reduced the number of Newton linear systems from 1,816 to 945. In 288 paired comparisons, it used fewer calls in 192, the same number in 36 and more in 60. The pairs share four fits, eight loading directions, three amplitudes and three acceptance tolerances. They are dependent. Two Picard steps required fewer calls at the smallest amplitude. The counts exclude training and residual evaluation. The measured online savings in suite C did not cover the training cost.

With the same Picard correction, the unconstrained hybrid used 567 calls. The constrained version used 562. Of the [288 direct comparisons](ScientificReview.md#what-the-nonlinear-comparison-isolates), 271 tied, 11 favored the constrained readout and six favored the unconstrained one. The 41% reduction above is relative to two Picard steps.

[Lean convergence and stopping theorem](../Supplements/Atlas/NonlinearLift.lean#L261) · [9,072 trajectories across all suites](../Supplements/Atlas/nonlinear.csv) · [Timing and training costs](../Supplements/Atlas/NonlinearLift.md#timing)

### A three-dimensional tube

We evaluated the [published DeepONet checkpoint and meshes](../Supplements/Refinement/README.md#network-and-finite-element-models-for-the-tube) on a static elastic quarter tube. The network predicts inner displacement from interface data. We differentiate that field to obtain strain and evaluate the linear elastic stress. We integrate the resulting traction and apply the opposite load to the outer FE model. The quadratic (P2) reference ties 15,741 interface locations and has 882,928 free displacement components. The two [surface meshes](../Supplements/Refinement/README.md#the-two-interface-meshes) use opposite diagonals. The nodal tie leaves a small jump between nodes.

[Wang et al., Algorithm 1 and equations (26)–(27)](https://arxiv.org/html/2606.08796v2#S2.SS3) relax interface stress and add the $L^2$ norms of the two subdomain displacement increments to test for convergence. Our static variant relaxes or accelerates the exterior trace map $T$. It stops on $\lVert T(x)-x\rVert_2/\lVert x_{\mathrm{FE}}\rVert_2$, using the known FE trace $x_{\mathrm{FE}}$ for retrospective comparison. The counts below belong to this implementation.

<p align="center"><a href="../Supplements/Refinement/README.md#a-three-dimensional-checkpoint-test"><picture><source media="(max-width: 680px)" srcset="figures/tube-section-mobile.svg"><img src="figures/tube-section.svg" width="1080" alt="At mid-height the tied FE and hybrid tube fields appear similar. IQN-ILS reduces the fixed-point residual faster, while both trace errors level off near two percent."></picture></a></p>

**Fig. 13.** Panels (a)–(c) show the section at $z=2$. The color bars give displacement magnitudes and the norm of the displacement difference in units of $10^{-3}$. The hybrid field combines the inner prediction and the outer FE solution recovered with the final accelerated trace imposed. We sample the two meshes independently on either side of the dashed arc. In (d) both methods reach a relative fixed-point residual below $10^{-7}$. In (e) both retain about **2.09% displacement error** on the interface.

| P2 measurement | Relaxation 0.1 | IQN-ILS, depth 8 |
|---|---:|---:|
| Updates | 118 | 24 |
| Fixed-point residual | 9.46e−8 | 7.13e−8 |
| Trace error | 2.094% | 2.094% |
| FE force imbalance | 23.16% | 23.16% |

For the last row we impose the final trace on **both FE subdomains** and sum their outward reactions. We divide the norm of this sum by the norm of the inner FE reaction at the reference trace. IQN-ILS reaches the fixed-point tolerance in fewer updates while the FE check still detects a substantial imbalance. These measurements describe our coupling of the published model.

[Both iteration histories](figures/tube_p2.csv) · [Norms and P1 comparison](../Supplements/Refinement/README.md#finite-element-residual-at-the-coupled-fixed-point) · [Meshes, weights and replay](../Supplements/Refinement/README.md#reproduce-this-study)

We repeated the test from zero without loading the global FE solution. We divided the trace defect by the current trace norm. At the sampled updates we imposed the same trace on both FE subdomains and divided the norm of the force sum by the sum of the two force norms.

<p align="center"><a href="TubeBalance.md"><picture><source media="(max-width: 680px)" srcset="figures/tube-balance-mobile.svg"><img src="figures/tube-balance.svg" width="1080" alt="Between updates 6 and 24, the IQN-ILS trace defect falls nearly five orders of magnitude while the FE imbalance rises from 9.73% to 11.47%."></picture></a></p>

**Fig. 14.** With IQN-ILS the relative trace defect fell by a factor of about **91,300** between updates 6 and 24. Over those same updates, the force imbalance rose from **9.73% to 11.47%**. Even the unscaled force discrepancy grew. The denominator here differs from the one used for 23.16% above. Each check costs two local FE solves. $k$ is the index of the common interface iterate.

[Definitions, 12 measurements and runnable code](TubeBalance.md) · [Vector figure](figures/tube-balance.svg)

### Checking a learned trace after a material change

Five independently trained DeepONets predict the nominal left reaction on a seven-dimensional interface. The right subdomain has ten free trace nodes. The coupling interpolates displacements and returns reactions by the transpose. Each iteration reached an update below $10^{-11}$. We then froze each proposed trace and tested it against a heterogeneous left subdomain that had supplied no training data.

<p align="center"><a href="figures/reaction-bounds.svg"><picture><source media="(max-width: 680px)" srcset="figures/reaction-bounds-mobile.svg"><img src="figures/reaction-bounds.svg" width="1080" alt="Nonmatching finite element meshes, predicted and reference traces, guaranteed energy intervals, and decay of the compliance width"></picture></a></p>

**Fig. 15.** All five frozen traces passed the nominal squared energy tolerance $10^{-3}$. **All five failed after the change.** One full target reaction per trial certified each failure. Using that same column and two endpoint solves gave five corrected traces with certified upper bounds below $7.2\times10^{-4}$. Even the exact nominal FE solution failed on the changed material. The experiment separates material mismatch from neural approximation error. Panel (d) uses a separate sequence of center queries. $t$ is the displacement trace at height $y$. The index $k$ counts additional reaction queries.

With a larger proportional prior, [a rank-one update](ReactionReuse.md) uses one reference solve per trial after a shared load solve. All five learned starts and two controls without a network meet the tolerance after correction. For the learned starts, the competing reference correction has smaller actual losses but inconclusive bounds.

Across [16 material patterns and seven starts](ReactionReuse.md#finite-catalogue-check), the reference correction meets the tolerance in 84 of 112 cases. Its bound certifies three. The conditioned center passes and is certified in all 112. A [separate proof for this mesh](ReactionReuse.md#a-sharp-design-result-for-this-mesh) identifies the pair that limits discrimination from one full reaction. The [refinement bound](ReactionReuse.md#under-mesh-refinement) shows why its identification margin cannot hold uniformly in unweighted nodal coordinates. This derivation and the exact rational catalogue checks are outside the Lean counts.

[Assembly, controls and arithmetic](../Experiments/ReactionBounds/README.md) · [Training and checks](../Experiments/ReactionBounds/study.py) · [Data](../Experiments/ReactionBounds/results.json) · [Vector figure](figures/reaction-bounds.svg?raw=1)

[Full material table](../Visualization/catalogue.csv) · [How to read the two corrections](ReactionReuse.md#finite-catalogue-check)

## Scope of the verification

The Lean kernel checks the formal statements and proofs. Mesh assembly, model fitting, numerical trajectories and plots use separate computational checks. The [mathematical guide](../Supplements/Atlas/README.md) connects classical results with [field recovery](../Supplements/Atlas/Reconstruction.md), [reuse of stored reactions](../Supplements/Atlas/HistoryGuard.md) and [nonlinear field predictions](../Supplements/Atlas/NonlinearLift.md). The projection and interface estimates require the stated coercivity, stability or residual assumptions. The discretization and training experiments test particular meshes and loads.

The combined graph contains 235 modules, 13,676 declarations, [6,263 source locations](../Visualization/README.md#counting-the-theorem-points) and 56,686 direct dependencies excluding self-references. The [reaction supplement](../Supplements/Probes/README.md) adds 236 explicit theorems and nine source-located projections of proof fields. Its [statements](../Supplements/Probes/claims.csv) and [direct references](../Supplements/Probes/edges.csv) extend the archived graph. The [companion index](../References/ProofIndex.md) adds 287 explicit theorems in 39 files. The [column-cut export](../References/Columns/Proofs.md) contributes 71 more. The [interface export](../References/Interfaces/Proofs.md) contributes 1,735 and the [nonlinear coupling export](../References/Interfaces/ForceProofs.md) contributes 1,821. The [verification guide](../Verification/README.md) gives the commands for the exports, which now appear together in the animations and both HTML viewers.

The [earlier 154-module export](../Supplements/Atlas/README.md#how-to-audit-a-claim) contains **4,606 declarations** and **18,654 distinct direct dependencies** between different declarations. The [edge table](../Supplements/Atlas/dependencies.csv) distinguishes references in types from references in bodies. The [statement register](../Verification/Proofs.csv) lists its 2,104 source-located theorems. Each of the 457 core theorems has [a formula, hypotheses and proof notes](../Verification/TheoremInventory.json). The register gives specific source relationships for 381. A [companion for the remaining 76](Blueprint/Origins.md) distinguishes seven comparisons with published formulas, 56 local derivations and 13 statements about examples. The 1,647 supplementary theorems are indexed by chapter. [Source guide and limits](ScientificReview.md) · [Historical citations](../References/Classical.md)

## Reproduce the results

### Numerical checks

From the repository root, run these commands in a Python 3.13 virtual environment. They verify the harmonic sweeps, repeat the seven-node training study and compare the nonlinear trajectories with the recorded data.

```sh
python -m pip install -r Experiments/Figures/requirements.txt
python -m pip install sympy==1.14.0 mpmath==1.3.0
python Experiments/Figures/overlap.py --check
python Verification/check_poisson.py
python -m Experiments.TraceAudit.study
python Verification/check_mechanics.py
python Verification/check_results.py
python Supplements/Stopping/study.py
python Supplements/Stopping/check.py
python Supplements/Atlas/nonlinear.py
python Supplements/Atlas/plot_lift.py
```

The [Poisson reconstruction](Proofs.md#three-reconstructions-against-one-global-solve) and [31-node training](Proofs.md#five-training-runs-and-two-stopping-decisions) have separate NumPy examples. The [spring networks](../Supplements/Interfaces/README.md#reproduce-the-results), [elasticity model](../Supplements/Reactions/README.md#reproduce-the-results) and [tube](../Supplements/Refinement/README.md#reproduce-this-study) include their own scripts and dependency lists. The tube also requires the external meshes and weights. After the quadratic run, use `python Verification/check_tube.py path/to/quad_results.json` to compare all 144 records.

### Lean and the proof graph

The [single graph](../Visualization/proof-graph.html?raw=1) lets you search the theorems and read their statements offline. The [full explorer](../Visualization/explorer.html?raw=1) also shows which declarations each proof uses. A separate <a href="../Visualization/media/orbit.mp4">comparison film</a> shows two layouts of the same 235 modules.

From the repository root, use Python 3.13 to verify the module hashes, source positions and selected paths. The first two commands check the reading paths and source positions. The third prints a chain of proof dependencies.

```sh
python Verification/Scripts/foundations.py
python Supplements/Atlas/paths.py
python Supplements/Atlas/paths.py DDM.NonlinearLift.nonlinear_solve DDM.Projection.energy
```

For kernel verification, install [elan](https://github.com/leanprover/elan). The project pins [Lean 4.36.0](../lean-toolchain) and [Mathlib fc4f59e](../lake-manifest.json). These commands build and audit the 51 core modules, then compile and independently replay the 103 earlier supplements and 39 reaction modules and compare the combined export with the statement and dependency tables.

```sh
python Verification/Scripts/verify.py --cache
lake env python Verification/Scripts/recheck_atlas.py
```

The [chapter-by-chapter route](../Supplements/Atlas/README.md#rebuild-the-combined-environment) documents the earlier incremental build. The [audit](../Supplements/Atlas/verification.txt) found only `propext`, `Classical.choice` and `Quot.sound` among the transitive axioms.

[Verification logs](../Verification/README.md) · [CI](https://github.com/cyhcyh070126-bot/Lean-DDM/actions) · [Figure scripts](../Experiments/Figures/README.md) · [Animation scripts](../Visualization/README.md#reproduce-the-animations) · [Theory guide](ROADMAP.md)

The [MIT LAMM project](https://github.com/lamm-mit/multiscale-fracture-lean) inspired the graph layouts and the organization by model and theorem. See the [visualization notice](../Verification/Scripts/ThirdParty/LAMM/NOTICE). [Lean-PF](https://github.com/dazhizhao/Lean-PF) inspired the presentation of formulas alongside figures. The proof data and numerical comparisons come from Lean-DDM.
