# Classical domain decomposition · theorem index

[Reading guide](Classical.md) · [Derivations](../docs/Blueprint/Classic.md) · [Home](../README.md)

Each group lists the source passage, the hypotheses used in Lean and the declarations that depend on them. Group identifiers belong to this index. The [edition notes](../docs/LiteratureSurvey.md#editions-and-online-access) distinguish manuscript pagination from published pages.

## Results and proofs · 74 groups

### P1 · Classical interval solutions

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1, p. 8, (1) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

Continuous source on ℝ and l < r. Derivatives at the endpoints use ordinary extensions. We prescribe the second derivative and track both endpoint values.

[Classical solution](../DDM/Poisson.lean#L16) (definition) · [First primitive](../DDM/Poisson.lean#L19) (definition) · [Particular solution](../DDM/Poisson.lean#L21) (definition) · [Slope correction](../DDM/Poisson.lean#L23) (definition) · [Dirichlet solution](../DDM/Poisson.lean#L25) (definition)

### P2 · Integrating the source twice

[Mathlib · intervalIntegral.integral_hasDerivAt_right](<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725>) · intervalIntegral.integral_hasDerivAt_right

The source is continuous. The affine correction is arbitrary. The fundamental theorem of calculus supplies a particular solution.

[Derivative of a primitive](../DDM/Poisson.lean#L30) (theorem) · [Derivative of the particular solution](../DDM/Poisson.lean#L34) (theorem) · [Derivative after an affine shift](../DDM/Poisson.lean#L38) (theorem) · [Affine invariance](../DDM/Poisson.lean#L44) (theorem) · [Local equation](../DDM/Poisson.lean#L52) (theorem)

### P3 · Endpoint and restriction identities

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1, p. 8, (1)–(2) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

Arbitrary endpoint values. The right identity needs l < r. The smaller interval lies inside the original one. These identities allow a global reference solution to be restricted to a subinterval.

[Left endpoint](../DDM/Poisson.lean#L55) (theorem) · [Right endpoint](../DDM/Poisson.lean#L59) (theorem) · [Restriction](../DDM/Poisson.lean#L63) (theorem)

### P4 · Differences of solutions are affine

[Mathlib · exists_hasDerivAt_eq_slope](<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/MeanValue.lean#L124>) · exists_hasDerivAt_eq_slope

Both classical solutions have the same source. The evaluation point is in the closed interval. For quotients assume l < r. The mean value theorem yields interpolation, uniqueness and well-posedness.

[Constant derivative](../DDM/Poisson.lean#L66) (theorem) · [Constant derivative gap](../DDM/Poisson.lean#L75) (theorem) · [Affine solution gap](../DDM/Poisson.lean#L85) (theorem) · [Slope from endpoints](../DDM/Poisson.lean#L93) (theorem) · [Linear interpolation](../DDM/Poisson.lean#L99) (theorem) · [Uniqueness](../DDM/Poisson.lean#L109) (theorem) · [Interval well-posedness](../DDM/Poisson.lean#L115) (theorem)

### S1 · Sequential subdomain solves

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1, p. 8, (2) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

0 < b ≤ a < L with outer values g and h. The initial trace at a is t. The right solve uses the newly computed left trace.

[One sequential sweep](../DDM/Schwarz.lean#L14) (definition) · [Incoming trace](../DDM/Schwarz.lean#L17) (definition) · [Left field](../DDM/Schwarz.lean#L20) (definition) · [Right field](../DDM/Schwarz.lean#L23) (definition)

### S2 · Error transfer in one sweep

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1, pp. 9–10, (3)–(4) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

Continuous source, 0 < b ≤ a < L. Write e = t − u(a) and s for the right input. Two affine errors give the exact multiplier in one dimension.

[Left field error](../DDM/Schwarz.lean#L28) (theorem) · [Right field error](../DDM/Schwarz.lean#L35) (theorem) · [One-sweep error](../DDM/Schwarz.lean#L43) (theorem) · [Geometric trace error](../DDM/Schwarz.lean#L51) (theorem)

### S3 · When overlap is necessary and sufficient

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1, p. 10, discussion after (4) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

0 < b ≤ a < L. Assume a continuous source for the all-input criterion. The zero-overlap case explains why identical Dirichlet exchange can stagnate.

[Zero overlap](../DDM/Schwarz.lean#L60) (theorem) · [Stagnation](../DDM/Schwarz.lean#L64) (theorem) · [Strict contraction factor](../DDM/Schwarz.lean#L68) (theorem) · [Limit of the trace](../DDM/Schwarz.lean#L72) (theorem) · [Overlap criterion](../DDM/Schwarz.lean#L84) (theorem)

### S4 · From trace convergence to uniform convergence

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1, pp. 9–10, error fields after (3) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

Positive interval lengths, points in the relevant closed interval. For convergence take a continuous source and 0 < b < a < L. Bounds at the interface control both entire fields.

[Interpolation weights](../DDM/Schwarz.lean#L99) (theorem) · [Bound on the left](../DDM/Schwarz.lean#L104) (theorem) · [Bound on the right](../DDM/Schwarz.lean#L110) (theorem) · [Uniform field convergence](../DDM/Schwarz.lean#L116) (theorem)

### A1 · Parallel exchange

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1, p. 10, (5) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

Both solves read the previous pair of traces. Allow arbitrary inputs and 0 < b ≤ a < L. Error identities use a continuous source. One sequential factor appears after two parallel rounds.

[Parallel step](../DDM/Parallel.lean#L11) (definition) · [Pair of errors](../DDM/Parallel.lean#L14) (definition) · [Off-diagonal transfer](../DDM/Parallel.lean#L19) (theorem) · [Two-step factor](../DDM/Parallel.lean#L26) (theorem) · [Swap without overlap](../DDM/Parallel.lean#L35) (theorem) · [Period-two orbit](../DDM/Parallel.lean#L39) (theorem)

### A2 · Convergence of the full parallel sequence

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1, discussion after (5) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

The recurrence is eₙ₊₂ = q eₙ with 0 ≤ q < 1. For the application take a continuous source and 0 < b < a < L. Both parity subsequences must converge.

[Even and odd traces](../DDM/Parallel.lean#L43) (theorem) · [Two-step recurrence](../DDM/Parallel.lean#L50) (theorem) · [Parallel convergence](../DDM/Parallel.lean#L73) (theorem)

### D1 · The mixed right problem

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.2, pp. 11–12, (6)–(7) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

Continuous source, left derivative d and right value h. Uniqueness compares solutions of the same equation. One Neumann condition and one exterior Dirichlet condition fix the affine ambiguity.

[Mixed solution](../DDM/Transmission.lean#L15) (definition) · [Mixed boundary data](../DDM/Transmission.lean#L18) (theorem) · [Mixed solution gap](../DDM/Transmission.lean#L28) (theorem) · [Mixed uniqueness](../DDM/Transmission.lean#L35) (theorem)

### D2 · Transferring coordinate derivatives

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §§2.2–2.3, (6)–(11) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

Continuous source, 0 < c < L, z = u(c), e = t − z. Coordinate derivatives use one orientation. Outward normal derivatives have opposite orientations.

[Left derivative error](../DDM/Transmission.lean#L40) (theorem) · [Right derivative error](../DDM/Transmission.lean#L47) (theorem) · [Neumann response](../DDM/Transmission.lean#L54) (definition) · [Right response error](../DDM/Transmission.lean#L57) (theorem) · [Relaxed D–N update](../DDM/Transmission.lean#L65) (definition) · [D–N multiplier](../DDM/Transmission.lean#L68) (theorem)

### D3 · Convergence from every initial value

[Mathlib · Specific limits](<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Basic.lean#L189>) · tendsto_pow_atTop_nhds_zero_iff

T(t) − z = q(t − z), where q = 1 − w/s and s > 0. A geometric power test gives both directions of the weight criterion.

[Powers of a scalar update](../DDM/Transmission.lean#L76) (theorem) · [Sharp scalar interval](../DDM/Transmission.lean#L82) (theorem)

### D4 · Dirichlet–Neumann relaxation and reconstruction

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.2, pp. 12–13, relaxation after (7) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

Continuous source, 0 < c < L. The weight ω multiplies the new value. We rescale the unit interval, switch weight conventions and distinguish an exact trace from a reconstructed field.

[D–N convergence interval](../DDM/Transmission.lean#L110) (theorem) · [Exact D–N weight](../DDM/Transmission.lean#L115) (theorem) · [Recover both fields](../DDM/Transmission.lean#L121) (theorem) · [Endpoint obstruction](../DDM/Transmission.lean#L134) (theorem)

### N1 · Neumann corrections for a common Dirichlet trace

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.3, pp. 13–14, (8)–(11) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

Common interface value t, 0 < c < L. J is the sum of outward derivatives. The correction problems have zero exterior data.

[Outward derivative jump](../DDM/Transmission.lean#L141) (definition) · [Jump from trace error](../DDM/Transmission.lean#L144) (theorem) · [Left Neumann correction](../DDM/Transmission.lean#L152) (definition) · [Right Neumann correction](../DDM/Transmission.lean#L153) (definition) · [Correction data](../DDM/Transmission.lean#L155) (theorem) · [Neumann–Neumann step](../DDM/Transmission.lean#L178) (definition)

### N2 · Neumann–Neumann multiplier and optimal weight

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.3, p. 14, (12) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

Continuous source, 0 < c < L, s = c(L−c)/L². Use the full jump. The full-jump normalization determines the weight interval.

[N–N multiplier](../DDM/Transmission.lean#L181) (theorem) · [N–N convergence interval](../DDM/Transmission.lean#L189) (theorem) · [Exact N–N weight](../DDM/Transmission.lean#L195) (theorem)

### F1 · Exchanging the roles of trace and derivative

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.4, p. 15, (13)–(16) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

Continuous source, 0 < c < L, common coordinate derivative d. The trace mismatch drives the dual iteration.

[Left flux solve](../DDM/Dual.lean#L13) (definition) · [Left mixed data](../DDM/Dual.lean#L16) (theorem) · [Left mixed gap](../DDM/Dual.lean#L26) (theorem) · [Displacement jump](../DDM/Dual.lean#L32) (theorem) · [Interface matching](../DDM/Dual.lean#L45) (theorem) · [Dual correction](../DDM/Dual.lean#L50) (definition) · [Dirichlet correction data](../DDM/Dual.lean#L53) (theorem) · [Derivative adjustment](../DDM/Dual.lean#L61) (theorem) · [Dual update](../DDM/Dual.lean#L65) (definition)

### F2 · Matching primal and dual error factors

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.4, p. 16, (17) and §2.3, (12) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

Continuous source, 0 < c < L, s = c(L−c)/L². The multipliers coincide even though the state variables differ.

[Dual multiplier](../DDM/Dual.lean#L68) (theorem) · [Dual weight range](../DDM/Dual.lean#L76) (theorem) · [Equal error factors](../DDM/Dual.lean#L82) (theorem)

### W1 · Normalizing the correction load

[J.-F. Bourgat, R. Glowinski, P. Le Tallec, M. Vidrascu · Variational Formulation and Algorithm for Trace Operator in Domain Decomposition Calculations](<https://www.ddm.org/DD02/Variational_Formulation_and_Algrithm_for_Trace_Operator_in_Domain_Decomposition_Calcula.pdf>) · p. 5, gradient computation and update

Unit coefficients and a common coordinate. The convergence results use continuous f and 0 < c < L. Halving the jump doubles the admissible weight scale.

[Half-jump load](../DDM/Conventions.lean#L13) (definition) · [Conversion to full jump](../DDM/Conventions.lean#L18) (theorem) · [Half-jump interval](../DDM/Conventions.lean#L24) (theorem) · [Optimal half-jump weight](../DDM/Conventions.lean#L30) (theorem)

### W2 · New and old value weights

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.2, pp. 12–13, raw update and old-value weight · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

Continuous source and 0 < c < L for convergence. The weight identity is algebraic. Convert weights before comparing parameter ranges.

[Weight on the old trace](../DDM/Conventions.lean#L34) (definition) · [Complementary weights](../DDM/Conventions.lean#L37) (theorem) · [Optimal old weight](../DDM/Conventions.lean#L42) (theorem) · [Unrelaxed threshold](../DDM/Conventions.lean#L46) (theorem)

### W3 · Effect of symmetric overlap

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.1, p. 10, discussion following (4) · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

0 < b ≤ a < L. For symmetric unit-length examples compare 0 ≤ i < j < 1. The exact one-dimensional multiplier decreases as the overlap grows.

[Gap from unit factor](../DDM/Conventions.lean#L52) (theorem) · [Symmetric geometry](../DDM/Conventions.lean#L60) (definition) · [Symmetric multiplier](../DDM/Conventions.lean#L62) (theorem) · [Effect of widening](../DDM/Conventions.lean#L69) (theorem)

### R1 · Nonoverlapping Robin subproblems

[P.-L. Lions · On the Schwarz Alternating Method III: A Variant for Nonoverlapping Subdomains](<https://www.ddm.org/DD03/On_the_Schwarz_Alternating_Method_III_A_Variant_for_Nonoverlapping_Subdomains_(Lions).pdf>) · Part II, pp. 205–206, (1)–(6)

Unit diffusion, 0 < c < L, p > 0 and continuous f for existence. Each local problem has an exterior Dirichlet value and one Robin condition.

[Positive Robin trace](../DDM/Robin.lean#L15) (definition) · [Negative Robin trace](../DDM/Robin.lean#L16) (definition) · [Reflection coefficient](../DDM/Robin.lean#L17) (definition) · [Left Robin solve](../DDM/Robin.lean#L19) (definition) · [Right Robin solve](../DDM/Robin.lean#L22) (definition) · [Outgoing datum](../DDM/Robin.lean#L25) (definition) · [Positive denominator](../DDM/Robin.lean#L28) (theorem) · [Left incoming difference](../DDM/Robin.lean#L31) (theorem) · [Right incoming difference](../DDM/Robin.lean#L38) (theorem) · [Left Robin data](../DDM/Robin.lean#L45) (theorem) · [Right Robin data](../DDM/Robin.lean#L58) (theorem) · [Left Robin uniqueness](../DDM/Robin.lean#L73) (theorem) · [Right Robin uniqueness](../DDM/Robin.lean#L81) (theorem)

### R2 · Sequential Robin–Schwarz

[M. J. Gander · Schwarz Methods over the Course of Time](<https://www.unige.ch/~gander/Preprints/SchwarzHistorical.pdf>) · §4.1, (4.1) · [Journal PDF](https://etna.ricam.oeaw.ac.at/vol.31.2008/pp228-255.dir/pp228-255.pdf)

Continuous source, 0 < c < L and common p > 0. Each local comparison uses the same source and exterior value. The product of two signed reflections determines convergence.

[Sequential Robin cycle](../DDM/Robin.lean#L26) (definition) · [Left reflected error](../DDM/Robin.lean#L88) (theorem) · [Right reflected error](../DDM/Robin.lean#L96) (theorem) · [Round-trip multiplier](../DDM/Robin.lean#L105) (theorem) · [Strict reflection](../DDM/Robin.lean#L116) (theorem) · [Robin limit](../DDM/Robin.lean#L121) (theorem) · [Transparent impedance](../DDM/Robin.lean#L137) (theorem)

### R3 · Parallel Robin–Schwarz

[P.-L. Lions · On the Schwarz Alternating Method III: A Variant for Nonoverlapping Subdomains](<https://www.ddm.org/DD03/On_the_Schwarz_Alternating_Method_III_A_Variant_for_Nonoverlapping_Subdomains_(Lions).pdf>) · Part II, p. 206, (3)–(4) and Part III, p. 208, Theorem 1

Equal positive impedance, 0 < c < L and a continuous source. This interval calculation uses old data on both sides. General weak convergence is a separate problem.

[Simultaneous Robin exchange](../DDM/Robin.lean#L143) (definition) · [Signed parallel errors](../DDM/Robin.lean#L146) (theorem) · [Signed two-step limit](../DDM/Robin.lean#L161) (theorem) · [Parallel Robin limit](../DDM/Robin.lean#L171) (theorem)

### M1 · Calculus for rectangular comparison

[H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · Printed pp. 275–276, auxiliary estimates

Along each axis the function is differentiable nearby and its derivative is differentiable at the point. A curvature test rules out an interior maximum after a strict perturbation.

[Coordinate curvature](../DDM/Maximum.lean#L13) (definition) · [Closed box](../DDM/Maximum.lean#L16) (definition) · [Harmonic field](../DDM/Maximum.lean#L18) (definition) · [Curvature at a peak](../DDM/Maximum.lean#L25) (theorem) · [Negating a curvature](../DDM/Maximum.lean#L51) (theorem) · [Opposite harmonic field](../DDM/Maximum.lean#L57) (theorem) · [Strict perturbation](../DDM/Maximum.lean#L63) (theorem)

### M2 · Maximum principle on a rectangle

[H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · Printed p. 275, boundary control of harmonic functions

0 ≤ l. Continuity on the closed box and vanishing sum of pure second derivatives inside. The barrier depends on x alone. Use a linear barrier for both signs.

[Comparison with a line](../DDM/Maximum.lean#L77) (theorem) · [Absolute comparison](../DDM/Maximum.lean#L120) (theorem)

### B1 · Two barrier estimates on strips

[P.-L. Lions · On the Schwarz Alternating Method II: Stochastic Interpretation and Order Properties](<https://www.ddm.org/DD02/On_the_Schwarz_Alternating_Method_2_Stochastic_Interpretation_and_Order_properties.pdf>) · §2, p. 51, Proposition 2, (12)–(13)

0 < b < a < L, zero exterior errors, continuous fields on each closed box, harmonic inside and M ≥ 0. Comparison yields a geometric upper bound for two rectangular subdomains.

[Boundary constraints](../DDM/Strips.lean#L12) (definition) · [Homogeneous exchange](../DDM/Strips.lean#L15) (definition) · [Transfer from the right edge](../DDM/Strips.lean#L22) (theorem) · [Transfer from the left edge](../DDM/Strips.lean#L39) (theorem) · [Half-cycle estimate](../DDM/Strips.lean#L56) (theorem) · [Trace decay](../DDM/Strips.lean#L69) (theorem) · [Two field bounds](../DDM/Strips.lean#L83) (theorem) · [Uniform decay](../DDM/Strips.lean#L102) (theorem)

### H1 · Successive increments solve a homogeneous problem

[H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · Printed pp. 277–279, alternating construction

Two overlapping rectangles with continuous local harmonic solutions, fixed external data and matching horizontal values on the overlap. Subtracting two iterates removes nonzero exterior data.

[Successive difference](../DDM/Alternating.lean#L13) (definition) · [Fixed horizontal data](../DDM/Alternating.lean#L15) (definition) · [Alternating fields](../DDM/Alternating.lean#L18) (definition) · [Curvature of a difference](../DDM/Alternating.lean#L27) (theorem) · [Restriction to a subbox](../DDM/Alternating.lean#L35) (theorem) · [Difference of harmonic functions](../DDM/Alternating.lean#L41) (theorem) · [Homogeneous increments](../DDM/Alternating.lean#L49) (theorem) · [Initial bound](../DDM/Alternating.lean#L65) (theorem)

### H2 · Uniform convergence without a global reference solution

[H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · Printed p. 280, geometric series and agreement on the overlap

0 < b < a < L, H > 0. Assume local harmonic sequences with compatible boundary data and alternating exchange. The continuous limits agree on the overlap. D6 and C2 prove harmonicity. C1 constructs the orbit.

[Geometric tail](../DDM/Alternating.lean#L75) (theorem) · [Mismatch on the overlap](../DDM/Alternating.lean#L99) (theorem) · [Agreement of limits](../DDM/Alternating.lean#L117) (theorem)

### V1 · Orthogonal projection and energy

[H. H. Bauschke, E. Matoušková, S. Reich · Projection and proximal point methods: convergence results and counterexamples](<https://www.math.toronto.edu/almut/MAT1000/P1P2-2004.pdf>) · p. 721, §3, (8)–(10)

Real inner product space with orthogonal projections onto A and B. An energy comparison for a pair of projections.

[Alternating projection step](../DDM/VonNeumann.lean#L18) (definition) · [Range of a sweep](../DDM/VonNeumann.lean#L20) (theorem) · [Preserved pairing](../DDM/VonNeumann.lean#L23) (theorem) · [Symmetry on the range](../DDM/VonNeumann.lean#L29) (theorem) · [Energy monotonicity](../DDM/VonNeumann.lean#L36) (theorem) · [Adjacent inner product](../DDM/VonNeumann.lean#L40) (theorem)

### V2 · A distance bound and the Cauchy property

[H. H. Bauschke, E. Matoušková, S. Reich · Projection and proximal point methods: convergence results and counterexamples](<https://www.math.toronto.edu/almut/MAT1000/P1P2-2004.pdf>) · p. 721, proof of Theorem 3.1, (11)

Real inner product space with projections onto A and B. The distance estimate starts after the first sweep. A telescoping energy bound controls arbitrary pairs of later iterates.

[Pairing across iterates](../DDM/VonNeumann.lean#L46) (theorem) · [Squared distance](../DDM/VonNeumann.lean#L60) (theorem) · [Cauchy convergence](../DDM/VonNeumann.lean#L72) (theorem)

### V3 · The von Neumann limit

[I. Babuška · On Schwarz’ algorithms in partial differential equations of mathematical physics](<https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf>) · §1, printed pp. 330–331, Theorem 1 and footnote 1

Real inner product space with projections onto A and B. Intersection projection and convergence use completeness. Strong convergence holds for each starting vector.

[Fixed points belong to the intersection](../DDM/VonNeumann.lean#L93) (theorem) · [Invariant inner product](../DDM/VonNeumann.lean#L105) (theorem) · [Closed intersection](../DDM/VonNeumann.lean#L112) (theorem) · [Projection onto the intersection](../DDM/VonNeumann.lean#L120) (theorem) · [Strong convergence](../DDM/VonNeumann.lean#L127) (theorem)

### V4 · The residual component of Schwarz error

[I. Babuška · On Schwarz’ algorithms in partial differential equations of mathematical physics](<https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf>) · §1, pp. 331–332, corollaries to Theorems 1 and 2

Real Hilbert space. Correct first in A and then in B using orthogonal projections. Density of the sum characterizes convergence to zero for all initial errors.

[Schwarz error limit](../DDM/VonNeumann.lean#L149) (theorem) · [Vanishing residual criterion](../DDM/VonNeumann.lean#L158) (theorem) · [Density criterion](../DDM/VonNeumann.lean#L229) (theorem)

### V5 · Alternating minimization and correction

[I. Babuška · On Schwarz’ algorithms in partial differential equations of mathematical physics](<https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf>) · §1, printed pp. 331–332, Theorem 2

Real inner product space with projectable correction spaces. For the limit assume completeness and exact minimization at every step. The variational problem and the projected update have the same minimizer.

[Best local correction](../DDM/VonNeumann.lean#L177) (definition) · [Pythagorean split](../DDM/VonNeumann.lean#L181) (theorem) · [Best correction iff projection](../DDM/VonNeumann.lean#L189) (theorem) · [Alternating minimizers](../DDM/VonNeumann.lean#L211) (theorem)

### I1 · Complex coordinates and directional derivatives

[Mathlib v4.36.0 · RealDeriv](<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/RealDeriv.lean#L47>) · RealDeriv · HasDerivAt.real_of_complex

A holomorphic function on a neighborhood, real parameters and the coordinate z = x + iy. The two coordinate curvatures of the real part cancel.

[Complex coordinates](../DDM/Interior.lean#L15) (definition) · [Real part on the plane](../DDM/Interior.lean#L17) (definition) · [Continuity of the chart](../DDM/Interior.lean#L19) (theorem) · [Second derivative on a line](../DDM/Interior.lean#L28) (theorem) · [Harmonic chart](../DDM/Interior.lean#L47) (theorem) · [Real part of an entire function](../DDM/Interior.lean#L62) (theorem)

### I2 · Harmonicity under uniform limits

[Mathlib v4.36.0 · BorelCaratheodory](<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/BorelCaratheodory.lean#L86>) · Complex.borelCaratheodory_zero and LocallyUniformLimit

Real parts of entire functions converge uniformly on a set. Use a small disk around an interior point. Normalize at the center before bounding imaginary parts. No derivative is exchanged with a uniform limit.

[Uniform Cauchy completeness](../DDM/Interior.lean#L21) (theorem) · [Centered representative](../DDM/Interior.lean#L68) (definition) · [Interior complex estimate](../DDM/Interior.lean#L70) (theorem) · [Recover a holomorphic representative](../DDM/Interior.lean#L91) (theorem) · [Harmonic limit](../DDM/Interior.lean#L135) (theorem)

### E1 · Harmonic lifts of individual sine modes

[Jeffrey R. Chasnov · Introduction to Differential Equations](<https://www.math.lamar.edu/faculty/maesumi/Syllabi/differential-equationsJeffreyRChasnov.pdf#page=124>) · §8.7.1, rectangular Dirichlet problem

Edge length h > 0 and signed normal distance w ≠ 0. A real part of an entire function lifts one mode.

[Single-edge lift](../DDM/Edge.lean#L15) (definition) · [Zero lift](../DDM/Edge.lean#L23) (theorem) · [Adding lifts](../DDM/Edge.lean#L26) (theorem) · [Scaling a lift](../DDM/Edge.lean#L37) (theorem) · [Edge angle](../DDM/Edge.lean#L46) (definition) · [Lifting a sine mode](../DDM/Edge.lean#L48) (theorem)

### E2 · Approximating continuous traces at zero endpoints

[Mathlib v4.36.0 · StoneWeierstrass](<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean#L295>) · ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints

h > 0, w ≠ 0. The target trace is continuous and vanishes at both ends. Apply Stone–Weierstrass to multipliers of the sine modes.

[Family of liftable products](../DDM/Edge.lean#L73) (definition) · [Multiplier algebra](../DDM/Edge.lean#L76) (definition) · [Cosine coordinate](../DDM/Edge.lean#L90) (definition) · [Cosine multiplier](../DDM/Edge.lean#L93) (theorem) · [Range of the angle](../DDM/Edge.lean#L105) (theorem) · [Separation of points](../DDM/Edge.lean#L110) (theorem) · [Weighted approximation](../DDM/Edge.lean#L117) (theorem) · [Approximation of zero-endpoint data](../DDM/Edge.lean#L132) (theorem)

### B2 · Combining data on all four sides

[Jeffrey R. Chasnov · Introduction to Differential Equations](<https://www.math.lamar.edu/faculty/maesumi/Syllabi/differential-equationsJeffreyRChasnov.pdf#page=124>) · §8.7.1, rectangular model with a separate corner construction

l < r, H > 0. The four boundary functions are continuous and agree at the corners. Subtract bilinear corner data, approximate each edge and restore the corner values.

[Compatible data](../DDM/Boundary.lean#L11) (definition) · [Boundary approximation](../DDM/Boundary.lean#L16) (definition) · [Vertical lift](../DDM/Boundary.lean#L23) (theorem) · [Horizontal lift](../DDM/Boundary.lean#L40) (theorem) · [Zero-corner sum](../DDM/Boundary.lean#L68) (theorem) · [Bilinear corner interpolant](../DDM/Boundary.lean#L84) (theorem) · [Prepare an entire approximant](../DDM/Boundary.lean#L100) (theorem)

### D5 · Existence and uniqueness from boundary data

[Jeffrey R. Chasnov · Introduction to Differential Equations](<https://www.math.lamar.edu/faculty/maesumi/Syllabi/differential-equationsJeffreyRChasnov.pdf#page=124>) · §8.7.1, with an independent proof for general continuous traces

0 ≤ l < r, H > 0. Existence uses continuous compatible boundary data. Boundary stability yields a unique solution on the closed box.

[Dirichlet solution](../DDM/Dirichlet.lean#L12) (definition) · [Stability in the maximum norm](../DDM/Dirichlet.lean#L19) (theorem) · [Uniqueness on the box](../DDM/Dirichlet.lean#L34) (theorem) · [Existence from approximation](../DDM/Dirichlet.lean#L47) (theorem) · [Well-posedness](../DDM/Dirichlet.lean#L85) (theorem)

### D6 · Limits of harmonic sequences

[H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · Printed p. 280, limit step on a rectangle

0 ≤ l < r, H > 0. Harmonic functions converge uniformly on the closed box. Solve for the limiting trace and use uniqueness of the uniform limit.

[Continuous trace](../DDM/Dirichlet.lean#L91) (theorem) · [Traces of a continuous field](../DDM/Dirichlet.lean#L95) (theorem) · [Uniform limit of harmonic functions](../DDM/Dirichlet.lean#L102) (theorem)

### C1 · Generating the alternating orbit

[H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · Printed pp. 277–280, alternating construction

0 < b < a < L, H > 0. Continuous exterior data agree at corners and the initial trace matches both endpoints. Local well-posedness and recursion supply the entire sequence.

[Admissible incoming trace](../DDM/Rectangle.lean#L12) (definition) · [Exact sequential orbit](../DDM/Rectangle.lean#L15) (definition) · [Trace admissibility](../DDM/Rectangle.lean#L23) (theorem) · [Orbit construction](../DDM/Rectangle.lean#L27) (theorem) · [Left exterior data](../DDM/Rectangle.lean#L51) (theorem) · [Homogeneous error exchange](../DDM/Rectangle.lean#L62) (theorem)

### C2 · From boundary values to two uniform limits

[H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · Printed p. 280, identification of the limits

0 < b < a < L and H > 0. The main result takes compatible continuous data and an initial trace. The gluing lemma takes an alternating orbit. The main theorem constructs both the exact global solution and the sequential orbit for Laplace’s equation.

[Geometric bound implies uniform convergence](../DDM/Rectangle.lean#L87) (theorem) · [Rectangle convergence from boundary data](../DDM/Rectangle.lean#L96) (theorem) · [Harmonic limits on the overlap](../DDM/Rectangle.lean#L124) (theorem)

### T1 · Certifying a stopping decision

[A Posteriori Stopping Criteria for Optimized Schwarz Domain Decomposition Algorithms in Mixed Formulations](<https://doi.org/10.1515/cmam-2018-0010>) · Abstract, background on stopping criteria

Exact sequential solves, 0 < b < a < L and H > 0. Bound the change in input over the entire interface. This bound follows from geometric contraction. The cited work concerns a different mixed Robin formulation.

[Restarting at a later sweep](../DDM/Stopping.lean#L14) (theorem) · [Bounding the current trace error](../DDM/Stopping.lean#L18) (theorem) · [Current and future field bounds](../DDM/Stopping.lean#L34) (theorem) · [Certified stopping](../DDM/Stopping.lean#L49) (theorem)

### T2 · An exact sine trajectory

[M. J. Gander, L. Halpern, F. Hubert, S. Krell · Optimized Overlapping DDFV Schwarz Algorithms](<https://www.unige.ch/~gander/Preprints/fvca2020_recouvrement.pdf#page=5>) · §4, continuous modal analysis

Box [0,2] × [0,π], 0 < d < 1, a = 1+d, b = 1−d. Exterior values vanish and the initial trace is sin y. The coefficient r applies once per transfer, twice per sweep.

[Twice the hyperbolic sine](../DDM/Thin.lean#L13) (definition) · [Single-transfer amplitude](../DDM/Thin.lean#L14) (definition) · [Shifted sine mode](../DDM/Thin.lean#L15) (definition) · [Left field at step n](../DDM/Thin.lean#L16) (definition) · [Right field at step n](../DDM/Thin.lean#L17) (definition) · [Positive denominator](../DDM/Thin.lean#L19) (theorem) · [Odd symmetry](../DDM/Thin.lean#L22) (theorem) · [Harmonicity of the mode](../DDM/Thin.lean#L24) (theorem) · [Zero reference solution](../DDM/Thin.lean#L33) (theorem) · [Incoming sine amplitude](../DDM/Thin.lean#L40) (theorem) · [Exact alternating trajectory](../DDM/Thin.lean#L45) (theorem)

### T3 · False stopping despite convergence

[M. J. Gander, L. Halpern, F. Hubert, S. Krell · Optimized Overlapping DDFV Schwarz Algorithms](<https://www.unige.ch/~gander/Preprints/fvca2020_recouvrement.pdf#page=5>) · §4, separation of variables. The stopping example is derived separately.

For each fixed n and ε > 0 choose d in (0,1) depending on n and ε. Convergence on a fixed geometry coexists with arbitrarily misleading updates as the geometry changes.

[Fixed-geometry convergence](../DDM/Thin.lean#L65) (theorem) · [Fixed-index limit](../DDM/Thin.lean#L75) (theorem) · [A misleading update](../DDM/Thin.lean#L89) (theorem)

### T4 · A sharp iteration criterion as overlap vanishes

[M. J. Gander, L. Halpern, F. Hubert, S. Krell · Optimized Overlapping DDFV Schwarz Algorithms](<https://www.unige.ch/~gander/Preprints/fvca2020_recouvrement.pdf#page=5>) · §4 for modal background. The equivalence is derived here.

On [0,2] × [0,π], let 0 < dⱼ < 1 tend to zero. Index exact sweeps by mⱼ. Initial trace error is at most one. Uniformity ranges over all admissible data. No optimal constant or priority claim is made.

[Accuracy over all inputs](../DDM/Budget.lean#L15) (definition) · [Exponential envelope](../DDM/Budget.lean#L23) (theorem) · [Sufficient accuracy](../DDM/Budget.lean#L39) (theorem) · [Necessary accuracy](../DDM/Budget.lean#L51) (theorem) · [Logarithmic rate bound](../DDM/Budget.lean#L63) (theorem) · [Sharp iteration criterion](../DDM/Budget.lean#L88) (theorem)

### L1 · Well-posed transmission between two materials

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.2, pp. 12–13, (7) and discussion. We allow unequal coefficients. · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

0 < c < L, k,j > 0. Normalized sources p,s admit continuous real extensions. Both derivatives point right. Fix both exterior values. The unique fixed trace gives a pair satisfying continuity and flux balance.

[Physical transmission problem](../DDM/Layers.lean#L13) (definition) · [Left Dirichlet solution](../DDM/Layers.lean#L17) (definition) · [Right mixed solution](../DDM/Layers.lean#L18) (definition) · [Stiffness ratio](../DDM/Layers.lean#L20) (definition) · [Positive stiffness ratio](../DDM/Layers.lean#L28) (theorem) · [Exact field differences](../DDM/Layers.lean#L32) (theorem) · [Returned trace slope](../DDM/Layers.lean#L49) (theorem) · [Balanced trace](../DDM/Layers.lean#L21) (definition) · [Compatibility determines the trace](../DDM/Layers.lean#L57) (theorem) · [Existence and uniqueness of the solution pair](../DDM/Layers.lean#L65) (theorem)

### L2 · Sharp relaxation range for both fields

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · §2.2, pp. 12–13, (7) and discussion. We allow unequal coefficients. · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

0 < c < L, k,j > 0, continuous normalized sources, fixed exterior values and a common derivative orientation. Weight the new value by ω. Recovering the trace and reconstructing the fields are distinct operations.

[Weighted interface step](../DDM/Layers.lean#L23) (definition) · [One-round error](../DDM/Layers.lean#L95) (theorem) · [Exact one-step weight](../DDM/Layers.lean#L105) (theorem) · [Sharp trace interval](../DDM/Layers.lean#L112) (theorem) · [Uniform convergence on both intervals](../DDM/Layers.lean#L123) (theorem) · [Failure of half relaxation](../DDM/Layers.lean#L163) (theorem)

### CS1 · Closed sums and bounded splitting

[G. Ciaramella & M. J. Gander · Analysis of the Parallel Schwarz Method for Growing Chains of Fixed-Sized Subdomains, Part III](<https://etna.ricam.oeaw.ac.at/vol.49.2018/pp210-243.dir/pp210-243.pdf>) · Theorem 2.6(a)–(c), p. 220, including (2.28).

Closed linear subspaces A and B in a real Hilbert space. The sum is algebraic. The reduced bound uses a positive constant. Both equivalences are proved. The proof uses a reduced addition map and a dual inner-product estimate.

[Uniformly bounded decompositions](../DDM/ClosedSum.lean#L16) (definition) · [Bounded lifts from a closed sum](../DDM/ClosedSum.lean#L21) (theorem) · [Completeness of the reduced range](../DDM/ClosedSum.lean#L36) (theorem) · [Closedness criterion](../DDM/ClosedSum.lean#L68) (theorem) · [Closedness for orthogonal complements](../DDM/ClosedSum.lean#L84) (theorem) · [Dual closed-sum equivalence](../DDM/ClosedSum.lean#L106) (theorem)

### CS2 · Full sums yield convergence

[G. Ciaramella & M. J. Gander · Analysis of the Parallel Schwarz Method for Growing Chains of Fixed-Sized Subdomains, Part III](<https://etna.ricam.oeaw.ac.at/vol.49.2018/pp210-243.dir/pp210-243.pdf>) · Theorem 2.6 and (2.28), p. 220, combined with the earlier two-space bounds.

Closed A and B span the whole real Hilbert space algebraically. Corrections are orthogonal. A sufficient constant for the existing energy bounds. No optimality claim.

[Stable decomposition from full span](../DDM/ClosedSum.lean#L111) (theorem) · [Convergence from algebraic spanning](../DDM/ClosedSum.lean#L120) (theorem)

### CY1 · Energy and asymptotic regularity

[Israel Halperin · The Product of Projection Operators](<https://acta.bibl.u-szeged.hu/13958/1/math_023_fasc_001_002_096-099.pdf>) · Theorem 1 on p. 96 and product estimates on pp. 97–98.

A fixed finite list of subspaces admitting orthogonal projections in a real inner product space. No stable decomposition. This proof uses the sum of squared step lengths and works in the application order of the list.

[Linear sweep operator](../DDM/Cyclic.lean#L17) (definition) · [Connection to sequential Schwarz](../DDM/Cyclic.lean#L21) (theorem) · [Norm bound for a full cycle](../DDM/Cyclic.lean#L26) (theorem) · [Motion controlled by the energy drop](../DDM/Cyclic.lean#L30) (theorem) · [Successive iterates approach one another](../DDM/Cyclic.lean#L51) (theorem)

### CY2 · Strong convergence and the Schwarz density criterion

[Israel Halperin · The Product of Projection Operators](<https://acta.bibl.u-szeged.hu/13958/1/math_023_fasc_001_002_096-099.pdf>) · Theorem 1, pp. 96–99. The original product lists factors in multiplication order.

A fixed finite list of orthogonal corrections. Completeness is used for the final projection limit in a real Hilbert space. The projection theorem is the real Hilbert version. The correction-space criterion is a consequence. No rate or varying order is asserted.

[Range of the displacement](../DDM/Cyclic.lean#L75) (definition) · [All common fixed points](../DDM/Cyclic.lean#L78) (theorem) · [Fixed vectors of a cycle](../DDM/Cyclic.lean#L108) (theorem) · [Linearity of powers](../DDM/Cyclic.lean#L121) (theorem) · [Decay on the closed displacement range](../DDM/Cyclic.lean#L127) (theorem) · [Strong limit of sequential corrections](../DDM/Cyclic.lean#L149) (theorem) · [When every error vanishes](../DDM/Cyclic.lean#L163) (theorem) · [Cyclic projections in application order](../DDM/Cyclic.lean#L190) (definition) · [Projection as complementary correction](../DDM/Cyclic.lean#L195) (theorem) · [Halperin’s projection theorem](../DDM/Cyclic.lean#L203) (theorem)

### LL1 · Interior convergence without boundary control

[S. Axler, P. Bourdon & W. Ramey · Harmonic Function Theory, second edition](<https://www.axler.net/HFT.pdf#page=24>) · Theorem 1.23, first conclusion, PDF p. 24. Compare Menon, Theorem 1.25.

Real functions on an open subset of the plane, continuous with opposite pure second derivatives. Uniform convergence on each contained closed ball of positive radius. The formalization uses the max metric. It treats harmonicity of the limit. Convergence of all higher derivatives and arbitrary dimension are outside this result.

[Pointwise Laplace equation](../DDM/LocalLimit.lean#L13) (definition) · [Translation of a second derivative](../DDM/LocalLimit.lean#L16) (theorem) · [Translation of the plane](../DDM/LocalLimit.lean#L25) (definition) · [Translation invariance of the equation](../DDM/LocalLimit.lean#L27) (theorem) · [Locally uniform harmonic limits](../DDM/LocalLimit.lean#L41) (theorem) · [Interior limit on a rectangle](../DDM/LocalLimit.lean#L81) (theorem)

### SM1 · Finite-sample stopping test

[A Posteriori Stopping Criteria for Optimized Schwarz Domain Decomposition Algorithms in Mixed Formulations](<https://doi.org/10.1515/cmam-2018-0010>) · Context only. Apply our rectangular whole-edge estimate to a Lipschitz change.

A finite covering of the interval, slope bound K ≥ 0, exact local solves and compatible traces in the rectangle model. K must be justified independently. The sample values alone do not supply it.

[Control between sample points](../DDM/Samples.lean#L13) (theorem) · [Certified stopping from samples](../DDM/Samples.lean#L22) (theorem)

### SM2 · An exact orbit invisible at the grid points

[M. J. Gander, L. Halpern, F. Hubert, S. Krell · Optimized Overlapping DDFV Schwarz Algorithms](<https://www.unige.ch/~gander/Preprints/fvca2020_recouvrement.pdf#page=5>) · Context from §4 on rectangular Fourier modes. The grid counterexample is derived here.

Unit-amplitude input sin(my) with a positive integer m, domain [0,2] × [0,π], exact sequential solves, cuts 1±d with 0<d<1. Grid spacing is π/m. The data depend on the grid. For each fixed iteration count and tolerance the overlap may be chosen sufficiently small.

[Harmonic wave of frequency m](../DDM/Samples.lean#L38) (definition) · [One transfer at frequency m](../DDM/Samples.lean#L41) (definition) · [Left field in round n](../DDM/Samples.lean#L42) (definition) · [Right field in round n](../DDM/Samples.lean#L43) (definition) · [Harmonicity of each mode](../DDM/Samples.lean#L48) (theorem) · [Amplitude at the incoming cut](../DDM/Samples.lean#L58) (theorem) · [The fields solve the alternating problem](../DDM/Samples.lean#L63) (theorem) · [Exact zeros at grid points](../DDM/Samples.lean#L83) (theorem) · [Value between two zero samples](../DDM/Samples.lean#L88) (theorem) · [Undetectable updates and large field errors](../DDM/Samples.lean#L93) (theorem)

### MU1 · Unique minimax D–N relaxation

[Chen-Song Zhang · Multilevel Iterative Methods, v0.9](<https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=130>) · Remark 2.10, PDF p. 47, with endpoints 1+a and 1+b.

0<a≤b, ratio μ in [a,b], real weight on the newly returned trace. Proof of minimax optimality over every real weight. The lower bound uses the existing modal result.

[Robust weight](../DDM/Contrast.lean#L13) (definition) · [Best worst-case rate](../DDM/Contrast.lean#L14) (definition) · [Uniform scalar error criterion](../DDM/Contrast.lean#L16) (definition) · [Opposite endpoint values](../DDM/Contrast.lean#L21) (theorem) · [The candidate meets its bound](../DDM/Contrast.lean#L30) (theorem) · [No smaller bound works](../DDM/Contrast.lean#L42) (theorem) · [Uniqueness of the weight](../DDM/Contrast.lean#L53) (theorem)

### MU2 · Actual extremizers for transmission

[M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · Section 2.2, (7), combined with the two-material derivation in Layers. · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)

Two unit intervals with coefficients μ>0 and one. Continuous normalized sources, arbitrary fixed exterior values. The limit is uniform in position for each fixed material pair. The quantifiers here do not assert joint convergence over unbounded initial values.

[Physical realization of a ratio](../DDM/Contrast.lean#L64) (theorem) · [Equivalence with actual one-step errors](../DDM/Contrast.lean#L74) (theorem) · [Common range for both fields](../DDM/Contrast.lean#L91) (theorem)

### RD1 · Extrema for two Schur blocks

[Alfio Quarteroni · Numerical Models for Differential Problems, Chapter 18](<https://doi.org/10.1007/978-88-470-5522-3_18>) · Chapter 18, p. 546, after system (18.53). We supply the finite-dimensional variational argument.

A finite nonempty real interface with receiving block N positive definite, D positive semidefinite and A=N+D. The lower and upper values are attained. The proof obtains an extremal direction without a supplied eigensystem.

[Rayleigh endpoints](../DDM/SharpDN.lean#L17) (definition) · [Scaling a quadratic form](../DDM/SharpDN.lean#L21) (theorem) · [Positive local energy](../DDM/SharpDN.lean#L26) (theorem) · [Energy continuity](../DDM/SharpDN.lean#L29) (theorem) · [Attained extreme stiffness ratios](../DDM/SharpDN.lean#L34) (theorem) · [Extremal generalized eigenvector](../DDM/SharpDN.lean#L70) (theorem)

### RD2 · From scalar inequalities to the exact matrix step

[Chen-Song Zhang · Multilevel Iterative Methods, v0.9](<https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=130>) · Remark 2.10, PDF p. 47. The argument here uses polarization in the receiving energy.

Real symmetric positive definite N and A. Exact correction. A nonnegative target factor is used in the energy bound. Noncommuting matrices are allowed. Only the reduction to the two signed endpoints assumes a nonnegative weight.

[Quadratic form test](../DDM/SharpDN.lean#L87) (definition) · [Mixed energy estimate](../DDM/SharpDN.lean#L90) (theorem) · [One-step norm estimate](../DDM/SharpDN.lean#L101) (theorem) · [Sharp endpoint test for nonnegative weights](../DDM/SharpDN.lean#L109) (theorem)

### RD3 · Exact range and optimal weight for interface displacements

[Alfio Quarteroni · Numerical Models for Differential Problems, Chapter 18](<https://doi.org/10.1007/978-88-470-5522-3_18>) · Chapter 18, p. 546. Compare Zhang, Remark 2.10, for the optimal Richardson parameter.

Finite nonempty trace, N positive definite and D positive semidefinite, symmetric real matrices, exact solves, new-value relaxation and arbitrary fixed loads. The final theorem constructs the unique trace and endpoint bounds, with no eigenmode or spectral bound supplied as input.

[Exact interface map](../DDM/SharpDN.lean#L132) (definition) · [A common factor for every initial trace](../DDM/SharpDN.lean#L135) (definition) · [Homogeneous error equation](../DDM/SharpDN.lean#L140) (theorem) · [Equivalence of quadratic and step tests](../DDM/SharpDN.lean#L147) (theorem) · [A minimax matrix relaxation](../DDM/SharpDN.lean#L160) (theorem) · [Iteration of a true endpoint mode](../DDM/SharpDN.lean#L186) (theorem) · [Sharp convergence interval in energy](../DDM/SharpDN.lean#L198) (theorem) · [Equivalence of energy and displacement convergence](../DDM/SharpDN.lean#L237) (theorem) · [From the two blocks to convergence](../DDM/SharpDN.lean#L269) (theorem)

### XZ1 · Recursive cost and exact equality witness

[Chen-Song Zhang · Multilevel Iterative Methods, v0.9](<https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=130>) · §4.3.2, Corollary 4.21, (4.21)–(4.22), p. 127.

Finite ordered list of orthogonal corrections in a real inner product space. A split includes one component per visit. The proof uses the tail after the current visit. The empty list accepts only zero with cost zero.

[Tail cost of a decomposition](../DDM/XZ.lean#L18) (definition) · [The loss operator](../DDM/XZ.lean#L22) (definition) · [Sign of the cost](../DDM/XZ.lean#L27) (theorem) · [Exact local difference of costs](../DDM/XZ.lean#L35) (theorem) · [A bound valid for any split](../DDM/XZ.lean#L54) (theorem) · [Energy represented by a linear operator](../DDM/XZ.lean#L67) (theorem) · [A split attaining equality at Mx](../DDM/XZ.lean#L89) (theorem) · [Quadratic homogeneity of the loss](../DDM/XZ.lean#L124) (theorem)

### XZ2 · Equivalence at every threshold

[Chen-Song Zhang · Multilevel Iterative Methods, v0.9](<https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=130>) · §4.3.2, (4.15), (4.21), with exact orthogonal corrections.

Finite orthogonal corrections in a real Hilbert space. Positive coercivity constants and nonnegative candidate cost bounds. Coercivity is derived from feasibility with uniform boundedness. The surjectivity argument uses the repository’s weak solution theorem.

[Uniform cost threshold](../DDM/XZ.lean#L129) (definition) · [A split bound controls the energy drop](../DDM/XZ.lean#L132) (theorem) · [Surjectivity of the loss operator](../DDM/XZ.lean#L143) (theorem) · [Two-way energy inequality](../DDM/XZ.lean#L160) (theorem) · [Pointwise splittings imply uniform control](../DDM/XZ.lean#L172) (theorem) · [Algebraic sum in visit order](../DDM/XZ.lean#L210) (definition) · [Exactly the vectors that split](../DDM/XZ.lean#L215) (theorem) · [Scaling a decomposition](../DDM/XZ.lean#L230) (theorem) · [Uniform cost from full span](../DDM/XZ.lean#L244) (theorem) · [Attainment for each right-hand side](../DDM/XZ.lean#L248) (theorem)

### XZ3 · The exact operator norm identity

[Chen-Song Zhang · Multilevel Iterative Methods, v0.9](<https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=130>) · Corollary 4.21, p. 127, (4.21) combined with (4.15).

Finite ordered exact corrections in a real Hilbert space. The supremum over unit vectors requires a nontrivial space and the identity requires full algebraic span. The quantitative threshold and the strict contraction criterion also apply without assuming a nonempty unit sphere. No inexact XZ formula is claimed.

[From vectors to the squared operator norm](../DDM/XZ.lean#L260) (theorem) · [Norm bound at every cost threshold](../DDM/XZ.lean#L276) (theorem) · [Strict contraction needs full algebraic span](../DDM/XZ.lean#L285) (theorem) · [Set of minimal unit-vector costs](../DDM/XZ.lean#L304) (definition) · [Least global threshold](../DDM/XZ.lean#L306) (theorem) · [Xu–Zikatanov identity for exact solves](../DDM/XZ.lean#L333) (theorem)

### XZ4 · Qualitative convergence without a uniform rate

[C. Badea, S. Grivaux & V. Müller · The rate of convergence in the method of alternating projections](<https://arxiv.org/abs/1006.2047>) · Theorem 4.1, pp. 14–15, closed-sum dichotomy. Compare Halperin, Theorem 1.

A fixed finite list of subspaces with orthogonal projections in a real Hilbert space. The last conclusion assumes dense proper algebraic sum. A conditional implication for dense proper sums. No claim of a constructed infinite-dimensional instance or of a particular slow rate.

[Orthogonal complement of the algebraic sum](../DDM/XZ.lean#L352) (theorem) · [Strong decay needs only density](../DDM/XZ.lean#L362) (theorem) · [Pointwise decay with operator norm one](../DDM/XZ.lean#L373) (theorem)

### RD4 · An increasing Euclidean error

[Alfio Quarteroni · Numerical Models for Differential Problems, Chapter 18](<https://doi.org/10.1007/978-88-470-5522-3_18>) · Chapter 18, p. 546, context only. The numerical matrices are our illustration.

Zero loads, two real coordinates, receiving matrix N=[[2,1],[1,1]], sending matrix D with all entries 4. A concrete counterexample to Euclidean monotonicity. No published theorem is refuted.

[Receiving matrix](../DDM/MetricExample.lean#L13) (definition) · [Sending matrix](../DDM/MetricExample.lean#L14) (definition) · [Two energies as sums of squares](../DDM/MetricExample.lean#L16) (theorem) · [Admissible noncommuting matrices](../DDM/MetricExample.lean#L21) (theorem) · [The extreme ratios are attained](../DDM/MetricExample.lean#L51) (theorem) · [An optimal convergent iteration](../DDM/MetricExample.lean#L68) (theorem) · [Growth of the first Euclidean error](../DDM/MetricExample.lean#L79) (theorem)

### SL1 · One vector for every horizon

[C. Badea, S. Grivaux & V. Müller · The rate of convergence in the method of alternating projections](<https://arxiv.org/abs/1006.2047>) · Theorem 4.1, pp. 14–15, conditions (2) and (6). Local norm construction.

Norm-one continuous linear maps on a real Banach space with nonincreasing image norms for each input. The target sequence tends to zero. This is an independent perturbation proof of a norm lower bound. No prescribed upper bound on the starting vector is claimed.

[A signed local adjustment](../DDM/Slow.lean#L12) (theorem) · [Time intervals cover every observation](../DDM/Slow.lean#L38) (theorem) · [One vector meets all lower bounds](../DDM/Slow.lean#L61) (theorem)

### SL2 · Arbitrarily slow Schwarz convergence

[C. Badea, S. Grivaux & V. Müller · The rate of convergence in the method of alternating projections](<https://arxiv.org/abs/1006.2047>) · Theorem 4.1, conditions (2), (6), (11), pp. 14–15.

A finite ordered list of exact projections onto closed correction spaces of a real Hilbert space. For the final theorem the sum is dense and proper. This is the norm version for a repeated cycle with trivial common fixed space. Other equivalences and quantitative refinements are separate.

[Concatenate repeated sweeps](../DDM/Slow.lean#L89) (definition) · [Ordered concatenation](../DDM/Slow.lean#L93) (theorem) · [A list realizes the operator power](../DDM/Slow.lean#L99) (theorem) · [Span of a concatenation](../DDM/Slow.lean#L108) (theorem) · [Repetition cannot enlarge a sum](../DDM/Slow.lean#L114) (theorem) · [No finite power contracts uniformly](../DDM/Slow.lean#L123) (theorem) · [All-step slow orbit with a zero limit](../DDM/Slow.lean#L135) (theorem)

### PL1 · Two explicit closed correction spaces

[H. H. Bauschke, J. M. Borwein & A. S. Lewis · The method of cyclic projections for closed convex sets in Hilbert space](<https://people.orie.cornell.edu/aslewis/publications/97-method.ps>) · Example 5.7.18, p. 32. Coordinate variant with a fixed choice of tilts.

Real square-summable sequences indexed by pairs of a natural number and a Boolean, with the coordinate Hilbert basis. We specify the spaces by orthogonality against normals. The example uses a related two-plane construction. The argument for slow convergence is independent of Step 3.

[Square-summable real pairs](../DDM/Planes.lean#L14) (definition) · [Coordinate Hilbert basis](../DDM/Planes.lean#L15) (definition) · [Normals to the two spaces](../DDM/Planes.lean#L17) (definition) · [The closed correction spaces](../DDM/Planes.lean#L20) (definition) · [Orthogonal projections exist](../DDM/Planes.lean#L23) (theorem) · [Membership via individual normals](../DDM/Planes.lean#L27) (theorem) · [Horizontal directions belong to U](../DDM/Planes.lean#L41) (theorem) · [Tilted directions belong to W](../DDM/Planes.lean#L46) (theorem) · [Density of the sum](../DDM/Planes.lean#L56) (theorem)

### PL2 · A fixed pair, all target sequences

[H. H. Bauschke, F. Deutsch & H. Hundal · Characterizing arbitrarily slow convergence in the method of alternating projections](<https://arxiv.org/abs/0710.2387>) · Theorem 1.4(2), printed p. 2. The local spaces are correction spaces.

The two explicit spaces are fixed independently of the real null sequence. The construction realizes the dense proper case in a concrete infinite-dimensional space.

[Every split requires a large component](../DDM/Planes.lean#L67) (theorem) · [The algebraic sum is proper](../DDM/Planes.lean#L77) (theorem) · [Arbitrarily slow convergence for this pair](../DDM/Planes.lean#L85) (theorem)

### OB1 · The spaces in the correction

[H. H. Bauschke, F. Deutsch & H. Hundal · Characterizing arbitrarily slow convergence in the method of alternating projections](<https://arxiv.org/abs/0710.2387>) · Section 4, (4.7)–(4.10), printed p. 11, PDF p. 13.

Real square-summable sequences. For n≥1 the displayed generators are scaled by n. Lean functions take n−1 as index. Orthogonal complements encode closed spans. We verify the coordinate recurrence, trivial intersection and nonclosed sum.

[Real sequence space](../DDM/Obstruction.lean#L13) (definition) · [Coordinate vectors](../DDM/Obstruction.lean#L14) (definition) · [Left generators](../DDM/Obstruction.lean#L15) (definition) · [Right generators](../DDM/Obstruction.lean#L16) (definition) · [Even-indexed subsequences](../DDM/Obstruction.lean#L17) (definition) · [Closed linear span](../DDM/Obstruction.lean#L18) (definition) · [A generator is in its closed span](../DDM/Obstruction.lean#L20) (theorem) · [A normal test on generators suffices](../DDM/Obstruction.lean#L23) (theorem) · [Coordinate recurrence on the intersection](../DDM/Obstruction.lean#L33) (theorem) · [The intersection vanishes](../DDM/Obstruction.lean#L57) (theorem) · [No bounded splitting exists](../DDM/Obstruction.lean#L86) (theorem)

### OB2 · Refutation of the intermediate equality

[H. H. Bauschke, F. Deutsch & H. Hundal · Characterizing arbitrarily slow convergence in the method of alternating projections](<https://arxiv.org/abs/0710.2387>) · Section 4, (4.7) and (4.13), printed pp. 11–12. Compare Bauschke, Borwein and Lewis (1997), p. 32, Step 3.

The closed spans A, B and the closed spans E, F of their even generators in the correction. This formalizes a published counterexample to one decomposition in the proof. It does not refute the rate dichotomy.

[An explicit witness to the missing component](../DDM/Obstruction.lean#L118) (theorem) · [Failure of equation (4.13)](../DDM/Obstruction.lean#L128) (theorem) · [A failed Step 3 in the nonclosed case](../DDM/Obstruction.lean#L144) (theorem)

### TH1 · Prescribed inner products and orthogonality

[H. H. Bauschke, J. M. Borwein & A. S. Lewis · The method of cyclic projections for closed convex sets in Hilbert space](<https://people.orie.cornell.edu/aslewis/publications/97-method.ps>) · Theorem 5.7.16, p. 31, Step 2 claim. Compare the generators of the correction (4.9).

Real sequence space and the two closed spans from Obstruction. Bounds may vary with the index and have no common gap below one. This checks the inequalities with a selected subsequence of the even generators.

[Even generator index](../DDM/Threshold.lean#L12) (definition) · [Common normalization factor](../DDM/Threshold.lean#L13) (definition) · [Normalized selected family](../DDM/Threshold.lean#L14) (definition) · [Normalization identity](../DDM/Threshold.lean#L16) (theorem) · [Unscaled Gram entries](../DDM/Threshold.lean#L21) (theorem) · [Unit vectors with controlled correlation](../DDM/Threshold.lean#L30) (theorem) · [Off-diagonal orthogonality](../DDM/Threshold.lean#L46) (theorem) · [Meet every lower threshold](../DDM/Threshold.lean#L54) (theorem)

### TH2 · The missing direction persists under subselection

[H. H. Bauschke, F. Deutsch & H. Hundal · Characterizing arbitrarily slow convergence in the method of alternating projections](<https://arxiv.org/abs/0710.2387>) · Section 4, (4.13), tested with the Step 2 bounds of Bauschke, Borwein and Lewis, p. 31.

For each real sequence with all terms below one, use unit vectors in the explicit left and right spaces. The spans are closed linear spans. An independent quantifier check on the published counterexample. No priority claim or refutation of the convergence theorem.

[The next odd generator is missed](../DDM/Threshold.lean#L76) (theorem) · [All Step 2 tests can hold when Step 3 fails](../DDM/Threshold.lean#L103) (theorem)

## Fingerprinted sources · 24 files

Page counts use the downloaded PDF and PostScript editions. Printed and author page numbers can differ. Fingerprints identify editions without redistributing the texts.

- 1870 · [H. A. Schwarz · Ueber einen Grenzübergang durch alternirendes Verfahren](<https://www.e-rara.ch/download/pdf/29398852.pdf>) · 17 pages
  - Printed pp. 275–280. Auxiliary estimate, disk and square, odd and even differences, agreement on the overlap. ETH 10.3931/e-rara-119443.
  - SHA-256 `b7c4db7f08b0bb2e2f11b80163bb0dbf9360ab1cf331a87b905725f5829e7bb6`
- 1958 · [I. Babuška · On Schwarz’ algorithms in partial differential equations of mathematical physics](<https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf>) · 17 pages
  - pp. 328–332, 343. §1, Theorems 1 and 2 and their corollaries on full sweeps, minimization and density.
  - SHA-256 `187bf4fe39a567a7b2508d61997ab4e60342c5a378803ec5c1eb255e63849ab1`
- 1962 · [Israel Halperin · The Product of Projection Operators](<https://acta.bibl.u-szeged.hu/13958/1/math_023_fasc_001_002_096-099.pdf>) · 4 pages
  - pp. 96–99. Theorem 1 and the stronger setting of Theorem 2. The real Hilbert projection case is formalized. The printed product applies the rightmost factor first.
  - SHA-256 `46393ecbf1e26417b476cc37187053f5195de9c1ae00c9aea3be7af71388cb59`
- 1988 · [P.-L. Lions · On the Schwarz Alternating Method I](<https://www.ddm.org/DD01/On_the_Schwarz_Alternating_Method._I.pdf>) · 42 pages
  - pp. 4–5, (3)–(11). From alternating boundary problems to projections onto orthogonal complements.
  - SHA-256 `39e1c4332bfe7a9da309dc7e980e6eaddce947649a08db3df8289a37f0152fe6`
- 1989 · [J.-F. Bourgat, R. Glowinski, P. Le Tallec, M. Vidrascu · Variational Formulation and Algorithm for Trace Operator in Domain Decomposition Calculations](<https://www.ddm.org/DD02/Variational_Formulation_and_Algrithm_for_Trace_Operator_in_Domain_Decomposition_Calcula.pdf>) · 14 pages
  - pp. 3 and 5. Half of the sum of outward fluxes is the correction load, with update weight ρ.
  - SHA-256 `9b9cd38563183b6955bb650c6b35205352bf5bbf56586f73ad8f8e90ef97cf35`
- 1989 · [P.-L. Lions · On the Schwarz Alternating Method II: Stochastic Interpretation and Order Properties](<https://www.ddm.org/DD02/On_the_Schwarz_Alternating_Method_2_Stochastic_Interpretation_and_Order_properties.pdf>) · 24 pages
  - pp. 49, 51–52, §2, Proposition 2, (12)–(13). We derive explicit rectangular estimates.
  - SHA-256 `74aa94151378c609eac5ce12efe9e09bd65e74ea38b6c9c98d222822c607bc78`
- 1990 · [P.-L. Lions · On the Schwarz Alternating Method III: A Variant for Nonoverlapping Subdomains](<https://www.ddm.org/DD03/On_the_Schwarz_Alternating_Method_III_A_Variant_for_Nonoverlapping_Subdomains_(Lions).pdf>) · 22 pages
  - pp. 205–208, II (1)–(10) and III Theorem 1. Equation (4) reads old neighboring data. General weak convergence lies outside this proof.
  - SHA-256 `572a24ee7501f45b05dfeb1dbca6f6cd2b66a4474d3039e8dbd3fd753c72df5f`
- 1992 · [J. Xu · Iterative Methods by Space Decomposition and Subspace Correction](<https://numerik.mi.fu-berlin.de/wiki/SS_2020/NumericsIII_Dokumente/Xu92.pdf#page=12>) · 34 pages · [Johns Hopkins copy](https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Xu1992.pdf)
  - Section 4.1, pp. 591–593 (PDF pp. 12–14). Theorem 4.1 bounds the condition number for (3.6). Corollary 4.2 concerns Algorithm 3.1. Theorem 4.4 bounds the successive product in Algorithm 3.3. Our projection estimates use their own constants.
  - SHA-256 `ff8eb20163f547b542fb477736f865c8ce738029fb6959ce3fc0cfcc05a648dc`
- 1997 · [H. H. Bauschke, J. M. Borwein & A. S. Lewis · The method of cyclic projections for closed convex sets in Hilbert space](<https://people.orie.cornell.edu/aslewis/publications/97-method.ps>) · 38 pages
  - Author-hosted PostScript dated 1996, published in Contemporary Mathematics 204 (1997). Theorem 5.7.16, Step 2 on p. 31, Step 3 display on p. 32 and Example 5.7.18. See the later correction by Bauschke, Deutsch and Hundal.
  - SHA-256 `dbc60587a13da15b3d1ad5f57ad702bf0dbd75db50a51ce4078ce6e0faf83b48`
- 2004 · [H. H. Bauschke, E. Matoušková, S. Reich · Projection and proximal point methods: convergence results and counterexamples](<https://www.math.toronto.edu/almut/MAT1000/P1P2-2004.pdf>) · 24 pages
  - p. 721, Theorem 3.1, (8)–(11). We use a distance estimate after a full sweep.
  - SHA-256 `f4bba3df8eb06ee2c4c01a11c3a74851d0c563b6a29d8bd57495b49b52c695c7`
- 2005 · [Govind Menon · Lectures on Partial Differential Equations](<https://www.dam.brown.edu/people/menon/publications/notes/pde.pdf#page=21>) · 67 pages
  - Theorem 1.25, PDF p. 21. Read with the preceding standing harmonicity hypothesis. Mean value argument for locally uniform limits.
  - SHA-256 `ed2cf8e1b93b342b7cf980a8caa35d243c05e87cef550810730874a472d587de`
- 2006 · [A. Netyanun, D. C. Solmon · Iterated Products of Projections in Hilbert Space](<https://www.math.utoronto.ca/almut/MAT1000/P1P2-2006.pdf>) · 6 pages
  - p. 644, historical introduction and Theorem 1, final reference [13]. The finite-family extension is a literature reference.
  - SHA-256 `81a7de5fadda6847b76847e97b34de6b94e902e819aa27aa98a2ca65739d07b6`
- 2007 · [H. H. Bauschke, F. Deutsch & H. Hundal · Characterizing arbitrarily slow convergence in the method of alternating projections](<https://arxiv.org/abs/0710.2387>) · 15 pages
  - Preprint, Theorem 1.4, printed p. 2. Section 4, printed pp. 10–12 (PDF pp. 12–14), especially (4.7) and (4.13). The failure concerns an intermediate decomposition. The theorem is retained.
  - SHA-256 `3c2899f2c9f47ce93361ff54627eb93606100408d10405696de9af5c946300a1`
- 2008 · [M. J. Gander · Schwarz Methods over the Course of Time](<https://www.unige.ch/~gander/Preprints/SchwarzHistorical.pdf>) · 28 pages · [Journal PDF](https://etna.ricam.oeaw.ac.at/vol.31.2008/pp228-255.dir/pp228-255.pdf)
  - Author manuscript, §§2.1–2.2, (2.2) and §4.1, (4.1). The latter uses sequential Robin transmission. ETNA 31, 228–255.
  - SHA-256 `d75fb2f7d8785a7e0b634b632ddc6150075de583212de248956a481ba71ae2a9`
- 2010 · [C. Badea, S. Grivaux & V. Müller · The rate of convergence in the method of alternating projections](<https://arxiv.org/abs/1006.2047>) · 23 pages
  - Preprint pp. 2–3 and Theorem 4.1, pp. 14–15, conditions (2), (6) and (11). Compare the all-step norm lower bound for a fixed cycle with dense proper sum. No inner product or essential norm conclusion is used.
  - SHA-256 `64e6aa72ee9360bfad090dd7063b20db5505bcceea4c1e5080eea9f2468acda7`
- 2014 · [M. J. Gander, G. Wanner · The Origins of the Alternating Schwarz Method](<https://www.unige.ch/~gander/Preprints/gander_mini_11.pdf>) · 8 pages · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-319-05789-7_46)
  - Author manuscript p. 7, Fig. 5 and p. 8, references 18–19. Published pp. 487–495.
  - SHA-256 `a359147eecb9e763cb90fc8cba80a0bde9efa50870084481c9b855fe1edc60fb`
- 2016 · [C. Badea & D. Seifert · Ritt operators and convergence in the method of alternating projections](<https://arxiv.org/abs/1510.04560>) · 17 pages
  - Version 2, pp. 2 and 10–11. Theorem 3.3 uses an inclination parameter. We do not assign this rate to our proof.
  - SHA-256 `61ed9d5169c86d7f5f6434457ab806324a1b7fef47a948f19d3c56d0bbb85a21`
- 2018 · [G. Ciaramella & M. J. Gander · Analysis of the Parallel Schwarz Method for Growing Chains of Fixed-Sized Subdomains, Part III](<https://etna.ricam.oeaw.ac.at/vol.49.2018/pp210-243.dir/pp210-243.pdf>) · 34 pages
  - p. 220, Theorem 2.6(a)–(c) and (2.28). The three conditions are proved in the real Hilbert setting. Chain-specific constants remain separate.
  - SHA-256 `8a1f189c8b1667f25495504b3dd786a6440e6e84891800fb7e5a445f07b9ccfb`
- 2018 · [Omer Ginat · The Method of Alternating Projections](<https://arxiv.org/abs/1809.05858>) · 66 pages
  - PDF pp. 24–27. Theorems 4.2 and 4.4 distinguish cyclic and quasiperiodic projection sequences. Our list is fixed.
  - SHA-256 `004f8b45b5a9cbf2bd28a419d43ba4ff67448c60513f476ecb1fd887b9bace0f`
- 2020 · [S. Axler, P. Bourdon & W. Ramey · Harmonic Function Theory, second edition](<https://www.axler.net/HFT.pdf#page=24>) · 260 pages
  - Theorem 1.23, PDF p. 24. Date of the electronic revision. Our result covers harmonicity in the plane, excluding the additional conclusion about all derivatives.
  - SHA-256 `4e64124f7e36993ee784e575a024505f99d484ccf959d2d3864eae9232af8bf1`
- 2023 · [Chen-Song Zhang · Multilevel Iterative Methods, v0.9](<https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=130>) · 274 pages
  - Remark 2.10, PDF p. 47, and §4.3.2, PDF pp. 128–130. Corollary 4.21 gives the exact-solve XZ costs (4.21)–(4.22).
  - SHA-256 `6f10d92478859b9233f05d7028771ba83e8bdc6db0995c2fb4e0f0be66504879`
- 2025 · [A. Reusken · Analysis of a Schwarz-Fourier domain decomposition method](<https://arxiv.org/pdf/2511.01616>) · 25 pages
  - arXiv 2511.01616, Theorem 5.3, (5.7)–(5.9). The bound after projection applies only on the specified interior region.
  - SHA-256 `2b9406db3dc5bc66329b3eb944a2c0d7d2672a7cae08c8038b2b178c7d419beb`
- 2026 · [M. J. Gander · Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://www.unige.ch/~gander/Preprints/7Things.pdf>) · 46 pages · [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-032-17810-7_5)
  - Author manuscript, §§2.1–2.4, pp. 8–16, (1)–(17). The chapter DOI supplies the year. Printed pages 99–144.
  - SHA-256 `3e0ffe6d8c1756d022078617326c5647c5c36098deda06839fcdd38ceb2035f1`
- 2026 · [N. Ghosh · Analysis of an inexact Schwarz domain decomposition method in 3D](<https://arxiv.org/pdf/2610.13793>) · 15 pages
  - arXiv 2610.13793, Theorem 5.3, (5.13)–(5.15). The three-dimensional spherical harmonic truncation has a radius restriction.
  - SHA-256 `60ef8c27f7c16baa2e7ff4901a41c98af5ce1bad335ba585c0f998c56c15d47e`

## Citation seeds · 40 DOI

The last two columns count Crossref reference fields and those with a DOI. A zero means the query returned no fields. Seeds include earlier work on coupling and numerical methods.

| Year | Work | Reference fields | With DOI |
|---|---|---:|---:|
| 1955 | [On the factorization of matrices](<https://doi.org/10.1007/bf02564273>) | 0 | 0 |
| 1956 | [Begründung des alternierenden Verfahrens durch Orthogonalprojektion](<https://doi.org/10.1002/zamm.19560360711>) | 6 | 3 |
| 1957 | [Über Schwarzsche Algorithmen in partiellen Differentialgleichungen der mathematischen Physik](<https://doi.org/10.1002/zamm.19570370704>) | 0 | 0 |
| 1958 | [On Schwarz' algorithms in partial differential equations of mathematical physics](<https://doi.org/10.21136/cmj.1958.100308>) | 0 | 0 |
| 1965 | [Numerical analogs to the Schwarz alternating procedure](<https://doi.org/10.1007/bf01397683>) | 8 | 4 |
| 1985 | [Inner/outer iterative methods and numerical Schwarz algorithms](<https://doi.org/10.1016/0167-8191%2885%2990003-1>) | 15 | 4 |
| 1986 | [Iterative Methods for the Solution of Elliptic Problems on Regions Partitioned into Substructures](<https://doi.org/10.1137/0723075>) | 35 | 20 |
| 1987 | [Domain decomposition algorithms for spectral methods](<https://doi.org/10.1007/bf02679107>) | 25 | 11 |
| 1988 | [An Iterative Procedure with Interface Relaxation for Domain Decomposition Methods](<https://doi.org/10.1137/0725069>) | 11 | 8 |
| 1988 | [Error bounds for the method of alternating projections](<https://doi.org/10.1007/bf02551235>) | 0 | 0 |
| 1988 | [The Schwarz Algorithm for Spectral Methods](<https://doi.org/10.1137/0725003>) | 29 | 17 |
| 1989 | [To Overlap or Not to Overlap: A Note on a Domain Decomposition Method for Elliptic Problems](<https://doi.org/10.1137/0910063>) | 25 | 11 |
| 1991 | [A method of finite element tearing and interconnecting and its parallel solution algorithm](<https://doi.org/10.1002/nme.1620320604>) | 18 | 8 |
| 1992 | [Generalized Schwarz Splittings](<https://doi.org/10.1137/0913032>) | 0 | 0 |
| 1992 | [Iterative Methods by Space Decomposition and Subspace Correction](<https://doi.org/10.1137/1034116>) | 58 | 33 |
| 1995 | [On the abstract theory of additive and multiplicative Schwarz algorithms](<https://doi.org/10.1007/s002110050115>) | 0 | 0 |
| 1997 | [Schwarz Methods: To Symmetrize or Not to Symmetrize](<https://doi.org/10.1137/s0036142994275743>) | 28 | 20 |
| 1997 | [Timely Communicaton: An Analysis for a Nonoverlapping Domain Decomposition Iterative Procedure](<https://doi.org/10.1137/s1064827595286797>) | 0 | 0 |
| 1998 | [A Schwarz auditive method with high order interface conditions and nonoverlapping subdomains](<https://doi.org/10.1051/m2an/1998320101071>) | 10 | 0 |
| 1999 | [A Restricted Additive Schwarz Preconditioner for General Sparse Linear Systems](<https://doi.org/10.1137/s106482759732678x>) | 16 | 10 |
| 2002 | [The method of alternating projections and the method of subspace corrections in Hilbert space](<https://doi.org/10.1090/s0894-0347-02-00398-3>) | 39 | 18 |
| 2003 | [A Preconditioner for Substructuring Based on Constrained Energy Minimization](<https://doi.org/10.1137/s1064827502412887>) | 16 | 6 |
| 2003 | [An Optimal Parallel Nonoverlapping Domain Decomposition Iterative Procedure](<https://doi.org/10.1137/s0036142902401281>) | 23 | 13 |
| 2004 | [Projection and proximal point methods: convergence results and counterexamples](<https://doi.org/10.1016/j.na.2003.10.010>) | 55 | 27 |
| 2005 | [Domain Decomposition Methods — Algorithms and Theory](<https://doi.org/10.1007/b137868>) | 0 | 0 |
| 2006 | [Optimized Schwarz Methods](<https://doi.org/10.1137/s0036142903425409>) | 41 | 22 |
| 2008 | [Fixed-point fluid–structure interaction solvers with dynamic relaxation](<https://doi.org/10.1007/s00466-008-0255-5>) | 41 | 31 |
| 2009 | [The Quasi-Newton Least Squares Method: A New and Fast Secant Method Analyzed for Linear Systems](<https://doi.org/10.1137/070710469>) | 30 | 23 |
| 2010 | [On the Similarities Between the Quasi-Newton Inverse Least Squares Method and GMRes](<https://doi.org/10.1137/090750354>) | 19 | 14 |
| 2010 | [Performance of partitioned procedures in fluid–structure interaction](<https://doi.org/10.1016/j.compstruc.2009.12.006>) | 54 | 45 |
| 2014 | [The Origins of the Alternating Schwarz Method](<https://doi.org/10.1007/978-3-319-05789-7_46>) | 20 | 3 |
| 2017 | [Analysis of the Parallel Schwarz Method for Growing Chains of Fixed-Sized Subdomains: Part I](<https://doi.org/10.1137/16m1065215>) | 27 | 22 |
| 2018 | [Analysis of the Parallel Schwarz Method for Growing Chains of Fixed-sized Subdomains: Part II](<https://doi.org/10.1137/17m1115885>) | 33 | 24 |
| 2018 | [Analysis of the parallel Schwarz method for growing chains of fixed-sized subdomains: Part III](<https://doi.org/10.1553/etna_vol49s210>) | 0 | 0 |
| 2020 | [A multi-vector interface quasi-Newton method with linear complexity for partitioned fluid–structure interaction](<https://doi.org/10.1016/j.cma.2019.112810>) | 46 | 26 |
| 2022 | [Cross-points in the Dirichlet-Neumann method I: well-posedness and convergence issues](<https://doi.org/10.1007/s11075-022-01445-1>) | 41 | 24 |
| 2022 | [Schwarz methods by domain truncation](<https://doi.org/10.1017/s0962492922000034>) | 150 | 115 |
| 2024 | [Cross-Points in the Neumann-Neumann Method](<https://doi.org/10.1007/978-3-031-50769-4_13>) | 0 | 0 |
| 2026 | [Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://doi.org/10.1007/978-3-032-17810-7_5>) | 77 | 63 |
| 2027 | [A non-overlapping Schwarz hybrid finite element–neural operator framework for solid mechanics on irregular domains](<https://doi.org/10.1016/j.cma.2026.119365>) | 45 | 21 |

## Title screening · 167 / 513 entries

The lists overlap. The following case-insensitive filter screens titles and does not establish that an item has been read.

    Schwarz|domain decomposition|alternating projection|dirichlet.neumann|neumann.neumann|subspace correction

| Year | Authors | Registered title |
|---|---|---|
| 1939 | Rolf Nevanlinna | [Über das alternierende Verfahren von Schwarz.](<https://doi.org/10.1515/crll.1939.180.121>) |
| 1957 | Ivo Babuška | [Über Schwarzsche Algorithmen in partiellen Differentialgleichungen der mathematischen Physik](<https://doi.org/10.1002/zamm.19570370704>) |
| 1958 | Ivo Babuška | [On Schwarz' algorithms in partial differential equations of mathematical physics](<https://doi.org/10.21136/cmj.1958.100308>) |
| 1965 | Keith Miller | [Numerical analogs to the Schwarz alternating procedure](<https://doi.org/10.1007/bf01397683>) |
| 1983 | R. Glowinski, Q.V. Dinh, J. Periaux | [Domain decomposition methods for nonlinear problems in fluid dynamics](<https://doi.org/10.1016/0045-7825%2883%2990045-2>) |
| 1984 | Q.V. Dihn, R. Glowinski, J. Périaux | [SOLVING ELLIPTIC PROBLEMS BY DOMAIN DECOMPOSITION METHODS WTIH APPLICATIONS](<https://doi.org/10.1016/b978-0-12-100560-3.50032-9>) |
| 1985 | Garry Rodrigue | [Inner/outer iterative methods and numerical Schwarz algorithms](<https://doi.org/10.1016/0167-8191%2885%2990003-1>) |
| 1987 | P. Zanolli | [Domain decomposition algorithms for spectral methods](<https://doi.org/10.1007/bf02679107>) |
| 1987 | Daniele Funaro | [Domain decomposition methods for pseudo spectral approximations](<https://doi.org/10.1007/bf01398883>) |
| 1988 | Daniele Funaro, Alfio Quarteroni, Paola Zanolli | [An Iterative Procedure with Interface Relaxation for Domain Decomposition Methods](<https://doi.org/10.1137/0725069>) |
| 1988 | Tony F. Chan, Diana C. Resasco | [Analysis of Domain Decomposition Preconditioners on L-Shaped and C- Shaped Regions](<https://doi.org/10.21236/ada199806>) |
| 1988 | Alfio Quarteroni, Giovanni Sacchi-Landriani | [Domain decomposition preconditioners for the spectral collocation method](<https://doi.org/10.1007/bf01066482>) |
| 1988 | Selahattin Kayalar, Howard L. Weinert | [Error bounds for the method of alternating projections](<https://doi.org/10.1007/bf02551235>) |
| 1988 | Thomas Hagstrom, R.P. Tewarson, Aron Jazcilevich | [Numerical experiments on a domain decomposition algorithm for nonlinear elliptic boundary value problems](<https://doi.org/10.1016/0893-9659%2888%2990097-3>) |
| 1988 | F.-X. Roux | [Tests on parallel machines of a domain decomposition method for a composite three-dimensional structural analysis problem](<https://doi.org/10.1145/55364.55391>) |
| 1988 | C. Canuto, D. Funaro | [The Schwarz Algorithm for Spectral Methods](<https://doi.org/10.1137/0725003>) |
| 1989 | L. D. Marini, A. Quarteroni | [A relaxation procedure for domain decomposition methods using finite elements](<https://doi.org/10.1007/bf01398917>) |
| 1989 | François-Xavier Roux | [Acceleration of the outer conjugate gradient by reorthogonalization for a domain decomposition method for structural analysis problems](<https://doi.org/10.1145/318789.318895>) |
| 1989 | Petter E. Bjørstad, Olof B. Widlund | [To Overlap or Not to Overlap: A Note on a Domain Decomposition Method for Elliptic Problems](<https://doi.org/10.1137/0910063>) |
| 1990 | MAKSYMILIAN DRYJA, OLOF B. WIDLUND | [Some Domain Decomposition Algorithms for Elliptic Problems](<https://doi.org/10.1016/b978-0-12-407475-0.50022-x>) |
| 1991 | James H. Bramble, Joseph E. Pasciak, Jun Ping Wang, Jinchao Xu | [Convergence estimates for product iterative methods with applications to domain decomposition](<https://doi.org/10.1090/s0025-5718-1991-1090464-8>) |
| 1992 | Xiao-Chuan Cai, Olof B. Widlund | [Domain Decomposition Algorithms for Indefinite Elliptic Problems](<https://doi.org/10.1137/0913013>) |
| 1992 | Wei Pai Tang | [Generalized Schwarz Splittings](<https://doi.org/10.1137/0913032>) |
| 1992 | Jinchao Xu | [Iterative Methods by Space Decomposition and Subspace Correction](<https://doi.org/10.1137/1034116>) |
| 1992 | Gundolf Haase, Ulrich Langer | [The non-overlapping domain decomposition multiplicative schwarz method](<https://doi.org/10.1080/00207169208804106>) |
| 1993 | Jan Mandel | [Balancing domain decomposition](<https://doi.org/10.1002/cnm.1640090307>) |
| 1993 | Wilhelm Heinrichs | [Domain Decomposition for Fourth-Order Problems](<https://doi.org/10.1137/0730021>) |
| 1993 | M. Griebel, P. Oswald | [On additive Schwarz preconditioners for sparse grid discretizations](<https://doi.org/10.1007/bf01385707>) |
| 1993 | H. H. Bauschke, J. M. Borwein | [On the convergence of von Neumann's alternating projection algorithm for two sets](<https://doi.org/10.1007/bf01027691>) |
| 1994 | Eric F. Van de Velde | [Domain Decomposition](<https://doi.org/10.1007/978-1-4612-0849-5_10>) |
| 1994 | Maksymilian Dryja, Olof B. Widlund | [Domain Decomposition Algorithms with Small Overlap](<https://doi.org/10.1137/0915040>) |
| 1994 | Tony F. Chan, Tarek P. Mathew | [Domain decomposition algorithms](<https://doi.org/10.1017/s0962492900002427>) |
| 1994 | H.H. Bauschke, J.M. Borwein | [Dykstra′s Alternating Projection Algorithm for Two Sets](<https://doi.org/10.1006/jath.1994.1136>) |
| 1995 | F. NATAF, F. ROGIER | [FACTORIZATION OF THE CONVECTION-DIFFUSION OPERATOR AND THE SCHWARZ ALGORITHM](<https://doi.org/10.1142/s021820259500005x>) |
| 1995 | M. Griebel, P. Oswald | [On the abstract theory of additive and multiplicative Schwarz algorithms](<https://doi.org/10.1007/s002110050115>) |
| 1995 | Xiao-Chuan Cai | [The Use of Pointwise Interpolation in Domain Decomposition Methods with Nonnested Meshes](<https://doi.org/10.1137/0916016>) |
| 1996 | Huosheng Sun, Wei-Pai Tang | [An Overdetermined Schwarz Alternating Method](<https://doi.org/10.1137/0917057>) |
| 1996 | Xiao-Chuan Cai, Yousef Saad | [Overlapping Domain Decomposition Algorithms for General Sparse Matrices](<https://doi.org/10.1002/%28sici%291099-1506%28199605/06%293:3%3C221::aid-nla80%3E3.0.co;2-7>) |
| 1996 | Tony F. Chan, Barry F. Smith, Jun Zou | [Overlapping Schwarz methods on unstructured meshes using non-matching coarse grids](<https://doi.org/10.1007/s002110050189>) |
| 1997 | F. Nataf, F. Nier | [Convergence rate of some domain decomposition methods for overlapping and nonoverlapping subdomains](<https://doi.org/10.1007/s002110050243>) |
| 1997 | Michael Holst, Stefan Vandewalle | [Schwarz Methods: To Symmetrize or Not to Symmetrize](<https://doi.org/10.1137/s0036142994275743>) |
| 1997 | Qingping Deng | [Timely Communicaton: An Analysis for a Nonoverlapping Domain Decomposition Iterative Procedure](<https://doi.org/10.1137/s1064827595286797>) |
| 1998 | Patrick Le Tallec, Jan Mandel, Marina Vidrascu | [A Neumann--Neumann Domain Decomposition Algorithm for Solving Plate and Shell Problems](<https://doi.org/10.1137/s0036142995291019>) |
| 1998 | Frédéric Nataf | [A Schwarz auditive method with high order interface conditions and nonoverlapping subdomains](<https://doi.org/10.1051/m2an/1998320101071>) |
| 1998 | Xiao-Chuan Cai, Charbel Farhat, Marcus Sarkis | [A minimum overlap restricted additive Schwarz preconditioner and applications in 3D flow simulations](<https://doi.org/10.1090/conm/218/03046>) |
| 1998 | Bjorn Engquist, Hong-Kai Zhao | [Absorbing boundary conditions for domain decomposition](<https://doi.org/10.1016/s0168-9274%2898%2900019-1>) |
| 1998 | Xiao-Chuan Cai, Mario A. Casarin, Frank W. Elliott, Olof B. Widlund | [Overlapping Schwarz algorithms for solving Helmholtz’s equation](<https://doi.org/10.1090/conm/218/03034>) |
| 1998 | Jinchao Xu, Jun Zou | [Some Nonoverlapping Domain Decomposition Methods](<https://doi.org/10.1137/s0036144596306800>) |
| 1999 | Xiao-Chuan Cai, Marcus Sarkis | [A Restricted Additive Schwarz Preconditioner for General Sparse Linear Systems](<https://doi.org/10.1137/s106482759732678x>) |
| 1999 | Alfio Quarteroni, Alberto Valli | [Domain Decomposition Methods for Compressible Flows](<https://doi.org/10.1007/978-94-011-4647-0_11>) |
| 1999 | Alfio Quarteroni, Alberto Valli | [Domain Decomposition Methods for Partial Differential Equations](<https://doi.org/10.1093/oso/9780198501787.001.0001>) |
| 1999 | Qingping Deng, Xiaobing Feng | [Two-level overlapping Schwarz methods for plate elements on unstructured meshes using non-matching coarse grids](<https://doi.org/10.1090/crmp/021/10>) |
| 2000 | Axel Klawonn, Olof B. Widlund | [A Domain Decomposition Method with Lagrange Multipliers and Inexact Solvers for Linear Elasticity](<https://doi.org/10.1137/s1064827599352495>) |
| 2000 | Charbel Farhat, Michael Lesoinne, Kendall Pierson | [A scalable dual-primal domain decomposition method](<https://doi.org/10.1002/1099-1506%28200010/12%297:7/8%3C687::aid-nla219%3E3.0.co;2-s>) |
| 2000 | Francis Collino, Souad Ghanemi, Patrick Joly | [Domain decomposition method for harmonic wave propagation: a general presentation](<https://doi.org/10.1016/s0045-7825%2899%2900228-5>) |
| 2002 | Martin J. Gander, Frédéric Magoulès, Frédéric Nataf | [Optimized Schwarz Methods without Overlap for the Helmholtz Equation](<https://doi.org/10.1137/s1064827501387012>) |
| 2002 | Jinchao Xu, Ludmil Zikatanov | [The method of alternating projections and the method of subspace corrections in Hilbert space](<https://doi.org/10.1090/s0894-0347-02-00398-3>) |
| 2003 | Heinz Bauschke, Frank Deutsch, Hein Hundal, Sung-Ho Park | [Accelerating the convergence of the method of alternating projections](<https://doi.org/10.1090/s0002-9947-03-03136-2>) |
| 2003 | Qingping Deng | [An Optimal Parallel Nonoverlapping Domain Decomposition Iterative Procedure](<https://doi.org/10.1137/s0036142902401281>) |
| 2003 | Y. Boubendir, A. Bendali | [Dealing with Cross-Points in a Non-Overlapping Domain Decomposition Solution of the Helmholtz Equation](<https://doi.org/10.1007/978-3-642-55856-6_51>) |
| 2003 | Martin J. Gander, Laurence Halpern, Frédéric Nataf | [Optimal Schwarz Waveform Relaxation for the One Dimensional Wave Equation](<https://doi.org/10.1137/s003614290139559x>) |
| 2003 | Evridiki Efstathiou, Martin J. Gander | [Why Restricted Additive Schwarz Converges Faster than Additive Schwarz](<https://doi.org/10.1023/b:bitn.0000014563.33622.1d>) |
| 2005 | Andrea Toselli, Olof B. Widlund | [Domain Decomposition Methods — Algorithms and Theory](<https://doi.org/10.1007/b137868>) |
| 2006 | Chokri Chniti, Frédéric Nataf, Francis Nier | [Improved interface conditions for a non-overlapping domain decomposition of a non-convex polygonal domain](<https://doi.org/10.1016/j.crma.2006.03.024>) |
| 2006 | Lizhen Qin, Xuejun Xu | [On a Parallel Robin‐Type Nonoverlapping Domain Decomposition Method](<https://doi.org/10.1137/05063790x>) |
| 2006 | Martin J. Gander | [Optimized Schwarz Methods](<https://doi.org/10.1137/s0036142903425409>) |
| 2007 | Achim Schädle, Lin Zschiedrich | [Additive Schwarz Method for Scattering Problems Using the PML Method at Interfaces](<https://doi.org/10.1007/978-3-540-34469-8_21>) |
| 2007 | M. J. Gander, L. Halpern, F. Magoulès | [An optimized Schwarz method with two‐sided Robin transmission conditions for the Helmholtz equation](<https://doi.org/10.1002/fld.1433>) |
| 2007 | Achim Schädle, Lin Zschiedrich, Sven Burger, Roland Klose, Frank Schmidt | [Domain decomposition method for Maxwell’s equations: Scattering off periodic structures](<https://doi.org/10.1016/j.jcp.2007.04.017>) |
| 2007 | A. St-Cyr, M. J. Gander, S. J. Thomas | [Optimized Multiplicative, Additive, and Restricted Additive Schwarz Preconditioning](<https://doi.org/10.1137/060652610>) |
| 2008 | S. H. Lui | [A Lions non-overlapping domain decomposition method for domains with an arbitrary interface](<https://doi.org/10.1093/imanum/drm011>) |
| 2008 | Chokri Chniti, Frédéric Nataf, Francis Nier | [Improved Interface Conditions for 2D Domain Decomposition with Corners: Numerical Applications](<https://doi.org/10.1007/s10915-008-9234-4>) |
| 2008 | Qin LiZhen, Shi ZhongCi, Xu XueJun | [On the convergence rate of a parallel nonoverlapping domain decomposition method](<https://doi.org/10.1007/s11425-008-0103-2>) |
| 2008 | Abdessamad Qaddouri, Lahcen Laayouni, Sébastien Loisel, Jean Côté, Martin J. Gander | [Optimized Schwarz methods with an overset grid for the shallow-water equations: preliminary results](<https://doi.org/10.1016/j.apnum.2007.01.015>) |
| 2009 | D. Bennequin, M. J. Gander, L. Halpern | [A homographic best approximation problem with application to optimized Schwarz waveform relaxation](<https://doi.org/10.1090/s0025-5718-08-02145-5>) |
| 2009 | Sébastien Loisel, Daniel B. Szyld | [On the geometric convergence of optimized Schwarz methods with applications to elliptic problems](<https://doi.org/10.1007/s00211-009-0261-3>) |
| 2009 | V. Dolean, M.J. Gander, L. Gerardo-Giorda | [Optimized Schwarz Methods for Maxwell's Equations](<https://doi.org/10.1137/080728536>) |
| 2010 | Victorita Dolean, Martin J. Gander | [Can the Discretization Modify the Performance of Schwarz Methods?](<https://doi.org/10.1007/978-3-642-11304-8_11>) |
| 2010 | Felix Kwok | [Is Additive Schwarz with Harmonic Extension Just Lions’ Method in Disguise?](<https://doi.org/10.1007/978-3-642-11304-8_51>) |
| 2010 | Xuejun Xu, Lizhen Qin | [Spectral Analysis of Dirichlet–Neumann Operators and Optimized Schwarz Methods with Robin Transmission Conditions](<https://doi.org/10.1137/080713653>) |
| 2011 | M. J. Gander | [On the influence of geometry on optimized Schwarz methods](<https://doi.org/10.1007/bf03322582>) |
| 2011 | Felix Kwok | [Optimized Additive Schwarz with Harmonic Extension as a Discretization of the Continuous Parallel Schwarz Method](<https://doi.org/10.1137/090781632>) |
| 2012 | Y. Boubendir, X. Antoine, C. Geuzaine | [A quasi-optimal non-overlapping domain decomposition algorithm for the Helmholtz equation](<https://doi.org/10.1016/j.jcp.2011.08.007>) |
| 2012 | Martin J. Gander, Felix Kwok | [Best Robin Parameters for Optimized Schwarz Methods at Cross Points](<https://doi.org/10.1137/110837218>) |
| 2012 | M. El Bouajaji, V. Dolean, M. J. Gander, S. Lanteri | [Optimized Schwarz Methods for the Time-Harmonic Maxwell Equations with Damping](<https://doi.org/10.1137/110842995>) |
| 2013 | Zhiming Chen, Xueshuang Xiang | [A Source Transfer Domain Decomposition Method for Helmholtz Equations in Unbounded Domain](<https://doi.org/10.1137/130917144>) |
| 2013 | Zhiming Chen, Xueshuang Xiang | [A Source Transfer Domain Decomposition Method for Helmholtz Equations in Unbounded Domain Part II: Extensions](<https://doi.org/10.4208/nmtma.2013.1217nm>) |
| 2013 | Christiaan C. Stolk | [A rapidly converging domain decomposition method for the Helmholtz equation](<https://doi.org/10.1016/j.jcp.2013.01.039>) |
| 2013 | Sébastien Loisel | [Condition Number Estimates for the Nonoverlapping Optimized Schwarz Method and the 2-Lagrange Multiplier Method for General Domains and Cross Points](<https://doi.org/10.1137/100803316>) |
| 2013 | Eric Cancès, Yvon Maday, Benjamin Stamm | [Domain decomposition for implicit solvation models](<https://doi.org/10.1063/1.4816767>) |
| 2013 | Filippo Lipparini, Benjamin Stamm, Eric Cancès, Yvon Maday, Benedetta Mennucci | [Fast Domain Decomposition Algorithm for Continuum Solvation Models: Energy and First Derivatives](<https://doi.org/10.1021/ct400280b>) |
| 2013 | Murthy N Guddati, Senganal Thirunavukkarasu | [Improving the Convergence of Schwarz Methods for Helmholtz Equation](<https://doi.org/10.1007/978-3-642-35275-1_22>) |
| 2013 | Martin J. Gander, Laurence Halpern, Kévin Santugini Repiquet | [Non Shape Regular Domain Decompositions: An Analysis Using a Stable Decomposition](<https://doi.org/10.1007/978-3-642-35275-1_57>) in $H^{1}_{0}$ |
| 2013 | Martin J. Gander, Felix Kwok | [On the Applicability of Lions’ Energy Estimates in the Analysis of Discrete Optimized Schwarz Methods with Cross Points](<https://doi.org/10.1007/978-3-642-35275-1_56>) |
| 2014 | I. Maier, B. Haasdonk | [A Dirichlet–Neumann reduced basis method for homogeneous domain decomposition problems](<https://doi.org/10.1016/j.apnum.2013.12.001>) |
| 2014 | Yongxiang Liu, Xuejun Xu | [A Robin-type Domain Decomposition Method with Red-Black Partition](<https://doi.org/10.1137/130933915>) |
| 2014 | Martin J. Gander, Soheil Hajian | [Block Jacobi for Discontinuous Galerkin Discretizations: No Ordinary Schwarz Methods](<https://doi.org/10.1007/978-3-319-05789-7_27>) |
| 2014 | A. Vion, C. Geuzaine | [Double sweep preconditioner for optimized Schwarz methods applied to the Helmholtz problem](<https://doi.org/10.1016/j.jcp.2014.02.015>) |
| 2014 | Martin J. Gander, Yingxiang Xu | [Optimized Schwarz Methods for Circular Domain Decompositions with Overlap](<https://doi.org/10.1137/130946125>) |
| 2014 | Martin J. Gander, Olivier Dubois | [Optimized Schwarz methods for a diffusion problem with discontinuous coefficient](<https://doi.org/10.1007/s11075-014-9884-2>) |
| 2014 | Matthieu Lecouvez, Bruno Stupfel, Patrick Joly, Francis Collino | [Quasi-local transmission conditions for non-overlapping domain decomposition methods for the Helmholtz equation](<https://doi.org/10.1016/j.crhy.2014.04.005>) |
| 2014 | Martin J. Gander, Gerhard Wanner | [The Origins of the Alternating Schwarz Method](<https://doi.org/10.1007/978-3-319-05789-7_46>) |
| 2015 | Ali Vaziri Astaneh, Murthy N. Guddati | [A two‐level domain decomposition method with accurate interface conditions for the Helmholtz problem](<https://doi.org/10.1002/nme.5164>) |
| 2015 | Victorita Dolean, Pierre Jolivet, Frédéric Nataf | [An Introduction to Domain Decomposition Methods](<https://doi.org/10.1137/1.9781611974065>) |
| 2015 | Martin J. Gander, Soheil Hajian | [Analysis of Schwarz Methods for a Hybridizable Discontinuous Galerkin Discretization](<https://doi.org/10.1137/140961857>) |
| 2015 | Martin J. Gander, Laurence Halpern, Kévin Santugini | [Continuous analysis of the additive Schwarz method: A stable decomposition in H 1 with explicit constants](<https://doi.org/10.1051/m2an/2014043>) |
| 2015 | Seungil Kim, Hui Zhang | [Optimized Schwarz Method with Complete Radiation Transmission Conditions for the Helmholtz Equation in Waveguides](<https://doi.org/10.1137/140980491>) |
| 2016 | Soheil Hajian | [An Optimized Schwarz Algorithm for a Discontinuous Galerkin Method](<https://doi.org/10.1007/978-3-319-18827-0_24>) |
| 2016 | Christiaan C. Stolk | [An improved sweeping domain decomposition preconditioner for the Helmholtz equation](<https://doi.org/10.1007/s10444-016-9475-y>) |
| 2016 | Zhiming Chen, Martin J. Gander, Hui Zhang | [On the Relation Between Optimized Schwarz Methods and Source Transfer](<https://doi.org/10.1007/978-3-319-18827-0_20>) |
| 2016 | Martin J. Gander, Yingxiang Xu | [Optimized Schwarz Method with Two-Sided Transmission Conditions in an Unsymmetric Domain Decomposition](<https://doi.org/10.1007/978-3-319-18827-0_65>) |
| 2016 | Martin J. Gander, Yingxiang Xu | [Optimized Schwarz Methods for Model Problems with Continuously Variable Coefficients](<https://doi.org/10.1137/15m1053943>) |
| 2016 | Martin J. Gander, Hui Zhang | [Optimized Schwarz Methods with Overlap for the Helmholtz Equation](<https://doi.org/10.1137/15m1021659>) |
| 2016 | Martin Gander, Yingxiang Xu | [Optimized Schwarz methods with nonoverlapping circular domain decomposition](<https://doi.org/10.1090/mcom/3127>) |
| 2016 | Seungil Kim, Hui Zhang | [Optimized double sweep Schwarz method by complete radiation boundary conditions](<https://doi.org/10.1016/j.camwa.2016.07.024>) |
| 2017 | R. Haferssas, P. Jolivet, F. Nataf | [An Additive Schwarz Method Type Theory for Lions's Algorithm and a Symmetrized Optimized Restricted Additive Schwarz Method](<https://doi.org/10.1137/16m1060066>) |
| 2017 | Martin Gander, Soheil Hajian | [Analysis of Schwarz methods for a hybridizable discontinuous Galerkin discretization: The many-subdomain case](<https://doi.org/10.1090/mcom/3293>) |
| 2017 | G. Ciaramella, M. J. Gander | [Analysis of the Parallel Schwarz Method for Growing Chains of Fixed-Sized Subdomains: Part I](<https://doi.org/10.1137/16m1065215>) |
| 2017 | Alejandro Mota, Irina Tezaur, Coleman Alleman | [The Schwarz alternating method in solid mechanics](<https://doi.org/10.1016/j.cma.2017.02.006>) |
| 2018 | Faycal Chaouqui, Martin J. Gander, Kévin Santugini-Repiquet | [A Coarse Space to Remove the Logarithmic Dependency in Neumann–Neumann Methods](<https://doi.org/10.1007/978-3-319-93873-8_13>) |
| 2018 | Alexander Heinlein, Axel Klawonn, Jascha Knepper, Oliver Rheinbach | [An Adaptive GDSW Coarse Space for Two-Level Overlapping Schwarz Methods in Two Dimensions](<https://doi.org/10.1007/978-3-319-93873-8_35>) |
| 2018 | G. Ciaramella, M. J. Gander | [Analysis of the Parallel Schwarz Method for Growing Chains of Fixed-sized Subdomains: Part II](<https://doi.org/10.1137/17m1115885>) |
| 2018 | Gabriele Ciaramella, Martin J. Gander | [Analysis of the parallel Schwarz method for growing chains of fixed-sized subdomains: Part III](<https://doi.org/10.1553/etna_vol49s210>) |
| 2018 | Victorita Dolean, Martin J. Gander, Erwin Veneros | [Asymptotic analysis of optimized Schwarz methods for maxwell’s equations with discontinuous coefficients](<https://doi.org/10.1051/m2an/2018041>) |
| 2018 | Petter E. Bjørstad, Martin J. Gander, Atle Loneland, Talal Rahman | [Does SHEM for Additive Schwarz Work Better than Predicted by Its Condition Number Estimate?](<https://doi.org/10.1007/978-3-319-93873-8_10>) |
| 2018 | Alexandre Vion, Christophe Geuzaine | [Improved sweeping preconditioners for domain decomposition algorithms applied to time-harmonic Helmholtz and Maxwell problems](<https://doi.org/10.1051/proc/201861093>) |
| 2018 | Alexander Heinlein, Axel Klawonn, Jascha Knepper, Oliver Rheinbach | [Multiscale coarse spaces for overlapping Schwarz methods based on the ACMS space in 2D](<https://doi.org/10.1553/etna_vol48s156>) |
| 2018 | Leonardo Zepeda-Nún͂ez, Laurent Demanet | [Nested Domain Decomposition with Polarized Traces for the 2D Helmholtz Equation](<https://doi.org/10.1137/15m104582x>) |
| 2019 | Martin J. Gander, Hui Zhang | [A Class of Iterative Solvers for the Helmholtz Equation: Factorizations, Sweeping Preconditioners, Source Transfer, Single Layer Potentials, Polarized Traces, and Optimized Schwarz Methods](<https://doi.org/10.1137/16m109781x>) |
| 2019 | Erkki Heikkola, Kazufumi Ito, Jari Toivanen | [A Parallel Domain Decomposition Method for the Helmholtz Equation in Layered Media](<https://doi.org/10.1137/18m1230906>) |
| 2019 | Wei Leng, Lili Ju | [An Additive Overlapping Domain Decomposition Method for the Helmholtz Equation](<https://doi.org/10.1137/18m1196170>) |
| 2019 | Xueshuang Xiang | [Double Source Transfer Domain Decomposition Method For Helmholtz Problems](<https://doi.org/10.4208/cicp.oa-2018-0063>) |
| 2019 | Martin J. Gander, Tommaso Vanzan | [Heterogeneous Optimized Schwarz Methods for Second Order Elliptic PDEs](<https://doi.org/10.1137/18m122114x>) |
| 2020 | Wei Leng, Lili Ju | [A Diagonal Sweeping Domain Decomposition Method with Source Transfer for the Helmholtz Equation](<https://doi.org/10.4208/cicp.oa-2020-0169>) |
| 2020 | Xavier Claeys, Francis Collino, Patrick Joly, Emile Parolin | [A Discrete Domain Decomposition Method for Acoustics with Uniform Exponential Rate of Convergence Using Non-local Impedance Operators](<https://doi.org/10.1007/978-3-030-56750-7_35>) |
| 2020 | Faycal Chaouqui, Martin J. Gander, Kévin Santugini-Repiquet | [A Local Coarse Space Correction Leading to a Well-Posed Continuous Neumann-Neumann Method in the Presence of Cross Points](<https://doi.org/10.1007/978-3-030-56750-7_8>) |
| 2020 | Yu Du, Haijun Wu | [A Pure Source Transfer Domain Decomposition Method for Helmholtz Equations in Unbounded Domain](<https://doi.org/10.1007/s10915-020-01249-2>) |
| 2020 | A. Modave, A. Royer, X. Antoine, C. Geuzaine | [A non-overlapping domain decomposition method with high-order transmission conditions and cross-point treatment for Helmholtz problems](<https://doi.org/10.1016/j.cma.2020.113162>) |
| 2020 | Martin J. Gander, Hui Zhang | [Analysis of Double Sweep Optimized Schwarz Methods: the Positive Definite Case](<https://doi.org/10.1007/978-3-030-56750-7_5>) |
| 2020 | Bo Song, Yao-Lin Jiang, Xiaolong Wang | [Analysis of two new parareal algorithms based on the Dirichlet-Neumann/Neumann-Neumann waveform relaxation method for the heat equation](<https://doi.org/10.1007/s11075-020-00949-y>) |
| 2020 | Martin J. Gander, Felix Kwok, Bankim C. Mandal | [Dirichlet–Neumann waveform relaxation methods for parabolic and hyperbolic problems in multiple subdomains](<https://doi.org/10.1007/s10543-020-00823-2>) |
| 2020 | Ivan G. Graham, Euan A. Spence, Jun Zou | [Domain Decomposition with Local Impedance Conditions for the Helmholtz Equation with Absorption](<https://doi.org/10.1137/19m1272512>) |
| 2020 | Shihua Gong, Ivan G Graham, Euan A Spence | [Domain decomposition preconditioners for high-order discretizations of the heterogeneous Helmholtz equation](<https://doi.org/10.1093/imanum/draa080>) |
| 2020 | Francis Collino, Patrick Joly, Matthieu Lecouvez | [Exponentially convergent non overlapping domain decomposition methods for the Helmholtz equation](<https://doi.org/10.1051/m2an/2019050>) |
| 2020 | R. Brunet, V. Dolean, M. J. Gander | [Natural Domain Decomposition Algorithms for the Solution of Time-Harmonic Elastic Waves](<https://doi.org/10.1137/19m125858x>) |
| 2020 | Martin J. Gander, Serge Van Criekingen | [New Coarse Corrections for Optimized Restricted Additive Schwarz Using PETSc](<https://doi.org/10.1007/978-3-030-56750-7_56>) |
| 2021 | Marcella Bonazzoli, Xavier Claeys, Frédéric Nataf, Pierre-Henri Tournier | [Analysis of the SORAS Domain Decomposition Preconditioner for Non-self-adjoint or Indefinite Problems](<https://doi.org/10.1007/s10915-021-01631-8>) |
| 2021 | Seungil Kim, Hui Zhang | [Convergence Analysis of the Continuous and Discrete Non-overlapping Double Sweep Domain Decomposition Method Based on PMLs for the Helmholtz Equation](<https://doi.org/10.1007/s10915-021-01640-7>) |
| 2021 | B. Després, A. Nicolopoulos, B. Thierry | [Corners and stable optimized domain decomposition methods for the Helmholtz problem](<https://doi.org/10.1007/s00211-021-01251-2>) |
| 2021 | Xavier Claeys | [Non-local variant of the optimised Schwarz method for arbitrary non-overlapping subdomain partitions](<https://doi.org/10.1051/m2an/2020083>) |
| 2021 | Xin Chen, Martin J. Gander, Yingxiang Xu | [Optimized Schwarz Methods with Elliptical Domain Decompositions](<https://doi.org/10.1007/s10915-020-01394-8>) |
| 2022 | Shihua Gong, Martin J. Gander, Ivan G. Graham, Euan A. Spence | [A Variational Interpretation of Restricted Additive Schwarz With Impedance Transmission Condition for the Helmholtz Problem](<https://doi.org/10.1007/978-3-030-95025-5_30>) |
| 2022 | Anthony Royer, Christophe Geuzaine, Eric Béchet, Axel Modave | [A non-overlapping domain decomposition method with perfectly matched layer transmission conditions for the Helmholtz equation](<https://doi.org/10.1016/j.cma.2022.115006>) |
| 2022 | Shihua Gong, Martin J. Gander, Ivan G. Graham, David Lafontaine, Euan A. Spence | [Convergence of parallel overlapping domain decomposition methods for the Helmholtz equation](<https://doi.org/10.1007/s00211-022-01318-8>) |
| 2022 | Shihua Gong, Ivan Graham, Euan Spence | [Convergence of restricted additive Schwarz with impedance transmission conditions for discretised Helmholtz problems](<https://doi.org/10.1090/mcom/3772>) |
| 2022 | Bastien Chaudet-Dumas, Martin J. Gander | [Cross-points in the Dirichlet-Neumann method I: well-posedness and convergence issues](<https://doi.org/10.1007/s11075-022-01445-1>) |
| 2022 | François Cuvelier, Martin J. Gander, Laurence Halpern | [Fundamental Coarse Space Components for Schwarz Methods with Crosspoints](<https://doi.org/10.1007/978-3-030-95025-5_4>) |
| 2022 | Ruiyang Dai, Axel Modave, Jean-François Remacle, Christophe Geuzaine | [Multidirectional sweeping preconditioners with non-overlapping checkerboard domain decomposition for Helmholtz problems](<https://doi.org/10.1016/j.jcp.2021.110887>) |
| 2022 | Xavier Claeys, Emile Parolin | [Robust treatment of cross-points in optimized Schwarz methods](<https://doi.org/10.1007/s00211-022-01288-x>) |
| 2022 | Martin J. Gander, Hui Zhang | [Schwarz methods by domain truncation](<https://doi.org/10.1017/s0962492922000034>) |
| 2022 | Wei Leng, Lili Ju | [Trace transfer-based diagonal sweeping domain decomposition method for the Helmholtz equation: Algorithms and convergence analysis](<https://doi.org/10.1016/j.jcp.2022.110980>) |
| 2024 | Martin J. Gander, Veronique Martin | [An Introduction to Heterogeneous Domain Decomposition Methods for Multi-Physics Problems](<https://doi.org/10.1007/978-3-031-50769-4_25>) |
| 2024 | Bastien Chaudet-Dumas, Martin J. Gander | [Cross-Points in the Neumann-Neumann Method](<https://doi.org/10.1007/978-3-031-50769-4_13>) |
| 2024 | Martin J. Gander, Laurence Halpern | [Piece-wise Constant, Linear and Oscillatory: a Historical Introduction to Spectral Coarse Spaces with Focus on Schwarz Methods](<https://doi.org/10.1007/978-3-031-50769-4_22>) |
| 2025 | Alejandro Mota, Daria Koliesnikova, Irina Tezaur, Jonathan Hoy | [A Fundamentally New Coupled Approach to Contact Mechanics via the Dirichlet‐Neumann Schwarz Alternating Method](<https://doi.org/10.1002/nme.70039>) |
| 2026 | Martin J. Gander | [Seven Things I Would Have Liked to Have Known When Starting to Work on Domain Decomposition](<https://doi.org/10.1007/978-3-032-17810-7_5>) |
| 2027 | Wei Wang, Abhinav Gupta, Haihui Ruan, Somdatta Goswami | [A non-overlapping Schwarz hybrid finite element–neural operator framework for solid mechanics on irregular domains](<https://doi.org/10.1016/j.cma.2026.119365>) |
