# Starting points in the Lean proofs

[The model](../README.md#the-model) · [3D explorer](../Visualization/explorer.html?raw=1) · [Historical sources](../References/Classical.md) · [More proof paths](../Supplements/Atlas/Paths.md)

## Eight routes through the proofs

In the downloaded explorer, choose **Follow a proof** and use the numbered steps. Each step after the first uses the preceding declaration in its Lean body. Other hypotheses and dependencies still enter at every step. The links below open the actual source lines.

### 1. Interval · Poisson to Schwarz

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DDM.Poisson.primitive`](../DDM/Poisson.lean#L30) | **The first integral.** F′(x) = f(x)<br>For continuous f, differentiate the integral from 0 to x. A second integration will give a particular solution of the local problem. |
| 2 | [`DDM.Poisson.shifted`](../DDM/Poisson.lean#L44) | **Two boundary constants.** u(x) = G(x) + c + (x − s)m<br>Here G is the second integral of f. Adding an affine function preserves the equation u″ = f. |
| 3 | [`DDM.Poisson.equation`](../DDM/Poisson.lean#L52) | **Local Poisson equation.** u″ = f<br>Choose the two affine coefficients from the boundary data. The endpoint identities are separate lemmas in the same file. |
| 4 | [`DDM.Schwarz.left_error`](../DDM/Schwarz.lean#L28) | **A boundary error travels inward.** eₗ(x) = (x/a) eₗ(a)<br>The two solutions use the same load and left boundary value. Their difference is affine and vanishes at the left endpoint. |
| 5 | [`DDM.Schwarz.transfer`](../DDM/Schwarz.lean#L43) | **One full exchange.** q = b(L − a) / [a(L − b)]<br>The left solve transmits b/a of its input error. The right solve returns a fraction (L − a)/(L − b) of that value. |
| 6 | [`DDM.Schwarz.geometric`](../DDM/Schwarz.lean#L51) | **Repeated exchange.** eₙ = qⁿ e₀<br>Iteration gives the exact signed trace error. Positive overlap makes q smaller than one. With coincident cuts q equals one. |

### 2. Rectangles · Boundary comparison

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DDM.Maximum.compare_abs`](../DDM/Maximum.lean#L120) | **Harmonic comparison.** \|u(x,y)\| ≤ mx + k<br>An affine upper bound for the absolute value on all four edges also bounds the harmonic function inside. |
| 2 | [`DDM.Strips.from_right`](../DDM/Strips.lean#L22) | **Linear barrier.** \|u(x,y)\| ≤ (x/a) M<br>Zero values on three sides and an absolute bound M at the right edge give an interior estimate. |
| 3 | [`DDM.Strips.both`](../DDM/Strips.lean#L83) | **Both subdomain fields.** Eₙ ≤ M qⁿ<br>Transfer the bound across both strips. Here M bounds the initial incoming error, and E measures the larger uniform local error. |
| 4 | [`DDM.Rectangle.end_to_end`](../DDM/Rectangle.lean#L96) | **Solution on the union.** Uₙ → u,   Vₙ → u<br>Compatible continuous Dirichlet data and a valid initial trace give a run. Both sequences converge uniformly on their own rectangles to the unique global solution. |

### 3. Weak problem · Galerkin and Céa

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DDM.Projection.galerkin`](../DDM/Projection.lean#L30) | **Galerkin orthogonality.** a(u − w, v) = 0   for v ∈ W<br>Subtract the full and restricted weak equations on their common test space. |
| 2 | [`DDM.Projection.cea`](../DDM/Projection.lean#L36) | **Best approximation bound.** ‖u − w‖ ≤ (M/α) ‖u − v‖<br>Use boundedness M, positive coercivity α and orthogonality. The estimate holds for every comparison vector v in W. |

### 4. Energy · Xu–Zikatanov identity

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DDM.Projection.energy`](../DDM/Projection.lean#L64) | **One orthogonal correction.** ‖x‖² = ‖Px‖² + ‖x − Px‖²<br>In the chosen energy inner product, the removed component is orthogonal to the remaining error. |
| 2 | [`DDM.Many.split_drop`](../DDM/Many.lean#L78) | **Loss over a sweep.** Δ(i :: l, x) = ‖Pᵢx‖² + Δ(l, x − Pᵢx)<br>Separate the energy removed at the first visit from that removed by all later visits. |
| 3 | [`DDM.XZ.attain`](../DDM/XZ.lean#L89) | **A splitting from the sweep.** x − Sx = Σᵢ dᵢ<br>The actual corrections split the loss vector. The theorem also identifies the cost of that particular splitting. |
| 4 | [`DDM.XZ.threshold`](../DDM/XZ.lean#L160) | **Splitting cost and energy loss.** ‖x‖² ≤ (1 + c) Δ(x)<br>For nonnegative c, admissibility of the splitting budget is equivalent to this inequality for every x. |
| 5 | [`DDM.XZ.norm_iff`](../DDM/XZ.lean#L276) | **Operator norm bound.** ‖S‖² ≤ 1 − 1/(1 + c)<br>A bound on the ordered splitting cost is equivalent to a bound on the squared norm of the product. |
| 6 | [`DDM.XZ.identity`](../DDM/XZ.lean#L333) | **The sharp constant.** ‖S‖² = 1 − 1/(1 + c∗)<br>For a nontrivial Hilbert space and a finite visit list whose algebraic sum is the full space, take the optimal splitting cost. |

### 5. Two materials · Dirichlet–Neumann

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DDM.Layers.trace_gap`](../DDM/Layers.lean#L49) | **Prescribed displacement to returned trace.** δtᵣ = −ρ δtₗ<br>Cut a rod at c. With positive coefficients k and j the stiffness ratio is ρ = k(L − c)/(jc). Both spatial derivatives point right. |
| 2 | [`DDM.Layers.one_round`](../DDM/Layers.lean#L95) | **Relaxed trace error.** eₙ₊₁ = [1 − ω(1 + ρ)] eₙ<br>Take a convex or extrapolated combination of the old and returned values, then subtract the equilibrium trace. |
| 3 | [`DDM.Layers.trace_iff`](../DDM/Layers.lean#L112) | **Sharp relaxation interval.** 0 < ω < 2/(1 + ρ)<br>All initial traces converge exactly for this open interval. Outside it the error factor has magnitude at least one. |
| 4 | [`DDM.Layers.uniform_iff`](../DDM/Layers.lean#L123) | **Recovery on both intervals.** uₗ → uₗ∗,   uᵣ → uᵣ∗<br>The same interval is necessary and sufficient for uniform convergence of both reconstructed fields for every starting trace. |

### 6. Blocks · Static condensation

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DDM.Schur.interior_pos`](../DDM/Schur.lean#L31) | **Interior stiffness.** K ≻ 0  ⇒  A ≻ 0<br>Restrict a real positive definite block matrix to interior degrees of freedom. |
| 2 | [`DDM.Schur.inner_row`](../DDM/Schur.lean#L85) | **Recover the interior.** u = A⁻¹(f − Bλ)<br>Invert the interior equation for a fixed interface vector λ. |
| 3 | [`DDM.Schur.condensation`](../DDM/Schur.lean#L101) | **The reduced system.** S = D − BᵀA⁻¹B<br>Solving the full system is equivalent to interior recovery together with the Schur equation for the trace. |

### 7. Interfaces · Balance and relaxation

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DDM.Interface.balance_iff`](../DDM/Interface.lean#L26) | **Balance the outward reactions.** (N + D)λ = f + g<br>Sum the two outward reactions. Their cancellation is exactly the assembled interface equation. |
| 2 | [`DDM.SharpDN.dirichlet_neumann`](../DDM/SharpDN.lean#L269) | **Convergence from every trace.** 0 < ω < 2/β<br>For N positive definite and D positive semidefinite on a nonempty finite trace space, β is the largest generalized eigenvalue of (N + D, N). |

### 8. Nonlinear fields · Residual test

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DDM.Projection.energy`](../DDM/Projection.lean#L64) | **Trace and interior components.** ‖x‖² = ‖Px‖² + ‖x − Px‖²<br>In the nonlinear application P projects onto the reference harmonic extension space. |
| 2 | [`DDM.NonlinearLift.decrease`](../Supplements/Atlas/NonlinearLift.lean#L111) | **Projected error decrease.** ‖Pe′‖² + (1 − q²)‖e‖² ≤ ‖Pe‖²<br>The projected step and the interior residual test give an energy inequality, with q = L + η(1 + L). |
| 3 | [`DDM.NonlinearLift.convergence`](../Supplements/Atlas/NonlinearLift.lean#L208) | **Convergence of the field.** ‖uₙ − z‖² → 0<br>The projected estimate controls the full error along an admissible sequence when q is below one. |
| 4 | [`DDM.NonlinearLift.nonlinear_solve`](../Supplements/Atlas/NonlinearLift.lean#L261) | **Equilibrium and stopping.** ‖R(uₙ)‖ ≤ ε  ⇒  ‖uₙ − z‖ ≤ ε<br>For the specified rational material law, the theorem proves existence of a fallback and a unique equilibrium, and gives the first stopping index for every admissible run. |

## Root modules

The combined export has 15 modules with no incoming reference from a different project module. Both declaration types and proof bodies count. Imports alone do not create an edge. For example, `DDM.Maximum` imports `DDM.Poisson`, but its exported declarations do not refer to any declaration in that module.

A root may use Mathlib, Lean primitives and earlier results within the same file. An independent modern example can therefore be a root. The count in the last column is the number of distinct other modules that refer directly to this module.

| Module | Subject | Example | Located theorems | Direct users |
|---|---|---|---:|---:|
| `DDM.Poisson` | Classical interval solutions | [`DDM.Poisson.primitive`](../DDM/Poisson.lean#L30) | 15 | 8 |
| `DDM.Maximum` | Harmonic comparison on a rectangle | [`DDM.Maximum.compare_abs`](../DDM/Maximum.lean#L120) | 6 | 11 |
| `DDM.Projection` | Weak equations and energy projections | [`DDM.Projection.weak_solution`](../DDM/Projection.lean#L20) | 9 | 10 |
| `DDM.Schur` | Static condensation | [`DDM.Schur.interior_pos`](../DDM/Schur.lean#L31) | 10 | 13 |
| `DDM.Bar` | Scalar stiffness and reaction error | [`FEMNO.bar_gate`](../DDM/Bar.lean#L173) | 20 | 12 |
| `DDM.Error` | Contraction with a changing error | [`DDM.Error.exact_limit`](../DDM/Error.lean#L30) | 4 | 16 |
| `DDM.Guard` | Acceptance and reference steps | [`FEMNO.Interface.guarded_error`](../DDM/Guard.lean#L94) | 7 | 1 |
| `DDM.Vector` | Vector perturbations | [`DDM.Vector.radial_lip`](../DDM/Vector.lean#L23) | 4 | 1 |
| `DDM.Acceleration` | Scalar acceleration | [`DDM.Acceleration.aitken_eq_iqn`](../DDM/Acceleration.lean#L45) | 8 | 0 |
| `DDM.Multisecant` | Multisecant residuals | [`DDM.Multisecant.certificate`](../DDM/Multisecant.lean#L32) | 5 | 0 |
| `OverlapStencil` | Discrete overlapping patches | [`DDM.OverlapStencil.exact_map`](../Supplements/SolverBridge/OverlapStencil.lean#L57) | 7 | 2 |
| `KrylovTrace` | Full and restricted residuals | [`DDM.KrylovTrace.different`](../Supplements/Atlas/KrylovTrace.md?plain=1#L194) | 28 | 6 |
| `CrossedCell` | Transfer across opposite diagonals | [`DDM.CrossedCell.corner_rule`](../Supplements/Refinement/README.md?plain=1#L2414) | 7 | 15 |
| `ReactionForms` | Positive forms for reaction measurements | [`DDM.Probes.Pos.cauchy`](../Supplements/Probes/ReactionForms.lean#L56) | 15 | 37 |
| `HybridNewton` | Local nonlinear corrections | [`DDM.HybridNewton.correction`](../Supplements/SolverBridge/HybridNewton.lean#L29) | 8 | 0 |

## Reproduction

Run `python Scripts/foundations.py` from the root. The command checks every route against the [atlas references](../Supplements/Atlas/dependencies.csv) and [reaction references](../Supplements/Probes/edges.csv), recomputes the root set and verifies this index against [the guide](../Visualization/foundations.py). To regenerate it after an intentional change, add `--write`. Run `python Supplements/Atlas/paths.py` to check source hashes and positions.
