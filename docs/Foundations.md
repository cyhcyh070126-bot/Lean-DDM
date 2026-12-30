# Starting points in the Lean proofs

[The model](../README.md#the-model) · [3D explorer](../Visualization/explorer.html?raw=1) · [Historical sources](../References/Classical.md) · [More proof paths](../Supplements/Atlas/Paths.md)

## 135 routes through the proofs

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

### 9. Weighted Schwarz · From a row to a full sweep

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`WeightedRows.row`](../References/WeightedRows.lean#L68) | **Separate the diagonal.** \|aᵢᵢ xᵢ\| ≤ \|(Ax)ᵢ\| + μ \|aᵢᵢ\| wᵢ R<br>With positive weights w and weighted error at most R, bound the off-diagonal sum by the row ratio μ. |
| 2 | [`SchwarzPatch.estimate`](../References/SchwarzPatch.lean#L18) | **Allow a local residual.** \|yᵢ\| ≤ (μ M + ε R) wᵢ<br>The updated vector has weighted size at most M. The row residual is measured relative to the incoming envelope R. |
| 3 | [`SchwarzPatch.shrink`](../References/SchwarzPatch.lean#L25) | **Control updated sites.** \|yᵢ\| ≤ (μ + ε) R wᵢ<br>An exterior value cannot exceed the incoming bound. With μ + ε below one, an interior maximum cannot exceed it either. |
| 4 | [`WeightedSweep.visits`](../References/WeightedSweep.lean#L14) | **Track each visit.** R stays valid throughout<br>A list of patch solves preserves the envelope. A site that has been visited retains the improved bound. |
| 5 | [`WeightedSweep.multiplicative`](../References/WeightedSweep.lean#L36) | **Cover all sites.** q = μ + ε<br>Coverage gives the smaller bound at every site at the end of a multiplicative sweep. |
| 6 | [`SchwarzRate.successive_limit`](../References/SchwarzRate.lean#L64) | **Repeat the sweep.** q < 1  ⇒  eₙ → 0<br>Use fixed local maps satisfying the scaled residual condition for all incoming errors. |
| 7 | [`HSchwarz.full`](../References/HSchwarz.lean#L42) | **Solve the exact patches.** ε = 0<br>A nonnegative inverse of the comparison matrix supplies suitable weights. The exact solves give convergence of both ordered and properly damped simultaneous updates. |

### 10. Parallel RAS · Single and paired iterations

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`TwoPass.interface`](../References/TwoPass.lean#L25) | **Compress an eigenmode.** CBv = λu,  DAu = λv<br>For an eigenvector (x,y) of the parallel update use the two traces u = Cy and v = Dx. |
| 2 | [`TwoPass.eigen_bound`](../References/TwoPass.lean#L32) | **Bound the product.** \|λ\|² ≤ ‖CB‖ ‖DA‖<br>For nonzero λ both trace norms are positive. Multiply the inequalities and cancel those norms. |
| 3 | [`TwoPass.radius`](../References/TwoPass.lean#L56) | **Count one update.** ρ(T) ≤ √P<br>In finite dimension take the supremum over eigenvalues with P the product of the two norms. |
| 4 | [`PoissonFour.exact_radius`](../References/PoissonFour.lean#L73) | **Exhibit a sharp mode.** ρ(T) = 1/4<br>On four interior sites, two overlapping three-site solves produce a mode attaining the square-root bound. |
| 5 | [`PoissonFour.one_step`](../References/PoissonFour.lean#L88) | **Test the rate convention.** P = 1/16 < ρ(T)<br>Using the product itself as a per-update bound fails for this restricted additive Schwarz iteration. |

### 11. Sampling · A guarantee after choosing the operator

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ProbeCaps.direction`](../References/ProbeCaps.lean#L39) | **Cover directions.** c ‖u‖ ≤ \|⟨u,xᵢ⟩\|<br>Normalize any nonzero vector and select a probe with sufficient absolute inner product. |
| 2 | [`ProbeCaps.sufficient`](../References/ProbeCaps.lean#L71) | **Use the adjoint.** c ‖A‖ ≤ maxᵢ ‖Axᵢ‖<br>Apply the directional bound to adjoint images and use the equality of the two operator norms. |
| 3 | [`ProbeCaps.exact_iff`](../References/ProbeCaps.lean#L84) | **Check necessity.** Coverage ⇔ uniform estimate<br>For positive c, rank-one tests give the converse when the inequality must hold for every bounded linear map. |
| 4 | [`ProbeSets.simultaneous`](../References/ProbeSets.lean#L80) | **Cover a finite family of cells.** Pr(success) ≥ 1 − N(1 − q)ᵐ⁺¹<br>Use m + 1 independent draws with probability at least q per prescribed cell. On the event that all N cells are hit the estimate holds simultaneously for every map. |

### 12. Newton · How two inexact solves drift apart

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`NewtonDefect.identity`](../References/NewtonDefect.lean#L23) | **Keep the residual signs.** B Δ = model discrepancies + Rr − s<br>The reduced derivative applied to the update gap contains both model discrepancies, the restricted full residual and the negative reduced residual. |
| 2 | [`NewtonDefect.restricted_residual`](../References/NewtonDefect.lean#L48) | **Use global agreement.** B Δ = Rr − s<br>Differentiating agreement of the full and reduced maps removes the two model terms. |
| 3 | [`NewtonBudget.forcing`](../References/NewtonBudget.lean#L17) | **Use a common tolerance.** β ‖Δ‖ ≤ 2η ‖R‖ ‖F(u)‖<br>Use a lower bound for the reduced derivative and apply the relative tolerance separately to each solve. |
| 4 | [`NewtonBudget.invariant`](../References/NewtonBudget.lean#L69) | **Control later inputs.** qₙ τ + bₙ ≤ τ<br>If the reduced update propagates the discrepancy with factor qₙ and the one-step allowance is bₙ, an initial discrepancy at most τ stays below or equal to τ. |

### 13. Robin mismatch · A limit of the default

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`UnpairedRobin.band`](../References/UnpairedRobin.lean#L19) | **Check a common mode.** r < 1  ⇔  g − f < 2p<br>For a single unrelaxed exchange with positive f, g and p, compare \|p − g\| with p + f. |
| 2 | [`UnpairedRobin.exceeds`](../References/UnpairedRobin.lean#L28) | **Test the geometric mean.** f = 1, g = 16, p = 4<br>The rate is 12/5 for these two positive impedances. Sharing an eigenbasis does not force equal paired eigenvalues. |

### 14. Optimal cut · The first two updates

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`OptimalCut.step_left`](../References/OptimalCut.lean#L106) | **Reconstruct the left field.** (T e)ⱼ = (j/a) eₐ<br>The left subdomain retains the sites through m. Its artificial boundary takes the previous value at a. |
| 2 | [`OptimalCut.pair_left`](../References/OptimalCut.lean#L116) | **Return across the overlap.** (T² e)ⱼ = q(j/b) eᵦ<br>After a second update the left field depends on the old value at b. The right field has the complementary slope. |
| 3 | [`OptimalCut.gain_lower`](../References/OptimalCut.lean#L168) | **Attain both peaks.** G(m) ≤ ‖T²‖∞<br>The input equal to one at every interior site attains the left and right peaks at m and m+1. |
| 4 | [`OptimalCut.exact_gain`](../References/OptimalCut.lean#L195) | **Identify the norm.** G(m) = ‖T²‖∞<br>The row bound matches the attained lower bound in the maximum norm. |
| 5 | [`OptimalCut.optimal`](../References/OptimalCut.lean#L212) | **Compare two legal cuts.** x = b(L−1)/(L−a+b)<br>Take the smaller gain at the floor and ceiling of x. Either one may attain it, and both can tie. |

### 15. Graded chain · Locate every optimal cut

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ColumnCut.Chain.constants`](../References/Columns/ColumnCut.lean#L637) | **Order the interfaces.** 0 < Xᵦ < Xₐ < Xₙ<br>Assume a strictly increasing coordinate starting at zero and two interior interfaces b < a. |
| 2 | [`ColumnCut.Chain.location`](../References/Columns/ColumnCut.lean#L686) | **Locate the crossing.** Xᵦ < X* < Xₐ<br>The two affine responses cross at X* = Xᵦ Xₙ / (Xₙ − Xₐ + Xᵦ). |
| 3 | [`ColumnCut.Chain.crossing_iff`](../References/Columns/ColumnCut.lean#L714) | **Characterize all minimizers.** Xₘ ≤ X* ≤ Xₘ₊₁<br>Compare neighboring cuts. If the target is a node, both adjacent legal cuts minimize the gain. |
| 4 | [`ColumnCut.Chain.optimal`](../References/Columns/ColumnCut.lean#L775) | **Attain the minimax gain.** minₘ maxᵤ ‖Tₘ²u‖∞<br>A legal bracket exists. The worst value for that bracket is attained on the unit box. |

### 16. Nonlinear grids · Obtain the two local solves

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ColumnCut.compare`](../References/Columns/ColumnCut.lean#L238) | **Compare residuals.** F(u) ≤ F(v) ⇒ u ≤ v<br>Use the grounded network and monotonicity of the site reactions. |
| 2 | [`ColumnCut.between`](../References/Columns/ColumnCut.lean#L335) | **Solve between barriers.** ∃! v, F(v) = f<br>With continuous reactions, lower and upper solutions enclose a unique solution. |
| 3 | [`ColumnCut.homogeneous`](../References/Columns/ColumnCut.lean#L386) | **Construct barriers.** F(u) = f<br>For reactions vanishing at zero, constant barriers give a solution for every trace when the nonnegative boundary weights sum to at most the local grounding coefficient. |
| 4 | [`ColumnCut.grounded_cut`](../References/Columns/ColumnCut.lean#L443) | **Choose a column.** minₘ maxᵤ ‖Tₘ²u − r‖∞<br>Use both weighted boundary loads and the two corners of an ordered input box on a finite rectangular grid. |

### 17. Nonlinear grids · Certify the sharp error

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ColumnCut.two_sweeps`](../References/Columns/ColumnCut.lean#L126) | **Separate the two compositions.** P ∘ Q, Q ∘ P<br>The exchange uses only the prescribed trace on each side of every legal cut. |
| 2 | [`ColumnCut.box_bound`](../References/Columns/ColumnCut.lean#L146) | **Evaluate the endpoints.** l ≤ u ≤ h<br>Monotone compositions bound every site error by the larger of its two endpoint errors. |
| 3 | [`ColumnCut.optimal_box`](../References/Columns/ColumnCut.lean#L207) | **Minimize the worst error.** minₘ maxᵤ ‖Tₘ²u − r‖∞<br>Choose a legal cut for the two envelopes. A box endpoint realizes the peak. |
| 4 | [`ColumnCut.rectangle`](../References/Columns/ColumnCut.lean#L421) | **Apply the network comparison.** P, Q monotone<br>Exact solves with monotone trace loads give the ordering needed on a finite rectangle. |
| 5 | [`ColumnCut.grounded_cut`](../References/Columns/ColumnCut.lean#L443) | **Supply the solvers.** F(u) = f<br>Grounded local systems with continuous monotone reactions vanishing at zero admit these solves. |

### 18. Staircase cuts · Free row choices

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ColumnCut.transfer`](../References/Columns/ColumnCut.lean#L42) | **Preserve a peak bound.** maxᵢ eᵢ ≤ v<br>A feasible threshold for one legal cut also bounds the selected cut. |
| 2 | [`ColumnCut.staircase`](../References/Columns/ColumnCut.lean#L555) | **Choose each row independently.** minₖ maxᵢ eᵢ(k)<br>Apply the bound row by row. This comparison imposes no smoothness or slope constraint between rows. |

### 19. Graph Laplacian · Reachability and comparison

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ColumnCut.positive_rhs_reaches`](../References/Columns/ColumnCut.lean#L1292) | **Trace a path to a pin.** Ax > 0<br>Minimize x on the vertices that cannot reach a pin. No positive edge leaves this set. A positive load at its minimum is impossible. |
| 2 | [`ColumnCut.pinned_iff`](../References/Columns/ColumnCut.lean#L1315) | **Test invertibility.** Ax = 1<br>A bijective operator solves the unit load. Conversely, reachability gives comparison, hence injectivity and then surjectivity. |
| 3 | [`ColumnCut.comparison_iff`](../References/Columns/ColumnCut.lean#L1325) | **Recover the order.** Au ≤ Av ⇒ u ≤ v<br>Comparison implies injectivity. For the linear patch with nonnegative edge weights and leakage it is equivalent to reachability. |

### 20. Interface spectra · BDDC and FETI-DP

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.shifted_symmetry`](../References/Interfaces/DualPrimal.lean#L207) | **Pull back the energy.** D = K − λI<br>Lifting by T makes the shifted operator symmetric in the energy product. |
| 2 | [`DualPrimal.no_chain`](../References/Interfaces/DualPrimal.lean#L217) | **Exclude Jordan chains.** D²u = 0 ⇒ Du = 0<br>Move one factor across the inner product. Injectivity of the lift forces Du to vanish. |
| 3 | [`DualPrimal.semisimple`](../References/Interfaces/DualPrimal.lean#L236) | **Identify the eigenspace.** ker Dⁿ ⊆ ker D<br>Every generalized eigenvector already lies in the ordinary eigenspace. |
| 4 | [`DualPrimal.algebraic_multiplicity`](../References/Interfaces/DualPrimal.lean#L244) | **Count roots.** λ ≠ 1<br>The transfer between complementary projections identifies eigenspaces. Semisimplicity gives the algebraic multiplicities. |
| 5 | [`DualPrimal.primal_dual`](../References/Interfaces/DualPrimal.lean#L311) | **Reverse the dual factors.** Kᴅ = S*SM M*<br>Taking the adjoint reverses the factors and preserves multiplicities. The nonunit roots agree. |

### 21. Vertex BDDC · Partial assembly

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.partial_solve`](../References/Interfaces/DualPrimal.lean#L593) | **Solve on the two squares.** x − y ∈ D<br>The copies of the edge share both endpoint values. The other trace nodes remain local. |
| 2 | [`DualPrimal.average_solution`](../References/Interfaces/DualPrimal.lean#L653) | **Average the two traces.** t x + (1 − t)y<br>The average is the identity on coarse functions and a scalar on the corner-free space. |
| 3 | [`DualPrimal.solve_and_average`](../References/Interfaces/DualPrimal.lean#L855) | **Identify the operator.** K = E Ã⁻¹ E* A<br>Positive local coefficients give a unique constrained solve for every assembled input. |
| 4 | [`DualPrimal.mirror_bddc`](../References/Interfaces/DualPrimal.lean#L862) | **Obtain the spectrum.** dim D = n − 1<br>On reflected meshes with at least two intervals both endpoint and edge modes exist. |

### 22. Vertex BDDC · Refinement

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.gain_excess`](../References/Interfaces/DualPrimal.lean#L634) | **Complete the square.** γ − 1 = ((a+b)t−a)²/(ab)<br>The excess is zero at the coefficient weight t = a/(a+b). |
| 2 | [`DualPrimal.gain_ge`](../References/Interfaces/DualPrimal.lean#L640) | **Order the two factors.** γ ≥ 1<br>Both diffusion coefficients are positive. |
| 3 | [`DualPrimal.attained`](../References/Interfaces/DualPrimal.lean#L736) | **Attain both extremes.** κ = γ<br>The complementary spaces provide eigenvectors at both endpoints. The two endpoints may coincide. |
| 4 | [`DualPrimal.mesh_ratio`](../References/Interfaces/DualPrimal.lean#L769) | **Count the modes.** 2 + (n − 1) = n + 1<br>The edge of a reflected P1 square has two corners and n − 1 interior nodes. |
| 5 | [`DualPrimal.mirror_bddc`](../References/Interfaces/DualPrimal.lean#L862) | **Check the realization.** K = E Ã⁻¹ E* A<br>The spectral ratio belongs to the solution of the partially assembled equations. |
| 6 | [`DualPrimal.refinement_invariant`](../References/Interfaces/DualPrimal.lean#L868) | **Refine the mesh.** κₘ = κₙ<br>Fix the contrast and averaging weight and vary the number of intervals from two upwards. |

### 23. BDDC · Uncertain coefficients

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.grid_compare`](../References/Interfaces/DualPrimal.lean#L1413) | **Compare triangle energies.** l b ≤ a ≤ u b<br>Compare both local energies on each reflected triangle, including triangles within one cell. |
| 2 | [`DualPrimal.trace_compare`](../References/Interfaces/DualPrimal.lean#L1448) | **Eliminate interior nodes.** l B ≤ A ≤ u B<br>Use the two different minimizing extensions of a common interface trace. |
| 3 | [`DualPrimal.weighted_bounds`](../References/Interfaces/DualPrimal.lean#L1513) | **Bound the spectrum.** 1 ≤ μ ≤ max{g(l,t), g(u,t)}<br>Use the same scalar weight at every free trace node. The corner values agree. |
| 4 | [`DualPrimal.sharp_ceiling`](../References/Interfaces/DualPrimal.lean#L1530) | **Test the two extremes.** a = l b  or  a = u b<br>Each proportional field attains its endpoint factor at every resolution with a free jump. |
| 5 | [`DualPrimal.minimax_grid`](../References/Interfaces/DualPrimal.lean#L1542) | **Balance the endpoints.** t/(1−t) = √(lu)<br>The optimal weight for the comparison class may differ from the optimum for a given pair. |

### 24. BDDC · One active jump

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.active_toward`](../References/Interfaces/DualPrimal.lean#L1918) | **Approach from one side.** q(t) = c J<br>A limit of normalized violating jumps attains the optimum and has the required slope sign. |
| 2 | [`DualPrimal.optimum_bracket`](../References/Interfaces/DualPrimal.lean#L1987) | **Bracket the slope.** q₁′ ≤ 0 ≤ q₂′<br>Approach the optimum from both sides, allowing a repeated largest eigenvalue. |
| 3 | [`DualPrimal.exact_direction`](../References/Interfaces/DualPrimal.lean#L2098) | **Read off the weight.** t = A[d] / (A[d] + B[d])<br>The same jump is worst for the optimal average and minimized by that weight. |
| 4 | [`DualPrimal.spectral_saddle`](../References/Interfaces/DualPrimal.lean#L2283) | **Recover the top eigenvalue.** min max = max min<br>The maximizing jump determines both the best scalar and its spectral cost. |
| 5 | [`DualPrimal.optimal_grid`](../References/Interfaces/DualPrimal.lean#L2317) | **Apply to reflected grids.** n ≥ 2<br>Positive element coefficients suffice. Only the two endpoint unknowns are identified. |

### 25. BDDC · Relative loss

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.active_sum`](../References/Interfaces/DualPrimal.lean#L2015) | **Stay in the active space.** c J − q = 0<br>Every linear combination of active jumps remains active by the parallelogram identity. |
| 2 | [`DualPrimal.single_jump`](../References/Interfaces/DualPrimal.lean#L2060) | **Combine active directions.** q′ = 0<br>The null space of the energy deficit contains a nonzero direction with zero slope. |
| 3 | [`DualPrimal.relative_gap`](../References/Interfaces/DualPrimal.lean#L2123) | **Evaluate another weight.** r/c ≥ 1 + (s−t)²/(t(1−t))<br>At the stationary jump the linear term vanishes and the quadratic term gives a relative loss. |
| 4 | [`DualPrimal.spectral_saddle`](../References/Interfaces/DualPrimal.lean#L2283) | **Compare maximum eigenvalues.** 0 < t < 1<br>Every competing scalar has a top eigenvalue at least as large as this directional bound. |

### 26. BDDC · A hidden conductance

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.wire_split`](../References/Interfaces/DualPrimal.lean#L2403) | **Solve the three coordinates.** 0 ≤ w ≤ 4<br>Fix the jump on the first two coordinates and solve for the minimum energy split. |
| 2 | [`DualPrimal.wire_parallel`](../References/Interfaces/DualPrimal.lean#L2416) | **Compute the parallel energy.** 4(24−w²)/(48−w²)<br>Changing one coupling changes the first parallel energy coefficient. |
| 3 | [`DualPrimal.wire_criterion`](../References/Interfaces/DualPrimal.lean#L2438) | **Test both channels.** d = (x,y,0)<br>The two coordinate inequalities are necessary and sufficient. |
| 4 | [`DualPrimal.connected_best`](../References/Interfaces/DualPrimal.lean#L2475) | **Optimize at full coupling.** t = 1/2<br>The first coordinate determines the maximum at its own minimum. |
| 5 | [`DualPrimal.no_restricted_rule`](../References/Interfaces/DualPrimal.lean#L2482) | **Compare the endpoints.** 1/2 ≠ 2/3<br>Equal restrictions to the jump space do not determine the best scalar. |

### 27. BDDC · Diagonal block data

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.branch_solution`](../References/Interfaces/DualPrimal.lean#L2636) | **Solve one branch.** δ = 1/(2p+2)<br>The stiff link runs either to ground or to a common primal vertex. |
| 2 | [`DualPrimal.branch_parallel`](../References/Interfaces/DualPrimal.lean#L2648) | **Evaluate the minimum.** J₀ / J₁ = p + 1<br>The diagonal blocks are identical. The minimum energy of a unit jump changes. |
| 3 | [`DualPrimal.twin_parallel`](../References/Interfaces/DualPrimal.lean#L2742) | **Assemble two branches.** D = {(x,0,y,0)}<br>Exchange the hidden link between the two sides of the interface. |
| 4 | [`DualPrimal.twin_criterion`](../References/Interfaces/DualPrimal.lean#L2775) | **Test the two jump modes.** c ≥ max{c₁,c₂}<br>Both bounds are necessary, and together they suffice for every admissible jump. |
| 5 | [`DualPrimal.twin_spectrum`](../References/Interfaces/DualPrimal.lean#L2796) | **Attain the spectrum.** μₘᵢₙ = 1<br>The larger coordinate quotient is the largest eigenvalue of the assembled action. |
| 6 | [`DualPrimal.spectral_obstruction`](../References/Interfaces/DualPrimal.lean#L2934) | **Let contrast grow.** sup κ / κₒₚₜ = ∞<br>For every rule using only the four diagonal blocks, one of the two systems forces arbitrarily large loss. |

### 28. BDDC · The price of missing data

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.price_identity`](../References/Interfaces/DualPrimal.lean#L2862) | **Add the two gain functions.** g(t) + g(1−t)<br>Reflection cancels the term linear in the displacement from equal weighting. |
| 2 | [`DualPrimal.price_lower`](../References/Interfaces/DualPrimal.lean#L2874) | **Bound the worse system.** max ≥ mean<br>The mean contains a positive quadratic correction away from one half. |
| 3 | [`DualPrimal.sharp_block_price`](../References/Interfaces/DualPrimal.lean#L2880) | **Balance the systems.** (p+1)² / (4p)<br>Equal weighting uniquely minimizes the worst relative cost across this pair of networks. |

### 29. BDDC · Matrix weights on a face

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.parallel_identity`](../References/Interfaces/DualPrimal.lean#L1661) | **Eliminate the split.** J + squared distance<br>The excess over a parallel sum is a nonnegative quadratic form. |
| 2 | [`DualPrimal.deluxe_identity`](../References/Interfaces/DualPrimal.lean#L3128) | **Restrict to jump coordinates.** W = (Aᴅ + Bᴅ)⁻¹ Bᴅ<br>The two visible restrictions determine the minimizer for every direction. |
| 3 | [`DualPrimal.deluxe_stable`](../References/Interfaces/DualPrimal.lean#L3136) | **Compare complementary projections.** ‖I − JE‖²<br>The pointwise comparison transfers any stability bound to the deluxe operator. |
| 4 | [`DualPrimal.deluxe_minimum`](../References/Interfaces/DualPrimal.lean#L3242) | **Minimize the largest eigenvalue.** min κ(W)<br>The unit eigenvalue fixes the lower end of the spectrum for all admissible matrix weights. |
| 5 | [`DualPrimal.twin_deluxe`](../References/Interfaces/DualPrimal.lean#L3341) | **Test both hidden couplings.** κ = p + 1<br>The matrix gives the informed value on both systems without reading the hidden couplings. |

### 30. BDDC · Sharp scalar guarantee

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.compare_face_cost`](../References/Interfaces/DualPrimal.lean#L3099) | **Compare one jump.** l Bᴅ ≤ Aᴅ ≤ u Bᴅ<br>Apply the two-sided estimate on the jump space alone. The other coordinates are unconstrained. |
| 2 | [`DualPrimal.scalar_from_matrix`](../References/Interfaces/DualPrimal.lean#L3109) | **Transfer stability.** max{g(l,t), g(u,t)}<br>A matrix bound multiplied by the envelope gives a bound for the scalar average. |
| 3 | [`DualPrimal.scalar_to_matrix_ratio`](../References/Interfaces/DualPrimal.lean#L3252) | **Pass to the spectrum.** κ(t) / κ(W)<br>A maximizing vector yields an eigenvalue, which converts the comparison to a condition number ratio. |
| 4 | [`DualPrimal.half_against_matrix`](../References/Interfaces/DualPrimal.lean#L3286) | **Take equal weights.** K(p) = (p+1)² / (4p)<br>Reciprocal endpoints give the same factor for all matrix competitors. |
| 5 | [`DualPrimal.minimax_matrices`](../References/Interfaces/DualPrimal.lean#L3314) | **Match the lower bound.** min max = K(p)<br>The two indistinguishable systems force the bound even against informed scalar choices. |

### 31. BDDC · A ratio fixed by the face

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.residual_floor`](../References/Interfaces/DualPrimal.lean#L3387) | **Remove the assembled trace.** C ≥ 1<br>A nonzero jump supplies a test for the complementary bound. |
| 2 | [`DualPrimal.residual_minimum`](../References/Interfaces/DualPrimal.lean#L3411) | **Read off the top mode.** min C = μₘₐₓ<br>The complementary inequality holds exactly up to its least upper bound. |
| 3 | [`DualPrimal.proportional_spectra`](../References/Interfaces/DualPrimal.lean#L3422) | **Scale the two costs.** Q₁ = c Q₂<br>A common denominator transfers proportionality to the extremal quotients. |
| 4 | [`DualPrimal.reciprocal_spectrum`](../References/Interfaces/DualPrimal.lean#L3482) | **Use the quadratic identity.** (p+1)²W(I−W) = pI<br>The deluxe and equal complementary costs have a constant ratio on the entire jump space. |
| 5 | [`DualPrimal.completion_invariant`](../References/Interfaces/DualPrimal.lean#L3529) | **Vary the hidden blocks.** κₑq / κᴅ = K(p)<br>Every positive definite completion of the crossed diagonal restrictions gives the same ratio. |
| 6 | [`DualPrimal.link_deluxe`](../References/Interfaces/DualPrimal.lean#L3701) | **Read the matrix optimum.** max(hq, hr)<br>For two independent links, the larger of the two channel heights gives the deluxe condition number. |
| 7 | [`DualPrimal.equal_link_gap`](../References/Interfaces/DualPrimal.lean#L3721) | **Match the strengths.** q = r<br>Even the best informed scalar loses the full factor when the two strengths agree. |
| 8 | [`DualPrimal.middle_example`](../References/Interfaces/DualPrimal.lean#L3730) | **Evaluate the midpoint.** 425/256 vs 17/16<br>At contrast four and strengths two, the best scalar costs 25/16 times the matrix optimum. |

### 32. BDDC · Two independent couplings

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.link_solution`](../References/Interfaces/DualPrimal.lean#L3578) | **Solve one channel.** k = p − q²/(p+2δ)<br>Eliminating the shared coordinate leaves a positive reduced stiffness. |
| 2 | [`DualPrimal.link_parallel`](../References/Interfaces/DualPrimal.lean#L3610) | **Minimize at fixed jump.** J(x) = kx²/(1+k)<br>The one-channel split realizes the least energy at a prescribed jump. |
| 3 | [`DualPrimal.link_denominator`](../References/Interfaces/DualPrimal.lean#L3651) | **Sum the channel energies.** J = Jq + Jr<br>Exchanging the subdomains in the second channel preserves the denominator. |
| 4 | [`DualPrimal.link_criterion`](../References/Interfaces/DualPrimal.lean#L3666) | **Test both coordinates.** C ≥ max of two costs<br>Two single-coordinate tests suffice for an arbitrary linear combination. |
| 5 | [`DualPrimal.link_spectrum`](../References/Interfaces/DualPrimal.lean#L3685) | **Attain the larger cost.** max(a g(t), b g(1−t))<br>The larger cost is the exact condition number at the chosen scalar weight. |

### 33. BDDC · The optimal scalar in closed form

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.imbalance_pos`](../References/Interfaces/DualPrimal.lean#L3789) | **Compare channel heights.** U = pa−b, V = pb−a<br>If neither separate minimum controls the maximum, both coefficients are positive. |
| 2 | [`DualPrimal.crossing_data`](../References/Interfaces/DualPrimal.lean#L3797) | **Locate the crossing.** t/(1−t) = √(U/V)<br>The crossing lies strictly between the two separate minima. |
| 3 | [`DualPrimal.crossing_min`](../References/Interfaces/DualPrimal.lean#L3838) | **Compare both sides.** max ≥ crossing value<br>One channel increases to the right and the other increases to the left. |
| 4 | [`DualPrimal.unique_link_choice`](../References/Interfaces/DualPrimal.lean#L3853) | **Include both outer cases.** p²V ≤ U or p²U ≤ V<br>An individual minimum wins when its channel is still dominant there. |
| 5 | [`DualPrimal.optimal_links`](../References/Interfaces/DualPrimal.lean#L3866) | **Minimize the condition number.** t = t(q,r)<br>The three cases give a unique optimal scalar among all real weights. |

### 34. BDDC · A pair of diagonal weights

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.jointMin_split`](../References/Interfaces/DualPrimal.lean#L3912) | **Eliminate three trace variables.** J + three squares<br>Keep the common primal coordinate free while minimizing the energy of a fixed jump. |
| 2 | [`DualPrimal.diagCost_formula`](../References/Interfaces/DualPrimal.lean#L3928) | **Use two real weights.** W = diag(s,t)<br>Write the complementary cost as a baseline plus two squared errors. |
| 3 | [`DualPrimal.mix_identity`](../References/Interfaces/DualPrimal.lean#L3947) | **Mix two test directions.** 3 Q(1,1) + Q(1,−1)<br>The linear terms in both weight deviations cancel at the ratio three to one. |
| 4 | [`DualPrimal.mix_lower`](../References/Interfaces/DualPrimal.lean#L3953) | **Bound every fixed pair.** c ≥ 7/4<br>The two tests force a quadratic penalty away from the common center. |
| 5 | [`DualPrimal.fixed_pair_minimum`](../References/Interfaces/DualPrimal.lean#L3960) | **Attain the minimum.** s = t = 5/8<br>This pair gives the same quotient on every nonzero jump and is the unique minimizer. |
| 6 | [`DualPrimal.two_weight_gap`](../References/Interfaces/DualPrimal.lean#L4005) | **Reverse the order.** 28/17 < 7/4<br>Choosing two weights after observing a single real jump gives a strictly smaller worst value. |

### 35. BDDC · Bounded weights in the trace operator

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.window_forms`](../References/Interfaces/DualPrimal.lean#L4901) | **Write both trace energies.** A + B = diag(1,1,28)<br>The third coordinate is shared and the first two may jump. |
| 2 | [`DualPrimal.window_input`](../References/Interfaces/DualPrimal.lean#L4936) | **Parameterize a trace pair.** d = (x,y,0)<br>Subtract a jump from the first trace to obtain the second trace. |
| 3 | [`DualPrimal.assembled_criterion`](../References/Interfaces/DualPrimal.lean#L4963) | **Eliminate the common trace.** Q ≤ cJ<br>For a fixed jump minimize the input energy over all three trace coordinates. |
| 4 | [`DualPrimal.window_top_iff`](../References/Interfaces/DualPrimal.lean#L4979) | **Identify the upper eigenvalue.** c = max Q/J<br>The least energy bound is the top eigenvalue of the preconditioned operator. |
| 5 | [`DualPrimal.bounded_bddc`](../References/Interfaces/DualPrimal.lean#L5001) | **Optimize over a closed interval.** s = t = 1/2 + min(h,1/8)<br>For this pair of local forms, the displayed choice uniquely minimizes the largest eigenvalue. |

### 36. BDDC · Two critical half-widths

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.contact_root`](../References/Interfaces/DualPrimal.lean#L4484) | **Locate a maximizing ratio.** 0 < r < 4h<br>Between the two switches the contact polynomial changes sign. |
| 2 | [`DualPrimal.contact_exists`](../References/Interfaces/DualPrimal.lean#L4502) | **Determine the contact value.** K(z) > 0<br>At the root, the difference between the weighted denominator and the numerator has positive curvature. |
| 3 | [`DualPrimal.interior_contact`](../References/Interfaces/DualPrimal.lean#L4556) | **Choose the upper root.** z = (L + √Δ)/78<br>Elimination gives two roots. Positive curvature and the contact location select the larger one. |
| 4 | [`DualPrimal.middle_strict`](../References/Interfaces/DualPrimal.lean#L4668) | **Place the fitted value.** 28/17 < V < 7/4<br>The fitted value lies strictly between the fixed plateau and the value on the axes. |
| 5 | [`DualPrimal.opening_threshold`](../References/Interfaces/DualPrimal.lean#L4675) | **Separate the two values.** V < C iff h > 1/8<br>At the threshold both orders still give the same value. |
| 6 | [`DualPrimal.saturation_threshold`](../References/Interfaces/DualPrimal.lean#L4701) | **Find the second switch.** V = 28/17 iff h ≥ 4/17<br>Even a fit to a single jump cannot beat the test on a coordinate axis. |
| 7 | [`DualPrimal.bounded_thresholds`](../References/Interfaces/DualPrimal.lean#L4734) | **Return to feasible pairs.** s,t in [1/2−h,1/2+h]<br>The critical widths characterize feasible bounds and test jumps, including equality. |

### 37. BDDC · Tied directions at the first threshold

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.fit_attained`](../References/Interfaces/DualPrimal.lean#L4119) | **Clip each coordinate.** \|4s−2\| ≤ 4h<br>Both squared distances can be minimized at once, even when a jump component vanishes. |
| 2 | [`DualPrimal.test_iff_fit`](../References/Interfaces/DualPrimal.lean#L4131) | **Eliminate the weights.** cD ≤ N<br>A fixed jump tests every feasible pair exactly when its fitted quotient is large enough. |
| 3 | [`DualPrimal.peak_directions`](../References/Interfaces/DualPrimal.lean#L4229) | **Reduce signs and scale.** 0 ≤ r ≤ 1<br>The smaller absolute component divided by the larger determines the aligned problem. |
| 4 | [`DualPrimal.all_peak_directions`](../References/Interfaces/DualPrimal.lean#L4663) | **Recover every test jump.** xy ≥ 0<br>The signs must agree off the axes, and the ratio must belong to the maximizing set. |
| 5 | [`DualPrimal.active_ratio_iff`](../References/Interfaces/DualPrimal.lean#L4838) | **Characterize fitted equality.** m = V<br>The witness condition is equivalent to equality for the minimum on a given ray. |
| 6 | [`DualPrimal.first_threshold_ties`](../References/Interfaces/DualPrimal.lean#L4844) | **Keep the entire tie.** 1/2 ≤ r ≤ 1<br>At half-width one eighth all these ratios maximize the fit when the signs agree. |

### 38. BDDC · A supremum without a maximizing jump

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.distance_square`](../References/Interfaces/DualPrimal.lean#L5376) | **Complete a square.** T D − P = 7u²/273<br>The single-square branch has an explicit upper bound and equality ratio. |
| 2 | [`DualPrimal.distance_arc_bound`](../References/Interfaces/DualPrimal.lean#L5396) | **Compare the two arcs.** r = (4−17a)/(17−4a)<br>Between the excess switches this ratio attains the larger value. |
| 3 | [`DualPrimal.excess_before`](../References/Interfaces/DualPrimal.lean#L5540) | **Include the equal-jump case.** h < 1/17<br>For smaller widths the maximum is attained. At the first excess switch an interval of ratios ties. |
| 4 | [`DualPrimal.sharp_excess`](../References/Interfaces/DualPrimal.lean#L5560) | **Decide attainment.** S = 7/17 for h ≥ 1/17<br>The supremum remains positive on the plateau, although the excess on the axis itself is zero. |

### 39. BDDC · Pointwise and uniform accuracy

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.jump_fold`](../References/Interfaces/DualPrimal.lean#L4185) | **Retain the relative sign.** 8(abs(xy) − xy)<br>Opposite signs increase the denominator at fixed magnitudes. |
| 2 | [`DualPrimal.excess_scaled`](../References/Interfaces/DualPrimal.lean#L5236) | **Subtract on the same ray.** E D = P<br>Off the axes only the two distances to the allowed intervals contribute to the excess numerator. |
| 3 | [`DualPrimal.excess_zero_iff`](../References/Interfaces/DualPrimal.lean#L5272) | **Find the first exact fit.** 4hr ≥ 1<br>The unrestricted minimum is reached when both normalized target entries fit. |
| 4 | [`DualPrimal.pointwise_exact`](../References/Interfaces/DualPrimal.lean#L5616) | **Fix one ray.** h ≥ 1/(4r)<br>Each off-axis ray has a finite threshold. On the axes equality already holds at zero width. |
| 5 | [`DualPrimal.not_uniform`](../References/Interfaces/DualPrimal.lean#L5628) | **Change the ray with the width.** E > 1/3<br>Every finite half-width leaves some positive component ratio with excess above one third. |

### 40. BDDC · Sharp rate near an axis

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.cone_maximum`](../References/Interfaces/DualPrimal.lean#L5689) | **Restrict the ratios.** r ≥ δ > 0<br>For half-width at least one quarter the smallest permitted aligned ratio maximizes the excess. |
| 2 | [`DualPrimal.scaled_identity`](../References/Interfaces/DualPrimal.lean#L5716) | **Resolve the shrinking interval.** t = 4hr<br>On the positive part of the scaled interval only one residual contributes. |
| 3 | [`DualPrimal.profile_identity`](../References/Interfaces/DualPrimal.lean#L5723) | **Subtract the limiting profile.** g = 7(1−t)²/17<br>The scaled discrepancy has an exact rational expression for positive t. |
| 4 | [`DualPrimal.profile_all`](../References/Interfaces/DualPrimal.lean#L5737) | **Include the axis.** g(0) = 0<br>The separate definition at zero preserves the discrepancy identity. |
| 5 | [`DualPrimal.correction_identity`](../References/Interfaces/DualPrimal.lean#L5770) | **Factor the remainder.** 225r + 136r²<br>The correction approaches its limit from below. |
| 6 | [`DualPrimal.correction_uniform`](../References/Interfaces/DualPrimal.lean#L5791) | **Bound the error uniformly.** 1/(500h)<br>This bound applies after multiplying the profile error by the half-width, for h at least one. |
| 7 | [`DualPrimal.sharp_profile_bracket`](../References/Interfaces/DualPrimal.lean#L5844) | **Test one third.** t = 1/3<br>This point gives a lower bound on the scaled supremum within the uniform remainder. |
| 8 | [`DualPrimal.sharp_profile_limit`](../References/Interfaces/DualPrimal.lean#L5859) | **Prove sharpness.** 56/7803<br>The scaled supremum and the test at one third have the same positive limit. |

### 41. BDDC · The peak at finite width

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.peak_cross`](../References/Interfaces/DualPrimal.lean#L5985) | **Cross multiply.** P(u)D(t) − P(t)D(u)<br>With the denominator evaluated at the scaled ratio, the linear term vanishes at a root. |
| 2 | [`DualPrimal.finite_strict_peak`](../References/Interfaces/DualPrimal.lean#L6016) | **Compare all other ratios.** H(t) < H(u) for t ≠ u<br>The remaining coefficient of the squared distance to the root is strictly positive. |
| 3 | [`DualPrimal.finite_peak_characterization`](../References/Interfaces/DualPrimal.lean#L6035) | **Locate the unique maximum.** 0 < u < 1/3<br>A sign change supplies a root. The strict comparison proves global uniqueness. |
| 4 | [`DualPrimal.peak_displacement`](../References/Interfaces/DualPrimal.lean#L6064) | **Resolve the shift.** s = h(1/3 − u)<br>The root equation expresses the scaled displacement as a bounded rational function. |
| 5 | [`DualPrimal.finite_peak_limit`](../References/Interfaces/DualPrimal.lean#L6090) | **Take the first limit.** s → 25/816<br>The peak tends to one third. The scaled displacement has a nonzero limit. |
| 6 | [`DualPrimal.second_shift_limit`](../References/Interfaces/DualPrimal.lean#L6207) | **Take the second limit.** 49771/5992704<br>Subtract the first limit and multiply by the half-width once more. |

### 42. BDDC · Primal stiffness and the fixed operator

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.primal_minimum`](../References/Interfaces/DualPrimal.lean#L6825) | **Eliminate the primal value.** J = 3‖d‖²/16 − (x+y)²/τ<br>Minimize the sum of input energies over both traces with a common primal coordinate. |
| 2 | [`DualPrimal.phase_assembled_criterion`](../References/Interfaces/DualPrimal.lean#L6927) | **Recover the energy test.** Q ≤ cD<br>The minimum is attained for each jump. This gives both directions of the criterion. |
| 3 | [`DualPrimal.phase_spectrum`](../References/Interfaces/DualPrimal.lean#L6955) | **Identify the spectral endpoints.** 1 and mc<br>The assembled operator has a unit mode and its top eigenvalue is the scaled sharp ceiling. |
| 4 | [`DualPrimal.phase_best_spectrum`](../References/Interfaces/DualPrimal.lean#L7347) | **Choose one pair of weights.** u = min(a,z)<br>The equal offsets are the only pair minimizing the top eigenvalue in the box. |
| 5 | [`DualPrimal.phase_physical_extrema`](../References/Interfaces/DualPrimal.lean#L8663) | **Compare the physical values.** τ = 80/3, h ≥ 1/4<br>The largest difference and the largest ratio occur at exactly the same parameters. |

### 43. BDDC · Two sharp comparisons

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.phase_relative`](../References/Interfaces/DualPrimal.lean#L7060) | **Compare two scalar bounds.** 1 + 1/(√p + √(p+1))²<br>The lesser of an increasing and a decreasing bound is largest where they meet. |
| 2 | [`DualPrimal.phase_relative_three`](../References/Interfaces/DualPrimal.lean#L7114) | **Set the base energy to three.** 8 − 4√3<br>The two upper bounds agree at offset 4 − 2√3. |
| 3 | [`DualPrimal.phase_two_sharp_bounds`](../References/Interfaces/DualPrimal.lean#L7290) | **Include the spectral scale.** 5(4 − 2√3)²/12<br>The conversion factor cancels for ratios. Its dependence on the coupling matters for differences. |
| 4 | [`DualPrimal.phase_attained`](../References/Interfaces/DualPrimal.lean#L7336) | **Exhibit equality.** b = 1/4, a ≥ 1<br>Both upper bounds are attained, with fitted value four in normalized units. |

### 44. BDDC · Where fitting stops helping

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.phase_arcs`](../References/Interfaces/DualPrimal.lean#L6481) | **Split the fitted numerator.** r ≤ a or r ≥ a<br>The clipped residual changes formula when the smaller absolute component reaches the scaled half-width. |
| 2 | [`DualPrimal.phase_saturation_upper`](../References/Interfaces/DualPrimal.lean#L6502) | **Check the last switch.** σ = min(4b,1)<br>A comparison with the axis or with the equal jump bounds both arcs. |
| 3 | [`DualPrimal.phase_saturation_iff`](../References/Interfaces/DualPrimal.lean#L6520) | **Exclude every smaller box.** V = M iff a ≥ σ<br>Below the threshold an interior test or the equal jump exceeds the limiting floor. |
| 4 | [`DualPrimal.phase_gap_peak`](../References/Interfaces/DualPrimal.lean#L8647) | **Locate the maximum gap.** 4 + z² − M<br>On the open branch the fixed optimum stops changing first. The difference peaks at saturation. |

### 45. BDDC · No continuous worst direction

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.phase_path_signs`](../References/Interfaces/DualPrimal.lean#L7380) | **Prescribe a ratio.** 0 < r < a < 1<br>Solve the stationary equation for the coupling and check the two strict inequalities. |
| 2 | [`DualPrimal.phase_fan`](../References/Interfaces/DualPrimal.lean#L7416) | **Certify the unique maximum.** b = bᵣ(a)<br>Every point of the path has the same unique maximizing ratio. |
| 3 | [`DualPrimal.phase_selection_limit`](../References/Interfaces/DualPrimal.lean#L7457) | **Pass to the common tie.** (b,a) → (1/4,1)<br>Continuity forces the selected ratio at the tie to equal the prescribed one. |
| 4 | [`DualPrimal.phase_no_continuous_selection`](../References/Interfaces/DualPrimal.lean#L7476) | **Compare two paths.** 1/3 ≠ 2/3<br>Two paths force incompatible limits for any selection of maximizing ratios. |

### 46. BDDC · Limit at fixed coupling

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.phase_contact`](../References/Interfaces/DualPrimal.lean#L6635) | **Certify the inner maximum.** K(r−x)²<br>An exact square on the first arc and a strict comparison on the second isolate the maximizing ratio. |
| 2 | [`DualPrimal.phase_mid_solution`](../References/Interfaces/DualPrimal.lean#L6699) | **Choose the larger root.** H(x) = 0<br>The fitted value satisfies a quadratic with a positive derivative at the chosen root. |
| 3 | [`DualPrimal.phase_rate_balance`](../References/Interfaces/DualPrimal.lean#L7508) | **Separate the approach rate.** w(1−r²) = r(1−br)<br>The same equation includes the saturated axis when the positive part vanishes. |
| 4 | [`DualPrimal.phase_rate_formula`](../References/Interfaces/DualPrimal.lean#L7525) | **Resolve the ratio.** r = 2w/(1+√(1+4w(w−b)))<br>Rationalization gives the root without dividing by a vanishing quadratic coefficient. |
| 5 | [`DualPrimal.phase_finite_rate_limit`](../References/Interfaces/DualPrimal.lean#L7566) | **Pass to a finite rate.** b → 1/4<br>Continuity gives the limiting ratio from the limiting scaled rate. |
| 6 | [`DualPrimal.phase_quarter_limit`](../References/Interfaces/DualPrimal.lean#L7592) | **Hold b at one quarter.** √6 − 2<br>The rate tends to one half when the half-width approaches one quarter from below. |

### 47. BDDC · One jump or two

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.phase_mixed_excess`](../References/Interfaces/DualPrimal.lean#L7694) | **Complete the mean energy.** X = (1,z;z,1)/(2−2bz)<br>At the proposed second moment the excess is proportional to a sum of two squares. |
| 2 | [`DualPrimal.phase_mixed_iff`](../References/Interfaces/DualPrimal.lean#L7705) | **Identify the unique moment.** zu = w = zv<br>Interior optimality fixes both diagonal entries and the off-diagonal entry. |
| 3 | [`DualPrimal.phase_mixed_rank`](../References/Interfaces/DualPrimal.lean#L7740) | **Determine the determinant.** w² < uv<br>The strict gap forces a positive determinant. |
| 4 | [`DualPrimal.phase_mixed_all_rank_two`](../References/Interfaces/DualPrimal.lean#L8047) | **Characterize the gap.** V < C<br>Exactly in the strict region every optimal moment needs two independent jumps. |

### 48. BDDC · The cost of a mixed test

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.reference_pair_coefficients`](../References/Interfaces/DualPrimal.lean#L8213) | **Normalize each test.** p and 1−p<br>The aligned and opposite jumps have different minimum input energies. |
| 2 | [`DualPrimal.reference_envelope_square`](../References/Interfaces/DualPrimal.lean#L8230) | **Complete both squares.** s = t = (34p−13)/(13+8p)<br>One pair of offsets must serve both jumps. |
| 3 | [`DualPrimal.reference_pair_optimum`](../References/Interfaces/DualPrimal.lean#L8241) | **Minimize at fixed probability.** E(p)<br>The minimizing pair is feasible and unique, including the two endpoints. |
| 4 | [`DualPrimal.reference_pair_maximin`](../References/Interfaces/DualPrimal.lean#L8286) | **Maximize over probabilities.** 7/4 at p = 13/20<br>This mixture recovers the best fixed value. |

### 49. BDDC · Sharp linear growth

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.growth_parameters`](../References/Interfaces/DualPrimal.lean#L8421) | **Bound the tangent direction.** 0 < L < 2z<br>The second component of the trial direction has absolute value less than one. |
| 2 | [`DualPrimal.growth_square`](../References/Interfaces/DualPrimal.lean#L8496) | **Factor the linear residual.** −(2z+L)d(x−zy)²<br>Removing the proposed slope leaves a nonpositive first-order term. |
| 3 | [`DualPrimal.growth_ray`](../References/Interfaces/DualPrimal.lean#L8508) | **Construct a trial displacement.** s = z−d, t = z+ed<br>The quadratic remainder gives a uniform upper estimate along the trial path. |
| 4 | [`DualPrimal.growth_spectral_sharp`](../References/Interfaces/DualPrimal.lean#L8539) | **Exclude a larger slope.** S = (1+b)L/3<br>Every larger slope fails at a sufficiently small positive distance. |
| 5 | [`DualPrimal.growth_reference`](../References/Interfaces/DualPrimal.lean#L8582) | **Evaluate the reference pair.** S = 7/23<br>The distance is measured in scaled offsets, four times the weight displacement. |

### 50. BDDC · Finite contact with a quadratic bound

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.growth_step_square`](../References/Interfaces/DualPrimal.lean#L8992) | **Identify the equality direction.** x = zy<br>At the prescribed step the slack is a positive multiple of a single square when the tilt is negative. |
| 2 | [`DualPrimal.growth_step_optimal`](../References/Interfaces/DualPrimal.lean#L9008) | **Attain the spectral ceiling.** d = −eΔ/(z(1−bz))<br>The test with zero slack realizes the new largest quotient. |
| 3 | [`DualPrimal.growth_curvature_sharp`](../References/Interfaces/DualPrimal.lean#L9053) | **Fix the linear term.** T = mz²/Δ<br>A positive step with equality excludes every larger quadratic coefficient. |
| 4 | [`DualPrimal.growth_curvature_anchor`](../References/Interfaces/DualPrimal.lean#L9091) | **Recover the exact spectrum.** 65/32 at d = 7/24<br>The increase in the top eigenvalue is 91/864. |

### 51. BDDC · Quadratic growth at positive tilt

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.reference_curvature_test`](../References/Interfaces/DualPrimal.lean#L9122) | **Move the test direction.** x = 1/2 + 7d/23<br>The error separates into a square and a positive cubic remainder. |
| 2 | [`DualPrimal.reference_curvature_component`](../References/Interfaces/DualPrimal.lean#L9129) | **Control one coordinate.** q = 12325/36501<br>An axis test covers a positive change and a moving test covers a negative change. |
| 3 | [`DualPrimal.reference_curvature_lower`](../References/Interfaces/DualPrimal.lean#L9146) | **Select the larger change.** d = max(\|s−1/2\|, \|t−1/2\|)<br>The estimate is symmetric in the two coordinate offsets. |
| 4 | [`DualPrimal.reference_curvature_spectrum`](../References/Interfaces/DualPrimal.lean#L9179) | **Return to physical units.** T = 5075/36501<br>At every positive distance the largest eigenvalue strictly exceeds the quadratic bound. |
| 5 | [`DualPrimal.reference_curvature_sharp`](../References/Interfaces/DualPrimal.lean#L9189) | **Prove the largest coefficient.** a > 1/2<br>Arbitrarily small admissible steps on the tangent ray exclude any larger coefficient. |

### 52. Matrix approximation · Fitting a real direction

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.reflection_scalar_fit`](../References/Interfaces/DualPrimal.lean#L9319) | **Interpolate the input.** s = x²−y², t = 2xy<br>A symmetric traceless map fixes the chosen real unit vector. |
| 2 | [`DualPrimal.reflection_per_jump`](../References/Interfaces/DualPrimal.lean#L9327) | **Minimize the Euclidean residual.** min = 0<br>The map can be chosen separately for each input. |
| 3 | [`DualPrimal.reflection_minimax_gap`](../References/Interfaces/DualPrimal.lean#L9398) | **Compare the two orders.** 0 < 1<br>Fixing one map before taking the worst residual gives one instead. |

### 53. Matrix approximation · A common real operator

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.reflection_axis_mean`](../References/Interfaces/DualPrimal.lean#L9346) | **Average the squared residuals.** 1 + s² + t²<br>Two coordinate directions test the same real symmetric map. |
| 2 | [`DualPrimal.reflection_fixed_floor`](../References/Interfaces/DualPrimal.lean#L9354) | **Bound the worst direction.** max ≥ 1<br>Only the zero map can attain the lower bound. |
| 3 | [`DualPrimal.reflection_minimax_gap`](../References/Interfaces/DualPrimal.lean#L9398) | **Attain both extrema.** max min = 0, min max = 1<br>The target identity lies outside the two-dimensional approximation space. |

### 54. Matrix approximation · Insufficient test blocks

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.trace_annihilator`](../References/Interfaces/DualPrimal.lean#L9432) | **Choose a common normal.** R = n vvᵀ / ‖v‖²<br>A nonzero kernel vector gives a symmetric residual of trace n that annihilates all inputs. |
| 2 | [`DualPrimal.trace_fewer`](../References/Interfaces/DualPrimal.lean#L9495) | **Fit fewer than n vectors.** 1 ≤ r < n<br>Every test permits a fit with zero squared loss. |
| 3 | [`DualPrimal.trace_two_blocks`](../References/Interfaces/DualPrimal.lean#L9524) | **Test two copies in dimension three.** 0 < 1<br>The fitted loss vanishes, although the optimal fixed ceiling is one. |

### 55. Matrix approximation · Full coordinate test

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.trace_diagonal`](../References/Interfaces/DualPrimal.lean#L9464) | **Sum the diagonal squares.** ‖R‖²F ≥ n<br>The trace constraint gives a lower bound on the sum of all squared entries. |
| 2 | [`DualPrimal.trace_full`](../References/Interfaces/DualPrimal.lean#L9505) | **Normalize the coordinate vectors.** r = n<br>The coordinate test forces unit loss and the identity residual attains it. |
| 3 | [`DualPrimal.trace_two_blocks`](../References/Interfaces/DualPrimal.lean#L9524) | **Compare two and three tests.** n = 3<br>The third independent block detects the gap missed by every pair. |

### 56. Probe design · Worst fitted loss

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.moment_scaled_gap`](../References/Interfaces/DualPrimal.lean#L9704) | **Separate the excess loss.** R₀ = nS / tr S<br>If SQ = cI and tr S is positive, the gap equals the loss of R − R₀. |
| 2 | [`DualPrimal.moment_scaled_minimum`](../References/Interfaces/DualPrimal.lean#L9712) | **Fit one symmetric residual.** min = n²c / tr S<br>For symmetric S the normalized fit has trace n and attains the minimum. |
| 3 | [`DualPrimal.attenuation_value`](../References/Interfaces/DualPrimal.lean#L9924) | **Attenuate one probe.** Qⱼ = Q − wⱼwⱼᵀ/sⱼ<br>Starting with invertible Q, the scaled equation also covers a singular damaged moment. |
| 4 | [`DualPrimal.attenuation_criterion`](../References/Interfaces/DualPrimal.lean#L9970) | **Test every loss scenario.** bⱼ ≤ (n²/g − tr H)(sⱼ − aⱼ)<br>For H = Q⁻¹, aⱼ is the leverage and bⱼ the squared norm of Hwⱼ. The target g is positive. |
| 5 | [`DualPrimal.probe_stability`](../References/Interfaces/DualPrimal.lean#L10080) | **Measure the slack.** ∑ ‖yⱼHwⱼ − S wⱼ‖² ≤ n²/g − S²<br>Here S is the scalar nM − ∑(M − yⱼ) for admissible weights and unit total probe energy. |
| 6 | [`DualPrimal.probe_bound`](../References/Interfaces/DualPrimal.lean#L10101) | **Bound the guaranteed score.** g ≤ n²/S²<br>A positive admissible S bounds the worst fitted loss for every design. |

### 57. Probe design · Realizing the optimal frame

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.frame_boundary_orthogonal`](../References/Interfaces/DualPrimal.lean#L10930) | **Find an orthogonal pair.** vⱼᵀvₖ = 0<br>In a Parseval frame a vector of squared norm one is orthogonal to all the others. |
| 2 | [`DualPrimal.frame_mix_restore`](../References/Interfaces/DualPrimal.lean#L10984) | **Rotate two vectors.** ℓⱼ + ℓₖ = tⱼ + tₖ<br>A plane rotation restores both prescribed energies while preserving the identity moment. |
| 3 | [`DualPrimal.frame_realization`](../References/Interfaces/DualPrimal.lean#L11013) | **Prescribe every squared norm.** 0 ≤ ℓⱼ ≤ 1,  ∑ ℓⱼ = n<br>Induction on the number of fractional entries constructs a real Parseval frame. |
| 4 | [`DualPrimal.reserve_optimum`](../References/Interfaces/DualPrimal.lean#L12635) | **Scale the frame.** G = n²/S²<br>Scaling by a reserve profile attains this score with S = nM − ∑(M − yⱼ). |
| 5 | [`DualPrimal.design_quad_exact`](../References/Interfaces/DualPrimal.lean#L12676) | **Evaluate five probes.** G = 400/529 for x ≥ 23/12<br>The strengths are (x, 11/6, 22/15, 1, 1), with x ≥ 11/6. The second branch is constant. |

### 58. Probe design · The weakest direction

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.floor_frame_gap`](../References/Interfaces/DualPrimal.lean#L11417) | **Subtract the damaged contribution.** Pₖ(x) = d‖x‖² + dRₖ(x)<br>The scaled Parseval construction expresses the remaining sample power as a floor plus a remainder. |
| 2 | [`DualPrimal.floor_frame_safe`](../References/Interfaces/DualPrimal.lean#L11429) | **Protect every direction.** Pₖ(x) ≥ d‖x‖²<br>The remainder is nonnegative for each attenuated probe k and every input x. |
| 3 | [`DualPrimal.floor_attains`](../References/Interfaces/DualPrimal.lean#L11450) | **Set the total energy to one.** C = ∑ sⱼℓⱼ/(sⱼ − ℓⱼ)<br>With q > 1, ℓⱼ = min(1, sⱼ/q) and ∑ ℓⱼ = n, the construction attains d = 1/C. |
| 4 | [`DualPrimal.floor_optimum`](../References/Interfaces/DualPrimal.lean#L12688) | **Match the upper bound.** d = 1/C<br>No unit-energy probe family guarantees a greater minimum squared gain. |
| 5 | [`DualPrimal.common_levels_optima`](../References/Interfaces/DualPrimal.lean#L12748) | **Compare both criteria.** pⱼ(A) = pⱼ(E) for every j<br>When positive scores are feasible, a common optimum exists exactly when the two energy profiles agree. |

### 59. Probe design · Planar tradeoff

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.frontier_direction`](../References/Interfaces/DualPrimal.lean#L12863) | **Test the dual probe.** d bⱼ ≤ aⱼ − aⱼ²/sⱼ<br>The directional floor limits the squared dual norm bⱼ in terms of the leverage aⱼ. |
| 2 | [`DualPrimal.frontier_upper`](../References/Interfaces/DualPrimal.lean#L12888) | **Bound the trace score.** G ≤ 36p(1−p)/(9+7p)<br>For strengths (x, 9/7, 1), compare all designs at the floor prescribed by an admissible share p. |
| 3 | [`DualPrimal.frontier_exact`](../References/Interfaces/DualPrimal.lean#L12918) | **Attain the bound on two axes.** d = min((1−1/x)p, 9(1−p)/16)<br>The first probe receives energy p. Both remaining probes lie on the other axis and split the balance 9 to 7. |
| 4 | [`DualPrimal.frontier_constrained`](../References/Interfaces/DualPrimal.lean#L13053) | **Impose the required gain.** d ≤ 9(x−1)/(25x−16)<br>For x ≥ 16/7, projecting the trace-optimal share onto the feasible interval gives the optimal score. |
| 5 | [`DualPrimal.frontier_examples`](../References/Interfaces/DualPrimal.lean#L13139) | **Compare the endpoints at x = 3.** 36/49 → 216/295<br>Raising the squared gain from 2/7 to 18/59 reduces the trace score by a fraction 1/295. |

### 60. Probe design · Scalar reduction

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.mix_moment_bound`](../References/Interfaces/DualPrimal.lean#L13350) | **Mix the row moments.** (∑ wa)² ≤ (∑ wb)(∑ wp)<br>Cauchy–Schwarz preserves a² ≤ bp under a common nonnegative combination. |
| 2 | [`DualPrimal.mix_admissible`](../References/Interfaces/DualPrimal.lean#L13371) | **Preserve both targets.** d b ≤ a − a²/s<br>A balanced redistribution preserves both the directional and trace inequalities. |
| 3 | [`DualPrimal.joint_necessary`](../References/Interfaces/DualPrimal.lean#L13714) | **Extract positive scales.** ∑ ℓᵢxᵢ = 1<br>A feasible positive trace score yields scales with a common value on rows where ℓᵢ < 1. |
| 4 | [`DualPrimal.joint_profile_iff`](../References/Interfaces/DualPrimal.lean#L13745) | **Recover actual probes.** wᵢ = √xᵢ vᵢ<br>Scaling a Parseval frame gives the converse and realizes both guarantees in the same family. |
| 5 | [`DualPrimal.joint_scalar_iff`](../References/Interfaces/DualPrimal.lean#L14116) | **Introduce the surcharge.** ∑ ℓᵢ/xᵢ + t ≤ n²/g<br>Write hᵢ = ℓᵢ/(sᵢ − ℓᵢ). The surcharge t must dominate hᵢ/xᵢ on every row. |
| 6 | [`DualPrimal.joint_one_parameter`](../References/Interfaces/DualPrimal.lean#L14130) | **Clip at fixed surcharge.** xᵢ = max(u, hᵢ/t, d(1+hᵢ))<br>For each feasible t the level u enforces the total energy constraint. |

### 61. Probe design · Three unequal losses

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.scalar_certificate_minimal`](../References/Interfaces/DualPrimal.lean#L13829) | **Minimize the reciprocal cost.** L = ∑ ℓᵢ/xᵢ + t<br>A certificate bounds the price of every feasible competitor at the same floor. |
| 2 | [`DualPrimal.joint_certificate`](../References/Interfaces/DualPrimal.lean#L14170) | **Convert cost to score.** G = n²/L<br>A minimizing allocation yields the largest guaranteed trace score. |
| 3 | [`DualPrimal.triple_optimum`](../References/Interfaces/DualPrimal.lean#L14456) | **Use three orthogonal probes.** G = 9/(1/a + 1/b + 100/(9c))<br>For strengths (2, 103/91, 100/91), the third scenario attains the worst score. |
| 4 | [`DualPrimal.triple_shared`](../References/Interfaces/DualPrimal.lean#L14481) | **Keep two scenarios tied.** 6/17 ≤ p ≤ 15/41<br>Here p = 103d/12. The second squared length is p and the third is 4p/3. |
| 5 | [`DualPrimal.triple_frontier`](../References/Interfaces/DualPrimal.lean#L14527) | **Join the four branches.** 0 ≤ d ≤ 36/781<br>The four formulas give the optimal trace score over the full range of feasible nonnegative floors. |

### 62. Probe design · All maximizing families

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.scalar_certificate_bound`](../References/Interfaces/DualPrimal.lean#L13790) | **Retain the reciprocal remainder.** L(x,t) + R(x,z) ≤ L(z,v)<br>A weighted sum of squares measures the cost of changing the scales from x to z. |
| 2 | [`DualPrimal.scalar_certificate_gap`](../References/Interfaces/DualPrimal.lean#L13819) | **Control each deviation.** R(x,z) ≥ 0<br>Positive row weights and nonnegative penalties make every term nonnegative. |
| 3 | [`DualPrimal.scalar_certificate_unique`](../References/Interfaces/DualPrimal.lean#L13837) | **Identify equal costs.** z = x,  v = t<br>Equality fixes the minimizing scales and the surcharge. |
| 4 | [`DualPrimal.joint_row_equality`](../References/Interfaces/DualPrimal.lean#L15214) | **Recover both row moments.** pⱼ = ℓⱼxⱼ,  bⱼ = ℓⱼ/xⱼ<br>At the certified price the row energies and squared dual norms are determined. |
| 5 | [`DualPrimal.joint_rigidity`](../References/Interfaces/DualPrimal.lean#L15358) | **Return to the original probes.** wⱼᵀQ⁻¹wⱼ = ℓⱼ<br>Every maximizing family has the prescribed leverage and energy in each row. |
| 6 | [`DualPrimal.joint_all_designs`](../References/Interfaces/DualPrimal.lean#L15451) | **Describe the remaining freedom.** wⱼ = √xⱼ vⱼ,  ‖vⱼ‖² = ℓⱼ<br>The maximizers are exactly the prescribed scalings of real Parseval frames with these squared norms. |

### 63. Probe design · Supporting slopes and corners

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.price_perspective`](../References/Interfaces/DualPrimal.lean#L16474) | **Vary the energy budget.** B = ∑ ℓᵢzᵢ<br>Normalizing by B changes the required floor from d to d/B in the supporting inequality. |
| 2 | [`DualPrimal.price_variation`](../References/Interfaces/DualPrimal.lean#L16541) | **Take a one-sided variation.** μ = (G − dβ)L²/n²<br>A supporting slope β at score G = n²/L determines the multiplier μ for the energy budget. |
| 3 | [`DualPrimal.tangent_certificate`](../References/Interfaces/DualPrimal.lean#L16909) | **Recover the row multipliers.** ∑ ℓᵢγᵢ = 1<br>Testing individual coordinates and the surcharge reconstructs a certificate for the given slope. |
| 4 | [`DualPrimal.joint_corner_iff`](../References/Interfaces/DualPrimal.lean#L16931) | **Locate possible corners.** k < max hᵢ<br>Two distinct supporting slopes at an interior floor require an attained nonmaximal weight k. |
| 5 | [`DualPrimal.joint_corner_finite_test`](../References/Interfaces/DualPrimal.lean#L16989) | **Test the strict tail.** θ² ∑ ℓᵢhᵢ < 1 + ∑ ℓᵢ/hᵢ<br>Both sums use hᵢ > k. Set θ = (1 + 1/k)/(1 + min hᵢ). Equality fails the corner test. |
| 6 | [`DualPrimal.joint_corner_terminal`](../References/Interfaces/DualPrimal.lean#L17005) | **Order the passing weights.** k < l < max hᵢ<br>If k passes, every larger attained weight below the maximum also gives a corner. |

### 64. Probe design · Sharp count at fixed redundancy

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.joint_corner_locations`](../References/Interfaces/DualPrimal.lean#L16954) | **Index corners by weights.** 1/d = ∑ ℓᵢ max(1+hᵢ, (1+1/k)hᵢ)<br>Every interior corner arises from an attained weight k below the maximum. |
| 2 | [`DualPrimal.joint_corner_bound`](../References/Interfaces/DualPrimal.lean#L16960) | **Count distinct levels.** number of corners ≤ n − 1<br>Each row below the maximum uses one unit of leverage, leaving positive leverage at the maximum. |
| 3 | [`DualPrimal.joint_corner_dimension`](../References/Interfaces/DualPrimal.lean#L16972) | **Include rank loss.** n ≥ 1,  r ≥ 1<br>The bound also holds when no positive floor can be guaranteed. |
| 4 | [`DualPrimal.redundant_explicit`](../References/Interfaces/DualPrimal.lean#L17490) | **Split the largest weight.** n = m + 1,  r = m + p<br>The p equal tail rows share one unit of leverage. The m smaller weights yield m distinct corners. |
| 5 | [`DualPrimal.joint_corner_sharp_redundant`](../References/Interfaces/DualPrimal.lean#L17517) | **Attain the count at fixed r.** r ≥ n,  sᵢ > 1<br>For every such pair of dimensions, partial attenuation alone can produce exactly n − 1 interior corners. |

### 65. Interface iteration · Sharp gain bound

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.step_rank_action`](../References/Interfaces/DualPrimal.lean#L17682) | **Choose a rank-one discrepancy.** A = cxxᵀ/‖x‖²<br>For a nonzero direction x the discrepancy acts by c along x and vanishes on its orthogonal complement. |
| 2 | [`DualPrimal.step_rank_loss`](../References/Interfaces/DualPrimal.lean#L17688) | **Measure the discrepancy.** ‖AW‖²F = c²‖Wᵀx‖²/‖x‖²<br>A weakly sampled direction permits a large discrepancy at a fixed probe error. |
| 3 | [`DualPrimal.step_reverse`](../References/Interfaces/DualPrimal.lean#L17715) | **Force a directional floor.** d = (ηε/τ)²<br>A uniform step bound of ρ + τ requires at least this squared gain for every single loss. |
| 4 | [`DualPrimal.step_bound_iff`](../References/Interfaces/DualPrimal.lean#L17744) | **Prove the converse.** ‖T + MA‖ ≤ ρ + τ<br>With ‖T‖ ≤ ρ and ‖M‖ ≤ η, the floor suffices for each allowed loss pattern under its own error budget ε. |
| 5 | [`DualPrimal.step_six_iff`](../References/Interfaces/DualPrimal.lean#L17761) | **Optimize six probes.** τ ≥ √165 ε/4<br>For sᵢ = 1 + 1/hᵢ with hᵢ from 24 to 29, ρ = 1/2 and η = 1/4, this condition exactly characterizes feasibility. |

### 66. Interface iteration · Reciprocal reactions

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.step_polarization`](../References/Interfaces/DualPrimal.lean#L17907) | **Polarize the work bounds.** 2⟨x, By⟩ ≤ g(‖x‖² + ‖y‖²)<br>Apply the upper and lower quadratic bounds at x + y and x − y. Reciprocity equates the two cross terms. |
| 2 | [`DualPrimal.step_reciprocal_gain`](../References/Interfaces/DualPrimal.lean#L17922) | **Control the norm.** ‖Bx‖² ≤ g²‖x‖²<br>For g positive use the pair Bx and gx. When g vanishes the same inequality forces Bx to vanish. |
| 3 | [`DualPrimal.passive_gain_upper`](../References/Interfaces/DualPrimal.lean#L17984) | **Bound the measured step.** g = max(ρ + η min(c, κ), ηc − ρ)<br>For B = ρI + ηA with η ≥ 0 set c = ε/√d at floor d > 0. Symmetry and nonnegative work of κI − A cap the upper endpoint. |
| 4 | [`DualPrimal.passive_minimax`](../References/Interfaces/DualPrimal.lean#L18087) | **Match the lower bound.** c²d = ε²<br>If d is the largest positive directional floor, no probe family of unit total energy improves this gain bound. |
| 5 | [`DualPrimal.passive_rate_minimax`](../References/Interfaces/DualPrimal.lean#L18417) | **Vary the Richardson weight.** g = max(1 − ωm, ωL − 1)<br>For the six probes take c = √165 ε > 0, m = 2 − min(c, 1) and L = 2 + c. Each ω ≥ 0 gives a sharp bound. |

### 67. Interface iteration · A jump in the best trace score

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.passive_six_formula`](../References/Interfaces/DualPrimal.lean#L18146) | **Identify the constant branch.** g = 3/4 for 1 ≤ c ≤ 5<br>At weight 1/4 the six-probe gain increases up to c = 1 and resumes increasing above c = 5. |
| 2 | [`DualPrimal.passive_six_radius`](../References/Interfaces/DualPrimal.lean#L18187) | **Find the largest admissible radius.** r = 5 for 1 ≤ c ≤ 5<br>On the constant branch the same gain permits radius 5. Elsewhere the largest radius is c. |
| 3 | [`DualPrimal.passive_six_design`](../References/Interfaces/DualPrimal.lean#L18215) | **Test each design.** d = c²/(165r²)<br>For c positive, a design meets the optimal gain bound exactly when every single loss preserves this directional floor. |
| 4 | [`DualPrimal.passive_trace_reduction`](../References/Interfaces/DualPrimal.lean#L18225) | **Impose that floor.** d = c²/4125 for 1 ≤ c ≤ 5<br>The remaining trace scores are precisely the feasible scores of the joint design problem at d. |
| 5 | [`DualPrimal.passive_trace_outside`](../References/Interfaces/DualPrimal.lean#L18272) | **Approach from the left.** G = 17100720/92932807<br>For 0 < c < 1 the required floor is 1/165. This fixes the maximum trace score. |
| 6 | [`DualPrimal.passive_trace_jump`](../References/Interfaces/DualPrimal.lean#L18283) | **Evaluate the threshold.** G(1) = 171007200/927004397<br>At c = 1 the required floor drops to 1/4125. The best trace score strictly increases. |
| 7 | [`DualPrimal.passive_trace_discontinuous`](../References/Interfaces/DualPrimal.lean#L18292) | **Compare with the left limit.** G(1⁻) < G(1)<br>Every function giving the best trace score at each positive c is discontinuous at one. |

### 68. Interface iteration · Five corners on the plateau

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.passive_plateau`](../References/Interfaces/DualPrimal.lean#L18330) | **Rescale the squared radius.** z = c²/25,  d = z/165<br>For 1/25 ≤ z ≤ 1, the constant gain leaves the trace score free to vary along the joint frontier. |
| 2 | [`DualPrimal.passive_support_extend`](../References/Interfaces/DualPrimal.lean#L18347) | **Extend a supporting line.** m → 165m<br>At an interior z, a supporting slope m for the restricted trace score gives slope 165m over the full range of floors. |
| 3 | [`DualPrimal.passive_corner_transfer`](../References/Interfaces/DualPrimal.lean#L18377) | **Transfer distinct slopes.** 1/25 < z < 1<br>The inverse slope transformation preserves distinctness. A corner occurs exactly when d is a corner of the joint frontier. |
| 4 | [`DualPrimal.passive_five_corners`](../References/Interfaces/DualPrimal.lean#L18391) | **Count the interior corners.** 264/265 ≤ z ≤ 4620/4621<br>There are exactly five corners of the best trace score in the squared radius variable. Both displayed endpoints are attained. |

### 69. Interface iteration · A nonsymmetric shear

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.shear_action`](../References/Interfaces/DualPrimal.lean#L18472) | **Move the first coordinate.** Ax = (9/5)x₁e₂<br>In six dimensions the discrepancy maps the first coordinate into the second. The trial reaction I − A has positive work but lacks reciprocity. |
| 2 | [`DualPrimal.shear_loss`](../References/Interfaces/DualPrimal.lean#L18496) | **Measure the shear.** ‖AW‖²F = (9/5)²‖Wᵀe₁‖²<br>Only the sampled power in the first coordinate contributes to the measured squared loss. |
| 3 | [`DualPrimal.shear_counterexample`](../References/Interfaces/DualPrimal.lean#L18505) | **Test a mixed direction.** 74/125 > 9/16<br>With the first probe weakened, the squared gain at weight 1/4 on 2e₁ + e₂ exceeds the reciprocal bound for c = 9/5. |

### 70. Nested solves · Cancellation of constant errors

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.nested_path_exact`](../References/Interfaces/DualPrimal.lean#L18616) | **Solve the perturbed recurrence.** xₖ₊₁ = −xₖ/4 − a/2 + b<br>The inner map halves its input and the outer map multiplies by −1/2. With constant errors a and b the limit is (4b − 2a)/5. |
| 2 | [`DualPrimal.nested_exact_bias`](../References/Interfaces/DualPrimal.lean#L18632) | **Characterize exact limits.** xₖ → 0  ⇔  b = a/2<br>Every initial value leads to the unperturbed fixed point precisely when the two contributions cancel. |
| 3 | [`DualPrimal.nested_counterexample`](../References/Interfaces/DualPrimal.lean#L18643) | **Keep both errors positive.** a = 1,  b = 1/2<br>Neither perturbation decays, yet the perturbed orbit agrees with the exact orbit from the same initial value. |

### 71. Nested solves · Reversing the outer error

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.nested_defect_limit`](../References/Interfaces/DualPrimal.lean#L18542) | **Take the signed difference.** eₖ = xₖ₊₁ − S(F(xₖ))<br>For continuous maps and a convergent orbit with limit z, the combined defect tends to z − S(F(z)). |
| 2 | [`DualPrimal.nested_limit_iff`](../References/Interfaces/DualPrimal.lean#L18553) | **Identify the fixed point.** z = u  ⇔  eₖ → 0<br>If the Lipschitz constants have product below one and u is a fixed point, the defect determines whether the limit is exact. |
| 3 | [`DualPrimal.nested_pair_iff`](../References/Interfaces/DualPrimal.lean#L18733) | **Compare two convergent orbits.** (aₖ, bₖ) and (aₖ, −bₖ)<br>Assume S has a Lipschitz inverse on its range. Both limits equal u exactly when the shared inner error and the outer error tend to zero. |

### 72. Planar reactions · Nonreciprocal step

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.polar_unit_pair`](../References/Interfaces/DualPrimal.lean#L18985) | **Normalize a direction.** x² + y² = 1,  bx = ay<br>Divide (a, b) by its length. A positive first component gives a unit vector with x positive. |
| 2 | [`DualPrimal.polar_attained_gain`](../References/Interfaces/DualPrimal.lean#L18992) | **Align the two contributions.** t + q = 4<br>For positive z, w, q and t, normalize (qz + tw, q(2 + u) − tv). The two terms in (2I + A)(x, y) align and their lengths add to four. |
| 3 | [`DualPrimal.polar_attain`](../References/Interfaces/DualPrimal.lean#L19015) | **Construct the discrepancy.** a = 2 + 4/(2 + r)<br>For 0 ≤ r ≤ 2 take p = (a + r)/2 and q = (a − r)/2. The trial reaction has nonnegative work. The step preserves the norm of the chosen input at cost a² + gr². |
| 4 | [`DualPrimal.polar_threshold`](../References/Interfaces/DualPrimal.lean#L19069) | **Locate the failure threshold.** B ≥ (2 + 4/(2 + r))² + gr²<br>For g ≥ 1 choose the root in [0, 2]. An admissible step can reach unit gain exactly when its squared measurement budget B meets this threshold. |
| 5 | [`DualPrimal.polar_critical`](../References/Interfaces/DualPrimal.lean#L19082) | **Determine the critical root.** gr(2 + r)³ = 8(r + 4)<br>There is a unique nonnegative root. For every budget below the critical cost all admissible planar steps are strict Euclidean contractions. |

### 73. Planar reactions · Lower bound from work

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.polar_dot`](../References/Interfaces/DualPrimal.lean#L18894) | **Bound a cross term.** ac + bd ≤ pq<br>For vectors (a, b) and (c, d) of lengths p and q, subtracting (ac + bd)² from p²q² gives (ad − bc)². |
| 2 | [`DualPrimal.polar_shift`](../References/Interfaces/DualPrimal.lean#L18902) | **Split the shifted action.** 4 ≤ t + q<br>A unit input with gain at least one for (2I + A)/4 gives this inequality for the lengths t = ‖(2 + u, z)‖ and q = ‖(v, w)‖. |
| 3 | [`DualPrimal.polar_ge_two`](../References/Interfaces/DualPrimal.lean#L18921) | **Remove the scalar shift.** 2 ≤ p + q<br>With p = ‖(u, z)‖ the shifted length t is at most 2 + p. The discrepancy must therefore contribute at least two. |
| 4 | [`DualPrimal.polar_cap`](../References/Interfaces/DualPrimal.lean#L18932) | **Impose nonnegative work.** (2 + b)a ≥ 8 + 2b<br>Write a = p + q and b = \|p − q\|. The work bound u + q ≤ 1 restricts these lengths whenever a unit input fails to contract. |
| 5 | [`DualPrimal.polar_threshold`](../References/Interfaces/DualPrimal.lean#L19069) | **Bound the measured cost.** B ≥ a² + gb² ≥ (2 + 4/(2 + r))² + gr²<br>For g ≥ 1 the weighted column cost dominates a² + gb². A tangent at the positive root r gives the second inequality. A constructed step attains equality. |

### 74. Planar reactions · Spectral stability

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.spectral_crossing`](../References/Interfaces/DualPrimal.lean#L19107) | **Locate a failing root.** det((2t+2)I + A) ≤ 0 or det(tI + A) ≥ (t+2)²<br>A real root cannot exit on the positive side. A conjugate pair reaches the circle when the product of the scaled roots reaches the squared radius. |
| 2 | [`DualPrimal.spectral_budget`](../References/Interfaces/DualPrimal.lean#L19193) | **Bound the squared cost.** B ≥ min{(2t+2)², (2t+4)(1+g)}<br>Split the discrepancy into two planar parts. The work constraint and the column estimate give a lower bound for each kind of failure. |
| 3 | [`DualPrimal.spectral_critical`](../References/Interfaces/DualPrimal.lean#L19223) | **Attain both branches.** t ≥ 0,  g ≥ 1<br>The diagonal example gives eigenvalue −1. A second example is a rotation. The cheaper of these two matrices realizes the lower bound. |
| 4 | [`DualPrimal.spectral_relaxation`](../References/Interfaces/DualPrimal.lean#L19235) | **Choose the relaxation.** ω(c+2) < 2,  ωc² < 2(1+g)<br>For 0 < ω ≤ 1/2 and squared budget c², these strict inequalities are necessary and sufficient to keep the spectral radius below one for every admissible fixed matrix. |

### 75. Planar reactions · Single-step gain

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.general_shift`](../References/Interfaces/DualPrimal.lean#L19274) | **Resolve a unit displacement.** t + 2 ≤ r + q<br>For a failing unit direction, the lengths of the two components after shifting the matrix sum to at least t + 2. |
| 2 | [`DualPrimal.general_cap`](../References/Interfaces/DualPrimal.lean#L19293) | **Bound the singular lengths.** (a−2)(b+2) ≥ 2t<br>Here a ≥ b ≥ 0 are the singular lengths of the discrepancy. Nonnegative work bounds the symmetric part of that matrix. |
| 3 | [`DualPrimal.gain_threshold`](../References/Interfaces/DualPrimal.lean#L19466) | **Find the gain threshold.** B ≥ (2+2t/(2+r))² + gr²<br>The stationary length r now denotes the smaller singular length of the optimizer. The tangent bound is attained by an explicit displacement and reaction. |
| 4 | [`DualPrimal.gain_critical`](../References/Interfaces/DualPrimal.lean#L19479) | **Identify the unique root.** gr(2+r)³ = 4t(2+r+t)<br>The root is nonnegative and satisfies r(2+r) ≤ 2t. The sharp threshold includes equality. |

### 76. Planar reactions · The gap between thresholds

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.gain_tangent`](../References/Interfaces/DualPrimal.lean#L19341) | **Support the feasible branch.** a(b) = 2+2t/(2+b)<br>Every feasible pair lies on or above the tangent at r. The excess over the tangent contains a squared difference. |
| 2 | [`DualPrimal.gain_remainder`](../References/Interfaces/DualPrimal.lean#L19352) | **Control the excess cost.** Δ ≥ (a−a(r))² + g(b−r)²<br>At the stationary value the linear terms cancel. The remaining squares control the distance from the minimum. |
| 3 | [`DualPrimal.gain_minimum`](../References/Interfaces/DualPrimal.lean#L19368) | **Minimize the weighted cost.** m = a(r)² + gr²<br>Discard the nonnegative remainder to compare the optimum with two explicit trials. |
| 4 | [`DualPrimal.gain_gap`](../References/Interfaces/DualPrimal.lean#L19487) | **Compare spectral costs.** m < min{(2t+2)²,(2t+4)(1+g)}<br>For t positive, test the smaller length zero against the negative real branch and R satisfying R(2+R)=2t against the conjugate branch. |
| 5 | [`DualPrimal.gain_window_exists`](../References/Interfaces/DualPrimal.lean#L19506) | **Characterize strict separation.** t > 0<br>A budget admitting unit gain while excluding every spectral failure exists precisely below half relaxation. |

### 77. Completion · One measured reaction

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.completion_gap`](../References/Interfaces/DualPrimal.lean#L19540) | **Test one displacement.** v − u ≥ 2<br>The prescribed first column is (1,3). Nonnegative work at (−1,1) bounds the real parts of the free column. |
| 2 | [`DualPrimal.completion_lower`](../References/Interfaces/DualPrimal.lean#L19545) | **Complete the squares.** ‖M‖² ≥ 12<br>After subtracting twelve the squared Frobenius cost dominates the squared distance from the second column (−1,1). |
| 3 | [`DualPrimal.completion_minimum`](../References/Interfaces/DualPrimal.lean#L19572) | **Attain the minimum.** u = −1,  v = 1<br>The real witness has nonnegative work on every complex displacement. Both imaginary parts vanish. |
| 4 | [`DualPrimal.completion_counterexample`](../References/Interfaces/DualPrimal.lean#L19595) | **Compare with the printed value.** 12 < 19<br>For this prescribed column the minimum is twelve over both fields. The value nineteen in the specialized expression is feasible but exceeds the minimum. |

### 78. Completion · The cubic equation

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.completion_family_identity`](../References/Interfaces/DualPrimal.lean#L19650) | **Expand the squared norm.** b = a(r³+2r)<br>For a real first column (a,b) with a positive, expand around the proposed second column (−ar³, ar²). |
| 2 | [`DualPrimal.completion_family_bound`](../References/Interfaces/DualPrimal.lean#L19657) | **Test the work.** ar² − r(u+b) + v ≥ 0<br>The test vector (−r,1) makes the linear remainder nonnegative. Equality in the norm forces both imaginary parts to vanish. |
| 3 | [`DualPrimal.completion_family_minimum`](../References/Interfaces/DualPrimal.lean#L19679) | **Complete the prescribed column.** ‖M‖² = a² + b² + a²(r⁶ + r⁴)<br>An explicit matrix attains the lower bound. Its work is a times a squared modulus. |

### 79. Changing reactions · Two-step returns

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.nondecrease`](../References/Interfaces/DualPrimal.lean#L19730) | **Test a single exchange.** ‖Tx‖ ≥ ‖x‖ > 0<br>Normalize the input to obtain a failing direction with the same squared measurement budget. |
| 2 | [`DualPrimal.returns_require_gain`](../References/Interfaces/DualPrimal.lean#L19744) | **Close the cycle.** x → y → x<br>If the error returns to its starting point, at least one step preserves or increases its norm. |
| 3 | [`DualPrimal.return_threshold`](../References/Interfaces/DualPrimal.lean#L19770) | **Attain the return.** B ≥ 4(t+1)<br>A matrix and its transpose attain the minimum budget. The first exchange swaps two coordinates and the second restores them. |
| 4 | [`DualPrimal.return_window`](../References/Interfaces/DualPrimal.lean#L19778) | **Compare fixed reactions.** 4(t+1) ≤ B < min{(2t+2)²,4t+8}<br>In this interval every admissible fixed reaction is stable. Two admissible reactions can sustain a nonzero cycle. |

### 80. Changing reactions · Sharp products

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.exchange_large`](../References/Interfaces/DualPrimal.lean#L19820) | **Use the work bound.** R² = 4t(t+1)+B<br>Decompose the planar discrepancy into two parts. The work bound limits the size of the shifted action by R−t. |
| 2 | [`DualPrimal.exchange_upper`](../References/Interfaces/DualPrimal.lean#L19855) | **Choose the smaller estimate.** B = 1<br>The elementary norm estimate suffices through budget one. Above that point the work bound gives the sharp value. |
| 3 | [`DualPrimal.exchange_envelope`](../References/Interfaces/DualPrimal.lean#L19942) | **Iterate the estimate.** ‖xₘ‖² ≤ L²ᵐ ‖x₀‖²<br>An admissible matrix can change at every step. Its budget and the relaxation stay fixed. |
| 4 | [`DualPrimal.exchange_sharp`](../References/Interfaces/DualPrimal.lean#L19965) | **Attain every power.** K ≥ (L²)ᵐ<br>Starting in a maximizing direction and alternating two matrices realizes the worst squared ratio for each length. |

### 81. Changing reactions · Optimal relaxation

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.exchange_support`](../References/Interfaces/DualPrimal.lean#L20059) | **Compare two relaxations.** D = 4−12ω+(B+8)ω²<br>A difference of squares isolates a positive quadratic remainder and one signed linear term. |
| 2 | [`DualPrimal.exchange_optimal`](../References/Interfaces/DualPrimal.lean#L20104) | **Choose the unique minimizer.** B₀ = 6−2√5<br>For budgets up to B₀ use a half step. The interior optimum applies above B₀. |
| 3 | [`DualPrimal.exchange_optimal_horizon`](../References/Interfaces/DualPrimal.lean#L20163) | **Minimize at any positive horizon.** m ≥ 1<br>Raising nonnegative gains to the same positive power preserves their strict order. |

### 82. Two measured directions · One-step failure

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.compression_plane`](../References/Interfaces/DualPrimal.lean#L20308) | **Choose the witness plane.** x, Ax ∈ span{u,v}<br>Rotate the orthonormal pair so that the second direction is perpendicular to the least expensive measured axis. |
| 2 | [`DualPrimal.compression_gain`](../References/Interfaces/DualPrimal.lean#L20368) | **Project a failing step.** g = q₂/q₁<br>The input and output norms are preserved. The cost of the planar discrepancy is at most the available cost divided by the smallest weight. |
| 3 | [`DualPrimal.measured_gain_iff`](../References/Interfaces/DualPrimal.lean#L20573) | **Embed a planar witness.** 0 < q₁ ≤ q₂<br>The two smallest weights are counted with multiplicity. Extend a failing planar example by zero on the other axes. |
| 4 | [`DualPrimal.measured_gain_threshold`](../References/Interfaces/DualPrimal.lean#L20663) | **Recover the exact cost.** q₁ mₜ(q₂/q₁)<br>The minimum over all dimensions reduces to the planar stationary equation with the indicated weight ratio. |

### 83. Two measured directions · Spectral failure

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.compression_determinant`](../References/Interfaces/DualPrimal.lean#L20386) | **Eliminate a complex vector.** det(λI−T) = 0<br>Write the real and imaginary equations separately and cancel a nonzero component. |
| 2 | [`DualPrimal.compression_spectral_block`](../References/Interfaces/DualPrimal.lean#L20401) | **Recover the two real equations.** λ = (X+iY)/(t+2)<br>The projected system has the characteristic equations of a real two-dimensional block. |
| 3 | [`DualPrimal.compression_spectral_left`](../References/Interfaces/DualPrimal.lean#L20435) | **Choose a nonzero real part.** u ≠ 0<br>Use the real and imaginary parts to specify a plane, extending a line if the two vectors are dependent. |
| 4 | [`DualPrimal.compression_spectral`](../References/Interfaces/DualPrimal.lean#L20468) | **Remove the choice of phase.** (u,v) ≠ (0,0)<br>A nonzero imaginary part suffices after exchanging the two vectors and reversing the imaginary sign. |
| 5 | [`DualPrimal.measured_spectral_threshold`](../References/Interfaces/DualPrimal.lean#L20634) | **Compare two failure modes.** min{q₁(2t+2)²,(q₁+q₂)(2t+4)}<br>One axis gives a negative real crossing. Two axes realize the complex crossing. |

### 84. Changing reactions · Uniform stability

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.uniform_step_compress`](../References/Interfaces/DualPrimal.lean#L20809) | **Compress each exchange.** B = ∑ᵢ ‖Aeᵢ‖² or larger<br>A complete orthonormal measurement basis gives an upper budget for each planar compression. |
| 2 | [`DualPrimal.uniform_step_upper`](../References/Interfaces/DualPrimal.lean#L20834) | **Return to the original space.** ‖Tx‖ ≤ L ‖x‖<br>Transfer the planar norm estimate back to the original input and output. |
| 3 | [`DualPrimal.uniform_exchange_envelope`](../References/Interfaces/DualPrimal.lean#L20880) | **Multiply the bounds.** ‖xₘ‖ ≤ Lᵐ ‖x₀‖<br>The witness plane may change at every step. The norm bound is independent of that plane. |
| 4 | [`DualPrimal.uniform_exchange_sharp`](../References/Interfaces/DualPrimal.lean#L20908) | **Attain the product bound.** sup ‖xₘ‖/‖x₀‖ = Lᵐ<br>One fixed pair of measured directions suffices for a maximizing sequence in any finite dimension at least two. |
| 5 | [`DualPrimal.uniform_exchange_decay_iff`](../References/Interfaces/DualPrimal.lean#L20924) | **Characterize uniform decay.** B < 4(t+1)<br>A constant prefactor in an exponential estimate cannot restore decay once the two-step cycle is affordable. |

### 85. Probe energies · A unique crossing

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.allocation_first_trial`](../References/Interfaces/DualPrimal.lean#L21193) | **Compare the weakest two probes.** k < ℓ<br>One test loses energy at a time. The smallest two attenuation divisors determine the first competing branch. |
| 2 | [`DualPrimal.allocation_secant`](../References/Interfaces/DualPrimal.lean#L21234) | **Bound the slope of the difference.** 5 ≤ ΔD/Δτ ≤ 16<br>Between any two distinct ratios from three quarters to one, test each minimizing direction at the other ratio. |
| 3 | [`DualPrimal.allocation_strict`](../References/Interfaces/DualPrimal.lean#L21254) | **Exclude a second crossing.** D is strictly increasing<br>The lower secant bound fixes the sign of every increment. |
| 4 | [`DualPrimal.allocation_crossing`](../References/Interfaces/DualPrimal.lean#L21319) | **Locate the optimum.** τ f(ℓ/τ) = f(kτ)<br>Continuity and opposite endpoint signs give a unique crossing in the interior. |

### 86. Probe energies · Rigidity of an optimum

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.allocation_normal`](../References/Interfaces/DualPrimal.lean#L21544) | **Isolate a single column.** x ⟂ span{wᵢ : i ≠ z}<br>With as many probes as dimensions there is a unit normal to the span of all but one column. |
| 2 | [`DualPrimal.allocation_plane`](../References/Interfaces/DualPrimal.lean#L21565) | **Construct a second direction.** x ⟂ y<br>Replace the first selected column by its normal before isolating the second column. This also works with dependent probes. |
| 3 | [`DualPrimal.allocation_test_gain`](../References/Interfaces/DualPrimal.lean#L21635) | **Test the proposed floor.** F ≤ P(r) ‖w_z‖²/k_z + r² ‖w_m‖²<br>An admissible planar reaction bounds the margin. Equality forces the first probe to be orthogonal to all others. |
| 4 | [`DualPrimal.allocation_rigidity`](../References/Interfaces/DualPrimal.lean#L21711) | **Recover the Gram matrix.** ⟨wᵢ,wⱼ⟩ = 0 for i ≠ j<br>Once the retained energies are fixed, apply the equality condition to each of the remaining columns. |

### 87. Probe energies · Attainment and comparison

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.allocation_tail_price`](../References/Interfaces/DualPrimal.lean#L21082) | **Price the remaining columns.** 4N ≤ k,  cᵢ ≤ 5N<br>The minimizing planar parameter bounds the price paid by the columns other than the first. |
| 2 | [`DualPrimal.allocation_polar_frontier`](../References/Interfaces/DualPrimal.lean#L21112) | **Use a spectral constraint.** x ≥ τv<br>The prescribed spectral margin forces a minimum retained energy in the first column. The remaining energy bounds the one-step margin. |
| 3 | [`DualPrimal.allocation_comparison`](../References/Interfaces/DualPrimal.lean#L21737) | **Allow arbitrary probe directions.** F ≤ v f(kτ)<br>At the crossing the comparison requires no spectral constraint. Further along the curve it applies to designs meeting the specified spectral margin. |
| 4 | [`DualPrimal.allocation_optimal`](../References/Interfaces/DualPrimal.lean#L21794) | **Match the upper bound.** S = 36τv<br>The orthogonal design attains both thresholds. Equality in the contraction comparison fixes the whole Gram matrix. |

### 88. Probe energies · Strict curvature

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.allocation_strict_trial`](../References/Interfaces/DualPrimal.lean#L21863) | **Separate two stationary roots.** τ ≠ σ<br>An optimizing parameter at one ratio gives a strict upper estimate at any other ratio. |
| 2 | [`DualPrimal.allocation_strict_support`](../References/Interfaces/DualPrimal.lean#L21886) | **Support the curve.** S = 36u<br>With the retained energy as coordinate, the estimate is linear and touches the curve at a single point. |
| 3 | [`DualPrimal.allocation_concavity`](../References/Interfaces/DualPrimal.lean#L21912) | **Compare with a chord.** F(S) > chord(S)<br>Apply the two strict support inequalities at the middle of three ordered spectral margins. |

### 89. Weighted exchanges · A common quadratic energy

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.switch_diagonal`](../References/Interfaces/DualPrimal.lean#L21964) | **Control the first entry.** k[L² − (t+a)²] ≥ M² − a²<br>Set k = 2t+1, L = t+2 and M = 2t+2. The difference is 2t(1−a)(M+a), nonnegative for −M ≤ a ≤ 1. |
| 2 | [`DualPrimal.switch_columns`](../References/Interfaces/DualPrimal.lean#L21972) | **Allocate the column budget.** s = Lk,   g ≥ s²<br>The budget controls the first row in the rescaled norm, leaving an allowance for the off-diagonal entry in the second row. |
| 3 | [`DualPrimal.switch_projected`](../References/Interfaces/DualPrimal.lean#L22021) | **Allow two different planes.** \|⟨v,w⟩\| ≤ 1<br>Bound the shifted second entry for every angle between the input and output directions orthogonal to the distinguished axis. |
| 4 | [`DualPrimal.switch_contraction`](../References/Interfaces/DualPrimal.lean#L22040) | **Specialize to one plane.** E(x,y) = sx² + y²<br>Taking v = w gives the planar estimate. The same energy applies to every admissible matrix. |

### 90. Weighted exchanges · Products on a plane

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.switch_contraction`](../References/Interfaces/DualPrimal.lean#L22040) | **Estimate one step.** ρ = 1 − (M² − B)/(kL³)<br>The energy multiplier is uniform over the weighted budget ball subject to the work inequality. |
| 2 | [`DualPrimal.switch_energy_product`](../References/Interfaces/DualPrimal.lean#L22064) | **Iterate in one metric.** Eₙ ≤ ρⁿ E₀<br>The discrepancy can change at every exchange. The axis and the parameter t remain fixed. |
| 3 | [`DualPrimal.switch_geometric`](../References/Interfaces/DualPrimal.lean#L22075) | **Recover the Euclidean norm.** ‖uₙ‖² ≤ s ρⁿ ‖u₀‖²<br>The change of metric costs one factor s for the entire product. |
| 4 | [`DualPrimal.switch_stability_iff`](../References/Interfaces/DualPrimal.lean#L22100) | **Locate the boundary.** B < (2t+2)²<br>At equality a single rank-one discrepancy reverses the first coordinate at each step. |

### 91. Weighted exchanges · All finite dimensions

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.switch_two_planes`](../References/Interfaces/DualPrimal.lean#L22186) | **Compress the discrepancy.** a² + c² + g(b²+d²) ≤ B<br>Bessel and Parseval bound the two projected columns, even when the two planes differ. |
| 2 | [`DualPrimal.switch_dimensional_step`](../References/Interfaces/DualPrimal.lean#L22217) | **Lift the energy estimate.** E(u) = ‖u‖² + (s−1)⟨eⱼ,u⟩²<br>The only preferred direction is the unit-weight axis. Its complement need not be invariant. |
| 3 | [`DualPrimal.switch_dimensional_bound`](../References/Interfaces/DualPrimal.lean#L22258) | **Bound the product.** ‖uₙ‖² ≤ s ρⁿ ‖u₀‖²<br>The same constants work in every real dimension of at least two. |
| 4 | [`DualPrimal.switch_dimensional_iff`](../References/Interfaces/DualPrimal.lean#L22303) | **Test the cheapest direction.** B < (2t+2)²<br>For t nonnegative and all other weights at least s², this condition is necessary and sufficient for uniform geometric decay. |

### 92. Varying budgets · Exact finite products

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.schedule_cost`](../References/Interfaces/DualPrimal.lean#L22336) | **Change the measurement basis.** ∑ᵢ ‖Afᵢ‖² = ∑ᵢ ‖Aeᵢ‖²<br>Expand with Parseval, move the discrepancy to its adjoint, then sum over the input basis. |
| 2 | [`DualPrimal.schedule_transport`](../References/Interfaces/DualPrimal.lean#L22351) | **Conjugate the discrepancy.** A ↦ QAQ⁻¹<br>An orthogonal map preserves work and cost. Scaling both errors leaves the same step feasible. |
| 3 | [`DualPrimal.schedule_attained`](../References/Interfaces/DualPrimal.lean#L22379) | **Match the incoming error.** ‖y‖ = G ‖x‖<br>Scale a maximizing pair and reflect its input onto the prescribed error. This also covers a zero input. |
| 4 | [`DualPrimal.schedule_sharp`](../References/Interfaces/DualPrimal.lean#L22642) | **Attain the product.** max ‖xₙ‖ = ‖x₀‖ ∏ⱼ Gⱼ<br>At each prescribed weight, choose a maximizing discrepancy for the error produced by the previous exchange. |

### 93. Varying budgets · One matrix for every weight

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.schedule_balance`](../References/Interfaces/DualPrimal.lean#L22407) | **Locate the optimal slope.** (r−v)(B+4q−2t−4) ≥ 0<br>At the optimal weight v, the second factor vanishes in the interior and is nonpositive at a half step. |
| 2 | [`DualPrimal.schedule_plane`](../References/Interfaces/DualPrimal.lean#L22440) | **Test the swapped direction.** z = G(y,x)<br>The planar maximizing pair at the optimal weight has the sign needed to compare all response weights r. |
| 3 | [`DualPrimal.schedule_support`](../References/Interfaces/DualPrimal.lean#L22492) | **Preserve the angle condition.** (r−v)⟨z,z−u⟩ ≥ 0<br>Lift the pair to two measurement axes and send its input to u. The error at the optimal weight is z. |
| 4 | [`DualPrimal.schedule_saddle`](../References/Interfaces/DualPrimal.lean#L22547) | **Quantify the penalty.** ‖x⁺‖² ≥ [G²+(r−v)²] ‖u‖²<br>One discrepancy enforces this inequality for every weight, including a response chosen after inspecting the matrix. |

### 94. Varying budgets · Optimal feedback

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.schedule_support`](../References/Interfaces/DualPrimal.lean#L22492) | **Orient the maximizing pair.** (r−v)⟨z,z−u⟩ ≥ 0<br>At the current error u, the discrepancy giving z at the optimal weight v supplies a comparison for every weight r. |
| 2 | [`DualPrimal.schedule_saddle`](../References/Interfaces/DualPrimal.lean#L22547) | **Reveal one discrepancy.** ‖x⁺‖ ≥ G ‖u‖<br>Whichever weight the policy selects after seeing this matrix, the output norm reaches at least the optimal gain times the input norm. |
| 3 | [`DualPrimal.schedule_adversary`](../References/Interfaces/DualPrimal.lean#L22665) | **Repeat after each response.** ‖xₙ‖ ≥ ‖x₀‖ ∏ⱼ Gⱼ<br>Against any deterministic policy, construct a history whose final norm meets the product of the optimal gains. |
| 4 | [`DualPrimal.schedule_minimax`](../References/Interfaces/DualPrimal.lean#L22686) | **Match the lower bound.** min K = ∏ⱼ Gⱼ<br>Choosing each weight from its own budget attains the best guaranteed ratio, even among policies observing all past and current matrices. |

### 95. Redundant probes · Two failure thresholds

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.redundant_axis`](../References/Interfaces/DualPrimal.lean#L22742) | **Align one axis.** wᵢ = ‖wᵢ‖ e₁<br>Complete the normalized affected probe to an orthonormal basis. Any axis works for a zero probe. |
| 2 | [`DualPrimal.redundant_diagonal`](../References/Interfaces/DualPrimal.lean#L22764) | **Compute the surviving weights.** b − ℓᵢ ‖wᵢ‖², b, …, b<br>Tightness fixes the intact cost. Losing a fraction of one squared response changes only its axis weight. |
| 3 | [`DualPrimal.redundant_thresholds`](../References/Interfaces/DualPrimal.lean#L22787) | **Choose the worst loss.** a = b − maxᵢ ℓᵢ ‖wᵢ‖² > 0<br>This least weight bounds every scenario. At a maximizing index the weighted norm and spectral thresholds are both attained. |
| 4 | [`DualPrimal.redundant_equal`](../References/Interfaces/DualPrimal.lean#L22849) | **Use redundancy.** a = b(1 − ℓ n/m)<br>With equal energies and more probes than dimensions, even the loss of one entire probe leaves a positive least weight. |

### 96. Redundant probes · Optimality among tight frames

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.redundant_intact`](../References/Interfaces/DualPrimal.lean#L22724) | **Sum the squared responses.** ∑ᵢ ‖Awᵢ‖² = b ∑ⱼ ‖Aeⱼ‖²<br>Apply the tight frame identity to each row of the discrepancy in an orthonormal basis. |
| 2 | [`DualPrimal.redundant_mass`](../References/Interfaces/DualPrimal.lean#L22736) | **Compute the total energy.** ∑ᵢ ‖wᵢ‖² = nb<br>The identity map gives the sum of squared probe lengths in dimension n. |
| 3 | [`DualPrimal.redundant_longest`](../References/Interfaces/DualPrimal.lean#L22892) | **Locate excess energy.** maxᵢ ‖wᵢ‖² > nb/m<br>If the energies differ, the largest must exceed the mean over all m probes. |
| 4 | [`DualPrimal.redundant_suboptimal`](../References/Interfaces/DualPrimal.lean#L22912) | **Compare the margins.** 0 < ℓ < 1<br>For a common partial loss, the excess energy reduces the surviving weight. Each failure then costs strictly less than with equal energies. |

### 97. Reflected exchanges · A stability gap

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.reflection_work`](../References/Interfaces/DualPrimal.lean#L22939) | **Complete the square.** (b+c)² ≤ 4(1−a)<br>With a zero lower diagonal entry this inequality guarantees nonnegative work of the reaction. |
| 2 | [`DualPrimal.reflection_cycle`](../References/Interfaces/DualPrimal.lean#L22945) | **Reflect the first coordinate.** bc = −2(a+M)<br>Changing both off-diagonal signs returns the state after two exchanges without changing the cost. |
| 3 | [`DualPrimal.reflection_obstruction`](../References/Interfaces/DualPrimal.lean#L22990) | **Choose a positive slack.** 1 ≤ g < (t+1)²<br>For every weight in this interval the reflected pair costs strictly less than the sign reversal. |
| 4 | [`DualPrimal.reflection_gap`](../References/Interfaces/DualPrimal.lean#L23012) | **Exclude fixed instability.** M² ≤ (2t+4)(1+g)<br>With this extra inequality every fixed matrix within the chosen budget is stable, while the two-cycle persists. |

### 98. Variable measurements · Changes of energy

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.drift_orthogonal`](../References/Interfaces/DualPrimal.lean#L23029) | **Use two orthogonal projections.** 2⟨p,x⟩⟨q,x⟩ ≤ ‖p‖ ‖q‖ ‖x‖²<br>Apply Bessel after normalization. A zero vector makes the product vanish. |
| 2 | [`DualPrimal.drift_projection`](../References/Interfaces/DualPrimal.lean#L23055) | **Compare the two axes.** D = ‖w+z‖ ‖w−z‖/2<br>The sum and difference of two unit vectors are orthogonal. Reversing an axis costs nothing. |
| 3 | [`DualPrimal.drift_compare`](../References/Interfaces/DualPrimal.lean#L23078) | **Compare successive energies.** C = 1 + (S−1)D + max(S−s,0)<br>Here s and S are the old and new energy weights. The two energy values refer to the same state. |
| 4 | [`DualPrimal.drift_product`](../References/Interfaces/DualPrimal.lean#L23119) | **Multiply the step bounds.** ‖uₙ₊₁‖² ≤ s₀ ρₙ ∏ (Cᵢρᵢ) ‖u₀‖²<br>Use a comparison factor only between consecutive exchanges. The last output requires no further change of metric. |

### 99. Disclosed discrepancies · Sharp response penalty

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.schedule_balance`](../References/Interfaces/DualPrimal.lean#L22407) | **Find a supporting direction.** v = 1/(t+2)<br>The interior optimum balances the two terms. At the upper endpoint the support is one-sided. |
| 2 | [`DualPrimal.schedule_plane`](../References/Interfaces/DualPrimal.lean#L22440) | **Choose the extremal pair.** (x,y) ↦ G(y,x)<br>The same pair supports the quadratic comparison for every admissible response. |
| 3 | [`DualPrimal.schedule_support`](../References/Interfaces/DualPrimal.lean#L22492) | **Transfer to the current input.** z = Tᵥ(A)u<br>Rotate and scale the maximizing step. The supporting inequality remains valid for the new input. |
| 4 | [`DualPrimal.schedule_penalty`](../References/Interfaces/DualPrimal.lean#L23203) | **Take the limit at zero.** c = (1−G²)/v²<br>One discrepancy attains this coefficient. As the response tends to zero the update approaches the identity, ruling out every larger coefficient. |

### 100. Switching · The critical weight

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.axis_excursion_prices`](../References/Interfaces/DualPrimal.lean#L23879) | **Test an expanding return.** g < (M² − ‖Aeⱼ‖²)/T(A)<br>Here M = 2t + 2. A word that amplifies the return to the observed axis is affordable below the cap precisely when every positive tail cost T(A) passes this test. |
| 2 | [`DualPrimal.axis_price_minimum`](../References/Interfaces/DualPrimal.lean#L23884) | **Locate the limiting step.** T(A) > 0<br>The word has at least one positive tail. A finite list therefore has a least price. |
| 3 | [`DualPrimal.axis_test_iff_weight`](../References/Interfaces/DualPrimal.lean#L23916) | **Take the supremum.** g ≥ g∗<br>Take the supremum of these minima together with the unit floor. At equality the strict budget removes every expanding return. |
| 4 | [`DualPrimal.critical_weight_iff`](../References/Interfaces/DualPrimal.lean#L23940) | **Recover the decay test.** B < (2t + 2)²<br>For g at or above the threshold, the scalar cap characterizes decay under arbitrary switching. Below it some smaller budget already fails. |

### 101. Switching · Two equal low weights

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.critical_weight_compare`](../References/Interfaces/DualPrimal.lean#L26935) | **Compare two frames.** g∗ ≤ max(1, b g′∗ / a)<br>Bound each source tail weight from below by a. Two transverse directions in the comparison frame have weights at most b. |
| 2 | [`DualPrimal.critical_weight_lower_three`](../References/Interfaces/DualPrimal.lean#L26964) | **Retain two directions.** g∗ ≥ max(1, G₃(t) / b)<br>Restrict the competitor to the observed direction and two transverse directions with weights at most b. |
| 3 | [`DualPrimal.critical_weight_three`](../References/Interfaces/DualPrimal.lean#L26980) | **Match the bounds.** g∗ = max(1, G₃(t) / a)<br>If two transverse weights attain the minimum a, the three-dimensional rule is exact in every larger dimension. |

### 102. Switching · Large shifts

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.critical_weight_cubic_lower`](../References/Interfaces/DualPrimal.lean#L24728) | **Construct a shear.** 16g∗ > (M² − 1)(t − 1)<br>Use a transverse direction of weight one. This obstruction applies for t at least five. |
| 2 | [`DualPrimal.critical_weight_asymptotic`](../References/Interfaces/DualPrimal.lean#L24764) | **Match the leading coefficient.** g∗ / t³ → 1/4<br>An energy estimate supplies the upper bound (t + 10)³ / 4 for t at least eighteen. |
| 3 | [`DualPrimal.critical_weight_profile`](../References/Interfaces/DualPrimal.lean#L24815) | **Rescale the cheapest direction.** g∗ / t³ → 1/(4m)<br>The smallest transverse weight m rescales the leading term even when the other weights differ. |
| 4 | [`DualPrimal.metric_weight_ratio`](../References/Interfaces/DualPrimal.lean#L28603) | **Compare with a quadratic test.** gQ / g∗ → 1<br>A common quadratic estimate has the same leading cost. This comparison concerns the large-shift limit. |

### 103. Switching · Finite product tests

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`DualPrimal.budget_endpoint_bound`](../References/Interfaces/DualPrimal.lean#L29120) | **Bound products at the endpoint.** K = (2t + 2)√Q<br>If all weights lie between one and Q, K bounds every product at the critical budget. |
| 2 | [`DualPrimal.budget_limit_rate`](../References/Interfaces/DualPrimal.lean#L29140) | **Move inside the bound.** ‖Pₙ‖ ≤ Kρⁿ<br>A strict budget margin gives a rate below one while retaining the same transient factor K. |
| 3 | [`DualPrimal.budget_window_upper`](../References/Interfaces/DualPrimal.lean#L29332) | **Invert the product estimate.** B∗ ≤ Bₙ + C log(K)/n<br>Here Bₙ is the lesser of the cap and the infimum of budgets allowing a nondecreasing norm after n steps. |
| 4 | [`DualPrimal.budget_window_enclosure`](../References/Interfaces/DualPrimal.lean#L29367) | **Bracket the transition.** Bₙ ≤ B∗ ≤ min(M², Bₙ + C log(K)/n)<br>Use a block decomposition for the lower bound. The upper error decays as the reciprocal of the window length. |

### 104. Scalar tests · Placement on a band

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.ScalarTest.band_gap`](../References/Interfaces/ForceLoop.lean#L9735) | **Find a phase gap.** n + 1 edges, n samples<br>One edge of the angular partition stays at least θ from every sample phase. |
| 2 | [`ForceLoop.ScalarTest.band_adversary`](../References/Interfaces/ForceLoop.lean#L9756) | **Construct the limiting response.** gain = 1 / cos θ<br>Choose a weight in the band that realizes the uncovered phase. |
| 3 | [`ForceLoop.ScalarTest.spectral_grid`](../References/Interfaces/ForceLoop.lean#L9768) | **Place samples halfway.** quality = cos θ<br>Phase midpoints attain the best uniform guarantee among grids of n scalar observations. |
| 4 | [`ForceLoop.ScalarTest.unique_angle`](../References/Interfaces/ForceLoop.lean#L9783) | **Identify the spacing.** φ(U) − φ(L) = 2nθ<br>The optimal value fixes a unique angle in the open first quadrant. The two phase endpoints depend on θ. |

### 105. Residuals · Three accuracy requirements

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.accuracy_iff`](../References/Interfaces/ForceLoop.lean#L3235) | **Test every return.** ⟨v,b⟩ + (τ + εγ)‖v‖ ≤ ε‖J∗v‖<br>The nonlinear term vanishes at the reference state and has Lipschitz bound γ. Every point with residual at most τ must lie within ε of that state. |
| 2 | [`ForceLoop.budgets`](../References/Interfaces/ForceLoop.lean#L3368) | **Separate the quantifiers.** −τ − εγ, τ − εγ, τ + εγ<br>The sign of the tolerance changes when one acceptable point suffices. The sign of the feedback cost changes if one can choose a favorable perturbation. |
| 3 | [`ForceLoop.three_force_limits`](../References/Interfaces/ForceLoop.lean#L3506) | **Test a ball of biases.** α ≤ (m − γ)ε − τ<br>This is the threshold for accuracy of every return. The two existence tests have limits (m − γ)ε + τ and (m + γ)ε + τ. The least adjoint gain is m. |

### 106. Residuals · Field errors and assembly

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.field_robust_iff`](../References/Interfaces/ForceLoop.lean#L3054) | **Transport a field perturbation.** α‖P∗v‖ ≤ spare(v)<br>P assembles a field discrepancy into a force. Test each direction against the margin left after the prescribed bias and feedback. |
| 2 | [`ForceLoop.critical_field`](../References/Interfaces/ForceLoop.lean#L3098) | **Eliminate direction scaling.** α ≤ inf spare(v)/‖P∗v‖<br>Only nonzero adjoint responses enter the quotient. Directions in the adjoint kernel must pass the unperturbed test. |
| 3 | [`ForceLoop.three_field_limits`](../References/Interfaces/ForceLoop.lean#L3421) | **Read the three field budgets.** −τ, τ, τ with reversed feedback<br>Compare all acceptable returns, existence for every feedback law and existence for some law. Field magnitudes enter through P. |

### 107. Local accuracy · Measured inverse response

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.ProbePoint.signed_direction`](../References/Interfaces/ForceLoop.lean#L25996) | **Use a signed tolerance.** ⟨v,d⟩ = 1<br>A directional normalization turns the amplitude test into inequalities indexed by one hyperplane. |
| 2 | [`ForceLoop.ProbePoint.upper_amplitude`](../References/Interfaces/ForceLoop.lean#L26022) | **Allow all stopping points.** α ≤ H(−τ,(1 − q)ε)<br>Controlling the entire set of accepted states also requires the residual tolerance alone to fit inside the target radius. |
| 3 | [`ForceLoop.ProbePoint.three_amplitudes`](../References/Interfaces/ForceLoop.lean#L26072) | **Compare return sets.** H(τ,(1 ± q)ε)<br>The smaller coefficient gives existence for each admissible model. The larger allows the choice of a favorable model. |

### 108. Acceleration · An exact solve of a biased equation

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.scalar_iqn_cancel`](../References/Interfaces/ForceLoop.lean#L1121) | **Fit the secant row.** V c = −r<br>A nonzero scalar residual row allows a zero least-squares error. |
| 2 | [`ForceLoop.scalar_iqn_collinear`](../References/Interfaces/ForceLoop.lean#L1129) | **Cancel the damping term.** Δx ∝ Δr<br>Collinearity makes the result independent of the relaxation weight in this unfiltered row formula. |
| 3 | [`ForceLoop.biased_iqn`](../References/Interfaces/ForceLoop.lean#L1165) | **Compute the limit in one update.** x = b / (1 − q)<br>The affine proxy has this root whenever q differs from one. A nonzero bias moves it away from the physical root at zero. |

### 109. Acceleration · Vanishing residual on an escaping path

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.drift_full_rank`](../References/Interfaces/ForceLoop.lean#L1260) | **Keep a nonzero row.** r(x) = −1/x for x ≥ 1<br>On this branch a distinct past value gives positive row mass. |
| 2 | [`ForceLoop.drift_iqn_jump`](../References/Interfaces/ForceLoop.lean#L1278) | **Bound the next step.** x⁺ ≥ x + 1<br>Every retained state is at least one. The scalar least-squares update moves to the right. |
| 3 | [`ForceLoop.drift_iqn_run`](../References/Interfaces/ForceLoop.lean#L1331) | **Iterate the inequality.** xₙ → ∞, r(xₙ) → 0<br>This continuous residual also has a zero at the origin. A small residual on the escaping branch gives no distance estimate. |

### 110. Acceleration · The role of old secants

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.CurrentRow.iqn_drop`](../References/Interfaces/ForceLoop.lean#L20127) | **Control a weighted secant.** m ≤ ΔR / Δx ≤ M<br>Compare the scalar least-squares update with the individual chord steps in a gauge adapted to the two sides of the root. |
| 2 | [`ForceLoop.CurrentRow.stale_rate`](../References/Interfaces/ForceLoop.lean#L20184) | **Accumulate the decrease.** n Eₙ₊ᵦ ≤ 9(h − l)/2<br>For M ≤ 2m the residual history may include the earliest anchors. The length h − l bounds the range of iterates. |
| 3 | [`ForceLoop.CurrentRow.stale`](../References/Interfaces/ForceLoop.lean#L20219) | **Pass to the limit.** κ ≤ 2<br>Assume the root-based slopes on the positive side are nondecreasing. The history stays in the stated interval and has positive secant mass unless the root is returned. |
| 4 | [`ForceLoop.CurrentRow.memory_threshold`](../References/Interfaces/ForceLoop.lean#L20457) | **Test necessity.** κ ≤ 2  ⇔  every admitted history converges<br>Above the threshold an anchored cycle defeats the uniform guarantee. Shorter memory can change the outcome. |

### 111. Coupling · Implicit interior equilibrium

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.TraceBall.implicit_lift`](../References/Interfaces/ForceLoop.lean#L7765) | **Control the interior response.** trace ↦ interior solve<br>Estimate differences of the exact interior solutions by the free contraction and the trace sensitivity. |
| 2 | [`ForceLoop.TraceBall.full_exchange`](../References/Interfaces/ForceLoop.lean#L8072) | **Close the interface map.** defect + rate × radius ≤ radius<br>An invariant ball and a strict secant bound give a fixed point and convergence of the exchange from every start in the ball. |
| 3 | [`ForceLoop.Plane.learned_coupling`](../References/Interfaces/ForceLoop.lean#L9406) | **Apply the local estimates.** errorₙ ≤ qⁿ p(x − z) / s<br>For the planar model, the prescribed reaction, recovery and metric inequalities imply convergence to the learned fixed point and a separate bound on its offset. |

### 112. Proxy checks · From computed centers to true error

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.Proxy.Check.localize`](../References/Interfaces/ForceLoop.lean#L24486) | **Bound the distance to the center.** (defect + step) / (1 − q)<br>Use a local contraction bound on a ball containing the candidate. |
| 2 | [`ForceLoop.Proxy.Check.distance`](../References/Interfaces/ForceLoop.lean#L24559) | **Enclose the relative error.** ‖x‖ − a ≤ ‖z‖ ≤ ‖x‖ + a<br>A reference computation within a of the physical solution z controls both numerator and denominator. The lower denominator must be positive. |
| 3 | [`ForceLoop.Proxy.local_acceptance`](../References/Interfaces/ForceLoop.lean#L24613) | **Use a force tolerance.** step ≤ ‖A‖ τ<br>Apply the preconditioner bound before converting the stopping tolerance to an upper bound for the relative displacement error. |

### 113. Reaction paths · Monotone displacement error

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.ForcePath.angle`](../References/Interfaces/ForceLoop.lean#L28135) | **Compare consecutive directions.** ‖u − v‖ ≤ k‖u‖ + g‖v‖<br>If k² + g² ≤ 1 the two directions have nonnegative inner product. |
| 2 | [`ForceLoop.ForcePath.displacement`](../References/Interfaces/ForceLoop.lean#L28162) | **Apply the secant identity.** ⟨xₐ − z, xᵦ − xₐ⟩ ≥ 0<br>Compare the physical map with the map mixed at b. Their Lipschitz bounds control the normalized secants. |
| 3 | [`ForceLoop.ForcePath.directed`](../References/Interfaces/ForceLoop.lean#L28184) | **Order the squared distances.** Eₐ² + ‖xᵦ − xₐ‖² ≤ Eᵦ²<br>This inequality compares two roots on the mixing path. E is displacement error relative to the physical root. |
| 4 | [`ForceLoop.ForcePath.ordered_iff`](../References/Interfaces/ForceLoop.lean#L28571) | **Find the uniform boundary.** k² + max(k,g)² ≤ 1<br>With two orthogonal unit directions available, the condition is necessary and sufficient for the whole class of contractive maps. |

### 114. Reaction paths · The affine physical map

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.ForcePath.slopes_obtuse`](../References/Interfaces/ForceLoop.lean#L28296) | **Reverse the direction.** k² + g² > 1<br>Outside the disk the two extreme slopes have product greater than one. |
| 2 | [`ForceLoop.ForcePath.affine_failure`](../References/Interfaces/ForceLoop.lean#L28403) | **Realize the secants in a plane.** Eᵦ < Eₐ for some a < b<br>Two affine contractions suffice to reverse the error ordering while both mixed equations have unique roots. |
| 3 | [`ForceLoop.ForcePath.affine_ordered_iff`](../References/Interfaces/ForceLoop.lean#L28590) | **Remove the nonlinear penalty.** k² + g² ≤ 1<br>Only the physical map needs to be affine for this sharp uniform test. The learned map may be nonlinear. |

### 115. Reaction paths · A unique tolerance crossing

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.ForcePath.directed`](../References/Interfaces/ForceLoop.lean#L28184) | **Order the nonlinear branch.** 0 ≤ a < b ≤ 1<br>The squared distance to the physical root increases by at least the squared distance between the two roots. |
| 2 | [`ForceLoop.ForcePath.error_strict`](../References/Interfaces/ForceLoop.lean#L28775) | **Exclude a common root.** G(z) ≠ z<br>A nonzero bias at the physical root gives strict growth under the order criterion. |
| 3 | [`ForceLoop.ForcePath.exact_cut`](../References/Interfaces/ForceLoop.lean#L28790) | **Locate the endpoint.** E(a) ≤ ε  ⇔  a ≤ a∗<br>Continuity gives a unique threshold for every target between zero and the final error. Both endpoints are included. |
| 4 | [`ForceLoop.Condensed.Patch.Lift.family`](../References/Interfaces/ForceLoop.lean#L29070) | **Apply the result to a finite element patch.** 0 ≤ ε ≤ ‖x₁ − z‖<br>Local bounds for the implicit interior and the learned step keep the whole family in the prescribed ball. |

### 116. Interior recovery · Minimax force

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.Condensed.reaction`](../References/Interfaces/ForceLoop.lean#L21348) | **Describe the uncertainty set.** θ = (M − m)/(2√(mM))<br>The possible condensed reactions at a fixed trace form a ball about the harmonic test force g of radius θ‖r‖. Here r is the free residual. |
| 2 | [`ForceLoop.Condensed.estimator_cost`](../References/Interfaces/ForceLoop.lean#L29264) | **Maximize over this ball.** ‖p − g‖ + θ‖r‖<br>For each proposed force p a point on the far side of the ball realizes this exact loss. |
| 3 | [`ForceLoop.Condensed.unique_output`](../References/Interfaces/ForceLoop.lean#L29275) | **Minimize the worst loss.** p = g<br>In this sector model only the center has worst error at most the radius. |

### 117. Interior recovery · Tangent elimination

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.Condensed.Patch.force_multiplier`](../References/Interfaces/ForceLoop.lean#L26785) | **Lift the residual estimate.** C = √(1 + θ²)<br>Bound the effect of a free residual on a trace force using the sector estimate. |
| 2 | [`ForceLoop.Condensed.Patch.tangent_estimate`](../References/Interfaces/ForceLoop.lean#L29456) | **Eliminate the first variation.** p = g − Tr<br>The linearized transfer T cancels the term of first order. Bound the remaining reaction error by the full Taylor remainder. |
| 3 | [`ForceLoop.Condensed.Patch.tangent_quadratic`](../References/Interfaces/ForceLoop.lean#L29539) | **Estimate the cell remainders.** ‖p − R‖ ≤ Ct‖r‖²<br>The bound t uses the local strains, the cubic coefficients and upper bounds for the element maps. |

### 118. Residual correction · One measured force

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.Refresh.pass`](../References/Interfaces/ForceLoop.lean#L10691) | **Test the corrected candidate.** δ + τ + γr + Kr²/2 ≤ ρU<br>Subtract the observation allowance δ from the initial measured norm to obtain U. A local error budget converts an accepted corrected residual into a physical reduction. |
| 2 | [`ForceLoop.Refresh.sufficient`](../References/Interfaces/ForceLoop.lean#L10746) | **Prove attainability.** r = (1 + ρ)U/m<br>Strong monotonicity and the variation bound give both existence for perturbed right-hand sides and the reduction for all accepted states in the ball. |
| 3 | [`ForceLoop.Refresh.exact_reduction`](../References/Interfaces/ForceLoop.lean#L10884) | **Test necessity.** ρ < 1<br>An adverse scalar law shows that the budget is sharp over the stated calibration class. |

### 119. Residual correction · Two readings

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.Secant.local_reduction`](../References/Interfaces/ForceLoop.lean#L13039) | **Use the older residual.** τ + a(V + qU) ≤ qU<br>The multiplier a contains the curvature bound and the search radius. V and U are the old and current physical residual magnitudes. |
| 2 | [`ForceLoop.Secant.guarantee`](../References/Interfaces/ForceLoop.lean#L13101) | **Apply the scalar bound.** radius = (1 + q)U / m<br>A secant interpolant controls the discrepancy across that radius. |
| 3 | [`ForceLoop.Secant.exact_budget`](../References/Interfaces/ForceLoop.lean#L13206) | **Check the converse.** uniform reduction ⇔ budget passes<br>A bent defect saturates the error estimate at the edge of the interval. |
| 4 | [`ForceLoop.Secant.sharp_curvature`](../References/Interfaces/ForceLoop.lean#L13231) | **Solve for curvature.** K ≤ 2m²(qU − τ) / [(1 + q)U(V + qU)]<br>This is a uniform scalar criterion for two readings under the stated assumptions on V and U. |

### 120. Repeated corrections · Arbitrary inner lengths

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.Restart.factor_formula`](../References/Interfaces/ForceLoop.lean#L26152) | **Sum the inner recurrence.** t₀ = h, tⱼ₊₁ = h + g(1 + tⱼ)<br>The first update subtracts a measured reaction. Each later step changes the learned map relative to the same center. |
| 2 | [`ForceLoop.Restart.factor_limit`](../References/Interfaces/ForceLoop.lean#L26165) | **Take the long run limit.** t∞ = (h + g) / (1 − g)<br>The learned contraction g is below one. The first-step bound h retains the observation error. |
| 3 | [`ForceLoop.Restart.all_lengths`](../References/Interfaces/ForceLoop.lean#L26172) | **Bound every length.** h + g(1 + Q) ≤ Q<br>The limiting inequality controls every finite number of inner steps. |
| 4 | [`ForceLoop.Restart.rate_exists`](../References/Interfaces/ForceLoop.lean#L26308) | **Ask for strict contraction.** h + 2g < 1<br>A common rate below one exists precisely on the open side of this line. |
| 5 | [`ForceLoop.Restart.schedule_iff`](../References/Interfaces/ForceLoop.lean#L26459) | **Allow variable lengths.** h = (k + δ) / (1 − δ)<br>Every admitted schedule converges under this condition. At equality a sequence of increasing lengths can keep the error away from zero. |

### 121. Repeated corrections · Application to a learned patch

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.Restart.force_budget`](../References/Interfaces/ForceLoop.lean#L26189) | **Account for observation error.** k + δ ≤ (1 − δ)((1 − g)Q − g)<br>The measured correction differs from the physical correction by at most δ times the norm of the measurement. |
| 2 | [`ForceLoop.Restart.true_limit`](../References/Interfaces/ForceLoop.lean#L26298) | **Preserve the physical root.** Q < 1<br>Every permitted restart contracts the distance to the reference state and keeps the next center in the ball. |
| 3 | [`ForceLoop.Condensed.Patch.Test.restarts`](../References/Interfaces/ForceLoop.lean#L26979) | **Test the computed centers.** ‖uₙ − z‖ ≤ Qⁿr<br>The checks use the reference residual at a computed field, its distance to the proxy center and the allowed spread of initial traces. |
| 4 | [`ForceLoop.Condensed.Patch.Test.physical_limit`](../References/Interfaces/ForceLoop.lean#L27004) | **Specialize the constants.** Q = 3/7, δ = 1/80<br>With the stated radius and contraction margins the first refresh achieves a relative trace bound of 33/3500. |
| 5 | [`ForceLoop.Condensed.Patch.fitted_restart`](../References/Interfaces/ForceLoop.lean#L27280) | **Include the learned predictor.** k = 15/64, g = 1/8<br>The hypotheses on the fitted map and patch supply the local constants. The restarted traces converge to the unique physical solution. |

### 122. One step · A polynomial acceptance test

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.LineStep.expansion`](../References/Interfaces/ForceLoop.lean#L27500) | **Expand the trial residual.** H(t) = h₀ + t h₁ + t²h₂ + t³h₃<br>The square of a cubic residual along a search direction has degree at most six. |
| 2 | [`ForceLoop.Condensed.Patch.line_identity`](../References/Interfaces/ForceLoop.lean#L27540) | **Include the moving denominator.** P(t) = ‖H(t)‖² − σ²‖x + tu‖²<br>The trace part of the trial changes with the step. The polynomial includes that change. |
| 3 | [`ForceLoop.Condensed.Patch.line_valid`](../References/Interfaces/ForceLoop.lean#L27833) | **Recover the norm test.** P(t) ≤ 0<br>For nonnegative σ the signed polynomial test is equivalent to the unsquared norm inequality. |
| 4 | [`ForceLoop.Condensed.Patch.line_errors`](../References/Interfaces/ForceLoop.lean#L27855) | **Control the full error.** σ = ε/(1 + ε)<br>Coercivity and a triangle inequality bound the trace and full errors relative to the physical solution. |

### 123. One step · Active cases

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.LineStep.support`](../References/Interfaces/ForceLoop.lean#L27580) | **Bound the curvature.** P(y) ≥ P(x) + P′(x)(y − x) + c(y − x)²<br>Bound the high-order coefficients on the entire step interval. |
| 2 | [`ForceLoop.LineStep.Sweep.half_line`](../References/Interfaces/ForceLoop.lean#L27944) | **Exclude one side.** x < t < y<br>If a sublevel case has lower loss at x than at t, a supporting inequality forces a higher loss at y. The reverse order is also allowed. |
| 3 | [`ForceLoop.LineStep.Sweep.crossing`](../References/Interfaces/ForceLoop.lean#L27981) | **Match the two active cases.** Lᵢ(t∗) = Lⱼ(t∗)<br>A bracket with opposite directions and strict slack in the other cases identifies the unique minimizer of the largest loss. |

### 124. Nonlinear bar · A trained response

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.CurrentRow.powers`](../References/Interfaces/ForceLoop.lean#L20609) | **Control the projective coordinate.** error ≤ ρⁿ<br>For a quadratic residual with the stated sign constraints, secant mixing propagates a power bound in transformed coordinates. |
| 2 | [`ForceLoop.CurrentRow.projective_limit`](../References/Interfaces/ForceLoop.lean#L20637) | **Return to displacement.** ρ < 1<br>The transformed coordinate tends to zero from every admitted pair of nonnegative starts. |
| 3 | [`ForceLoop.CurrentRow.Iteration.converge`](../References/Interfaces/ForceLoop.lean#L20786) | **Include initialization.** xₙ → p<br>The scalar history rule must supply legal columns up to termination. |
| 4 | [`ForceLoop.CurrentRow.IQN_and_FE`](../References/Interfaces/ForceLoop.lean#L20857) | **Compare the two roots.** R̂(p) = 0<br>A fitted quadratic gives the physical displacement only at specific values of the load parameter. |
| 5 | [`ForceLoop.CurrentRow.trained_limit`](../References/Interfaces/ForceLoop.lean#L20984) | **Test the training sites.** x = a or x = b or extra(a,b,x) = 0<br>For positive x the theorem classifies agreement for the fitted response under its window assumptions. |

### 125. Stored interior data · The optimal uniform rate

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.Carry.two_checks`](../References/Interfaces/ForceLoop.lean#L23183) | **Test neighboring block lengths.** k + 2 and k + 3<br>Under the split condition these two lengths control the repeated blocks. |
| 2 | [`ForceLoop.Carry.formula`](../References/Interfaces/ForceLoop.lean#L23217) | **Take the larger root.** max(q^(1/(k+2)), (BCρ^(k+1))^(1/(k+3)))<br>A bound on the two blocks is equivalent to covering the entire family. |
| 3 | [`ForceLoop.Carry.optimal`](../References/Interfaces/ForceLoop.lean#L23461) | **Certify sharpness.** rate ≤ r < 1<br>Propagation gives a sufficient rate. Repeating an adverse block prevents any smaller uniform rate. |

### 126. Admissible perturbations · The last amplitude

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.quadratic_iff`](../References/Interfaces/ForceLoop.lean#L2202) | **Complete the square.** Aα² + 2Bα + C ≤ 0<br>At a fixed state the force tolerance gives a scalar quadratic. Its leading coefficient is the squared norm of the disturbance. |
| 2 | [`ForceLoop.window_iff`](../References/Interfaces/ForceLoop.lean#L2216) | **Restrict to nonnegative amplitudes.** ‖v + αu‖ ≤ τ<br>A zero direction contributes either the whole ray or the empty set. For a nonzero direction use the two roots when the discriminant is nonnegative. |
| 3 | [`ForceLoop.endpoint_dominates`](../References/Interfaces/ForceLoop.lean#L2262) | **Take the right endpoint.** α ≤ b<br>When a zero disturbance never passes at its own state, every feasible amplitude lies below a feasible upper endpoint. |
| 4 | [`ForceLoop.last_amplitude`](../References/Interfaces/ForceLoop.lean#L2287) | **Compute the supremum.** sup S = sup endpoints<br>Assume the feasible set is nonempty and bounded above. Gaps below the supremum can remain. |

### 127. Local acceleration · A filtered least-squares step

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.iqn_identity`](../References/Interfaces/ForceLoop.lean#L804) | **Separate the history correction.** Δx = Xc − ω(r + Vc)<br>Here X contains differences of the trace, V differences of residuals and c the fitted coefficients. |
| 2 | [`ForceLoop.iqn_step_length`](../References/Interfaces/ForceLoop.lean#L831) | **Control travel.** ‖Δx‖ ≤ (ω + K)‖r‖<br>The projected residual is no larger than the original. The history length bound controls the other term. |
| 3 | [`ForceLoop.iqn_local`](../References/Interfaces/ForceLoop.lean#L893) | **Estimate the nonlinear remainder.** ρ = q + abδ(ω + 2K)<br>The rate combines the linearized residual estimate with the cost of tangent variation. Both norm comparisons enter the estimate. |
| 4 | [`ForceLoop.iqn_solve`](../References/Interfaces/ForceLoop.lean#L1950) | **Keep iterates in the ball.** N(rₙ) ≤ ρⁿ N(r₀)<br>The initial residual and the total allowed travel must fit inside the radius. Under these conditions and ρ below one the iterates converge. |
| 5 | [`ForceLoop.iqn_solve_cutoff`](../References/Interfaces/ForceLoop.lean#L1983) | **Apply the fit bound.** K = √s / (τμ)<br>This result requires the stated coefficient and secant bounds for s columns. It does not cover an arbitrary QR implementation. |

### 128. Physical residual · A fallback step

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.strong_step`](../References/Interfaces/ForceLoop.lean#L4084) | **Estimate a physical update.** q² ≥ 1 − 2mω + L²ω²<br>Use strong monotonicity and Lipschitz continuity on the region of interest. |
| 2 | [`ForceLoop.fallback_decrease`](../References/Interfaces/ForceLoop.lean#L4145) | **Allow reaction error.** ρ ≥ q + (1 + q)η<br>An error of at most η times the physical residual increases the worst contraction factor by at most (1 + q)η. |
| 3 | [`ForceLoop.guarded_convergence`](../References/Interfaces/ForceLoop.lean#L4178) | **Mix accepted and fallback steps.** ‖Rₙ‖ ≤ ρⁿ‖R₀‖<br>Require sufficient decrease and a length bound on each accepted proposal. The radius condition also covers the travel of fallback steps. |

### 129. Joint observations · Adaptive force measurements

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`ForceLoop.Joint.middle_first`](../References/Interfaces/ForceLoop.lean#L18409) | **Read the common component first.** t ≥ adaptiveLevel(h)<br>After observing the shared value, choose one of the two remaining observations. |
| 2 | [`ForceLoop.Joint.sequential_pair`](../References/Interfaces/ForceLoop.lean#L18424) | **Allow either order.** min(endLevel, adaptiveLevel)<br>Compare with the strategy that measures both end components. Adaptivity has value only when the shared-first bound wins. |
| 3 | [`ForceLoop.Joint.cost_curve`](../References/Interfaces/ForceLoop.lean#L19042) | **Account for the full budget.** zero to three readings<br>The separate sharp tests compare observation budgets at fixed tolerance. Three readings determine both outputs. |

### 130. Antiplane shear · From stress to virtual work

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`Antiplane.stress_work`](../References/Antiplane.lean#L32) | **Test the stress field.** div(vτ) = ∇v · τ + v div τ<br>Integrate the product rule with the outward signs on all four faces. |
| 2 | [`Antiplane.weak_form`](../References/Antiplane.lean#L61) | **Apply equilibrium.** −div τ = b<br>The body force is per unit volume. Move its work to the load side. |
| 3 | [`AxialShear.equilibrium`](../References/AxialShear.lean#L63) | **Use symmetric strain.** σ : ε(v) = G ∇w · ∇v<br>The two shear pairs contribute equally in the three-dimensional contraction. |

### 131. Condensation · Work of the interface force

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`Elasticity.potential_blocks`](../References/Elasticity.lean#L104) | **Partition the potential.** K = [A B; Bᵀ D]<br>Separate the interior load from the interface load. |
| 2 | [`Elasticity.loaded_gap`](../References/Elasticity.lean#L114) | **Recover the interior.** u = A⁻¹(f − Bz)<br>At fixed trace, the energy gap is half the interior error squared in the A norm. |
| 3 | [`ReducedWork.increment`](../References/ReducedWork.lean#L51) | **Vary the trace.** S = D − Bᵀ A⁻¹ B<br>The quadratic term uses the condensed stiffness because the interior also moves. |
| 4 | [`ReducedWork.derivative`](../References/ReducedWork.lean#L61) | **Measure the reaction.** dΠ = vᵀ(Sz − d)<br>The directional derivative is the work of the residual force in a virtual trace displacement. |

### 132. Trace transfer · Displacement and force

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`Elasticity.residual_form`](../References/Elasticity.lean#L170) | **Pull back the reaction.** S = N + Pᵀ D P<br>Force transfer is the transpose of displacement interpolation in nodal work coordinates. |
| 2 | [`Elasticity.sweep_formula`](../References/Elasticity.lean#L188) | **Apply the Neumann solve.** z′ = z − ω N⁻¹r<br>The receiver acts on the assembled residual with the specified interface load. |
| 3 | [`Elasticity.nonmatching_dn`](../References/Elasticity.lean#L196) | **Bound the step.** 0 < ω < 2/b<br>Here b is the largest quotient of the assembled stiffness relative to the receiving stiffness. |

### 133. Layered strips · Six free displacements

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`GlobalStrip.interior_work`](../References/GlobalStrip.lean#L28) | **Fix the trace variation.** δz = 0<br>Only the interior rows contribute on this subspace. |
| 2 | [`GlobalStrip.recover_iff`](../References/GlobalStrip.lean#L34) | **Test every free interior row.** Au + Bz = 0<br>The loads in this test act only on the common edge. |
| 3 | [`GlobalStrip.assembled`](../References/GlobalStrip.lean#L49) | **Share the two trace tests.** (Sₗ + Sᵣ)z = p<br>The two outward reactions add. The applied line force enters once. |
| 4 | [`GlobalStrip.exact_field`](../References/GlobalStrip.lean#L75) | **Recover the nodal field.** z = (462, 432) / 745<br>The two recovered interiors and this trace solve the complete eight-cell weak problem. |

### 134. Dirichlet–Neumann · Reversing the receiver

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`Receiver.positive_ratio`](../References/Receiver.lean#L18) | **Check the lower endpoint.** 0 < ℓ ≤ u<br>Both Schur forms are positive on every nonzero trace. |
| 2 | [`Receiver.switch`](../References/Receiver.lean#L26) | **Invert the energy ratios.** [ℓ,u] → [1/u,1/ℓ]<br>The two original extremizers also attain the reversed endpoints in the opposite order. |
| 3 | [`Receiver.reverse_half`](../References/Receiver.lean#L108) | **Use half relaxation.** ℓ > 1/3<br>This strict condition characterizes convergence from every start after reversal. |

### 135. Material layers · A geometric test

| Step | Declaration | Reading |
|---|---|---|
| 1 | [`Strip.positive`](../References/Strip.lean#L51) | **Ground the strip.** K > 0<br>Every free node in the two-layer mesh can reach a clamp along the element legs. |
| 2 | [`Strip.interface_pos`](../References/Strip.lean#L92) | **Eliminate the first pair.** S > 0<br>The two trace degrees of freedom inherit positive definiteness. |
| 3 | [`StripModes.physical`](../References/StripModes.lean#L68) | **Resolve the two modes.** (1,1), (1,−1)<br>The two vertical nodes can move in phase or in opposite directions. |
| 4 | [`LayerOrder.layer_pair`](../References/LayerOrder.lean#L52) | **Reverse the layers.** ℓ = 1, u = 1 + δ<br>The uniform mode has the same stiffness on the two strips. Contrast and geometry affect the other mode. |
| 5 | [`LayerOrder.role_effect`](../References/LayerOrder.lean#L73) | **Compare the half steps.** δ/2 and δ/(2 + 2δ)<br>The receiver with the stiffer interface layer always has a factor below one half. |
| 6 | [`LayerOrder.switch_test`](../References/LayerOrder.lean#L102) | **Use unit cells.** δ = 192/53<br>At contrast five only the right receiver converges from every starting trace at half relaxation. |

## Root modules

The combined export has 26 modules with no incoming reference from a different project module. Both declaration types and proof bodies count. Imports alone do not create an edge. For example, `DDM.Maximum` imports `DDM.Poisson`, but its exported declarations do not refer to any declaration in that module.

A root may use Mathlib, Lean primitives and earlier results within the same file. An independent modern example can therefore be a root. The count in the last column is the number of distinct other modules that refer directly to this module.

| Module | Subject | Example | Located theorems | Direct users |
|---|---|---|---:|---:|
| `Ref.Antiplane` | Equilibrium in antiplane shear | [`Antiplane.weak_form`](../References/Antiplane.lean#L61) | 5 | 1 |
| `DDM.Poisson` | Classical interval solutions | [`DDM.Poisson.primitive`](../DDM/Poisson.lean#L30) | 15 | 8 |
| `DDM.Maximum` | Harmonic comparison on a rectangle | [`DDM.Maximum.compare_abs`](../DDM/Maximum.lean#L120) | 6 | 11 |
| `DDM.Projection` | Weak equations and energy projections | [`DDM.Projection.weak_solution`](../DDM/Projection.lean#L20) | 9 | 11 |
| `DDM.Schur` | Static condensation | [`DDM.Schur.interior_pos`](../DDM/Schur.lean#L31) | 10 | 18 |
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
| `Ref.WeightedRows` | Positive comparison weights | [`WeightedRows.scaling`](../References/WeightedRows.lean#L38) | 4 | 5 |
| `Ref.ForceLoop` | Nonlinear interface forces | [`ForceLoop.ForcePath.ordered_iff`](../References/Interfaces/ForceLoop.lean#L28571) | 1821 | 0 |
| `Ref.DualPrimal` | BDDC weights and primal coupling | [`DualPrimal.spectral_obstruction`](../References/Interfaces/DualPrimal.lean#L2934) | 1735 | 0 |
| `Ref.ColumnCut` | Optimal cuts on nonlinear grids | [`ColumnCut.grounded_cut`](../References/Columns/ColumnCut.lean#L443) | 71 | 0 |
| `Ref.OptimalCut` | Optimal cut for a pair of parallel updates | [`OptimalCut.optimal`](../References/OptimalCut.lean#L212) | 23 | 0 |
| `Ref.TwoPass` | Parallel interface products | [`TwoPass.radius`](../References/TwoPass.lean#L56) | 8 | 1 |
| `Ref.UnpairedRobin` | Mismatched scalar spectra | [`UnpairedRobin.band`](../References/UnpairedRobin.lean#L19) | 7 | 0 |
| `Ref.RestrictedNewton` | Restriction of a Newton update | [`RestrictedNewton.newton_steps`](../References/RestrictedNewton.lean#L82) | 7 | 2 |
| `Ref.PowerMean` | Growth of operator powers | [`PowerMean.complex`](../References/PowerMean.lean#L49) | 7 | 2 |
| `Ref.DenseDraws` | Dense random probes | [`DenseDraws.dense`](../References/DenseDraws.lean#L39) | 2 | 1 |

## Reproduction

Run `python Verification/Scripts/foundations.py` from the root. The command checks every route against the [atlas references](../Supplements/Atlas/dependencies.csv), [reaction references](../Supplements/Probes/edges.csv), [companion references](../References/companion_edges.csv), [column-cut references](../References/Columns/column_graph.csv), [spectral references](../References/Interfaces/spectral_graph.csv) and [coupled solver references](../References/Interfaces/force_graph.csv), recomputes the root set and verifies this index against [the guide](../Visualization/foundations.py). To regenerate it after an intentional change, add `--write`. Run `python Supplements/Atlas/paths.py` to check source hashes and positions.
