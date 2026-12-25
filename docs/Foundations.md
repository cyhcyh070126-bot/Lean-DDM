# Starting points in the Lean proofs

[The model](../README.md#the-model) · [3D explorer](../Visualization/explorer.html?raw=1) · [Historical sources](../References/Classical.md) · [More proof paths](../Supplements/Atlas/Paths.md)

## 55 routes through the proofs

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

## Root modules

The combined export has 24 modules with no incoming reference from a different project module. Both declaration types and proof bodies count. Imports alone do not create an edge. For example, `DDM.Maximum` imports `DDM.Poisson`, but its exported declarations do not refer to any declaration in that module.

A root may use Mathlib, Lean primitives and earlier results within the same file. An independent modern example can therefore be a root. The count in the last column is the number of distinct other modules that refer directly to this module.

| Module | Subject | Example | Located theorems | Direct users |
|---|---|---|---:|---:|
| `DDM.Poisson` | Classical interval solutions | [`DDM.Poisson.primitive`](../DDM/Poisson.lean#L30) | 15 | 8 |
| `DDM.Maximum` | Harmonic comparison on a rectangle | [`DDM.Maximum.compare_abs`](../DDM/Maximum.lean#L120) | 6 | 11 |
| `DDM.Projection` | Weak equations and energy projections | [`DDM.Projection.weak_solution`](../DDM/Projection.lean#L20) | 9 | 11 |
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
| `Ref.WeightedRows` | Positive comparison weights | [`WeightedRows.scaling`](../References/WeightedRows.lean#L38) | 4 | 5 |
| `Ref.DualPrimal` | BDDC weights and primal coupling | [`DualPrimal.spectral_obstruction`](../References/Interfaces/DualPrimal.lean#L2934) | 655 | 0 |
| `Ref.ColumnCut` | Optimal cuts on nonlinear grids | [`ColumnCut.grounded_cut`](../References/Columns/ColumnCut.lean#L443) | 71 | 0 |
| `Ref.OptimalCut` | Optimal cut for a pair of parallel updates | [`OptimalCut.optimal`](../References/OptimalCut.lean#L212) | 23 | 0 |
| `Ref.TwoPass` | Parallel interface products | [`TwoPass.radius`](../References/TwoPass.lean#L56) | 8 | 1 |
| `Ref.UnpairedRobin` | Mismatched scalar spectra | [`UnpairedRobin.band`](../References/UnpairedRobin.lean#L19) | 7 | 0 |
| `Ref.RestrictedNewton` | Restriction of a Newton update | [`RestrictedNewton.newton_steps`](../References/RestrictedNewton.lean#L82) | 7 | 2 |
| `Ref.PowerMean` | Growth of operator powers | [`PowerMean.complex`](../References/PowerMean.lean#L49) | 7 | 2 |
| `Ref.DenseDraws` | Dense random probes | [`DenseDraws.dense`](../References/DenseDraws.lean#L39) | 2 | 1 |

## Reproduction

Run `python Verification/Scripts/foundations.py` from the root. The command checks every route against the [atlas references](../Supplements/Atlas/dependencies.csv), [reaction references](../Supplements/Probes/edges.csv), [companion references](../References/companion_edges.csv) and [column-cut references](../References/Columns/column_graph.csv), recomputes the root set and verifies this index against [the guide](../Visualization/foundations.py). To regenerate it after an intentional change, add `--write`. Run `python Supplements/Atlas/paths.py` to check source hashes and positions.
