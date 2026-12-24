# Starting points in the Lean proofs

[The model](../README.md#the-model) · [3D explorer](../Visualization/explorer.html?raw=1) · [Historical sources](../References/Classical.md) · [More proof paths](../Supplements/Atlas/Paths.md)

## 22 routes through the proofs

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
| `Ref.DualPrimal` | Complementary energy projections | [`DualPrimal.primal_dual`](../References/Interfaces/DualPrimal.lean#L311) | 70 | 0 |
| `Ref.ColumnCut` | Optimal cuts on nonlinear grids | [`ColumnCut.grounded_cut`](../References/Columns/ColumnCut.lean#L443) | 71 | 0 |
| `Ref.OptimalCut` | Optimal cut for a pair of parallel updates | [`OptimalCut.optimal`](../References/OptimalCut.lean#L212) | 23 | 0 |
| `Ref.TwoPass` | Parallel interface products | [`TwoPass.radius`](../References/TwoPass.lean#L56) | 8 | 1 |
| `Ref.UnpairedRobin` | Mismatched scalar spectra | [`UnpairedRobin.band`](../References/UnpairedRobin.lean#L19) | 7 | 0 |
| `Ref.RestrictedNewton` | Restriction of a Newton update | [`RestrictedNewton.newton_steps`](../References/RestrictedNewton.lean#L82) | 7 | 2 |
| `Ref.PowerMean` | Growth of operator powers | [`PowerMean.complex`](../References/PowerMean.lean#L49) | 7 | 2 |
| `Ref.DenseDraws` | Dense random probes | [`DenseDraws.dense`](../References/DenseDraws.lean#L39) | 2 | 1 |

## Reproduction

Run `python Verification/Scripts/foundations.py` from the root. The command checks every route against the [atlas references](../Supplements/Atlas/dependencies.csv), [reaction references](../Supplements/Probes/edges.csv), [companion references](../References/companion_edges.csv) and [column-cut references](../References/Columns/column_graph.csv), recomputes the root set and verifies this index against [the guide](../Visualization/foundations.py). To regenerate it after an intentional change, add `--write`. Run `python Supplements/Atlas/paths.py` to check source hashes and positions.
