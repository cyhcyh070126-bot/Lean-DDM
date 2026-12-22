"""Guided reading paths. Each consecutive pair must be a Lean body reference."""

ROUTES = [
    ("Interval · Poisson to Schwarz", [
        ("Poisson.primitive", "The first integral", "F′(x) = f(x)",
         "For continuous f, differentiate the integral from 0 to x. A second integration will give a particular solution of the local problem."),
        ("Poisson.shifted", "Two boundary constants", "u(x) = G(x) + c + (x − s)m",
         "Here G is the second integral of f. Adding an affine function preserves the equation u″ = f."),
        ("Poisson.equation", "Local Poisson equation", "u″ = f",
         "Choose the two affine coefficients from the boundary data. The endpoint identities are separate lemmas in the same file."),
        ("Schwarz.left_error", "A boundary error travels inward", "eₗ(x) = (x/a) eₗ(a)",
         "The two solutions use the same load and left boundary value. Their difference is affine and vanishes at the left endpoint."),
        ("Schwarz.transfer", "One full exchange", "q = b(L − a) / [a(L − b)]",
         "The left solve transmits b/a of its input error. The right solve returns a fraction (L − a)/(L − b) of that value."),
        ("Schwarz.geometric", "Repeated exchange", "eₙ = qⁿ e₀",
         "Iteration gives the exact signed trace error. Positive overlap makes q smaller than one. With coincident cuts q equals one.")]),
    ("Rectangles · Boundary comparison", [
        ("Maximum.compare_abs", "Harmonic comparison", "|u(x,y)| ≤ mx + k",
         "An affine upper bound for the absolute value on all four edges also bounds the harmonic function inside."),
        ("Strips.from_right", "Linear barrier", "|u(x,y)| ≤ (x/a) M",
         "Zero values on three sides and an absolute bound M at the right edge give an interior estimate."),
        ("Strips.both", "Both subdomain fields", "Eₙ ≤ M qⁿ",
         "Transfer the bound across both strips. Here M bounds the initial incoming error, and E measures the larger uniform local error."),
        ("Rectangle.end_to_end", "Solution on the union", "Uₙ → u,   Vₙ → u",
         "Compatible continuous Dirichlet data and a valid initial trace give a run. Both sequences converge uniformly on their own rectangles to the unique global solution.")]),
    ("Weak problem · Galerkin and Céa", [
        ("Projection.galerkin", "Galerkin orthogonality", "a(u − w, v) = 0   for v ∈ W",
         "Subtract the full and restricted weak equations on their common test space."),
        ("Projection.cea", "Best approximation bound", "‖u − w‖ ≤ (M/α) ‖u − v‖",
         "Use boundedness M, positive coercivity α and orthogonality. The estimate holds for every comparison vector v in W.")]),
    ("Energy · Xu–Zikatanov identity", [
        ("Projection.energy", "One orthogonal correction", "‖x‖² = ‖Px‖² + ‖x − Px‖²",
         "In the chosen energy inner product, the removed component is orthogonal to the remaining error."),
        ("Many.split_drop", "Loss over a sweep", "Δ(i :: l, x) = ‖Pᵢx‖² + Δ(l, x − Pᵢx)",
         "Separate the energy removed at the first visit from that removed by all later visits."),
        ("XZ.attain", "A splitting from the sweep", "x − Sx = Σᵢ dᵢ",
         "The actual corrections split the loss vector. The theorem also identifies the cost of that particular splitting."),
        ("XZ.threshold", "Splitting cost and energy loss", "‖x‖² ≤ (1 + c) Δ(x)",
         "For nonnegative c, admissibility of the splitting budget is equivalent to this inequality for every x."),
        ("XZ.norm_iff", "Operator norm bound", "‖S‖² ≤ 1 − 1/(1 + c)",
         "A bound on the ordered splitting cost is equivalent to a bound on the squared norm of the product."),
        ("XZ.identity", "The sharp constant", "‖S‖² = 1 − 1/(1 + c∗)",
         "For a nontrivial Hilbert space and a finite visit list whose algebraic sum is the full space, take the optimal splitting cost.")]),
    ("Two materials · Dirichlet–Neumann", [
        ("Layers.trace_gap", "Prescribed displacement to returned trace", "δtᵣ = −ρ δtₗ",
         "Cut a rod at c. With positive coefficients k and j the stiffness ratio is ρ = k(L − c)/(jc). Both spatial derivatives point right."),
        ("Layers.one_round", "Relaxed trace error", "eₙ₊₁ = [1 − ω(1 + ρ)] eₙ",
         "Take a convex or extrapolated combination of the old and returned values, then subtract the equilibrium trace."),
        ("Layers.trace_iff", "Sharp relaxation interval", "0 < ω < 2/(1 + ρ)",
         "All initial traces converge exactly for this open interval. Outside it the error factor has magnitude at least one."),
        ("Layers.uniform_iff", "Recovery on both intervals", "uₗ → uₗ∗,   uᵣ → uᵣ∗",
         "The same interval is necessary and sufficient for uniform convergence of both reconstructed fields for every starting trace.")]),
    ("Blocks · Static condensation", [
        ("Schur.interior_pos", "Interior stiffness", "K ≻ 0  ⇒  A ≻ 0",
         "Restrict a real positive definite block matrix to interior degrees of freedom."),
        ("Schur.inner_row", "Recover the interior", "u = A⁻¹(f − Bλ)",
         "Invert the interior equation for a fixed interface vector λ."),
        ("Schur.condensation", "The reduced system", "S = D − BᵀA⁻¹B",
         "Solving the full system is equivalent to interior recovery together with the Schur equation for the trace.")]),
    ("Interfaces · Balance and relaxation", [
        ("Interface.balance_iff", "Balance the outward reactions", "(N + D)λ = f + g",
         "Sum the two outward reactions. Their cancellation is exactly the assembled interface equation."),
        ("SharpDN.dirichlet_neumann", "Convergence from every trace", "0 < ω < 2/β",
         "For N positive definite and D positive semidefinite on a nonempty finite trace space, β is the largest generalized eigenvalue of (N + D, N).")]),
    ("Nonlinear fields · Residual test", [
        ("Projection.energy", "Trace and interior components", "‖x‖² = ‖Px‖² + ‖x − Px‖²",
         "In the nonlinear application P projects onto the reference harmonic extension space."),
        ("NonlinearLift.decrease", "Projected error decrease", "‖Pe′‖² + (1 − q²)‖e‖² ≤ ‖Pe‖²",
         "The projected step and the interior residual test give an energy inequality, with q = L + η(1 + L)."),
        ("NonlinearLift.convergence", "Convergence of the field", "‖uₙ − z‖² → 0",
         "The projected estimate controls the full error along an admissible sequence when q is below one."),
        ("NonlinearLift.nonlinear_solve", "Equilibrium and stopping", "‖R(uₙ)‖ ≤ ε  ⇒  ‖uₙ − z‖ ≤ ε",
         "For the specified rational material law, the theorem proves existence of a fallback and a unique equilibrium, and gives the first stopping index for every admissible run.")]),
    ("Weighted Schwarz · From a row to a full sweep", [
        ("WeightedRows.row", "Separate the diagonal", "|aᵢᵢ xᵢ| ≤ |(Ax)ᵢ| + μ |aᵢᵢ| wᵢ R",
         "With positive weights w and weighted error at most R, bound the off-diagonal sum by the row ratio μ."),
        ("SchwarzPatch.estimate", "Allow a local residual", "|yᵢ| ≤ (μ M + ε R) wᵢ",
         "The updated vector has weighted size at most M. The row residual is measured relative to the incoming envelope R."),
        ("SchwarzPatch.shrink", "Control updated sites", "|yᵢ| ≤ (μ + ε) R wᵢ",
         "An exterior value cannot exceed the incoming bound. With μ + ε below one, an interior maximum cannot exceed it either."),
        ("WeightedSweep.visits", "Track each visit", "R stays valid throughout",
         "A list of patch solves preserves the envelope. A site that has been visited retains the improved bound."),
        ("WeightedSweep.multiplicative", "Cover all sites", "q = μ + ε",
         "Coverage gives the smaller bound at every site at the end of a multiplicative sweep."),
        ("SchwarzRate.successive_limit", "Repeat the sweep", "q < 1  ⇒  eₙ → 0",
         "Use fixed local maps satisfying the scaled residual condition for all incoming errors."),
        ("HSchwarz.full", "Solve the exact patches", "ε = 0",
         "A nonnegative inverse of the comparison matrix supplies suitable weights. The exact solves give convergence of both ordered and properly damped simultaneous updates.")]),
    ("Parallel RAS · One update or two?", [
        ("TwoPass.interface", "Compress an eigenmode", "CBv = λu,  DAu = λv",
         "For an eigenvector (x,y) of the parallel update use the two traces u = Cy and v = Dx."),
        ("TwoPass.eigen_bound", "Bound the product", "|λ|² ≤ ‖CB‖ ‖DA‖",
         "For nonzero λ both trace norms are positive. Multiply the inequalities and cancel those norms."),
        ("TwoPass.radius", "Count one update", "ρ(T) ≤ √P",
         "In finite dimension take the supremum over eigenvalues with P the product of the two norms."),
        ("PoissonFour.exact_radius", "Exhibit a sharp mode", "ρ(T) = 1/4",
         "On four interior sites, two overlapping three-site solves produce a mode attaining the square-root bound."),
        ("PoissonFour.one_step", "Test the rate convention", "P = 1/16 < ρ(T)",
         "Using the product itself as a per-update bound fails for this restricted additive Schwarz iteration.")]),
    ("Sampling · A guarantee after choosing the operator", [
        ("ProbeCaps.direction", "Cover directions", "c ‖u‖ ≤ |⟨u,xᵢ⟩|",
         "Normalize any nonzero vector and select a probe with sufficient absolute inner product."),
        ("ProbeCaps.sufficient", "Use the adjoint", "c ‖A‖ ≤ maxᵢ ‖Axᵢ‖",
         "Apply the directional bound to adjoint images and use the equality of the two operator norms."),
        ("ProbeCaps.exact_iff", "Check necessity", "Coverage ⇔ uniform estimate",
         "For positive c, rank-one tests give the converse when the inequality must hold for every bounded linear map."),
        ("ProbeSets.simultaneous", "Cover a finite family of cells", "Pr(success) ≥ 1 − N(1 − q)ᵐ⁺¹",
         "Use m + 1 independent draws with probability at least q per prescribed cell. On the event that all N cells are hit the estimate holds simultaneously for every map.")]),
    ("Newton · How two inexact solves drift apart", [
        ("NewtonDefect.identity", "Keep the residual signs", "B Δ = model discrepancies + Rr − s",
         "The reduced derivative applied to the update gap contains both model discrepancies, the restricted full residual and the negative reduced residual."),
        ("NewtonDefect.restricted_residual", "Use global agreement", "B Δ = Rr − s",
         "Differentiating agreement of the full and reduced maps removes the two model terms."),
        ("NewtonBudget.forcing", "Use a common tolerance", "β ‖Δ‖ ≤ 2η ‖R‖ ‖F(u)‖",
         "Use a lower bound for the reduced derivative and apply the relative tolerance separately to each solve."),
        ("NewtonBudget.invariant", "Control later inputs", "qₙ τ + bₙ ≤ τ",
         "If the reduced update propagates the discrepancy with factor qₙ and the one-step allowance is bₙ, an initial discrepancy at most τ stays below or equal to τ.")]),
    ("Robin mismatch · A limit of the default", [
        ("UnpairedRobin.band", "Check a common mode", "r < 1  ⇔  g − f < 2p",
         "For a single unrelaxed exchange with positive f, g and p, compare |p − g| with p + f."),
        ("UnpairedRobin.exceeds", "Test the geometric mean", "f = 1, g = 16, p = 4",
         "The rate is 12/5 for these two positive impedances. Sharing an eigenbasis does not force equal paired eigenvalues.")]),
    ("Optimal cut · The first two updates", [
        ("OptimalCut.step_left", "Reconstruct the left field", "(T e)ⱼ = (j/a) eₐ",
         "The left subdomain retains the sites through m. Its artificial boundary takes the previous value at a."),
        ("OptimalCut.pair_left", "Return across the overlap", "(T² e)ⱼ = q(j/b) eᵦ",
         "After a second update the left field depends on the old value at b. The right field has the complementary slope."),
        ("OptimalCut.gain_lower", "Attain both peaks", "G(m) ≤ ‖T²‖∞",
         "The input equal to one at every interior site attains the left and right peaks at m and m+1."),
        ("OptimalCut.exact_gain", "Identify the norm", "G(m) = ‖T²‖∞",
         "The row bound matches the attained lower bound in the maximum norm."),
        ("OptimalCut.optimal", "Compare two legal cuts", "x = b(L−1)/(L−a+b)",
         "Take the smaller gain at the floor and ceiling of x. Either one may attain it, and both can tie.")]),
]


def checked_routes(ids, deps, snippets):
    bodies = {(a, b) for a, b, mode in deps if mode & 2}
    result = []
    for title, items in ROUTES:
        steps = [dict(id=ids[name if name in ids else "DDM." + name], label=label, eq=eq, read=caption)
                 for name, label, eq, caption in items]
        assert all(s["id"] in snippets for s in steps)
        for a, b in zip(steps, steps[1:]):
            assert (a["id"], b["id"]) in bodies, (title, a["label"], b["label"])
        result.append(dict(title=title, steps=steps))
    return result
