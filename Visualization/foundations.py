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
]


def checked_routes(ids, deps, snippets):
    bodies = {(a, b) for a, b, mode in deps if mode & 2}
    result = []
    for title, items in ROUTES:
        steps = [dict(id=ids["DDM." + name], label=label, eq=eq, read=caption)
                 for name, label, eq, caption in items]
        assert all(s["id"] in snippets for s in steps)
        for a, b in zip(steps, steps[1:]):
            assert (a["id"], b["id"]) in bodies, (title, a["label"], b["label"])
        result.append(dict(title=title, steps=steps))
    return result
