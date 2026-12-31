# Choosing the cut in a parallel Poisson update

The question concerns the first two updates measured on the entire grid. The [RAS setting](../../References/TwoPass.md) uses homogeneous endpoint errors, the one-dimensional uniform Dirichlet stencil, exact overlapping solves and disjoint retained rows. The comparison in [Gander, Loisel and Szyld, equations (2.5) and (2.9)](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=6) supplies the iteration context. The finite-step cut problem is a separate deduction here.

1. Index the real field by the interior sites of a grid with $L$ intervals. Assume $0<b<a<L$ and retain the left values through $m$, where $b\le m<a$. Construct the parallel operator from the two affine Dirichlet extensions of the incoming values at $a$ and $b$.
2. Evaluate each branch twice. At the exchange sites the two-step factor is $q=b(L-a)/(a(L-b))$. The peak on the left occurs at $m$ and the peak on the right at $m+1$ for the constant unit input. This input also attains the operator norm bound for all cuts.
3. Divide the two peak bounds by the same positive factor. Their crossing is $x=b(L-1)/(L-a+b)$. Show that $b\le x\le a-1$. Before the crossing the right peak decreases strictly. After it the left peak increases strictly.
4. Prove admissibility and optimality by comparing the two integer neighbors of $x$. Include an integral crossing, a one-cut overlap and ties between distinct cuts. Keep the two-step norm distinct from the asymptotic trace factor.
5. For the [direct rule](../../References/TwoPass.md#a-direct-integer-formula), compare the right branch at one integer with the left branch at the next. With $d=L-a+b$, prove that a cut is legal and optimal exactly when $md\le bL\le (m+1)d$. Use the quotient and remainder to enumerate every solution, including ties.

The [finite sweep](../../References/Figures/cuts.csv) tests a separate residual implementation. Its range limits only the experimental check.
