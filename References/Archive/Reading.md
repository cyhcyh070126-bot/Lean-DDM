# From weighted maximum norms to paired rates

[Comparison table](comparison.csv) · [Source fingerprints](reading.csv) · [Weighted proof](../WeightedSchwarz.md) · [One or two steps](../TwoPass.md)

Two of the 481 DOI leads outside the frozen index led directly to the checks below. The other six files were selected to compare related methods and follow the arguments beyond the bibliography's year range. The locators use PDF page numbers, including any cover. Each claim refers to the linked edition.

## Earlier formulations

- **1993.** [Cowsar, Theorem 4, (11)–(14)](https://ntrs.nasa.gov/api/citations/19940019207/downloads/19940019207.pdf#page=7) treats nonconforming elements of Lagrange type. A stable decomposition controls the lower spectral bound. Interactions between the subspaces enter the upper bound through strengthened Cauchy–Schwarz constants. The [NASA catalogue](https://ntrs.nasa.gov/citations/19940019207) dates this work to November 1993. Do not use its 1994 identifier as a publication year or conflate this item with the mixed method under `Cowsar:1995:BDD`.
- **1996.** [Tidriri, ICASE 96-4](https://ntrs.nasa.gov/api/citations/19960047581/downloads/19960047581.pdf#page=3) investigates compressible flow, with the [introduction](https://ntrs.nasa.gov/api/citations/19960047581/downloads/19960047581.pdf#page=5) describing the use of Schwarz and matrix-free Newton–Krylov. This is evidence of an early application. It supplies no proof of the restriction identity in [our nonlinear argument](../RestrictedNewton.md). Keep `Tidriri:2001:DSN` as a separate record.
- **1997.** [Frommer, Schwandt and Szyld, Lemma 2.1 and Theorem 3.1](https://etna.ricam.oeaw.ac.at/vol.5.1997/pp48-61.dir/pp48-61.pdf#page=4) derive a norm bound by scaling the entries with a positive vector. Their convergence statement includes the asynchronous assumptions in Definition 1.2. Our traversal reads the current state on each visit. Delayed data would require a different argument.
- **1999.** [Frommer and Szyld](https://link.springer.com/article/10.1007/s002110050449) appear as reference 6 in [Bru et al.](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=15). This is a bibliographic link. We have no theorem-level comparison for that edition.

## Two records found in the historical comparison

**2004 · `Bru:2004:OAM`.** [Theorem 2](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=7) treats the damped additive method for real H-matrices. Read the positive damping requirement with [equation (8)](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=3). Zero would leave the iterate unchanged. [Theorem 6](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=10) analyzes the successive product. The [Lean derivation](../HSchwarz.lean#L42) treats both in error coordinates under a common finite cover and a nonnegative inverse of the comparison matrix. [Theorem 5](https://personales.upv.es/~rbru/Additive-H-matrices.pdf#page=9) requires (32)–(33) on the inexact local matrices. Our [endpoint obstruction](../SchwarzEndpoint.lean) tests a separate residual condition.

**2008 · `Dohrmann:2008:DDL`.** [Dohrmann, Klawonn and Widlund, Theorem 3.1](https://cs.nyu.edu/~widlund/070685841.pdf#page=5) give a condition number bound for their two-dimensional overlapping additive construction,

```math
\kappa(P_{\mathrm{ad}})\le C(1+H/\delta)(1+\log(H/h))^2 .
```

The initial partition uses John subdomains with shape-regular triangulations. The constant depends on the John and Poincaré parameters, coloring and shape regularity. The operator includes a coarse correction. Counting the number of patches at a coordinate does not give this result. In particular, the displayed estimate grows when the overlap decreases with fixed subdomain diameter. This geometric theorem remains a target.

## Dependence of the constants on the discretization

**2007.** [Li and Widlund, Assumption 1](https://www.math.kent.edu/~li/Papers/LiCMAME.pdf#page=10) bound averaging in the broken energy seminorm. [Assumption 2](https://www.math.kent.edu/~li/Papers/LiCMAME.pdf#page=18) requires a common multigrid factor strictly below one. In [Theorem 3](https://www.math.kent.edu/~li/Papers/LiCMAME.pdf#page=19) the preconditioned quadratic form lies between $c$ and $C\Phi_2(H,h)$ times the original energy. Even if $c$ and $C$ are independent of the mesh and number of subdomains, one must still estimate $\Phi_2$. These statements use the authors' manuscript. The [journal version](https://www.sciencedirect.com/science/article/abs/pii/S0045782506002611) has different pagination.

**2012.** [Gander, Loisel and Szyld, Theorem 3.2](https://pure.hw.ac.uk/ws/portalfiles/portal/9225249/szyld2.pdf#page=9) use the two interface maps in (3.16). The [proof and four-point test](../TwoPass.md) distinguish a full return from one parallel update. The spectral bound concerns asymptotic rates. A one-step operator norm may still exceed one.

**2026.** [Landajuela, Theorem 2](https://arxiv.org/pdf/2606.14181v1#page=5) treats a common eigenbasis. Our [parameter test](../UnpairedRobin.md) distinguishes the aligned geometric mean from the minimax choice when the pairing of the scalar eigenvalues is unknown.

## Recheck the editions

Use `python References/Archive/check.py --pdf-map FILE` with a JSON object whose keys are the eight `edition` values in [reading.csv](reading.csv) and whose values are paths to the corresponding PDFs. The default offline check verifies metadata and links against the reading notes. The optional check compares the file bytes.
