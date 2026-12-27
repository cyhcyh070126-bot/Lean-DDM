# Source passages for nonlinear coupling

The [comparison](Reading.md) relates these passages to the results. Page numbers count PDF sheets from one. Each title opens the first listed sheet. A publication link may lead to a revision with different numbering. The dates of arXiv records refer to first submission. Version suffixes identify the PDFs used.

The [machine-readable index](sources.json) records the PDF digests and short page markers. [The checker](sources.py) can compare the exact files with those records. A matching marker locates a passage. Assessing its hypotheses and the interpretation below requires reading the passage in context.

[Coupled subdomains and stopping tests](#coupled-subdomains-and-stopping-tests) · [Nonlinear interface equations and local replacements](#nonlinear-interface-equations-and-local-replacements) · [Defect correction, physical residuals and learned steps](#defect-correction-physical-residuals-and-learned-steps) · [Relaxation, acceleration and stored secants](#relaxation-acceleration-and-stored-secants) · [Location, error direction and robustness](#location-error-direction-and-robustness) · [Switching, transients and critical weights](#switching-transients-and-critical-weights) · [Field accuracy, arithmetic and work](#field-accuracy-arithmetic-and-work)

## Coupled subdomains and stopping tests

**Wang et al.** (2026, arXiv 2606.08796v1). [A Non-Overlapping Schwarz Hybrid Finite Element-Neural Operator Framework for Solid Mechanics on Irregular Domains](<https://arxiv.org/pdf/2606.08796v1#page=8>).

Eq. (27), Algorithm 1, Table 2 and Figs. 5, 6, 9, 10, pp. 8, 9, 11, 15, 16, 20, 21. The monitored norm adds two changes of the subdomain displacement. The field plots and iteration histories motivate separate panels for the physical residual and trace error. [Publication](https://doi.org/10.1016/j.cma.2026.119365)

**Wang et al.** (2026, arXiv 2606.08796v2). [A Non-Overlapping Schwarz Hybrid Finite Element-Neural Operator Framework for Solid Mechanics on Irregular Domains](<https://arxiv.org/pdf/2606.08796v2#page=8>).

Eq. (27), Algorithm 1, Table 2 and Figs. 6, 7, 10, 11, pp. 8, 9, 13, 16, 17, 21, 22. The revised numbering matters for comparing the two versions. The same increment test appears beside the traction exchange. The table compares work and displacement accuracy. [Publication](https://doi.org/10.1016/j.cma.2026.119365)

**Wang et al.** (2025, arXiv 2504.11383v4). [Time Marching Neural Operator FE Coupling: AI Accelerated Physics Modeling](<https://arxiv.org/pdf/2504.11383v4#page=11>).

Algorithms 1 and 2, pp. 11, 13. Overlapping boundary exchange couples an FE model to one or two learned regions. The finite problem here instead transfers an assembled force through a common trace. [Publication](https://doi.org/10.1016/j.cma.2025.118319)

**Huang et al.** (2026, arXiv 2612.21304v1). [Learning Local Solution Maps for Nonlinear Finite Element Static Condensation](<https://arxiv.org/pdf/2612.21304v1#page=7>).

Eqs. (19)–(23), Theorems 4.1–4.2, Corollary 4.1, Algorithm 1, pp. 7, 8, 13, 15, 17, 21. The local maps enter static condensation. A pointwise trace bound uses the residual discrepancy and solve error. A separate uniform bound gives root existence. The field estimate also contains discretization and quadrature terms.

**Gong et al.** (2026, arXiv 2612.35305v1). [Neural Subdomain Solvers for Schwarz Methods: A Study of Generalization and Convergence](<https://arxiv.org/pdf/2612.35305v1#page=15>).

Figs. 7 and 11, pp. 15, 19. Subdomain right-hand sides change during Krylov iteration. Relative prediction errors vary with the eigenmode. These observations motivate direction tests for the assembled force in a different solver.

**Wu et al.** (2024). [Transolver: A Fast Transformer Solver for PDEs on General Geometries](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/wu24r/wu24r.pdf#page=4>).

Eqs. (1)–(4), pp. 4, 5. The architecture learns latent slices, attends across them and returns to mesh points. That construction alone gives no bound on the assembled traction or the derivative of an interface map. [Publication](https://proceedings.mlr.press/v235/wu24r.html)

**Engström** (2024, arXiv 2410.14339v1). [Convergence of the Dirichlet-Neumann method for semilinear elliptic equations](<https://arxiv.org/pdf/2410.14339v1#page=16>).

Theorem 4.2 and Corollary 5.2, pp. 16, 17. The Steklov–Poincaré maps have the differentiability required for local linear convergence under the stated semilinear assumptions. Both a sufficiently close initial trace and sufficiently small relaxation enter the conclusion. [Publication](https://doi.org/10.1137/24M1703550)

**Birken** (2013, arXiv 1309.7766v2). [Termination criteria for inexact fixed point methods](<https://arxiv.org/pdf/1309.7766v2#page=4>).

Theorems 1 and 4, pp. 4, 6. A contraction converts a persistent error to a solution bound. For two nested solves the first error is scaled by the sensitivity of the second. Our exclusion test also needs a lower bound on the observable defect. [Publication](https://doi.org/10.1002/nla.1982)

**Degroote** (2013). [Partitioned Simulation of Fluid–Structure Interaction. Coupling Black-Box Solvers with Quasi-Newton Techniques](<https://backoffice.biblio.ugent.be/download/4239437/8536044#page=31>).

Algorithm 5.1, pp. 31, 32. The interface algorithm collects differences of output and residual, then solves a least-squares problem. The one-column example keeps the output correction and the sign of that residual. [Publication](https://doi.org/10.1007/s11831-013-9085-5)

**Delaissé et al.** (2023). [Quasi-Newton Methods for Partitioned Simulation of Fluid–Structure Interaction Reviewed in the Generalized Broyden Framework](<https://backoffice.biblio.ugent.be/download/01GXRMX0V70A3W5T1BG1V8GY5W/01GXT6A9DM936E5N6XFPQVBP31#page=14>).

Eqs. (67)–(73), Algorithm 2 and Table 5, pp. 14, 15, 16, 24. Residual differences, reuse and filtering determine the secant model. The work comparison concerns partitioned fluid–structure interaction. We specify the singular-value filter separately for the shear experiment. [Publication](https://doi.org/10.1007/s11831-023-09907-y)

## Nonlinear interface equations and local replacements

**Dolean et al.** (2016, arXiv 1605.04419v1). [Nonlinear Preconditioning: How to use a Nonlinear Schwarz Method to Precondition Newton's Method](<https://arxiv.org/pdf/1605.04419v1#page=4>).

Fig. 2.1 and the RASPEN construction, p. 4. A nonlinear Schwarz map supplies a residual for Newton iteration. A slow stationary solve and its Newton acceleration can have very different iteration counts. [Publication](https://doi.org/10.1137/15M102887X)

**Chaouqui et al.** (2021, arXiv 2103.16999v1). [Linear and nonlinear substructured Restricted Additive Schwarz iterations and preconditioning](<https://arxiv.org/pdf/2103.16999v1#page=5>).

Theorems 3.1 and 4.1, two-level extension (5.3), pp. 5, 10, 14. Trace equivalence of the restricted iterations uses an explicit restriction and extension identity. An arbitrary learned trace need not satisfy it. [Publication](https://doi.org/10.1007/s11075-022-01255-5)

**Engström and Hansen** (2021, arXiv 2105.00649v1). [Convergence Analysis of the Nonoverlapping Robin-Robin Method for Nonlinear Elliptic Equations](<https://arxiv.org/pdf/2105.00649v1#page=18>).

Theorem 8.9, p. 18. The Robin exchange is represented by Peaceman–Rachford splitting for a nonlinear interface equation. Its convergence hypotheses include properties of the exact subdomain solutions. [Publication](https://doi.org/10.1137/21M1414942)

**Engström and Hansen** (2023, arXiv 2308.15314v1). [Linearly convergent nonoverlapping domain decomposition methods for quasilinear parabolic equations](<https://arxiv.org/pdf/2308.15314v1#page=24>).

Theorem 2, iterations (7.3) and (7.4), p. 24. Modified Dirichlet–Neumann iterations have a small-parameter linear rate in a parabolic space-time setting. The choice of unknown and the modification both matter for this conclusion. [Publication](https://doi.org/10.1007/s10543-024-01038-5)

**Engström and Hansen** (2023, arXiv 2312.11177v1). [Modified Neumann-Neumann methods for semi- and quasilinear elliptic equations](<https://arxiv.org/pdf/2312.11177v1#page=10>).

Theorems 4.1 and 7.1, Corollary 8.2, pp. 10, 14, 19. For the first modified Neumann–Neumann method the discrete factor is independent of the approximation spaces under the stated assumptions. Our numerical force bounds retain their dependence on the mesh. [Publication](https://doi.org/10.1016/j.apnum.2024.08.011)

**Yin et al.** (2022, arXiv 2203.00003v1). [Interfacing Finite Elements with Deep Neural Operators for Fast Multiscale Modeling of Mechanics Problems](<https://arxiv.org/pdf/2203.00003v1#page=7>).

Algorithm 1, p. 7. One coupling procedure covers coincident and separated boundaries by changing the exchanged data. It provides a direct precedent for replacing one local solve. [Publication](https://doi.org/10.1016/j.cma.2022.115027)

**Taghibakhshi et al.** (2022, arXiv 2205.09833v2). [Learning Interface Conditions in Domain Decomposition Solvers](<https://arxiv.org/pdf/2205.09833v2#page=5>).

Eq. (10) and Theorem 1, p. 5. The loss uses random test directions to probe error propagation in a learned transmission condition. The training objective differs from a tolerance on a returned physical displacement. [Publication](https://doi.org/10.52202/068431-0524)

**Sun et al.** (2023, arXiv 2301.07361v2). [Dirichlet-Neumann learning algorithm for solving elliptic interface problems](<https://arxiv.org/pdf/2301.07361v2#page=6>).

Theorems 3.1–3.2 and Algorithm 3.1, pp. 6, 9, 13. The analysis treats subproblems solved by training along a Dirichlet–Neumann iteration. Freezing a map before the iteration removes this source of changing errors. [Publication](https://doi.org/10.4208/cicp.OA-2024-0046)

**del Pino et al.** (2023, arXiv 2305.19199v1). [A boundary-oriented reduced Schwarz domain decomposition technique for parametric advection-diffusion problems](<https://arxiv.org/pdf/2305.19199v1#page=11>).

Theorem 2, p. 11. The reduced Schwarz bound has a decaying initial term and a persistent term proportional to an approximation tolerance. A small upper bound can certify accuracy. A large one alone cannot exclude it.

**Tezaur et al.** (2025, arXiv 2511.20687v4). [Hybrid coupling with operator inference and the overlapping Schwarz alternating method](<https://arxiv.org/pdf/2511.20687v4#page=11>).

Algorithms 1 and 3, pp. 11, 17. The authors tune the regularization of inferred subdomain models with overlapping coupling in mind. Accuracy of a single local prediction and accuracy in a coupled run are distinct objectives. [Publication](https://doi.org/10.1002/nme.70408)

**Mondal et al.** (2026, arXiv 2609.17837v2). [Adaptive hybrid coupling with operator inference, the overlapping Schwarz alternating method and reinforcement learning](<https://arxiv.org/pdf/2609.17837v2#page=8>).

Adaptive model choice and reward, pp. 8, 12. The reward uses reference information during training and prices switches between fidelities. Our refresh decision instead tests the physical residual at run time.

**Dimola et al.** (2026, arXiv 2607.15171v2). [Multiscale Mixed-Dimensional Simulation via Domain Decomposition and Non-Intrusive Neural Model Order Reduction](<https://arxiv.org/pdf/2607.15171v2#page=6>).

Propositions 1 and 2, pp. 6, 11. The uniform surrogate error is multiplied by a transfer constant and the inverse contraction gap. The discrete Robin contraction is a separate statement. Our bias test asks when a given tolerance is impossible.

**Zhang et al.** (2026, arXiv 2607.17723v1). [A domain decomposition online-learning-enhanced nonlinear elimination preconditioner](<https://arxiv.org/pdf/2607.17723v1#page=5>).

Algorithms 1 and 2, pp. 5, 13. Online approximation enters nonlinear elimination as a preconditioning step. Re-evaluating the physical equations changes which solutions can be accepted.

**Ling et al.** (2026, arXiv 2606.25952v1). [Principal-Part Decomposition for Neural Operator Learning of Dirichlet-to-Neumann Maps](<https://arxiv.org/pdf/2606.25952v1#page=6>).

Theorems 5.2–5.3, p. 6. The map is separated into a principal part and a remainder. A prediction guarantee relative to a distribution of boundary data needs additional control along an iterative trajectory.

**Secchi et al.** (2026, arXiv 2605.12343v1). [Neural-Schwarz Tiling for Geometry-Universal PDE Solving at Scale](<https://arxiv.org/pdf/2605.12343v1#page=15>).

Algorithm 1, p. 15. The construction separates domain preprocessing from repeated Schwarz inference. Our experiment fixes a single interface and checks entry into the region of validity from the specified start.

**Jiang et al.** (2026, arXiv 2608.02036v1). [Convex Neural Energy Elements: Monolithic Finite-Element Assembly of Geometry-Parameterized Neural Operators with Stability and Error Guarantees](<https://arxiv.org/pdf/2608.02036v1#page=5>).

Theorem 2, p. 5. Convex element energies give a lower curvature bound away from admitted nullspaces. This points to an alternative to computing the symmetric part of a possibly nonsymmetric learned reaction.

## Defect correction, physical residuals and learned steps

**Böhmer et al.** (1984). [The Defect Correction Approach](<https://ir.cwi.nl/pub/1831/1831D.pdf#page=5>).

Eqs. (3.10)–(3.11a), p. 5. Applying a cheap solver to a modified right-hand side and applying it to a residual give different iterations for nonlinear maps. The former is the precedent for refreshing an additive force defect. [Publication](https://ir.cwi.nl/pub/1831)

**Désidéri and Hemker** (1995). [Convergence Analysis of the Defect-Correction Iteration for Hyperbolic Problems](<https://ir.cwi.nl/pub/10214/10214D.pdf#page=5>).

Section 1.3, Eqs. (15)–(17), p. 5. The low-order operator drives an iteration for another discretization. A few corrective solves and convergence of the repeated correction require separate analysis. [Publication](https://doi.org/10.1137/0916007)

**Dembo et al.** (1982). [Inexact Newton Methods](<https://wiki.math.ntnu.no/_media/tma4180/2018v/inexactnewton.pdf#page=4>).

Theorem 2.3, p. 4. A uniform relative forcing term below one gives local convergence of inexact Newton under the derivative and invertibility hypotheses. The residual of the linear solve is distinct from the neural force defect. [Publication](https://doi.org/10.1137/0719025)

**Eisenstat and Walker** (1996). [Choosing the Forcing Terms in an Inexact Newton Method](<https://users.wpi.edu/~walker/Papers/forcing_terms%2CSISC_17%2C1996%2C16-32.pdf#page=4>).

Choices 1 and 2, Eqs. (2.1) and (2.6), pp. 4, 5. The authors adapt inner accuracy to nonlinear progress. Our refresh inequality allocates separate tolerances to the force measurement and the corrected solve. [Publication](https://doi.org/10.1137/0917003)

**Ferreira and Svaiter** (2012). [A robust Kantorovich’s theorem on the inexact Newton method with relative residual error tolerance](<https://files.cercomp.ufg.br/weby/up/328/o/RobusInexNew_2012.pdf#page=4>).

Theorem 2.1, p. 4. A majorant and a relative residual tolerance give a convergence region for inexact Newton. The fixed lower growth constant in our displacement test is an additional item to bound. [Publication](https://doi.org/10.1016/j.jco.2012.02.002)

**March et al.** (2011). [Gradient-based multifidelity optimisation for aircraft design using Bayesian model calibration](<https://kiwi.oden.utexas.edu/papers/Multifidelity-optimization-March-Wang-Willcox.pdf#page=3>).

Eqs. (3)–(5), p. 3. Additive model calibration agrees in value and gradient at the current design. This motivates the distinction between a force correction and a force plus tangent correction. [Publication](https://doi.org/10.1017/S0001924000006473)

**Cao et al.** (2022, arXiv 2210.03008v2). [Residual-based error correction for neural operator accelerated infinite-dimensional Bayesian inverse problems](<https://arxiv.org/pdf/2210.03008v2#page=14>).

Eq. (27), p. 14. The quadratic estimate uses Newton equivalence in a neighborhood where the hypotheses hold. The application is Bayesian inversion. The printed equation number changes in the journal. [Publication](https://doi.org/10.1016/j.jcp.2023.112104)

**Cao et al.** (2023). [Residual-based error correction for neural operator accelerated infinite-dimensional Bayesian inverse problems](<https://prashjha.github.io/publication/cao-2022-residual/cao-2022-residual.pdf#page=13>).

Eq. (28), p. 13. The published version identifies the Newton step and gives the local squared-error estimate. A reference stiffness used once in a coupled solve need not be the exact derivative. [Publication](https://doi.org/10.1016/j.jcp.2023.112104)

**Jha** (2024). [Residual-based error corrector operator to enhance accuracy and reliability of neural operator surrogates of nonlinear variational boundary-value problems](<https://prashjha.github.io/publication/jha-2023-corrector/jha-2023-corrector.pdf#page=6>).

Theorems 2 and 3, pp. 6, 7. The analysis covers solvability and bounds for a corrector based on a nonlinear variational problem. Our measured displacement error compares with a fixed FE solution. [Publication](https://doi.org/10.1016/j.cma.2023.116595)

**Jha and Enakoutsa** (manuscript). [Neural Operators with Residual-Based Correction: Applications to Optimization and Bayesian Inference](<https://prashjha.github.io/publication/jha-2026-nop-chapter/jha-2026-nop-chapter.pdf#page=11>).

Theorem 1, p. 11. The quadratic estimate retains a bound on the inverse derivative and regularity along the segment. An inaccurate tangent contributes a first-order term in the certificate here.

**Wu et al.** (2026, arXiv 2602.06842v2). [Are Deep Learning Based Hybrid PDE Solvers Reliable? Why Training Paradigms and Update Strategies Matter](<https://arxiv.org/pdf/2602.06842v2#page=9>).

Algorithms 1 and 2, p. 9. The comparison changes Anderson’s least-squares data from fixed-point residuals to physical residuals. The distinction is essential when the two equations have different zeros. [Publication](https://doi.org/10.1109/mcse.2026.3696587)

**Heaton et al.** (2020, arXiv 2003.01880v3). [Safeguarded Learned Convex Optimization](<https://arxiv.org/pdf/2003.01880v3#page=4>).

Theorem 2, p. 4. The safeguard admits learned steps under a residual test and has a convergent fallback for the specified averaged operator. Our physical test additionally converts the residual into a trace tolerance. [Publication](https://doi.org/10.1609/aaai.v37i6.25950)

**Hsieh et al.** (2019, arXiv 1906.01200v1). [Learning Neural PDE Solvers with Convergence Guarantees](<https://arxiv.org/pdf/1906.01200v1#page=4>).

Theorem 1 and Proposition 2, pp. 4, 6. For a fixed linear iterator, correctness can persist under changes in forcing and boundary values. Changing the nonlinear tangent is outside this transfer argument.

**Wu et al.** (2025, arXiv 2507.17328v2). [A Learning-based Domain Decomposition Method](<https://arxiv.org/pdf/2507.17328v2#page=9>).

Theorem 1, Eq. (12), p. 9. Uniform approximation by some finite composition on a compact set is an existence result. Convergence of one fitted map iterated indefinitely needs a separate argument. [Publication](https://doi.org/10.1016/j.cma.2026.118799)

**Hintermüller and Ning** (2026, arXiv 2611.18992v1). [NeRI: Neural Residual Iteration for Elliptic Operator Equations and Variational Inequalities](<https://arxiv.org/pdf/2611.18992v1#page=5>).

Algorithm 1 and Theorem 3.1, pp. 5, 6. The reduced residual dynamics select a solution in an affine trial space. Even an exact reduced solution can retain error in excluded directions.

**Mukherjee et al.** (2026, arXiv 2603.19165v4). [Rigorous Error Certification for Neural PDE Solvers: From Empirical Residuals to Solution Guarantees](<https://arxiv.org/pdf/2603.19165v4#page=4>).

Definition 2 and Theorems 1–2, p. 4. Compactness and the distribution of residual evaluations enter arguments passing from samples to equation errors. The shear computations instead enclose all traces in selected balls.

**Qiu et al.** (2025, arXiv 2512.21319v1). [Variationally correct operator learning: Reduced basis neural operator with a posteriori error estimation](<https://arxiv.org/pdf/2512.21319v1#page=13>).

Theorem 1, Eq. (55), p. 13. For the specified mixed approximation an error-residual equivalence controls both flux and state. Our bound for a learned interior field accounts separately for an unbalanced interior residual. [Publication](https://doi.org/10.1016/j.cma.2026.119228)

**Ishizaka** (2026, arXiv 2602.01636v3). [Low-order CR--RT equilibrated-flux certification for semilinear problems on anisotropic meshes](<https://arxiv.org/pdf/2602.01636v3#page=7>).

Theorem 3.3, p. 7. The author uses a stability lower bound and admissibility inequalities to localize a semilinear solution. We certify a fixed discrete trace problem, with a separate error budget for the recovered field. [Publication](https://doi.org/10.1016/j.cam.2026.118329)

## Relaxation, acceleration and stored secants

**Fang and Saad** (2009). [Two classes of multisecant methods for nonlinear acceleration](<https://cseweb.ucsd.edu/classes/sp24/cse291-e/papers/Newton/MultisecantFangSaad.pdf#page=9>).

Type II updates and Eq. (16), p. 9. Several inverse updates satisfy the same multisecant conditions. The choice of least-change norm and retained history affects the next step. [Publication](https://doi.org/10.1002/nla.617)

**Zhang et al.** (2018, arXiv 1808.03971v1). [Globally Convergent Type-I Anderson Acceleration for Non-Smooth Fixed-Point Iterations](<https://arxiv.org/pdf/1808.03971v1#page=16>).

Algorithm 3 and Theorem 6, p. 16. The global result applies to a safeguarded type I implementation. A memory length alone does not identify that algorithm. [Publication](https://doi.org/10.1137/18m1232772)

**Evans et al.** (2018, arXiv 1810.08455v2). [A proof that Anderson acceleration improves the convergence rate in linearly converging fixed point methods (but not in those converging quadratically)](<https://arxiv.org/pdf/1810.08455v2#page=11>).

Theorems 4.1–4.2, pp. 11, 12. At depths one and two the first-order residual gain appears alongside higher-order terms. Minimizing the history combination controls only part of a nonlinear step. [Publication](https://doi.org/10.1137/19M1245384)

**Pollock and Rebholz** (2019, arXiv 1909.04638v2). [Anderson acceleration for contractive and noncontractive operators](<https://arxiv.org/pdf/1909.04638v2#page=3>).

Algorithm 2.2, Lemma 4.1 and Theorem 4.3, pp. 3, 7, 9. The depth-one residual estimate is conditional on control of the recent differences. In scalar tests we isolate a nonzero secant denominator explicitly. [Publication](https://doi.org/10.1093/imanum/draa095)

**Chen and Vuik** (2022, arXiv 2202.05295v1). [Non-stationary Anderson acceleration with optimized damping](<https://arxiv.org/pdf/2202.05295v1#page=8>).

Algorithm 3, p. 8. This method optimizes damping in the accelerated iteration. A change in damping cannot remove a fixed load bias from the residual being minimized. [Publication](https://doi.org/10.1016/j.cam.2024.116077)

**Pollock and Rebholz** (2022, arXiv 2211.12953v2). [Filtering for Anderson acceleration](<https://arxiv.org/pdf/2211.12953v2#page=5>).

Algorithms 2.1 and 2.4, pp. 5, 6. Angle filtering removes nearly dependent history columns. Discarding small singular directions of a history matrix is another rule with a different retained subspace. [Publication](https://doi.org/10.1137/22M1536741)

**Tang et al.** (2024, arXiv 2403.14961v2). [Anderson Acceleration with Truncated Gram-Schmidt](<https://arxiv.org/pdf/2403.14961v2#page=3>).

Algorithm 2.1 and Theorem 2.7, pp. 3, 8. A residual estimate for truncated orthogonalization assumes a symmetric positive definite system and constant mixing. Our fitted interface Jacobian need not be symmetric. [Publication](https://doi.org/10.1137/24m1648600)

**Feng et al.** (2024, arXiv 2407.10472v2). [Convergence Analysis of the Alternating Anderson-Picard Method for Nonlinear Fixed-point Problems](<https://arxiv.org/pdf/2407.10472v2#page=6>).

Theorem 3.1, p. 6. The equivalence with a multisecant GMRES step concerns an alternating Anderson–Picard scheme. We report the number of outer steps separately from residual evaluations. [Publication](https://doi.org/10.1137/24m1676922)

**Lepage-Saucier** (2024, arXiv 2408.16920v1). [Anderson acceleration with adaptive relaxation for convergent fixed-point iterations](<https://arxiv.org/pdf/2408.16920v1#page=5>).

Theorem 2.1 and Algorithm 2, pp. 5, 7. Adaptive relaxation is analyzed first in a symmetric linear setting. The shear trajectories use the unclipped Aitken update with a reset for a zero denominator.

**Bian and Li** (2026, arXiv 2609.28950v1). [A nonmonotone globalization framework for Anderson acceleration for contractive and nonexpansive fixed point problems](<https://arxiv.org/pdf/2609.28950v1#page=6>).

Theorem 2.7, p. 6. A nonmonotone globalization rule yields convergence under the hypotheses on the map and acceptance rule. The convergence target is still a zero of the chosen residual.

**Lerman and Zhang** (2026, arXiv 2610.30073v1). [When Windowed Anderson Acceleration Converges Faster](<https://arxiv.org/pdf/2610.30073v1#page=6>).

Theorems 3.1 and 4.1, pp. 6, 8. The polynomial test concerns a windowed method for a linear map. Our bounded-weight calculation allows time variation and measures a different worst case.

**Quartz et al.** (2026, arXiv 2612.02735v1). [On the Global Convergence of Anderson Acceleration](<https://arxiv.org/pdf/2612.02735v1#page=4>).

Theorems 1–2, p. 4. The authors give a sufficient Lipschitz range for depth one and construct divergent deeper iterations even on smooth contractions with unique least-squares solutions. The thresholds do not apply directly to filtered IQN-ILS.

**Cortild and Peypouquet** (2024, arXiv 2401.16870v2). [Krasnoselskii-Mann Iterations: Inertia, Perturbations and Approximation](<https://arxiv.org/pdf/2401.16870v2#page=3>).

Theorem 2.1, p. 3. The perturbed inertial iteration assumes a common fixed point and summability conditions. A persistent reaction offset generally moves the fixed point. [Publication](https://doi.org/10.1007/s10957-024-02600-5)

**Kohlenbach and Pinto** (2021, arXiv 2102.03981v1). [Quantitative translations for viscosity approximation methods in hyperbolic spaces](<https://arxiv.org/pdf/2102.03981v1#page=3>).

Eq. (5), p. 3. The viscosity–Browder construction follows implicit fixed points of convex combinations. We ask how the distance to the physical endpoint varies along a force mixture. [Publication](https://doi.org/10.1016/j.jmaa.2021.125823)

## Location, error direction and robustness

**Dontchev et al.** (2003). [The Radius of Metric Regularity](<https://people.orie.cornell.edu/aslewis/publications/03-radius.pdf#page=5>).

Theorem 1.5, Eq. (1.13), p. 5. In finite dimensions the radius for loss of metric regularity equals the reciprocal regularity modulus. Moving a regular root outside a prescribed accuracy ball is a different event. [Publication](https://doi.org/10.1090/S0002-9947-02-03088-X)

**Dontchev et al.** (2018, arXiv 1807.02198v2). [The Radius of Metric Subregularity](<https://arxiv.org/pdf/1807.02198v2#page=3>).

Definitions of subregularity and strong subregularity, p. 3. An estimate for distance to a solution set does not generally select a particular solution. Our local displacement test fixes the physical zero. [Publication](https://doi.org/10.1007/s11228-019-00523-2)

**Gfrerer and Kruger** (2022, arXiv 2210.13790v2). [The Radius of Metric Regularity Revisited](<https://arxiv.org/pdf/2210.13790v2#page=2>).

Theorem 1.1, p. 2. The perturbation class enters the regularity radius. A force direction scaled by one amplitude and a Lipschitz perturbation of the entire map impose different restrictions. [Publication](https://doi.org/10.1007/s11228-023-00681-4)

**Kuwaranancharoen and Sundaram** (2018, arXiv 1804.07699v2). [On the Location of the Minimizer of the Sum of Two Strongly Convex Functions](<https://arxiv.org/pdf/1804.07699v2#page=2>).

Lemma 1, p. 2. A bound on each gradient gives necessary distance and angle constraints for the minimizer of a sum. We compare two points on a path with both endpoint maps held fixed. [Publication](https://doi.org/10.1109/cdc.2018.8619735)

**Zamani et al.** (2024, arXiv 2403.05467v1). [On the Set of Possible Minimizers of a Sum of Convex Functions](<https://arxiv.org/pdf/2403.05467v1#page=4>).

Theorem 3.4, p. 4. The location bound exploits strong convexity and joint restrictions on the gradients. A general reaction law need not be a gradient. [Publication](https://doi.org/10.1109/LCSYS.2024.3414378)

**Bolte and Pauwels** (2020, arXiv 2001.07999v2). [Curiosities and counterexamples in smooth convex optimization](<https://arxiv.org/pdf/2001.07999v2#page=36>).

Section 5.4, Eq. (31), p. 36. Even a smooth convex regularization path can have infinite length. Monotonicity of the distance from one endpoint would not by itself give a bound on path length. [Publication](https://doi.org/10.1007/s10107-021-01707-1)

**Taylor et al.** (2015, arXiv 1502.05666v6). [Smooth Strongly Convex Interpolation and Exact Worst-case Performance of First-order Methods](<https://arxiv.org/pdf/1502.05666v6#page=10>).

Theorem 4, p. 10. Finite smooth strongly convex interpolation requires pairwise constraints on values and gradients. To claim a sharp counterexample within this class one must also realize the data by a potential. [Publication](https://doi.org/10.1007/s10107-016-1009-3)

**Ryu et al.** (2019, arXiv 1902.09788v4). [Scaled Relative Graph: Nonexpansive operators via 2D Euclidean Geometry](<https://arxiv.org/pdf/1902.09788v4#page=26>).

Theorem 7, p. 26. The scaled relative graph for a composition admits a product rule under geometric assumptions on the operator classes. We instead derive a two-increment inner-product inequality directly. [Publication](https://doi.org/10.1007/s10107-021-01639-w)

**Padoan** (2026, arXiv 2604.02407v2). [Scaled Relative Graphs in Normed Spaces](<https://arxiv.org/pdf/2604.02407v2#page=4>).

Proposition 1, p. 4. The logarithmic norm couples gain and a directional cosine in a normed space. Our sharp path example uses real Hilbert geometry.

**Waldron** (1996). [The error in linear interpolation at the vertices of a simplex](<https://www.math.auckland.ac.nz/~waldron/Preprints/Triangle/triangle.pdf#page=11>).

Theorem 4.1, Eq. (4.2) in the technical report, p. 11. For linear interpolation in a simplex the curvature bound contains the squared circumradius less squared distance to its center. The location of a saved force sample therefore matters. [Publication](https://doi.org/10.1137/S0036142996313154)

**Cao et al.** (2023, arXiv 2307.00358v3). [The Error in Multivariate Linear Extrapolation with Applications to Derivative-Free Optimization](<https://arxiv.org/pdf/2307.00358v3#page=8>).

Theorems 4.1 and 4.4, pp. 8, 11. Affine extrapolation may require signed coefficients. Sharpness in selected cones is a warning against carrying an interpolation constant to arbitrary extrapolation. [Publication](https://doi.org/10.1080/10556788.2026.2678174)

**Lim and McCann** (manuscript). [Geometrical bounds for the variance and recentered moments](<https://www.math.utoronto.ca/mccann/papers/LimMcCann20.pdf#page=2>).

Theorem 1, p. 2. The support geometry limits the variance of a convex combination. This helps interpret a weighted second moment in a history-dependent error budget. [Publication](https://doi.org/10.1287/moor.2021.1125)

**Vasin and Gasnikov** (2026, arXiv 2603.12376v1). [Lower and upper bounds of the convergence rate of gradient methods with composite noise in gradient](<https://arxiv.org/pdf/2603.12376v1#page=2>).

Eq. (8) and Theorem 5.2, pp. 2, 11. Composite gradient error has a relative part and an additive part. The cited rate uses a smoothness and Polyak–Łojasiewicz assumption. Our contraction estimate is in a trace norm.

**Vasin et al.** (2026, arXiv 2610.24863v1). [Adaptive First-Order Methods with Composite Gradient Error](<https://arxiv.org/pdf/2610.24863v1#page=5>).

Theorems 2.2–2.3, p. 5. The adaptive and known-parameter cases have different information about the error. We identify the constants that must be supplied before a residual check is a certificate.

**Vernimmen and Glineur** (2025, arXiv 2506.17145v2). [Worst-case convergence analysis of relatively inexact gradient descent on smooth convex functions](<https://arxiv.org/pdf/2506.17145v2#page=13>).

Theorems 2.3 and 2.4, pp. 13, 25. One-step worst-case rates vary across step-size regimes for relatively inexact gradients. A minimax step for a family of measured force corrections solves a different problem. [Publication](https://doi.org/10.1016/j.neucom.2025.131883)

**Jambulapati et al.** (2023, arXiv 2310.18265v1). [Structured Semidefinite Programming for Recovering Structured Preconditioners](<https://arxiv.org/pdf/2310.18265v1#page=3>).

Outer scaling problem and informal Theorem 1, pp. 3, 5. This scaling minimizes a condition number after diagonal rescaling. The diagnostic weights here change the set of admissible errors while leaving the iteration formula fixed. [Publication](https://doi.org/10.52202/075280-0743)

**Gao et al.** (2023, arXiv 2312.15594v2). [Scalable Approximate Optimal Diagonal Preconditioning](<https://arxiv.org/pdf/2312.15594v2#page=3>).

Theorems 2.1 and 3.1, pp. 3, 4. The semidefinite formulation allows diagonal preconditioners in a subspace. Our critical weight addresses stability for every permitted switching sequence. [Publication](https://doi.org/10.1007/s10589-026-00770-8)

## Switching, transients and critical weights

**Wirth** (2002). [The generalized spectral radius and extremal norms](<https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/wirth/Publikationen/gsr.pdf#page=4>).

Theorem 1.1, p. 4. A compact irreducible family admits a norm attaining its joint spectral radius as an induced bound. Our weight argument uses an explicit cost restriction and scalar observations of products. [Publication](https://doi.org/10.1016/S0024-3795%2801%2900446-3)

**Plischke and Wirth** (2008). [Duality results for the joint spectral radius and transient behavior](<https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/wirth/Publikationen/jsr_dual.pdf#page=7>).

Definitions 4.1 and 4.4, pp. 7, 8. An extremal norm for asymptotic growth and a norm encoding a finite transient bound answer different questions. The stability factor here is allowed to depend on the chosen budget. [Publication](https://doi.org/10.1016/j.laa.2007.12.009)

**Kozyakin** (2008, arXiv 0810.2157v3). [On explicit a priori estimates of the joint spectral radius by the generalized Gelfand formula](<https://arxiv.org/pdf/0810.2157v3#page=8>).

Lemma 2, Eq. (20), p. 8. Irreducibility allows growth in one direction to be transported to other directions by bounded-length products. The axial test in this repository exploits the specific matrices available under its budget. [Publication](https://doi.org/10.1007/s12591-010-0010-1)

**Kozyakin** (2009, arXiv 0909.3170v7). [An explicit Lipschitz constant for the joint spectral radius](<https://arxiv.org/pdf/0909.3170v7#page=3>).

Theorem 1, p. 3. The perturbation estimate compares joint radii through a Hausdorff distance and an irreducibility measure. Our threshold changes the admissible cost of each factor. [Publication](https://doi.org/10.1016/j.laa.2010.01.028)

**Kozyakin et al.** (2009, arXiv 0909.4374v1). [Quasi-Controllability and Estimates of Amplitudes of Transient Regimes in Discrete Systems](<https://arxiv.org/pdf/0909.4374v1#page=3>).

Theorem 4, p. 3. The transient bound uses quasi-controllability and absolute stability. A finite amplification along one individual trajectory would not alone contradict exponential decay.

**Morris** (2011, arXiv 1109.4648v1). [Rank one matrices do not contribute to the failure of the finiteness property](<https://arxiv.org/pdf/1109.4648v1#page=2>).

Eq. (1.1) and Theorem 1.1, p. 2. A rank condition and a strict gap for a finite family can ensure realization by a finite product. We take a supremum over arbitrarily long lists without presuming a maximizing list.

**Ahmadi and Parrilo** (2012). [Joint Spectral Radius of Rank One Matrices and the Maximum Cycle Mean Problem](<https://web.mit.edu/~parrilo/www/pubs/files/AhmadiParrilo-Joint%20spectral%20radius%20of%20rank%20one%20matrices%20and%20the%20maximum%20cycle%20mean%20problem.pdf#page=1>).

Theorem 2.2, p. 1. Finite families of rank-one matrices lead to a maximum cycle mean. The shifted interface updates can have higher rank even when their discrepancies have rank one. [Publication](https://doi.org/10.1109/CDC.2012.6425992)

**Breuillard** (2021, arXiv 2103.09089v2). [On the joint spectral radius](<https://arxiv.org/pdf/2103.09089v2#page=2>).

Theorems 1–2, p. 2. For a bounded family with positive joint spectral radius the normalized spectral radii of products have unit limit superior. The axial witness in our criterion uses a particular matrix entry. [Publication](https://doi.org/10.1007/978-3-031-05331-3_1)

**Ahmadi et al.** (2011, arXiv 1111.3427v2). [Joint Spectral Radius and Path-Complete Graph Lyapunov Functions](<https://arxiv.org/pdf/1111.3427v2#page=7>).

Theorem 2.4, p. 7. A path-complete graph of Lyapunov inequalities gives an upper bound for arbitrary switching. Our explicit quadratic certificate is one possible sufficient test. [Publication](https://doi.org/10.1137/110855272)

**Philippe et al.** (2015, arXiv 1503.06984v3). [Stability of discrete-time switching systems with constrained switching sequences](<https://arxiv.org/pdf/1503.06984v3#page=4>).

Theorem 2.3, p. 4. When switching obeys a graph, a compatible family of norms characterizes stability. We allow the load-independent cost constraint at each factor without a transition graph. [Publication](https://doi.org/10.1016/j.automatica.2016.05.015)

**Mason and Wirth** (2013, arXiv 1306.3814v1). [Extremal norms for positive linear inclusions](<https://arxiv.org/pdf/1306.3814v1#page=8>).

Theorem 3.2, p. 8. Boundedness at unit joint spectral radius follows here under cone invariance and irreducibility. A restriction on the work of a linear discrepancy alone does not impose entrywise positivity. [Publication](https://doi.org/10.1016/j.laa.2013.11.020)

**Epperlein and Wirth** (2023, arXiv 2311.18633v2). [The joint spectral radius is pointwise Hölder continuous](<https://arxiv.org/pdf/2311.18633v2#page=17>).

Theorem 16, p. 17. The modulus for an increasing family of matrix sets depends on the reducibility index. We prove the critical weight by comparing finite products directly. [Publication](https://doi.org/10.1016/j.laa.2024.09.016)

**Mejstrik and Reif** (2023, arXiv 2308.05244v2). [Hybrid approach to the joint spectral radius computation](<https://arxiv.org/pdf/2308.05244v2#page=5>).

Theorem 2.3, p. 5. A bounded product tree certifies an upper bound under a covering hypothesis. Sampling products up to a fixed depth alone cannot certify the all-depth threshold. [Publication](https://doi.org/10.1016/j.laa.2025.06.024)

## Field accuracy, arithmetic and work

**Huynh et al.** (2011 manuscript). [A Static Condensation Reduced Basis Element Method: Approximation and a Posteriori Error Estimation](<https://www.dam.brown.edu/AFOSR_MURI_pub/HKP_RBcomponents_M2AN_Patera_Static.pdf#page=11>).

Proposition 3.1, Eq. (51), p. 11. A perturbation smaller than the least eigenvalue preserves definiteness of the reduced system. Our nonlinear reaction test evaluates growth on a specified neighborhood. [Publication](https://doi.org/10.1051/m2an/2012022)

**Buhr et al.** (2019, arXiv 1902.08300v2). [Localized model reduction for parameterized problems](<https://arxiv.org/pdf/1902.08300v2#page=17>).

Theorem 4.1, Eq. (34), p. 17. The transfer modes yield optimal local spaces for a specified approximation problem. The choice of trace norm also affects how our field errors are observed.

**Bertrand and Boffi** (2019, arXiv 1907.00440v1). [The Prager-Synge theorem in reconstruction based a posteriori error estimation](<https://arxiv.org/pdf/1907.00440v1#page=5>).

Theorem 2.2, Eq. (2.6), p. 5. The Prager–Synge identity pairs a conforming displacement with an equilibrated flux. Our field lift controls a discrete displacement without assuming an equilibrated learned stress.

**Huang et al.** (2025, arXiv 2504.00510v2). [Operator Learning with Domain Decomposition for Geometry Generalization in PDE Solving](<https://arxiv.org/pdf/2504.00510v2#page=5>).

Algorithm 1 and Theorem 1, pp. 5, 6. The additive Schwarz comparison includes preprocessing and postprocessing in the definition of the learned solve. For our nonoverlapping problem the corresponding output is an assembled interface force.

**Czarnecki et al.** (2017, arXiv 1706.04859v3). [Sobolev Training for Neural Networks](<https://arxiv.org/pdf/1706.04859v3#page=4>).

Theorems 1 and 2, p. 4. Value and derivative approximation can be imposed together, with a compatibility restriction on the targets. Our bar study perturbs the derivative at fixed force value.

**Liang and Gao** (2026, arXiv 2606.31921v2). [Interface-Aware Neural Newton Preconditioning for Robust Cohesive Zone Model Simulations](<https://arxiv.org/pdf/2606.31921v2#page=6>).

Algorithm 1, p. 6. Here a neural model intervenes after a failed Newton step and predicts a modified start. This role keeps the physical residual in the solve and differs from replacing the subdomain reaction.

**Gantner et al.** (2020, arXiv 2003.10785v1). [Rate optimality of adaptive finite element methods with respect to the overall computational costs](<https://arxiv.org/pdf/2003.10785v1#page=8>).

Theorem 4, Eq. (24), p. 8. Full linear convergence of a quasi-error counts solver iterations as well as mesh changes under estimator and stopping assumptions. [Publication](https://doi.org/10.1090/mcom/3654)

**Haberl et al.** (2020, arXiv 2004.13137v1). [Convergence and quasi-optimal cost of adaptive algorithms for nonlinear operators including iterative linearization and algebraic solver](<https://arxiv.org/pdf/2004.13137v1#page=11>).

Theorem 4, Eq. (29), p. 11. The multi-index estimate incorporates linearization, algebraic error and estimation. Our work count fixes the mesh and prices different kinds of force evaluation. [Publication](https://doi.org/10.1007/s00211-021-01176-w)

**Brunner et al.** (2022, arXiv 2212.00353v6). [Adaptive FEM with quasi-optimal overall cost for nonsymmetric linear elliptic PDEs](<https://arxiv.org/pdf/2212.00353v6#page=9>).

Theorem 4.1, p. 9. Full convergence of an adaptive inexact method for nonsymmetric elliptic systems uses separate parameters for the nested iterations. Our restart analysis also keeps separate error budgets. [Publication](https://doi.org/10.1093/imanum/drad039)

**Bringmann et al.** (2023, arXiv 2311.15738v5). [On full linear convergence and optimal complexity of adaptive FEM with inexact solver](<https://arxiv.org/pdf/2311.15738v5#page=15>).

Theorem 16 and Proposition 20, pp. 15, 20. The rate for Algorithm C counts inner iterations. The nonlinear application uses uniform slope bounds. For the cubic shear law we bound the slope on a verified strain range. [Publication](https://doi.org/10.1016/j.camwa.2024.12.013)

**Castelli and Lessard** (2011, arXiv 1112.5052v1). [A method to rigorously enclose eigendecompositions of interval matrices](<https://arxiv.org/pdf/1112.5052v1#page=4>).

Theorem 2.1 and Lemma 2.3, pp. 4, 5. The radius inequalities certify a local fixed point and its uniqueness for an eigenpair calculation. We use the same type of invariance and derivative tests on a different finite system.

**Johansson** (2016, arXiv 1611.02831v1). [Arb: Efficient Arbitrary-Precision Midpoint-Radius Interval Arithmetic](<https://arxiv.org/pdf/1611.02831v1#page=2>).

Midpoint-radius types and precision control, pp. 2, 3. Ball arithmetic encloses roundoff through a center and a radius. The numerical replay must still justify that its inputs represent the intended coefficients and that the region covers every state used. [Publication](https://doi.org/10.1109/TC.2017.2690633)

[Study](README.md) · [Comparison](Reading.md) · [Data and verification](Data.md)
