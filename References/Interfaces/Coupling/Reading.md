# Classical interface estimates and learned reactions

The central distinction is the equation being solved. In a preconditioner the model selects a step for the physical residual. A learned reaction in place of a subdomain changes the residual itself. At a fixed load a small increment, a zero of the learned residual and a trace within a prescribed distance of the FE solution are three separate observations.

The [source index](Sources.md) lists the passages used for comparison. Its page numbers refer to the linked PDFs. The [mathematical inventory](../ForceProofs.md) identifies which statements have Lean proofs.

## From subdomain solves to trace errors

An exact subdomain solve leaves a map from trace values to reactions. On a shared interface, testing both sides against the same virtual displacement determines the sign and the dual transfer. Engström derives local Dirichlet–Neumann convergence for semilinear equations in [Theorem 4.2 and Corollary 5.2](https://arxiv.org/pdf/2410.14339v1#page=16) using properties of the exact trace maps. The initial trace and relaxation both enter the hypotheses. The [modified Neumann–Neumann result](https://arxiv.org/pdf/2312.11177v1#page=19) gives a mesh-independent factor under its discrete assumptions. The [shear computation](Shear.md) instead bounds the assembled maps separately on each pair of meshes.

For inexact local solves Birken’s [Theorems 1 and 4](https://arxiv.org/pdf/1309.7766v2#page=4) show why the error in the first solve must be propagated through the second. [Theorem 2 of del Pino et al.](https://arxiv.org/pdf/2305.19199v1#page=11) gives a decaying term and a residual contribution for reduced Schwarz iteration. [Proposition 1 of Dimola et al.](https://arxiv.org/pdf/2607.15171v2#page=6) gives a corresponding limit superior for a contractive iteration with stable assembly of surrogate perturbations. In our notation a uniform update error $b$ and a contraction factor $q$ give a contribution $b/(1-q)$. The quantity $b$ is measured **after** transfer and response of the neighboring subdomain. It cannot generally be replaced by a training loss on fields.

[Huang et al., Theorem 4.1 and Corollary 4.1](https://arxiv.org/pdf/2612.21304v1#page=13) separate a conditional trace estimate from the existence of a learned root. Theorem 4.2 also accounts for field approximation and quadrature. We fix the discrete FE reference. Our [lower bound](Bounds.md) excludes any trace satisfying both tolerances when the assembled discrepancy at the physical solution is too large. A lower growth bound gives the converse safety test for **each** returned state in its domain. The [branch calculation](Path.md) concerns **existence** along a one-parameter family. It includes sharp uniform order conditions and examples in which the admissible amplitudes are disconnected.

## Assembly, acceleration and stopping

[Wang et al., Algorithm 1](https://arxiv.org/pdf/2504.11383v4#page=11) exchange displacement data across an overlap. Their [nonoverlapping formulation](https://arxiv.org/pdf/2606.08796v2#page=8) uses traction transfer. In the latter paper Eq. (27) adds the two norms of successive changes in subdomain displacement. At a fixed point both changes vanish, including at a fixed point with a biased force. We measure the change in **trace** separately from the two assembled residuals. The two increment measures have different domains and normalizations.

A method can find a zero of the supplied residual quickly and still violate the physical tolerance. [Degroote, Algorithm 5.1](https://backoffice.biblio.ugent.be/download/4239437/8536044#page=32) and [Delaissé et al., Eqs. (67)–(73) and Algorithm 2](https://backoffice.biblio.ugent.be/download/01GXRMX0V70A3W5T1BG1V8GY5W/01GXT6A9DM936E5N6XFPQVBP31#page=14) motivate the output and residual differences in the least-squares step. The latter algorithm and the QR filter are on PDF sheet 16. The shear code uses a singular-value cutoff with the stated memory and fallback. In the [scalar bar](Bar.md) untruncated Aitken and current-minus-history IQN have explicit limits. The limit proofs require the precise secant rules there.

The [filtering analysis of Pollock and Rebholz](https://arxiv.org/pdf/2211.12953v2#page=5) distinguishes small angles between columns from large differences in their sizes. [Quartz et al., Theorems 1–2](https://arxiv.org/pdf/2612.02735v1#page=4) exhibit a strong dependence on memory in unfiltered Anderson acceleration. The arbitrary-depth divergence construction there requires depth at least two. Neither result decides convergence of a filtered IQN implementation on our maps. The accelerated shear histories establish finite stopping events.

## What a physical evaluation buys

The [defect-correction iterations](https://ir.cwi.nl/pub/1831/1831D.pdf#page=5) in Eqs. (3.10) and (3.11a) distinguish a residual correction from a change of right-hand side. Our [restart](Restart.md) uses one physical measurement followed by a selectable number of learned updates. The extremal scalar example attains the bound for **all** restart lengths with the same laws. This makes it possible to characterize both a fixed accuracy budget and convergence for every choice of restart lengths.

A derivative changes the conclusion. [Cao et al., Eq. (27) in the preprint](https://arxiv.org/pdf/2210.03008v2#page=14) and [Eq. (28) in the journal](https://prashjha.github.io/publication/cao-2022-residual/cao-2022-residual.pdf#page=13) use equivalence with a Newton step for local quadratic error reduction. [Jha’s Theorems 2–3](https://prashjha.github.io/publication/jha-2023-corrector/jha-2023-corrector.pdf#page=6) analyze a variational corrector. For an approximate interior field our [tangent transfer](Correction.md) gives the reaction after one free Newton step. For the cheaper fixed reference solve we minimize a bound over an interval of common step sizes. A numerical improvement from that solve carries no claim of quadratic convergence.

The work estimates count distinct operations. [Haberl et al., Theorem 4](https://arxiv.org/pdf/2004.13137v1#page=11) and [Bringmann et al., Theorem 16](https://arxiv.org/pdf/2311.15738v5#page=15) track inner iterations in adaptive FEM. Here the mesh is fixed and the cost of a refresh depends on how far the interior solve is taken. For the cubic flux the slope bound holds on an enclosed strain range.

## Relation to the figures

| Observables | Comparison with the literature |
|---|---|
| Reference field, learned field and absolute error | Wang et al., [v1](https://arxiv.org/pdf/2606.08796v1#page=15), Figs. 5 and 9, and [v2](https://arxiv.org/pdf/2606.08796v2#page=16), Figs. 6 and 10. Here the plotted field is the displacement for a specified shear load. |
| Iteration histories | Figs. 6 and 10 in v1, Figs. 7 and 11 in v2. We retain iteration as the horizontal coordinate and separate the trace change, proxy residual, physical residual and trace error. |
| Mode and direction dependence | [Gong et al., Figs. 7 and 11](https://arxiv.org/pdf/2612.35305v1#page=15) compare subdomain vector norms along Krylov iterations and accuracy by eigenmode. We use prescribed load shapes and assembled force directions. |
| Counts and work | Table 2 in both versions of Wang et al. and [Table 5 of Delaissé et al.](https://backoffice.biblio.ugent.be/download/01GXRMX0V70A3W5T1BG1V8GY5W/01GXT6A9DM936E5N6XFPQVBP31#page=24) motivate reporting work alongside accuracy. Our counts come from [the saved runs](Data.md). |
| Amplitude, stability and measurement cost | The path, extremal examples and restart plots use the equations and data in this study. The [weight plot](Weights.md) concerns products of admissible error operators. Its horizontal coordinate has a different meaning from the fraction of a learned reaction. |

## Search and scope

The search through 27 December 2026 covered arXiv titles and abstracts, primary journal and conference pages, author manuscripts, and references in the papers above. Queries combined *nonlinear Steklov–Poincaré*, *inexact Schwarz*, *learned subdomain*, *neural static condensation*, *neural Dirichlet-to-Neumann*, *defect correction*, *multifidelity calibration*, *Anderson filtering*, *IQN-ILS*, *fixed-point path*, *joint spectral radius* and *critical weight*. Publication records were compared with manuscript titles and authors where available. The source index counts editions, including distinct versions of a paper. It is a selected reading list. It makes no priority claim.

The triangle inequalities and the classical perturbed contraction estimate are background. The specific comparisons to check for possible earlier results are the two sharp [ordering tests](Path.md), the [all-length refresh budget](Restart.md), the [finite scalar test design](Bounds.md) and the [finite-product weight formula](Weights.md). Each has its own quantifiers and its own adversarial class. The papers above provide related estimates and methods. They do not certify the fitted weights or the calculations reported here.

[Study overview](README.md) · [Sources](Reading.md) · [Lean proof index](../ForceProofs.md) · [All plates](figures/coupling.pdf)
