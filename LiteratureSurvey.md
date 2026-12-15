# Literature survey and formalization choices

[Home](README.md) · [Reading records](References/reading.json) · [Citation data](References/history.json) · [Verified declarations](TheoremInventory.json)

Start with the [classical reading guide](References/Classical.md) and the [49 statement groups](References/ClassicIndex.md). The guide follows the construction of [rectangular solutions, stopping bounds and layered transmission](References/Classical.md). A [comparison with Lean-PF](Blueprint/ResearchAudit.md) examines how the quantifiers in an asymptotic statement affect its interpretation.

## From boundary problems to interface solvers

| Date | Source and evidence | Role in Lean-DDM |
|---|---|---|
| 1869 / 1870 | [Gander’s historical account](https://etna.ricam.oeaw.ac.at/vol.31.2008/pp228-255.dir/pp228-255.pdf), [the printed Schwarz article](https://www.e-rara.ch/zut/content/zoom/29398855?query=Schwarz) and [catalogue record](https://books.google.com/books/about/Ueber_einen_Grenz%C3%BCbergang_durch_alterni.html?id=tMcxYAAACAAJ) | Preserve the historical date and the printed edition separately. The original disk and square motivate a different rectangular proof. |
| 1964 | [Céa, Annales de l’Institut Fourier 14(2)](https://archive.numdam.org/articles/10.5802/aif.181/), bibliography and article entry | We give a modern coercive quasi-optimality argument. |
| 1986 | [Bjørstad and Widlund, SIAM J. Numer. Anal. 23, 1097–1120](https://doi.org/10.1137/0723075), bibliographic lead | Substructuring motivates the discrete Schur interface. |
| 1991 | [Farhat and Roux on FETI](https://doi.org/10.1002/nme.1620320604), bibliography | Dual constraints, local nullspaces and coarse problems remain open here. Our matrix analysis uses a positive definite anchor. |
| 1992 | [Xu, SIAM Review 34, 581–613](https://doi.org/10.1137/1034116), [§4.1](https://numerik.mi.fu-berlin.de/wiki/SS_2020/NumericsIII_Dokumente/Xu92.pdf#page=12), Theorems 4.1 and 4.4 | Exact projection variants with explicit sufficient bounds for parallel and ordered corrections. |
| 2002 | [Xu and Zikatanov, JAMS 15, 573–597](https://doi.org/10.1090/S0894-0347-02-00398-3), bibliography and abstract | Relating exact product norms to optimal decompositions remains a target. |
| 2003 | [Dohrmann on constrained energy minimization](https://doi.org/10.1137/S1064827502412887), bibliography | The Schur energy minimum is a precursor to BDDC. Constraints and scaling still require analysis. |
| 2005 | [Toselli and Widlund](https://doi.org/10.1007/b137868), [Chapter 2, p. 40](https://ndl.ethernet.edu.et/bitstream/123456789/22450/1/Andrea%20Toselli.pdf#page=54), Assumption 2.2 | Our constant C bounds the sum of squared norms in a common energy space. Inexact solves, strengthened Cauchy–Schwarz and uniform mesh constants are separate assumptions. |
| 2006 | [Gander on optimized Schwarz](https://doi.org/10.1137/S0036142903425409), bibliographic lead | A scalar reflection over a mode interval supplies a tractable minimax test. |
| 2008 | [Gander, ETNA 31, 228–255](https://etna.ricam.oeaw.ac.at/volumes/2001-2010/vol31/abstract.php?pages=228-255), [§3 and Fig. 3.1](https://etna.ricam.oeaw.ac.at/vol.31.2008/pp228-255.dir/pp228-255.pdf#page=8) | Compare boundary data, overlap, update schedules and the sequential Robin convention. |

## Acceleration and learned responses

| Date | Reading | What carries over |
|---|---|---|
| 2008 | [Küttler and Wall](https://doi.org/10.1007/s00466-008-0255-5) | Dynamic relaxation motivates the scalar example. Aitken’s scalar identity does not settle vector relaxation. |
| 2009–2010 | [Haelterman et al. on QN–LS](https://doi.org/10.1137/070710469), [IQN–ILS and GMRES](https://doi.org/10.1137/090750354), [Degroote et al., §4, (11a,b)](https://backoffice.biblio.ugent.be/download/940207/940246#page=10) | Track input, output and residual difference columns separately. One-column equivalence and the multicolumn balance identity use explicit assumptions. |
| 2016 / 2021 | [RASPEN](https://arxiv.org/abs/1605.04419) and [SRASPEN](https://arxiv.org/abs/2103.16999), preprint abstracts | Distinguish a local nonlinear solve, outer interface root finding and nonlinear preconditioning. |
| 2017 / 2022 | Mota, Tezaur and collaborators via [references 24 and 25](https://arxiv.org/html/2504.11383v1) | Solid mechanics, transient integration, recovered stress and nonlinear constitutive laws require their own checks. |
| 2019 / 2020 | [DeepONet](https://arxiv.org/abs/1910.03193) and [Spenke et al. on multivector updates](https://doi.org/10.1016/j.cma.2019.112810) | The experiment uses a branch–trunk representation. History reuse and inverse Jacobian maintenance remain separate tasks. |
| 2024 | [Machine learning and domain decomposition methods](https://link.springer.com/article/10.1007/s44207-024-00003-y), §5.2 | Replacing a subdomain, learning transmission conditions and learning a preconditioner are distinct. The experiment addresses replacement. |
| 2025 | [Wang et al., overlapping FEM–NO](https://arxiv.org/html/2504.11383v1), Algorithm 1 | The one-dimensional model perturbs the first displacement transfer only. It omits time stepping, additional relaxation and interpolation. |
| 2025 | [Worst-case analysis of relatively inexact gradient descent](https://arxiv.org/html/2506.17145v1), introduction | The reference is the true gradient. We measure error relative to the received correction and supply a change of variables in MatrixEnergy.rescaling. |
| 2026 | [Nonoverlapping FEM–NO](https://arxiv.org/html/2606.08796#S2.SS3), §2.3, Algorithm 1, (26)–(27). The [publication DOI](https://doi.org/10.1016/j.cma.2026.119365) has issued year 2027 in the snapshot. | The finite element side receives a previous traction. The operator takes displacements, then interface stress is mixed and projected. The paper monitors displacement changes. Our model concerns assembled nodal reactions. |

For outward reactions, discrete balance reads $r_N(x)+r_D(x)=0$. Stress requires an oriented normal to give traction. Obtaining nodal forces further requires integration against boundary basis functions. Our discrete model begins with assembled reactions. The force-mixing identity in [Bar](DDM/Bar.lean) assumes a scalar affine response and compatible history. It does not imply general equivalence of stress and displacement relaxation.

## Other proof libraries

- [MIT LAMM](https://github.com/lamm-mit/multiscale-fracture-lean) organizes conditional propagation results from potentials, chains and continuum models. Its [pinned renderer](https://github.com/lamm-mit/multiscale-fracture-lean/tree/6f32aaf17294dfb8ec21b880b705d37b4b0c9917/viz) supplies the layout with module branches and declaration leaves. The Apache 2.0 [license](ThirdParty/LAMM/LICENSE) and [notice](ThirdParty/LAMM/NOTICE) remain in the repository. We did not import its fracture model or replay its proofs.
- [Lean-PF](https://github.com/dazhizhao/Lean-PF) separates the [visualization](https://github.com/dazhizhao/Lean-PF/tree/main/visualization) from [declaration references](https://github.com/dazhizhao/Lean-PF/blob/main/verification/proof_graph.json). Its length-scale analysis helped motivate separate tests of agreement at a solution and contraction near it. Our comparison uses source and published records.
- [Meta ATLAS](https://github.com/facebookresearch/atlas-lean/blob/main/v1/README.md), [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint) and [ProofGraph](https://proofgraph.org/) inform indexing, readable arguments and graph analysis. This project currently uses Markdown, a Lean environment extractor and offline SVG.
- [PDEAtlas](https://lean-dojo.github.io/PDEAtlas/index.html), [OpenMath](https://github.com/uw-math-ai/OpenMath) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) are leads for PDE foundations and review practice. Public descriptions and directories were inspected. Versions, licenses and individual declarations need further review.
- [SciLean](https://github.com/lecopivo/SciLean) and [Lean Computational Mathematics](https://github.com/the-numerical-proving-ground/lean-computational-mathematics) are candidates for later reuse. Mathlib is the current direct external mathematics dependency.

## Evidence and next searches

The [Crossref snapshot](References/crossref.json) contains 1,041 fields from 40 seeds, 646 DOI-bearing records, 644 distinct pairs and 395 fields without a DOI. It contains 512 titled entries and five unresolved DOI mismatches. Follow the [primary index](References/ClassicIndex.md) for editions, locators and fingerprints. These sets overlap. The graph runs from cited work to citing work.

Before transferring a theorem, check its original conditions against the local statement. Next trace the implications between density, closed sums and stable splittings from Babuška’s 1958 corollaries to Ciaramella–Gander III, Theorem 2.6. Preserve [the evidence](References/reading.json) for any mismatch. Other search terms include relative inexact Richardson, defect correction, adaptive model switching, surrogate management, preconditioned trace error and non-intrusive global–local coupling. Proof acceptance, a first implementation and mathematical novelty require separate evidence.
