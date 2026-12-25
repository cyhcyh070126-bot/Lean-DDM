# Scalar averaging in constrained substructuring

[Results and experiments](Contrast.md) · [Derivation](../../docs/Blueprint/Contrast.md) · [PDF editions and page markers](scaling_sources.csv) · [Preprint metadata](../preprints.csv)

The question is how much of the local Schur operators is needed to choose a single scalar averaging weight. Three earlier results delimit the question. The abstract auxiliary-space estimate supplies the spectral interval, the face eigenproblem supplies a jump quotient, and real matrix orthogonality supplies a general mechanism for an extremizing direction.

## Averaging and elimination

[Dohrmann (2003)](https://epubs.siam.org/doi/10.1137/S1064827502412887) constructs the preconditioner by constrained energy minimization. [Anderson and Duffin (1969)](https://www.sciencedirect.com/science/article/pii/0022247X69902005) give the matrix parallel sum. For positive definite local forms its energy on a jump $d$ is

```math
\begin{aligned}
J_d&=d^\top B(A+B)^{-1}A d\\[6pt]
   &=\min_{x-y=d}\{x^\top A x+y^\top B y\}.
\end{aligned}
```

The order matters. Here $A$ and $B$ are full trace matrices, including the primal variables. Restrict the argument $d$ after evaluating the minimum. Replacing both matrices by their principal blocks on the jump space before minimizing suppresses common primal motion. The [three-coordinate calculation](Contrast.md#one-hidden-link) measures that difference.

Pechstein and Dohrmann distinguish face blocks from further reductions in the [published article](https://etna.ricam.oeaw.ac.at/volumes/2011-2020/vol46/abstract.php?pages=273-336). The locators below refer to the technical report. Its equation (65) gives the face cost when the first side receives weight $t$. Its Lemma 5.14 treats a particular local constraint strategy. Here the denominator uses one common primal value on the two sides, and the jump problem gives the exact extremum for the whole two-subdomain operator. A localized bound for many faces requires its own argument.

| Source and locator | Comparison |
|---|---|
| [Li and Widlund (2005), Theorem 1](https://cs.nyu.edu/media/publications/TR2004-857.pdf#page=22) | Compare the two preconditioned spectra under their precise assembly conventions. The spectral unit mode in this study follows from a separate kernel argument. |
| [Mandel and Sousedík (2007), Lemma 4.1](https://arxiv.org/pdf/0708.4031v1#page=6) | A left inverse and a positive definite auxiliary problem give the basic spectral interval. The Lean proof uses the variational solve explicitly. |
| [Mandel, Sousedík and Dohrmann (2008), Theorem 14](https://arxiv.org/pdf/0712.3977v2#page=11) | The multispace comparison explains why different realizations can have the same nontrivial spectrum. Here only the two-space construction is used. |
| [Sousedík and Mandel (2008), Theorem 6.2](https://arxiv.org/pdf/0802.4328v3#page=15) | Their identification concerns P-FETI-DP and BDDC preconditioners. The scalar minimization below stays on the primal side. |
| [Mandel, Sousedík and Šístek (2009), Theorem 1](https://arxiv.org/pdf/0910.5863v2#page=5) | The adaptive construction starts with a global spectral bound. Restricting admissible jumps changes that bound. |
| [Lee (2013), Lemma 4.1](https://cs.nyu.edu/media/publications/TR2013-958.pdf#page=7) | The lower bound for deluxe plate preconditioning motivates checking the lower spectral endpoint separately. |
| [Beirão da Veiga et al. (2013), Theorem 4.4](https://cs.nyu.edu/media/publications/TR2013-955.pdf#page=10) | Corner constraints for two-dimensional isogeometric discretizations lead to a mesh estimate under specific geometric assumptions. |
| [Calvo (2014), Theorem 6.2](https://cs.nyu.edu/media/publications/TR2014-965.pdf#page=14) | The analysis for irregular curl-conforming subdomains uses different trace estimates. The scalar grid argument uses nodal traces. |
| [Calvo and Widlund (2015), Lemma 2.1](https://cs.nyu.edu/media/publications/TR2015-979.pdf#page=7) | An omitted face eigenvalue controls the remaining jump. Their choice of primal constraints is distinct from selecting a scalar after fixing those constraints. |
| [Pechstein and Dohrmann (2016), Theorem 2.8](https://ricamwww.ricam.oeaw.ac.at/files/reports/16/rep16-20.pdf#page=10) | The global jump projection is complementary to assembled averaging. Its role here is to transfer an attained bound to an eigenmode. |
| [Pechstein and Dohrmann (2016), Lemma 5.10](https://ricamwww.ricam.oeaw.ac.at/files/reports/16/rep16-20.pdf#page=34) | The identity for a parallel sum underlies the full matrix scaling calculation. |
| [Pechstein and Dohrmann (2016), (65)](https://ricamwww.ricam.oeaw.ac.at/files/reports/16/rep16-20.pdf#page=35) | Taking scalar weights on the face gives the numerator of the restricted jump quotient. |
| [Pechstein and Dohrmann (2016), Lemma 5.14](https://ricamwww.ricam.oeaw.ac.at/files/reports/16/rep16-20.pdf#page=36) | Strategy 4 uses a reduced face eigenproblem with its own constraint assumptions. Its quotient has the reciprocal orientation to the cost used here. |
| [Pechstein and Dohrmann (2016), Corollary 6.1](https://ricamwww.ricam.oeaw.ac.at/files/reports/16/rep16-20.pdf#page=45) | Deluxe weights turn the numerator matrix into a parallel sum. The scalar obstruction does not extend to arbitrary matrix weights. |
| [Kim, Chung and Wang (2016), Theorem 1](https://arxiv.org/pdf/1606.07560v1#page=16) | The adaptive three-dimensional estimate depends on an eigenvalue tolerance and local topology. The examples here keep the primal space fixed. |
| [Dohrmann, Pierson and Widlund (2019), Theorem 1](https://cs.nyu.edu/media/publications/TR2019-993.pdf#page=10) | The vertex-based approximation acts on a coarse solve with a path hypothesis. The present auxiliary solve is exact. |
| [Heinlein et al. (2020), 4.1. Variations](https://epub.oeaw.ac.at/0xc1aa5572_0x003c1ad0.pdf#page=15) | Beam configurations test the placement of large coefficients. The two inclusion grids below use a different prescribed geometry. |
| [Badia, Martín and Nguyen (2020), Theorem 3](https://arxiv.org/pdf/2001.07289v1#page=4) | The subobject analysis bounds the spectrum by changing the auxiliary space. Here only the averaging map varies. |
| [Brown, He and MacLachlan (2021), Theorem 3.2](https://arxiv.org/pdf/2108.01841v1#page=7) | The Fourier analysis locates the lower endpoint for its periodic operators. The finite networks require no translation invariance. |
| [Na and Xu (2022), Theorem 3.2](https://arxiv.org/pdf/2212.12216v1#page=8) | Symmetry simplifies the interface iteration for high contrast. A relaxation parameter and an averaging weight belong to different operators. |

## One active direction

Equip the domain of jumps with the parallel-sum norm. Equip the product of the two trace spaces with the block energy norm. The map

```math
T_t d=((1-t)d,-td)
```

is affine in $t$. Its squared operator norm is the largest jump quotient. At a minimizing weight the operator is Birkhoff–James orthogonal to the derivative of this affine path. Choose orthonormal bases in the two energy norms and pad the rectangular matrices with zero columns. Since the optimal norm is positive, a norm-attaining unit vector cannot have a nonzero component in the padded coordinates. The real matrix criterion therefore furnishes a stationary maximizing jump.

The abstract precedent is [Bhatia and Šemrl (1999)](https://www.sciencedirect.com/science/article/pii/S0024379598101349). For real matrices the relevant statement is Theorem 2.6 of Roy, Senapati and Sain below. The [Lean argument](DualPrimal.lean#L2283) proves this instance directly by compactness, the parallelogram identity and the intermediate value theorem. It also yields the explicit relative loss for another weight. Orthogonality alone does not compare two systems whose observations coincide.

| Source and locator | Comparison |
|---|---|
| [Tarcsay (2015), Theorem 2.1](https://arxiv.org/pdf/1501.01922v1#page=3) | Orthogonal projection yields a variational representation of the parallel sum. Here strict positivity gives a unique minimizing split. |
| [Tarcsay and Titkos (2020), Corollary 2.3](https://arxiv.org/pdf/2002.01714v1#page=6) | Positive block completion allows singular blocks under a range condition. Strict positivity here permits ordinary inverses. |
| [Faber, Liesen and Tichý (2013), (1.4)](https://arxiv.org/pdf/1302.5535v1#page=2) | Ideal and worst-case GMRES illustrate why exchanging the order of two extrema requires proof. Polynomial residuals need separate arguments. |
| [Sain (2016), Theorem 2.2](https://arxiv.org/pdf/1607.08488v1#page=3) | Opposite one-sided tests characterize real operator orthogonality. This is the closest abstract analogue of the two active jumps. |
| [Sain, Paul and Mal (2018), Theorem 2.2](https://arxiv.org/pdf/1810.04845v1#page=3) | Connected norm-attaining sets up to sign yield a single witness. The Lean argument uses the nullspace of a nonnegative quadratic form. |
| [Choi and Kim (2021), Proposition 2.3](https://arxiv.org/pdf/2101.08407v1#page=4) | A density statement for multilinear maps concerns another space and a different quantifier. It does not establish existence for each interface. |
| [Roy, Senapati and Sain (2024), Theorem 2.6](https://arxiv.org/pdf/2407.13713v1#page=5) | Their proof of the real matrix criterion yields a single stationary norm-attaining direction after an isometric change of coordinates and zero padding. |

## Other trace spaces and solvers

| Source and locator | Comparison |
|---|---|
| [Šístek et al. (2011), numerical results](https://arxiv.org/pdf/1101.1775v3#page=12) | Parallel Stokes experiments involve an indefinite saddle point system. They do not justify the use of a positive definite quotient for the full problem. |
| [Šístek, Březina and Sousedík (2015), 8. Numerical results](https://arxiv.org/pdf/1504.07085v1#page=17) | The mixed-hybrid flow examples use combined dimensions and motivate testing how interfaces are represented. |
| [Kůs and Šístek (2017), 5. Numerical results](https://arxiv.org/pdf/1703.06494v1#page=25) | The adaptive Poisson and elasticity runs change the mesh topology. The grid experiment here keeps the two sides reflected. |
| [Peng, Shu and Wang (2017), Theorem 4.1](https://arxiv.org/pdf/1704.07674v1#page=15) | Mortar assembly also gives an averaging and inverse factorization, but its transfer operators must be specified to compare traces. |
| [Bertoluzza, Pennacchio and Prada (2017), Corollary 4.3](https://arxiv.org/pdf/1708.03599v3#page=13) | The virtual element estimate uses a discrete trace argument. The reflected-grid result below uses elementwise comparability instead. |
| [Huynh, Pavarino and Scacchi (2021), Theorem 5.2](https://arxiv.org/pdf/2101.02959v2#page=10) | The bidomain estimate for deluxe solvers depends on both material and time discretization parameters. |
| [Bevilacqua, Klawonn and Lanser (2024), Table 1](https://arxiv.org/pdf/2409.02860v1#page=6) | The Stokes comparison varies subdomain count and viscosity patterns. Here only two subdomains are present. |
| [Chu, Pavarino and Zampini (2025), Theorem 5.7](https://arxiv.org/pdf/2504.04859v1#page=17) | The three-field Biot estimate is a block-system result with mesh dependence. Its hypotheses differ from the network model. |
| [Badia et al. (2025), Theorem 3.2](https://arxiv.org/pdf/2506.11956v2#page=13) | The hybrid polytopal estimate requires regular coarse faces and appropriate degrees of freedom. These assumptions matter for a future nonmatching extension. |
| [Antil, Kirk and Rakhimov (2026), Theorem 4.1](https://arxiv.org/pdf/2609.09541v1#page=23) | The broken Schur operator for constrained control has a Fredholm and kernel analysis. A positive energy norm requires additional justification there. |
| [Tu, Zeng and Zhang (2026), Theorem 4.8](https://arxiv.org/pdf/2612.29614v1#page=12) | The complex reaction–diffusion analysis bounds an operator for a GMRES argument under three specified assumptions. A real SPD spectral ratio cannot replace that argument. |

## Matrix averaging and related optimization problems

The [matrix comparison](Contrast.md#matrix-weights-on-the-same-data) uses a known face minimizer and compares it with a restricted class of scalar decisions. The first four entries below concern domain decomposition. The last six separate classical inequalities and diagonal preconditioning from this information constraint. The preprint dates refer to the first postings. For Ghadimi et al. the link identifies the retitled third version.

| Source and locator | Comparison |
|---|---|
| [Tu (2005), Theorem 5.2](https://cs.nyu.edu/media/publications/TR2005-862.pdf#page=18) | The three-level estimate contains two mesh ratios. The present two-subdomain factor compares averaging rules at fixed resolution. |
| [Beirão da Veiga et al. (2015), The deluxe averaging operator](https://cs.nyu.edu/media/publications/TR2015-977.pdf#page=6) | The face formula gives the assembled value. Writing it as a correction of the first trace changes which block appears on the right-hand side. |
| [Pechstein and Dohrmann (2016), Lemma 6.4](https://ricamwww.ricam.oeaw.ac.at/files/reports/16/rep16-20.pdf#page=46) | The weighted trace of the face numerator is minimized by the same matrix. Their lemma also permits semidefinite summands with definite sum. |
| [Pechstein and Dohrmann (2016), Corollary 6.5](https://ricamwww.ricam.oeaw.ac.at/files/reports/16/rep16-20.pdf#page=46) | They minimize a sum of reciprocal eigenvalues under a nonsingularity hypothesis. Here a pointwise identity controls the largest eigenvalue of a two-subdomain operator. |
| [Furuichi (2017), the Kantorovich constant](https://arxiv.org/pdf/1706.03333v3#page=2) | The scalar function used for the price is the classical Kantorovich constant. Its occurrence alone carries no claim of priority. |
| [Moradi, Gümüş and Heydarbeygi (2017), Theorem A](https://arxiv.org/pdf/1708.04547v4#page=1) | The authors recall a positive-map inequality with the same constant for a spectral interval. Their map and inverse comparison differ from the decision problem here. |
| [Jambulapati et al. (2020), Proposition 1](https://arxiv.org/pdf/2008.01722v2#page=9) | A sparsity-dependent approximation to optimal diagonal scaling provides an example of a relative guarantee. Our allowed choices are interface averages. |
| [Qu et al. (2022), Theorem 2](https://arxiv.org/pdf/2209.00809v2#page=12) | One-sided optimal diagonal preconditioning admits a semidefinite formulation. The matrix here acts on jumps with fixed primal values. |
| [Gao et al. (2023), Theorem 3.1](https://arxiv.org/pdf/2312.15594v2#page=4) | Optimization in a prescribed subspace compares the outcome with its generating choices. Here the competitor can use every linear correction on the jump space. |
| [Ghadimi et al. (2025), Theorem 2.7](https://arxiv.org/pdf/2509.23439v3#page=10) | The gradient formula uses simple extreme eigenpairs. The scalar saddle argument in this study allows a repeated largest eigenvalue. |

## More than one test direction

| Source | Relation to the two-weight problem |
|---|---|
| [Andruchow et al. (2011), Theorem 2](https://arxiv.org/pdf/1104.3841v1#page=2) | A positive semidefinite witness characterizes minimum operator norm for a Hermitian matrix under real diagonal perturbations. The weighted trace quotient here gives a different subspace after changing the domain norm. |
| [Grover (2017), Theorem 1](https://arxiv.org/pdf/1705.07288v1#page=2) | Orthogonality to a matrix subspace admits a density matrix supported on the top singular space. The theorem concerns complex matrices and allows real or complex subspaces. The [two-weight calculation](Contrast.md#two-diagonal-weights) uses real jumps only. |
| [Faber, Liesen and Tichý (2013), Theorem 5.1](https://arxiv.org/pdf/1302.5535v1#page=13) | For real nonsingular matrices and polynomial degrees in their stated range, the ideal and worst-case GMRES values agree exactly in the saddle-point case. This is an analogy about quantifiers. |
| [Mal and Paul (2019), Corollary 2.5](https://arxiv.org/pdf/1912.03635v1#page=3) | A convex combination of norm-attaining tests can certify orthogonality to a finite-dimensional operator subspace. The real Hilbert spaces of jumps and residuals here satisfy the hypotheses. Normalize the residual map to unit norm first. |

Equip the real jump plane with the inner product induced by $J$. In the product of the two trace spaces use the norm squared $A[u]+B[v]$. The map and its admissible perturbations are

```math
\begin{aligned}
T_Wd&=(Wd,Wd-d),\\[7pt]
L_Hd&=(Hd,Hd),
\end{aligned}
```

where $H$ ranges over real diagonal maps on the jump plane. The squared operator norm of $T_W$ is the worst quotient. At the optimum, dividing this map by $\sqrt{7/4}$ gives a unit operator. The two tests attain its norm after normalizing each jump in the $J$ norm. The linear terms of the weighted sum vanish for every $L_H$. Since $J(1,1)=13/56$ and $J(1,-1)=21/56$, coefficients three and one on the energy inequalities become convex weights $13/20$ and $7/20$ on the two normalized tests. This gives the setting of Mal and Paul.

The explicit real trace forms and the strict gap are checked directly in Lean. The operator comparison explains where a mixture of tests enters the proof. We make no priority claim for the example or for the need to combine tests.

## Scope of the comparison

The four-coordinate example fixes the primal space, leaves both diagonal blocks of each subdomain visible and varies the off-diagonal couplings. The loss is relative to the best scalar for each system. This comparison differs from lower bounds for a prescribed coefficient rule, minimization over matrix scalings, or enrichment of the coarse space. The comparisons above establish relevant precedents. The sharp comparison with scalar and matrix benchmarks is a result of this development. The search does not establish its priority.

The 52 linked locations in the tables come from 45 PDFs. Links use one-based PDF page numbers. For arXiv, the parenthesized year records the first posting, except for the January 2008 revision of the multispace paper. The full version is in each URL. The Li and Widlund report carries a January 2005 title-page date and the identifier TR2004-857. The three historical publisher links in the text serve as bibliographic pointers. The report and journal version of the same work count as one study.

Run `python References/Interfaces/check_scaling.py` to compare the links, digests and data tables. The optional `--pdf-dir` argument accepts a directory of the recorded editions, with any filenames. The checker locates each PDF by SHA-256 and verifies its page marker. A match identifies the passage. Interpreting it requires reading the hypotheses.
