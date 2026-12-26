# Interface averaging and the design of test vectors

[Scalar and matrix weights](Contrast.md) · [Bounded weights](Bounded.md#two-thresholds) · [Derivation](../../docs/Blueprint/Contrast.md) · [Probe design](ProbeDesign.md) · [Interior corners](Corners.md) · [PDF editions and page markers](scaling_sources.csv) · [Preprint metadata](../preprints.csv)

The choice of averaging weights depends on which entries of the local Schur operators are available and when the interface jump is known. A fixed pair of weights must work for every jump. A pair chosen after observing the jump can exploit its direction. Early studies of BDDC already considered this second choice. Here we compare the two worst energy quotients when the weights lie in a prescribed interval.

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

## Averaging a prescribed jump

Čertíková and coauthors considered both a diagonal matrix of weights and a single weight shared by several nodes. Their 2010 derivation distinguishes the stationarity equations for a given jump from rules that use fixed test vectors. In a diagonal fit, the distinction matters even for two coordinates. A zero jump component makes its own weight immaterial. Dividing the corresponding stationarity equation by that component would impose an extra condition.

| Source and locator | Comparison |
|---|---|
| [Čertíková et al. (2010), 4.2 Approximate minimization](https://dml.cz/bitstream/handle/10338.dmlcz/702737/PANM_15-2010-1_7.pdf#page=6) | Equation (10) on p. 32 differentiates the energy of a complementary projection with respect to diagonal weights. The derivative in each coordinate retains the jump component as a factor. |
| [Čertíková et al. (2010), actual interface jump](https://dml.cz/bitstream/handle/10338.dmlcz/702737/PANM_15-2010-1_7.pdf#page=7) | Equation (12) gives a scalar ratio of Schur energies. Method IV on p. 33 recomputes that scalar at each step of a two-subdomain Poisson iteration. The authors test cases with and without coarse nodes. |
| [Čertíková, Burda and Šístek (2012), Variant I](https://am2012.math.cas.cz/proceedings/contributions/certikova.pdf#page=4) | Equation (6) on p. 58 evaluates local and assembled energies on a prescribed test vector. A face indicator assigns the same weight to every node on the face. |
| [Čertíková, Šístek and Burda (2013), unit jumps](https://panm16.math.cas.cz/proceedings_final/035_certikova.pdf#page=4) | Section 4 compares unit jumps and unit loads with arithmetic, Schur-diagonal and stiffness-diagonal weights. The unit-jump rule uses a fixed test on each face. |
| [Čertíková, Šístek and Burda (2015), Lemma 1](https://dml.cz/bitstream/handle/10338.dmlcz/702662/PANM_17-2014-1_10.pdf#page=4) | When averaging is a left inverse of injection, (3) on p. 49 bounds the error in the preconditioned residual by a sum of two energy norms. One term contains the complementary projection. Equation (4) evaluates the square of the other. |
| [Čertíková, Šístek and Burda (2015), for a given jump](https://dml.cz/bitstream/handle/10338.dmlcz/702662/PANM_17-2014-1_10.pdf#page=5) | Equation (5) on p. 50 seeks a diagonal representation of the action of a full scaling matrix on one jump, for two subdomains without a coarse space. A zero jump component requires a zero target component for exact representation. |

The [two-weight example](Contrast.md#two-diagonal-weights) keeps a common primal coordinate in the energy minimization. Its two dual coordinates may receive different weights. Restricting both weights to $[1/2-h,1/2+h]$ with $h\ge0$ adds a feasibility condition even when neither jump component vanishes.

## Bounded weights and the order of optimization

For a fixed pair, the supremum of the quotient over nonzero jumps is a squared operator norm in the energy inner products. The operator depends affinely on the weights. For a prescribed jump, fitting the pair is a least-squares problem with two bounds per variable. These are distinct optimization problems. The [two thresholds](Bounded.md#two-thresholds) mark the onset of a strict gap and the half-width beyond which enlarging the box no longer lowers the worst fitted value.

| Source and locator | Comparison |
|---|---|
| [Boyd and Vandenberghe (2004), Matrix norm minimization](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf#page=183) | Pages 169–170 treat the spectral norm of an affine matrix function. In orthonormal bases for the two energy spaces the fixed-pair problem minimizes its square with bounds on both coefficients. |
| [Boyd and Vandenberghe (2004), Saddle-point interpretation](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf#page=252) | Equations (5.46) and (5.47) distinguish the general max–min inequality from equality. For $0\le h\le1/8$, taking both weights at the upper endpoint and using the jump $(1,1,0)$ gives a saddle point. |
| [Stark and Parker (1995), bounded-variable least-squares](https://www.stat.berkeley.edu/~stark/Preprints/bvls.pdf#page=2) | Equation (1) gives the bounded least-squares formulation. The [numerical check](scaling.py) builds a residual matrix from Cholesky factors of both local forms and solves for the two weights. |
| [Parikh and Boyd (2013), Projection onto a box](https://web.stanford.edu/~boyd/papers/pdf/prox_algs.pdf#page=64) | Section 6.2.4 projects onto intervals coordinate by coordinate. For a jump $(x,y)$ and half-width $h$, the radii in the completed squares are $h\lvert x\rvert$ and $h\lvert y\rvert$. Each can be zero. |
| [Aksoy and Lewicki (2010), Theorem 2.2](https://arxiv.org/pdf/1007.2205v1#page=4) | For a convex set of approximants, translate the candidate to zero and take its residual as the target. The norming pair in the optimality condition may depend on the competing operator. |
| [Aksoy and Lewicki (2010), Remark 2.7](https://arxiv.org/pdf/1007.2205v1#page=6) | The full primal and dual unit balls give the operator norm. The rectangular map here can be made square by adding zero columns in orthonormal coordinates. |
| [Liesen and Tichý (2013), Theorem 1.1](https://arxiv.org/pdf/1310.5880v1#page=2) | The two orders agree for a linear span of functions of one normal matrix under the stated functional calculus assumptions. Positive definiteness of the two local energies alone does not supply that representation. |
| [Faber, Liesen and Tichý (2025), Corollary 11](https://arxiv.org/pdf/2506.09687v1#page=11) | For a target outside a linear matrix space, the approximation is optimal in spectral norm exactly when the convex hull of the joint numerical range on the top right singular subspace of the residual contains zero. |
| [Faber, Liesen and Tichý (2025), Theorem 18](https://arxiv.org/pdf/2506.09687v1#page=17) | The two orders agree exactly when a single norming direction satisfies the orthogonality equations. The theorem covers unrestricted linear combinations of the two weight perturbations. Interval constraints fall outside its hypotheses. |
| [Faber, Liesen and Tichý (2025), Corollary 20](https://arxiv.org/pdf/2506.09687v1#page=18) | For a two-dimensional real approximation space, a top right singular subspace of dimension at least three suffices for equality. The top right singular subspace in the unrestricted example has dimension two. |

For these trace forms the worst values agree exactly when $0\le h\le1/8$. For larger boxes the fitted pair gives a strictly smaller worst value. This value first reaches the unrestricted optimum $28/17$ at $h=4/17$. The constants depend on the prescribed quadratic forms.

## Primal coupling and mixed tests

In the [family with variable primal coupling](Phases.md), the dual blocks of the two local forms stay fixed. The common primal value can move when the jump is prescribed. Eliminating this value changes the denominator of the quotient. It leaves the numerator unchanged because the complementary correction has zero primal component.

| Source and locator | Role of the primal coordinate |
|---|---|
| [Pechstein and Dohrmann (2016), Definition 2.21](https://ricamwww.ricam.oeaw.ac.at/files/reports/16/rep16-20.pdf#page=14) | Equation (30) imposes continuity through linear functionals of the jump. Here one functional selects the third coordinate. Its common value remains free in the minimization. |
| [Pechstein and Dohrmann (2016), Remark 5.15](https://ricamwww.ricam.oeaw.ac.at/files/reports/16/rep16-20.pdf#page=37) | Part (ii) explains how retaining neighboring primal constraints can introduce off-diagonal blocks in the reduced eigenproblem. This is a related mechanism. The example here varies coupling to one shared coordinate while keeping both dual blocks fixed. |
| [Calvo and Widlund (2015), minimum norm extension](https://cs.nyu.edu/media/publications/TR2015-979.pdf#page=6) | The minimum-energy extension subtracts a Schur term containing the off-diagonal face block. Their extension is local to one subdomain. The two-trace calculation minimizes over a common primal value. |

On the two-dimensional jump space let $G$ represent the positive definite minimum energy and let $M(w)$ represent the complementary energy for a pair of weights $w$. A single nonzero jump $d$ defines the matrix

```math
X_d=\frac{dd^\top}{d^\top Gd}.
```

A mixture assigns probabilities to such tests and uses their weighted mean. The possible means form a compact convex set. Indeed, conjugating by $G^{1/2}$ takes this set to the positive semidefinite matrices of trace one, whose spectral decompositions give the probabilities and directions.

```math
\begin{aligned}
\mathcal X&=\{X\succeq 0:\mathrm{tr}(GX)=1\},\\[6pt]
\Phi(X,w)&=\mathrm{tr}(M(w)X).
\end{aligned}
```

At fixed weights a linear objective on $\mathcal X$ attains its maximum at a rank-one test. At fixed $X$ the objective is a convex combination of squared norms of affine functions of the weights. For a nonempty closed bounded weight box $K$, denote the best fixed value by $C$. Sion’s theorem then gives

```math
\begin{aligned}
C&=\min_{w\in K}\max_{X\in\mathcal X}\Phi(X,w)\\[7pt]
 &=\max_{X\in\mathcal X}\min_{w\in K}\Phi(X,w).
\end{aligned}
```

The right side requires one pair of weights for the entire mixture. Restricting the outer maximum on the right to $X_d$ recovers the fitted value. The [two-direction calculation](#more-than-one-test-direction) illustrates the distinction. Its two normalized tests have probabilities $13/20$ and $7/20$ and give a rank-two mean.

| Source and locator | Role of the test space |
|---|---|
| [Sion (1958), 3.4. Theorem](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf#page=5) | On p. 174 the minimax equality applies to compact convex strategy sets. For the energy quotient one can use the diagonal weight box and positive semidefinite jump moments of unit energy. A single jump restricts the moment to rank one, a nonconvex set. |
| [Overton (1992), Theorem 1](https://courant.nyu.edu/~overton/papers/pdffiles/lsoe.pdf#page=4) | Equations (1)–(3) on p. 91 give equal maxima over unit vectors and positive semidefinite matrices of trace one. After normalization in the jump energy, this replacement preserves the worst value at any fixed weights. |
| [Overton (1992), Theorem 3](https://courant.nyu.edu/~overton/papers/pdffiles/lsoe.pdf#page=5) | Equation (7) on p. 92 represents generalized gradients by positive semidefinite multipliers of unit trace on the leading eigenspace. At an interior optimum, a mixture of two active directions can cancel the weight derivatives even when no single direction does. |
| [Martínez-Legaz (2005), Theorem 2.2](https://journalofconvexanalysis.com/articles/jca12009/jca12009.pdf#page=2) | The joint image of the unit sphere under two real quadratic forms is convex in dimension at least three. The two weight derivatives are quadratic forms on the active jump space. The shared primal coordinate does not raise its dimension above two. |
| [Grover (2017), best possible upper bound on rank](https://arxiv.org/pdf/1705.07288v1#page=10) | Remark 4 gives a case where every admissible density matrix has full rank. For a nonzero scalar multiple of the identity and the complex traceless subspace the density is the normalized identity. The restricted real jump problem has a different, coupling-dependent moment. |
| [Faber, Liesen and Tichý (2025), Corollary 7](https://arxiv.org/pdf/2506.09687v1#page=8) | Equation (2.5) uses positive weights on singular vector pairs to certify a best spectral approximation from a linear space. The two balanced tests here give an explicit distribution for the interior solution. At the boundary of the weight box, the directional inequalities are one-sided. |

These results explain why mixing jumps changes the optimization problem. The locations of the transitions depend on the entries of the trace matrices. None of the cited comparison results gives the transition parameters for this family.

## Two real tests in matrix approximation

A positive semidefinite moment on a two-dimensional jump space is a sum of at most two rank-one matrices. A two-dimensional **approximation space** imposes a different restriction. Its dimension counts the free coefficients of the approximant. The number of inputs needed to attain the fixed optimum can also depend on the dimension of the **input space**.

The statements below refer to the cited journal edition of Faber, Liesen and Tichý. Theorem 20 corresponds to Theorem 18 in the 2025 preprint linked above. Conjecture 23 appears in the journal version. The doubled formula is Theorem 24 there and Theorem 21 on p. 20 of the first preprint.

| Source and locator | Comparison |
|---|---|
| [Faber, Liesen and Tichý (2026), Theorem 20](https://depositonce.tu-berlin.de/bitstreams/f1c1a6dd-068c-40e8-a7dd-19bf270155bd/download#page=20) | The characterization on pp. 197–198 requires a single norming vector satisfying all the orthogonality conditions. A probability distribution on norming vectors can satisfy the averaged equations even when no individual vector does. |
| [Faber, Liesen and Tichý (2026), Conjecture 23](https://depositonce.tu-berlin.de/bitstreams/f1c1a6dd-068c-40e8-a7dd-19bf270155bd/download#page=23) | The conjecture on p. 200 proposes equality for every two-dimensional real approximation space and every target outside it. The example below uses a real plane of symmetric matrices and the identity target. |
| [Ambrozie, Kuzma and Müller (2010), Example 3.1](https://www.imar.ro/~purice/Inst/2013/CAmbrozie/proc10184.pdf#page=7) | The authors give both generators on p. 1727 and prove that their images of each nonzero vector span the plane. This proves the pointwise interpolation property used here. |
| [Faber, Liesen and Tichý (2026), Theorem 24](https://depositonce.tu-berlin.de/bitstreams/f1c1a6dd-068c-40e8-a7dd-19bf270155bd/download#page=24) | The doubled problem in (4.3) on p. 201 uses a common approximant on two inputs. In the proof the passage from convex hull membership to a convex combination of two points needs additional justification. |
| [Davidson, Marcoux and Radjavi (2008), Example 1.4](https://www.math.uwaterloo.ca/~krdavids/Preprints/DavMarRadTrans2.pdf#page=4) | On p. 4 of the authors’ manuscript, taking the annihilator of the identity matrix in dimension three gives the full complex traceless space. It can interpolate arbitrary values on two independent vectors. Our real symmetric example only requires interpolation of the identity. |

**One input.** In Example 3.1 of Ambrozie, Kuzma and Müller the generators act by $A(x,y)=(x,-y)$ and $B(x,y)=(y,x)$. For a unit vector $(x,y)$ the choice $s=x^2-y^2$ and $t=2xy$ gives an exact fit to the identity by $sA+tB$. For fixed coefficients the mean squared residual on the two coordinate axes is $1+s^2+t^2$. The zero approximant attains the resulting lower bound. The [two extrema](DualPrimal.lean#L9398) in Euclidean norm are therefore zero and one, respectively, contradicting the proposed equality in Conjecture 23.

**Two inputs.** In (4.3) the maximum is indexed by $v$ but both the normalization and the residual use $w$. We take $w$ to be the same unit vector in both places, as in the proof. Set $Y=I_3$ and take the five-dimensional space of real symmetric traceless matrices. Write $w=(u,v)$ with $\lVert u\rVert_2^2+\lVert v\rVert_2^2=1$. For any such pair, choose a unit vector $n$ perpendicular to both inputs. Then

```math
X=I_3-3nn^\top
```

belongs to this space and fixes both inputs. Conversely, for any fixed $X$ in the space, $R=I_3-X$ is symmetric of trace three. Hence

```math
\lVert I_2\otimes R\rVert_2
=\lVert R\rVert_2
\ge \frac{\mathrm{tr}(R)}{3}=1.
```

Equality holds at $X_\ast=0$. The [two-block calculation](DualPrimal.lean#L9524) gives zero and one for the squared norms, hence also for the norms in (4.3). This contradicts the unrestricted formula in the cited edition. Three input blocks suffice in this example.

The rank obstruction also identifies the failing step in the convex hull argument. At $X_\ast=0$, a pair of vectors satisfying all the averaged orthogonality conditions would give a real symmetric matrix $P$ of trace one and rank at most two, orthogonal to every symmetric traceless matrix. Testing against $P-I_3/3$ forces $P=I_3/3$, which has rank three. The [related example in Grover’s Remark 4](#primal-coupling-and-mixed-tests) concerns the full complex traceless subspace.

## Sharp growth of the fixed quotient

When $0<b<2/5$ and $z<a$, the [first threshold](Phases.md) $z$ satisfies $b(4+z^2)=2z$ and $0<z<1$. With $D_b(x,y)=x^2+y^2-2bxy$, write the largest normalized quotient at fixed offsets as

```math
\begin{aligned}
Q_{s,t}(x,y)&=3(x^2+y^2)\\[3pt]
&\quad +(sx-y)^2+(ty-x)^2,\\[6pt]
F_b(s,t)&=\max_{D_b(x,y)=1}Q_{s,t}(x,y).
\end{aligned}
```

The identity $Q_{z,z}=(4+z^2)D_b$ makes every jump direction active. For a perturbation $v=(v_1,v_2)$ define

```math
\begin{aligned}
H_v(x,y)&=2v_1(zx^2-xy)\\[3pt]
&\quad+2v_2(zy^2-xy),\\[6pt]
\psi_b(v)&=\max_{D_b(x,y)=1}H_v(x,y).
\end{aligned}
```

At a fixed jump the change in the numerator along $t v$ is $tH_v(x,y)+t^2(v_1^2x^2+v_2^2y^2)$. On the energy ellipse, $(1-b)(x^2+y^2)\le 1$. Maximizing over the ellipse gives, for $t\ge 0$,

```math
\begin{aligned}
E_b(t,v)&=F_b(z+tv_1,z+tv_2)\\[3pt]
 &\quad -F_b(z,z),\\[6pt]
0&\le E_b(t,v)-t\psi_b(v)\\[3pt]
 &\le \frac{t^2\lVert v\rVert_\infty^2}{1-b}.
\end{aligned}
```

Consequently $\psi_b$ is the one-sided directional derivative. Its minimum on $\lVert v\rVert_\infty=1$ gives the largest global linear growth constant on the box. The lower estimate holds for every displacement, and every direction is feasible for sufficiently small positive $t$ because $z<a$. The physical quotient carries the additional factor $(1+b)/3$.

| Source and locator | Relation to the growth estimate |
|---|---|
| [Hiriart-Urruty and Lewis (1999), Theorem 3.3](https://people.orie.cornell.edu/aslewis/publications/99-clarke.pdf#page=5) | Equation (3.4) on p. 17 gives the directional derivative of the largest eigenvalue by restricting the perturbation to its leading eigenspace. After normalization in the jump energy, the whole two-dimensional space is active at the optimum. |
| [Lewis (1999), Lemma 5](https://people.orie.cornell.edu/aslewis/publications/99-nonsmooth.pdf#page=13) | The first-order expansion on p. 13 has a remainder uniform in the direction of a symmetric matrix perturbation. The sum of two squared residuals here gives an explicit quadratic bound in the offsets. |
| [Burke and Deng (2002), Theorem 2.2](https://sites.math.washington.edu/~burke/papers/reprints/45-wsm1-better-copy.pdf#page=5) | Equation (7) characterizes weak sharp minima for a lower semicontinuous convex objective on a closed convex set. At an isolated interior minimizer the criterion reduces to a lower bound on directional derivatives in the chosen norm. Here the distance is the maximum of the two absolute offset changes. |

## Continuity at a vanishing jump component

Let $m_h(d)$ be the least quotient at a nonzero jump $d$ over the finite box, and let $m_\infty(d)$ be the unrestricted minimum. The [excess near an axis](Bounded.md#directions-near-an-axis) compares these values at the same jump before taking a supremum. Along $d=(1,r,0)$, the unrestricted value approaches $21/17$ as $r$ decreases to zero but equals $28/17$ on the axis. A finite box gives a continuous value taking $28/17$ there. The excess therefore approaches $7/17$ while its value on the axis is zero.

| Source and locator | Comparison |
|---|---|
| [Feinberg, Kasyanov and Voorneveld (2013), Berge’s Maximum Theorem](https://arxiv.org/pdf/1309.7708v1#page=2) | The compact version recalled on p. 2 applies to the continuous quotient on normalized jumps and a constant compact box. It gives continuity of the fitted minimum. |
| [Feinberg, Kasyanov and Voorneveld (2013), Theorem 1.2](https://arxiv.org/pdf/1309.7708v1#page=2) | Their extension requires compact sublevel sets over compact parameter sets. On an axis one unrestricted weight is free, so a sublevel set containing a minimizer is already unbounded at that single parameter. |
| [Feinberg, Kasyanov and Kraemer (2021), Example 6](https://arxiv.org/pdf/2109.06299v1#page=17) | In their account of the Luque-Vásquez and Hernández-Lerma example, the objective is continuous. For a positive parameter approaching zero the minimizer in (7) escapes to infinity, and the value jumps at zero. |
| [Koliha (2001), Theorem 1.6](https://journals.msp.org/mscand/article/download/885/884#page=4) | For a convergent sequence of nonzero matrices with nonzero limit, convergence of the pseudoinverses is equivalent to convergence of the range projections to the limiting range projection. The size of a fitting error also depends on the target. |
| [Koliha (2001), Corollary 1.8](https://journals.msp.org/mscand/article/download/885/884#page=4) | Eventual equality of ranks with the limit characterizes pseudoinverse convergence for these square matrices. The diagonal map from weights to corrections loses rank on either axis. |
| [Hunter (2014), Example 9.9](https://www.math.ucdavis.edu/~hunter/intro_analysis_pdf/ch9.pdf#page=4) | The powers $x^n$ on the closed unit interval converge at every point. At the endpoint the error is zero, while arbitrarily close to it the error approaches one. |
| [Hunter (2014), Theorem 9.16](https://www.math.ucdavis.edu/~hunter/intro_analysis_pdf/ch9.pdf#page=7) | A uniform limit of continuous functions on an interval is continuous. Restriction to the segment above rules out uniform convergence of the finite-box minima to the unrestricted one. |
| [Dittmer et al. (2020), Theorem 4.2](https://arxiv.org/pdf/1812.03889v2#page=8) | The soft truncated singular value decomposition filter in (4.22) gives the same scalar clipping factors after a change of variables. The jump normalization and the value on the axis require separate calculations. |

For $h>0$, take $\alpha=1/(64h^2)$ in the filter of Dittmer et al. Then $F_\alpha(\sigma)=\min(1,4h\sigma)$ for $\sigma\ge0$. Write $`t_+=\max(t,0)`$. For $0<r\le1$ the two factors in the excess satisfy

```math
\begin{aligned}
(1-4hr)_+ &= 1-F_\alpha(r),\\[6pt]
(r-4h)_+ &= r\big(1-F_\alpha(1/r)\big).
\end{aligned}
```

The filter specifies the scalar factors. The trace forms supply the denominator $17(1+r^2)-8r$ in the normalized difference. The supremum of the excess is $7/17$ for every finite $h\ge1/17$. No jump attains it in this range. Taking the two suprema before subtracting gives zero for $h\ge4/17$.

## Frames and optimal design under one loss

Write $Q=\sum_j w_jw_j^\top$ with $\mathrm{tr} Q=1$ and $Q_j=Q-w_jw_j^\top/s_j$, where $s_j\ge 1$. For positive definite $Q_j$, the two guarantees are the smallest values over $j$ of $n^2/\mathrm{tr}(Q_j^{-1})$ and $\lambda_{\min}(Q_j)$. A singular $Q_j$ gives zero for both. For $r>n$, or $r=n$ with every $s_j>1$, let $q>1$ be the largest level for which the numbers $\ell_j=\min(1,s_j/q)$ sum to $n$.

| Source and locator | Comparison |
|---|---|
| [Kadison (2002), Theorem 7](https://nsoum.github.io/misc/collected-works-of-kadison/2000s/2002_ThePythagoreanTheoremI.TheFiniteCase.pdf#page=4) | p. 4181. A diagonal in $[0,1]^r$ with positive integer sum $n$ admits a real orthogonal projection of rank $n$. Factoring this projection gives a Parseval frame with those squared lengths. |
| [Massey and Ruiz (2007), Proposition 2.3](https://arxiv.org/pdf/0710.1258v1#page=4) | p. 4. For prescribed squared lengths, the spectrum minimal in the majorization order retains the largest entries and equalizes the rest. With lengths squared $s_j$ and dimension $n$, the common tail value is $q$. |
| [Massey and Ruiz (2007), Theorem 4.7](https://arxiv.org/pdf/0710.1258v1#page=8) | p. 8. Equation (12) separates the leading orthogonal vectors from a tight frame on their orthogonal complement. The objective is a convex spectral functional of the original frame operator. |
| [Zhao, Chen and Lee (2012), Theorem 4.3](https://arxiv.org/pdf/1210.7397v1#page=10) | p. 10. Equations (15) and (16) characterize minimum frame potential for irregular prescribed coefficients in dimensions two and three. |
| [Zhao, Chen and Lee (2012), Fig. 2](https://arxiv.org/pdf/1210.7397v1#page=11) | p. 11. In panel (a), the dominant sensor direction is perpendicular to the remaining collinear directions. The geometry also occurs in the planar loss problem, where the probe masses vary with the required directional bound. |
| [Loukili and Maslouhi (2020), (25)](https://arxiv.org/pdf/2011.05761v2#page=8) | p. 8. Equations (24) and (25) reduce one erasure to a weighted maximum of Parseval squared lengths. For independent erasure probabilities $\pi_j=1/(1+s_j)$, the weight of erasing only $j$ is proportional to $1/s_j$. |
| [Loukili and Maslouhi (2020), Proposition 4.7](https://arxiv.org/pdf/2011.05761v2#page=9) | p. 9. After removing the common probability factor, their optimum is $1/q$ in the notation above. |
| [Loukili and Maslouhi (2020), Theorem 4.8](https://arxiv.org/pdf/2011.05761v2#page=10) | p. 10. Their optimal squared lengths are $\ell_j$. In the present problem they determine the optimum under the restriction $Q=I/n$. Choosing the spectrum of $Q$ adds another optimization variable. |
| [Cominetti, Mascarenhas and Silva (2014), A dual reformulation](https://www.ime.unicamp.br/~pjssilva/pdfs/papers/cqk.pdf#page=3) | p. 153. Equations (3)–(5) determine a box-constrained quadratic minimizer from one multiplier. The leverage balance follows by choosing quadratic coefficients $1/s_j$, unit equality coefficients and bounds zero and one. |
| [Cominetti, Mascarenhas and Silva (2014), (6)](https://www.ime.unicamp.br/~pjssilva/pdfs/papers/cqk.pdf#page=4) | p. 154. The lower-bound formula also gives the second level after the substitution $u_j=y_j^2-1$. The coefficients for this application are given below. |
| [Goyal, Kovačević and Kelner (2001), Theorem 4.4](https://math.mit.edu/~kelner/publications/GKK_ACHA2001.pdf#page=19) | p. 221. Under noise model (14) and linear reconstruction (16), a tight frame minimizes both the average and the worst mean squared error over single complete erasures among equal-norm frames. |
| [Goyal, Kovačević and Kelner (2001), (A.19)](https://math.mit.edu/~kelner/publications/GKK_ACHA2001.pdf#page=28) | p. 230. Each erasure contributes the trace of the inverse surviving frame operator times the noise variance divided by dimension. This identifies the inverse-trace criterion before any optimization over unequal losses. |
| [Dereziński and Warmuth (2018), Theorem 6](https://www.jmlr.org/papers/volume19/17-781/17-781.pdf#page=10) | p. 10. With full support, volume sampling gives the expected inverse Gram matrix at a prescribed sample size. Replication yields the integer-strength bound below. |
| [Gao, Ye, Zeng and Zhou (2025), Theorem 2](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A35n110.pdf#page=7) | p. 209. Under strict feasibility, a constrained optimum on a fixed candidate set minimizes a weighted sum of criteria with complementary slackness. |
| [Gao, Ye, Zeng and Zhou (2025), Example 1](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A35n110.pdf#page=8) | p. 210. The leading criterion is the negative least eigenvalue. Other criteria may include the trace of the inverse. Here one chooses a single set of directions and masses before learning which probe suffers the loss. |

### Two scalar balances

For $Q=I/n$, the Parseval squared lengths are $a_j=n\lVert w_j\rVert^2$. A single loss gives $\mathrm{tr}(Q_j^{-1})=n^2+na_j/(s_j-a_j)$ when $a_j<s_j$. The optimal maximum of $a_j/s_j$ is $1/q$, so the tight-frame score is $n(q-1)/(1+n(q-1))$.

Both scalar balances for the unrestricted score have a quadratic programming interpretation. In the notation of Cominetti, Mascarenhas and Silva, the first multiplier is $1/q$ with zero linear term and budget $n$. For the second, put $c_j=s_j-\ell_j>0$. Choose diagonal entries $D_{jj}=c_j^3/\ell_j^2$, linear coefficients $a_j=-D_{jj}$ and equality coefficients $b_j=c_j$. Their formula with multiplier $L^2$ gives

```math
\begin{aligned}
u_j&=\max\left(0,\frac{L^2\ell_j^2}{c_j^2}-1\right),\\[6pt]
\sum_j c_j u_j&=1,\qquad y_j=\sqrt{1+u_j}.
\end{aligned}
```

These substitutions recover the scalar equations. The bound for arbitrary probe directions requires a separate argument.

### Integer strengths

For positive integer $s_j$, stack $s_j$ copies of $w_j^\top/\sqrt{s_j}$ to form a matrix of $D=\sum_j s_j$ rows. Deleting any one copy from group $j$ gives Gram matrix $Q_j$. Suppose $D>n$ and every deletion leaves rank $n$. With $D-1$ rows selected by volume sampling, Theorem 6 of Dereziński and Warmuth gives the first equality below, where $J$ denotes the group of the deleted row.

```math
\begin{aligned}
\mathbb E \mathrm{tr}(Q_J^{-1})
&=\frac{D-n+1}{D-n}\mathrm{tr}(Q^{-1})\\[6pt]
&\ge \frac{D-n+1}{D-n} n^2.
\end{aligned}
```

The inequality uses $\mathrm{tr}Q=1$. Some deletion has inverse trace at least this large, so the worst score is at most $(D-n)/(D-n+1)$. A rank-losing deletion gives the bound directly. Replication requires integer strengths.

## Probe design under partial loss

| Source and locator | Comparison |
| --- | --- |
| [Fickus et al. (2012), (4)](https://arxiv.org/pdf/1210.0139v1#page=3) | The lower bound $\alpha_K$ minimizes the squared analysis gain over unit directions and all surviving subsets of size $K$. Taking $K=m-1$ gives the case of one complete erasure from a fixed frame of $m>n$ probes. |
| [Fickus et al. (2012), Theorem 1](https://arxiv.org/pdf/1210.0139v1#page=4) | A finite net on the sphere gives bounds on the two extreme gains of a given frame. The optimization here varies the frame subject to one total energy budget. |
| [Achanta, Xu and Dasgupta (2012), Problem formulation](https://arxiv.org/pdf/1212.3359v1#page=2) | The design maximizes the smallest singular value among surviving submatrices with a fixed number of columns. Each original column has unit norm. Squaring the singular value gives the directional criterion. |
| [Achanta, Xu and Dasgupta (2012), Theorem 4.1](https://arxiv.org/pdf/1212.3359v1#page=3) | The planar result treats three surviving columns and an even initial count. Four initial columns give one complete erasure. Equal column norms fix the surviving trace, so the condition number and the least eigenvalue give the same ordering in two dimensions. |
| [Kutyniok et al. (2012), Definition 2.1](https://arxiv.org/pdf/1204.1880v3#page=4) | Positive rescaling to a Parseval frame defines positive scalability. For a finite frame the positive scale factors have a positive minimum. |
| [Kutyniok et al. (2012), Theorem 2.7](https://arxiv.org/pdf/1204.1880v3#page=8) | Parts (i) and (ii) characterize strict scalability by a diagonal rescaling of the analysis operator to an isometry. In the optimal directional construction, the squared factors $(s_j-\ell_j)/(d s_j)$ recover the Parseval frame when $d>0$. |
| [Arati, Devaraj and Mondal (2024), Proposition 3.1](https://arxiv.org/pdf/2411.00502v1#page=6) | The one-erasure objective combines a spectral radius and an operator norm for a dual pair. For a self-dual Parseval frame it reduces to the largest weighted squared column norm. The directional criterion allows the undamaged frame to have unequal eigenvalues. |
| [Nakai et al. (2022), (3)](https://arxiv.org/pdf/2204.12695v2#page=4) | For more sensors than latent variables, the A criterion minimizes the trace of the inverse information matrix. Maximizing the reciprocal score $G$ gives the same ordering on positive definite moments. |
| [Nakai et al. (2022), (4)](https://arxiv.org/pdf/2204.12695v2#page=4) | In the same regime the E criterion maximizes the smallest eigenvalue of the information matrix. The directional guarantee $d$ takes a further minimum over the possible losses. |
| [Nakai et al. (2022), Figure 12](https://arxiv.org/pdf/2204.12695v2#page=18) | The figure compares the A and E indices of discrete sensor selections on a random data set. The planar frontier here varies the energy shares continuously and evaluates both criteria after attenuation. |
| [Zhang (2026), (1.1)](https://arxiv.org/pdf/2609.20306v1#page=1) | For a square nonsingular design and isotropic observation noise, the inverse trace determines the mean squared estimation error. The block fit uses the same trace functional with a deterministic residual. |
| [Zhang (2026), Theorem 1.1](https://arxiv.org/pdf/2609.20306v1#page=3) | The preprint gives an inverse Frobenius norm bound for square designs with entries in $[0,1]$ and characterizes equality by S-matrices. The probes here have a total squared norm constraint and may have signed entries. |
| [White et al. (2026), (14)](https://arxiv.org/pdf/2604.14497v1#page=5) | The accelerometer design downweights sensors using their failure probabilities and minimizes a penalized log determinant of the covariance under a cost constraint. |
| [White et al. (2026), (15)](https://arxiv.org/pdf/2604.14497v1#page=6) | The objective averages failure scenarios. The authors also discuss replacing the average with a maximum or conditional value at risk. Our loss fractions describe deterministic reductions in probe energy. |
| [Xie and Maciejewski (2018), (5)](https://atmos.colostate.edu/~aam/pdf/journals/99.pdf#page=2) | For an isotropic robot Jacobian the objective is a weighted sum of the smallest singular values after individual joint failures. A worst-case bound under a shared energy constraint permits anisotropy before failure. |
| [Wang et al. (2026), Algorithm 1](https://arxiv.org/pdf/2606.08796v1#page=9) | Lines 11–16 pass the finite element displacement to the neural operator and return a traction obtained from relaxed stresses. The directional estimate applies to a fixed linear discrepancy in this transfer or to a fixed linearization. |

## Joint inverse trace and directional gain

The same probes must satisfy the inverse trace bound and the directional floor after each allowed loss. The following comparisons separate the reconstruction model, the redistribution of leverage and the remaining scalar allocation.

| Source and locator | Comparison |
| --- | --- |
| [Kutyniok et al. (2007), Robustness to Subspace Erasures](https://arxiv.org/pdf/0709.2340v1#page=8) | The estimator uses the filter fitted to the intact tight fusion frame. The erasure analysis assumes isotropic signal covariance. Here the inverse in the trace criterion is formed after the loss. |
| [Kutyniok et al. (2007), (9)](https://arxiv.org/pdf/0709.2340v1#page=10) | The extra mean squared error for one missing subspace is proportional to its dimension when the other factors are fixed. The probe problem allows unequal row lengths and a specified loss fraction for each row. |
| [Fickus, Mixon and Poteet (2011), Problem 1](https://arxiv.org/pdf/1107.1912v1#page=2) | The completion problem minimizes the trace of the inverse frame operator for prescribed new lengths and fixed earlier measurements. The joint design varies all rows under one energy budget. |
| [Fickus, Mixon and Poteet (2011), Theorem 3](https://arxiv.org/pdf/1107.1912v1#page=3) | The authors restate the eigenstep construction of Cahill et al. for real frames with prescribed squared lengths and spectrum. The construction here starts with a Parseval frame and rescales its rows. Orthogonality between distinct scale groups determines the resulting moment spectrum. |
| [Bruckstein et al. (2018), (7)](https://arxiv.org/pdf/1807.10899v1#page=8) | For probes aligned with covariance eigenvectors, the error with all packets available is a sum of reciprocals of prior precision plus measurement precision. The scalar variables count observations along fixed axes. |
| [Bruckstein et al. (2018), (8)](https://arxiv.org/pdf/1807.10899v1#page=9) | The continuous relaxation sets all positive counts from one common level, with a correction for prior precision. The joint design has an additional lower bound on each scale from the required directional gain. |
| [vom Ende and Dirr (2019), Definition 1](https://arxiv.org/pdf/1911.01061v5#page=4) | Use $s$ as the weight vector. Dividing column $j$ of the coupling $B$ by $s_j$ gives a column stochastic matrix $A$ with $As=s$ and $Aa=\ell$. Conversely, multiplying column $j$ by $s_j$ recovers the coupling. |
| [vom Ende and Dirr (2019), Proposition 1](https://arxiv.org/pdf/1911.01061v5#page=5) | For vectors of equal total mass, the positive-part inequalities in (iii) are equivalent to the norm test in (v) by $`2u_+=\lvert u\rvert+u`$. Both sums here equal $n$. The clipped target satisfies the inequalities for every feasible leverage vector. The exchange proof constructs the coupling directly. |
| [Schoot Uiterkamp, Gerards and Hurink (2020), Corollary 3](https://arxiv.org/pdf/2008.11829v1#page=6) | For the stated continuous allocation classes, a minimizer for a strictly convex common cost also minimizes any convex common cost. This applies to the quadratic and reciprocal costs at fixed trace penalty. |
| [Schoot Uiterkamp, Gerards and Hurink (2020), Optimization over a single linear constraint](https://arxiv.org/pdf/2008.11829v1#page=7) | Equations (1) and (2) give the box formulation. With $z_i=\ell_i x_i$, weights $\ell_i$ and zero shifts, the reciprocal cost is $\sum_i\ell_i/x_i$. The trace penalty $t$ remains to be chosen. |

### Weighted majorization and clipping

Take $0\le a_i\le1$, $\sum_i a_i=n$, and $\ell_i=\min\lbrace 1,s_i/q\rbrace$ with the same total. The weighted majorization test follows in two cases. For $z\ge1/q$ every positive part $`(\ell_i-zs_i)_+`$ vanishes. For $z<1/q$ write $b=n-z\sum_i s_i$. Then

```math
\begin{aligned}
\sum_i(\ell_i-zs_i)_+
  &= b+\sum_i(zs_i-\ell_i)_+ \\[6pt]
  &\le b+\sum_i(zs_i-a_i)_+ \\[6pt]
  &=\sum_i(a_i-zs_i)_+ .
\end{aligned}
```

Indeed, a positive contribution from $zs_i-\ell_i$ requires $\ell_i=1$, hence $\ell_i\ge a_i$. This argument gives an independent derivation of the existence of a coupling. The [exchange construction](ProbeDesign.md#redistribution-of-leverage) gives an explicit coupling.

For a feasible fixed $t>0$, let $h_i=\ell_i/(s_i-\ell_i)$ and $m_i=\max\lbrace h_i/t,d(1+h_i)\rbrace$. The resource constraints become $\sum_i z_i=1$ and $\ell_i m_i\le z_i\le1$. The common cost $f(y)=1/y$ can be extended below $\min_i m_i>0$ by its tangent there. The extension is convex and agrees with the reciprocal on the feasible set. Thus the continuous allocation result applies after the [probe design problem](ProbeDesign.md) has been reduced to scalar variables.

## Corners of the directional frontier

A corner here means an interior floor at which the optimal trace score has two distinct supporting slopes. A change in the binding constraints alone does not establish a corner.

| Passage | Relation to the directional floor |
|---|---|
| [Cheng and Yang (2019), Theorem 3.1](https://par.nsf.gov/servlets/purl/10357373#page=4) | With the other multipliers fixed or subject to (3.3), a design constraint response is nondecreasing in its own multiplier. This property underlies a bisection procedure for compound designs. |
| [Aravkin, Burke and Friedlander (2013), Theorem 5.2](https://sites.math.washington.edu/~burke/papers/reprints/75-value_fnc2013.pdf#page=11) | Under the qualifications in part 4, the subgradient component for a scalar upper bound is the negative of an admissible multiplier. In the probe problem the parameter raises several lower bounds at once. |
| [Mohammad-Nezhad and Terlaky (2019), Definition 4](https://engineering.lehigh.edu/sites/engineering.lehigh.edu/files/_DEPARTMENTS/ise/pdf/tech-papers/19/ISE_Report%2819T-018%29.pdf#page=11) | For a linear perturbation of the objective, a transition point is a singleton invariancy set with a change of optimal partition arbitrarily close by. |
| [Mohammad-Nezhad and Terlaky (2019), Lemma 3](https://engineering.lehigh.edu/sites/engineering.lehigh.edu/files/_DEPARTMENTS/ise/pdf/tech-papers/19/ISE_Report%2819T-018%29.pdf#page=12) | Under their interior point hypothesis the authors use semialgebraicity to prove that the interior has finitely many such transitions. Their definition concerns the conic partition. |
| [Gebken, Bieker and Peitz (2022), Lemma 4](https://d-nb.info/1279586060/34#page=11) | At a Pareto critical point that is noncritical for $g$, nonuniqueness of the weight on $f$ implies that its gradient belongs to the affine hull of the subdifferential of $g$. The converse uses a relative interior hypothesis. |
| [Gebken, Bieker and Peitz (2022), Fig. 5b](https://d-nb.info/1279586060/34#page=22) | The discussion contrasts two images of points on a regularization path. The front has a kink at the image of $x^3$. A corner of the path at $x^4$ has no such kink in its image. |
| [Kurdyka (1998), Lemma 1](https://www.numdam.org/article/AIF_1998__48_3_769_0.pdf#page=5) | The infimum of a nonnegative definable function over each nonempty fiber of a definable map is definable. |
| [Kurdyka (1998), Lemma 2](https://www.numdam.org/article/AIF_1998__48_3_769_0.pdf#page=5) | A definable function of one real variable on an open interval admits a finite subdivision on whose open pieces it is continuously differentiable. |

For fixed positive $\ell_i$ and $h_i$, let $L(d)$ be the minimum of $\sum_i\ell_i/x_i+t$ over the scalar budgets at floor $d$. The constraints require $x_i>0$, $\sum_i\ell_i x_i=1$, $x_i\ge d(1+h_i)$ and $t x_i\ge h_i$. These inequalities and the objective are semialgebraic. Projection onto $d$ gives the fibers in Lemma 1. On the feasible interior, $L(d)>0$, so the score $n^2/L(d)$ is also semialgebraic. Lemma 2 therefore gives qualitative finiteness of the corners.

A bound in terms of dimension requires a location formula. For $\ell_i=\min(1,s_i/q)$ with $q>1$, $\sum_i\ell_i=n$ and $h_i=\ell_i/(s_i-\ell_i)$, consider the candidate floors indexed by distinct $k$ among the $h_i$ below $\max_j h_j$.

```math
 \begin{aligned}
 A_k&=1+1/k,\\[6pt]
 d(k)^{-1}&=\sum_i\ell_i\max(1+h_i,A_k h_i).
 \end{aligned}
```

Every row with $\ell_i<1$ has $h_i=1/(q-1)$, the largest possible value. Each distinct lower value therefore requires a row of mass one. A maximizing row retains positive mass, leaving at most $n-1$ distinct candidates. The [converse for supporting lines](Corners.md#from-a-supporting-line-to-a-multiplier) locates every interior corner in this list. The strict test can discard some of these candidates.

## Measured reactions in a Dirichlet–Neumann step

Replacing the left reaction $K$ by $N$ changes the [linear error step](LinearStep.md) by $M(K-N)$. The following comparisons distinguish the sign of this perturbation, the measurement criterion and the assumptions on $N$.

| Passage | Relation to the step estimate |
|---|---|
| [Deparis et al. (2007), (6)](https://cims.nyu.edu/dd16/proceedings/quarteroni_DD16.pdf#page=5) | The structural Dirichlet-to-Neumann map returns the interface traction for a given displacement. Equilibrium sets the sum of the two outward tractions to zero. |
| [Deparis et al. (2007), (9)](https://cims.nyu.edu/dd16/proceedings/quarteroni_DD16.pdf#page=6) | The relaxed Richardson update preconditions the negative sum of the two tractions. Both the relaxation and the preconditioner may vary with the iterate. |
| [Deparis et al. (2007), (11)](https://cims.nyu.edu/dd16/proceedings/quarteroni_DD16.pdf#page=7) | Dirichlet–Neumann uses the structural tangent as the preconditioner. With a fixed linear right map $S_R$, the factor on a left reaction error $K-N$ is $\omega S_R^{-1}$. |
| [Monge and Birken (2017), (31)](https://arxiv.org/pdf/1705.05201v1#page=14) | Interior elimination for a coupled heat problem gives the unrelaxed iteration matrix $-(S^{(2)})^{-1}S^{(1)}$. The paper studies the spectral radius. Our estimate controls the Euclidean norm after one update. |
| [Gander, Masson and Vanzan (2021), (5)](https://arxiv.org/pdf/2103.09562v2#page=3) | The authors minimize the largest residual over a list of probes. A strip example shows why this objective can give a poor Robin parameter. |
| [Gander, Masson and Vanzan (2021), (7)](https://arxiv.org/pdf/2103.09562v2#page=4) | The revised objective uses ratios of measured responses. For scalar transmission parameters and probes forming a common eigenbasis, its minimization recovers the spectral radius optimization for their Schwarz iteration. |
| [Guevara Vasquez, Milton and Onofrei (2009), Lemma 2](https://arxiv.org/pdf/0911.1501v1#page=5) | After interior elimination, the static response of a spring network is symmetric and positive semidefinite. Its columns also satisfy force and torque balance. We impose only the first two conditions on the trial matrix. |
| [Gillis and Sharma (2016), (P)](https://arxiv.org/pdf/1612.01354v2#page=1) | With $X=W_\theta$ and $B=K W_\theta$, the positive semidefinite Procrustes objective is $\lVert (N-K)W_\theta\rVert_F^2$. We bound this objective by $\varepsilon^2$ and maximize the step norm over the resulting set. |
| [Gillis and Sharma (2016), Lemma 2.1](https://arxiv.org/pdf/1612.01354v2#page=3) | Full row rank gives a unique least squares fit. If $K=\kappa I$ with $\kappa\ge0$ and the directional floor is positive, the fit is $K$. A positive tolerance admits other trial maps. |

For a fixed linear error map about a common fixed point, take $T=\rho I$, $M=\eta I$ and $K=\kappa I$, where $\eta,\kappa\ge0$. If $N$ is symmetric positive semidefinite, the damage pattern has directional floor $d>0$ and the measured discrepancy is at most $\varepsilon$, the eigenvalues of $K-N$ lie in $[-c,\min(c,\kappa)]$ with $c=\varepsilon/\sqrt d$. The largest absolute value of $\rho+\eta t$ on this interval gives the norm bound. If a weakened block attains $d$ in a unit direction $v$, a discrepancy $t v v^\top$ at the controlling endpoint attains the bound. The extremum ranges over matrices passing the test for the observed pattern. It need not describe a specified family of physical subdomains.

## Relaxation and errors in nested solves

The Richardson weight depends on spectral endpoints. For two inexact subdomain solves, the errors can cancel before the next update.

| Passage | Scope of the comparison |
|---|---|
| [Zhang (2023), Remark 2.10](https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=47) | For a positive definite symmetric matrix with extreme eigenvalues $m$ and $L$, the optimal Richardson weight is $2/(m+L)$. The [measured reaction problem](LinearStep.md) requires a common weight for every admissible matrix. Two endpoint perturbations certify sharpness over this family. |
| [Berinde (2002), Theorem 1](https://vberinde.cunbm.utcluj.ro/wp-content/uploads/BSUBM-2002-Berinde.pdf#page=3) | The setting is a strict contraction of a complete metric space. In a nested solve take the composition as the contraction. |
| [Berinde (2002), (6)](https://vberinde.cunbm.utcluj.ro/wp-content/uploads/BSUBM-2002-Berinde.pdf#page=4) | Part (v) equates convergence of any sequence to the fixed point with decay of its one-step defect. Applied to $S\circ F$, this tests the combined error. It makes no assertion about a particular decomposition of that error. |
| [Birken (2013), Theorem 4](https://arxiv.org/pdf/1309.7766v2#page=6) | Equation (15) perturbs the inner and outer calls separately. The iteration is assumed to be well defined and convergent. The product of the two Lipschitz constants is less than one. |
| [Birken (2013), (17)](https://arxiv.org/pdf/1309.7766v2#page=7) | The final sentence of Theorem 4, immediately after (17), asserts that both perturbations must decay for the limit to be exact. The [scalar example](NestedErrors.md) satisfies the hypotheses and has two nonzero constant perturbations whose contributions cancel. |
| [Birken (2013), (18)](https://arxiv.org/pdf/1309.7766v2#page=7) | The right side bounds the error from above. Vanishing error does not force that bound to vanish. For a convergent sequence the exact test uses the signed defect of the composition. |
| [Andersson (2025), Inexact Matrix Splitting](https://www.diva-portal.org/smash/get/diva2:1991879/FULLTEXT01.pdf#page=52) | Section 4.1 of the KTH thesis (printed p. 37) introduces additive errors at the inner and outer evaluations. Its matrix splitting example includes the scalar choices $M=-2$, $N=1/2$ and $b=0$. |
| [Andersson (2025), Theorem 2](https://www.diva-portal.org/smash/get/diva2:1991879/FULLTEXT01.pdf#page=53) | On printed p. 38 the general statement also requires decay of both perturbations for an exact limit. On the closed real line in the complex plane the same constant perturbations give the exact iterates. This comparison concerns the general iteration, without imposing a particular inner solver. |
| [Luneau and Deteix (2025), Theorem 2.1](https://arxiv.org/pdf/2509.22846v3#page=4) | For two convergent sequences and uniform error bounds, the theorem bounds the distance between their limits. It cites Birken as reference [8]. The bound permits cancellation and is consistent with the example. |

The Birken comparison concerns the March 2014 revision of the 2013 preprint. It addresses only the necessity statement for two perturbations. The one-map criterion in [Theorem 2](../../Supplements/SolverBridge/Sources.md#bi58) is consistent with the signed defect test. On 26 December 2026, the [Crossref update index](https://api.crossref.org/works?filter=updates%3A10.1002%2Fnla.1982&rows=20) returned no entries for the journal DOI. This check does not establish the wording of the published article.

## A planar step without reciprocity

| Passage | Scope of the comparison |
|---|---|
| [Guerra (2018), conformal–anticonformal decomposition](https://arxiv.org/pdf/1812.06689v2#page=5) | The two real plane components give the coordinates in the proof. We use nonnegative singular values, taking the absolute value of the signed difference on the next page. |
| [Gillis and Sicilia (2024), (NP)](https://arxiv.org/pdf/2406.02203v2#page=2) | Take $N=I-A$ and $X=B=\mathrm{diag}(1,\sqrt g)$ in the nonsymmetric semidefinite fit. Its objective is the weighted column cost and its cone is exactly the work constraint. |
| [Gillis and Sicilia (2024), Theorem 3.1](https://arxiv.org/pdf/2406.02203v2#page=7) | The result describes minimizers of the fit. In our specialization $N=I$ gives zero cost before imposing $\lVert 3I-N\rVert_2\ge4$. This additional requirement excludes that solution. |
| [Guglielmi et al. (2017), (3)](https://arxiv.org/pdf/1702.02486v1#page=2) | The perturbation model includes $I/2+\Delta X^{-1}/4$ with $\Delta=AX$. The Frobenius norm of $\Delta$ prices the two columns differently. |
| [Guglielmi et al. (2017), Discrete-time systems](https://arxiv.org/pdf/1702.02486v1#page=16) | The discrete stability radius concerns eigenvalues reaching the unit circle. Here the largest singular value reaches one. A single step can fail to contract even when its powers decay. |
| [Fazzi et al. (2020), (1.5)](https://arxiv.org/pdf/2010.15954v2#page=2) | The distance can involve a right weight and a Frobenius norm. |
| [Fazzi et al. (2020), (1.8)](https://arxiv.org/pdf/2010.15954v2#page=3) | Their contractivity condition is on a transfer function. In the [planar step](Oblique.md) nonnegative work is imposed on the reaction $N$, while the tested operator is $(3I-N)/4$. |
| [Noferini and Poloni (2020), hyperbola](https://arxiv.org/pdf/2002.07052v2#page=11) | Immediately before Lemma 5.9 the authors minimize squared distance to a hyperbola by solving a quartic. The weighted scalar boundary below has the same geometry after a change of units. Their application is proximity to Schur stability. |

## Spectral stability of the planar step

| Passage | Scope of the comparison |
|---|---|
| [Agarwal (2018), 3.2. Planar systems](https://arxiv.org/pdf/1810.03311v2#page=13) | The opening paragraph states the strict Schur test for a real matrix of order two. The bound $\lvert\mathrm{tr}(T)\rvert<1+\det T$ gives both endpoint tests for the characteristic polynomial and implies $\det T>-1$. The remaining condition is $\det T<1$. |
| [Guglielmi and Protasov (2018), Theorem 1](https://arxiv.org/pdf/1802.03054v1#page=5) | For the entrywise nonnegative reference $I/2$, the Frobenius distance to the nearest matrix with spectral radius at least one is $1/2$. With $T=I/2+A/4$ this gives $C_g(A)\ge4$ for $g\ge1$. The minimizer $A=2e_1e_1^\top$ violates the work constraint on $I-A$. |
| [Mehl, Mehrmann and Sharma (2016), Definition 3.1](https://page.math.tu-berlin.de/~mehl/papers/mms2.pdf#page=15) | Parts 2 and 3 preserve positive semidefiniteness of a perturbed dissipation matrix. The perturbations are symmetric and the spectral boundary is the imaginary axis. The interface reaction may have a skew part and the discrete step is tested against the unit circle. |
| [Mehl, Mehrmann and Sharma (2016), Theorem 3.7](https://page.math.tu-berlin.de/~mehl/papers/mms2.pdf#page=18) | For negative semidefinite perturbations of the dissipation, the two cases depend on the rank of a pair of vectors formed from an eigenvector of $JQ$. In the planar step the two competing costs arise from a real eigenvalue at $-1$ and a complex conjugate pair. |

## Minimum norm with one prescribed column

| Passage | Scope of the comparison |
|---|---|
| [Baghel, Gillis and Sharma (2021), Corollary 3.3](https://arxiv.org/pdf/2104.01170v1#page=9) | For $x=e_1$ and $y=(1,3)^\top$, the right side of (3.16) is $19$. A real matrix of squared Frobenius norm $12$ satisfies the interpolation and positivity conditions, so it also gives a counterexample in the stated complex class. The example concerns the minimum, leaving the feasibility test intact. |
| [Baghel, Gillis and Sharma (2021), Corollary 1](https://orbi.umons.ac.be/bitstream/20.500.12907/42410/1/63_Characterization_of_the_dissipative_mappings_and_their_application_to_perturbations_of_dissipative-Hamiltonian_systems.pdf#page=8) | Equation (19) of the postprint deposited at the University of Mons gives the same expression with different numbering. These two editions represent one study. |
| [Gillis and Sicilia (2024), (11)](https://arxiv.org/pdf/2406.02203v2#page=9) | The real Procrustes problem has zero residual in this example. With $W_1=\Lambda=1$ and $Z=3$, the variable part of the squared norm is $(t-3)^2+t^4/16$. The fixed column contributes $10$. |
| [Gillis and Sicilia (2024), Theorem 3.4](https://arxiv.org/pdf/2406.02203v2#page=10) | The unique minimizer $t=2$ gives the second column $(-1,1)^\top$ and total squared norm $12$. The direct lower bound for this example agrees with the more general real result. |

## Switching and optimal relaxation

| Passage | Scope of the comparison |
|---|---|
| [Plischke and Wirth (2007), Proposition 18](https://www-10b015.pages.gwdg.de/papers/LAA_DualityResults.pdf#page=15) | The Euclidean norm is extremal for a semigroup closed under adjoints. The proof uses $S^{\ast}S$. The work inequality and the Frobenius budget are both invariant under transposition, so this result applies to the switched family. |
| [Dai (2012), Theorem 1](https://arxiv.org/pdf/1206.2110v1#page=3) | For a finite family, a norm-maximizing word determines the joint spectral radius if its product with its transpose is admissible at twice the length. Taking the pair $T,T^\top$ gives the length-one case. Alternating these factors from a leading right singular vector of $T$ also attains the bound at every odd horizon. |
| [Ryu, Taylor, Bergeling and Giselsson (2018), Proposition 4](https://arxiv.org/pdf/1812.00146v3#page=6) | The two-point interpolation proof constructs a scaled rotation for linearly independent input and output differences. In the plane its columns have equal length. A bound on their combined squared length can therefore exclude this interpolant even when one column alone meets the bound. |
| [Ryu, Taylor, Bergeling and Giselsson (2018), 5. Automatic optimal parameter selection](https://arxiv.org/pdf/1812.00146v3#page=15) | The authors minimize a worst-case squared contraction factor over splitting parameters. In the planar problem the single parameter satisfies $0<\omega\le 1/2$. The transition at $B=6-2\sqrt{5}$ locates the change from an endpoint to an interior minimizer under this restriction. |
| [Ryu, Hannah and Yin (2019), Fact 5](https://arxiv.org/pdf/1902.09788v4#page=17) | The sharp forward-step factor for $\mu$-strongly monotone, $K$-Lipschitz operators is $\sqrt{1-2\omega\mu+\omega^2K^2}$ for $0<\mu<K$. The operator $2I-A$ admits $\mu=1$ and $K=2+\sqrt{B}$. These two constants discard the shared column budget on $A$. |

## Partial attenuation and switched products

| Passage | Scope of the comparison |
|---|---|
| [Fickus and Mixon (2012), Definition 1](https://arxiv.org/pdf/1202.4525v2#page=2) | The criterion controls the condition number of each surviving subframe after a prescribed number of complete erasures. The square experiment below keeps one weakened column and tests a reaction against an instability criterion. |
| [Filová and Harman (2012), sum of k smallest eigenvalues](https://www.sav.sk/journals/uploads/0912142903fi-ha.pdf#page=3) | The design criterion aggregates the smallest information eigenvalues. Here two measured directions suffice, with different weights determined by a constrained failure mechanism. |
| [Kozyakin (2015), (2)](https://arxiv.org/pdf/1511.05665v1#page=1) | Stability is required for every switching sequence. The interface model fixes the point about which the error is measured and permits the discrepancy to change at each update. |
| [Kozyakin (2015), (3)](https://arxiv.org/pdf/1511.05665v1#page=2) | The joint spectral radius describes asymptotic growth. The interface bound also specifies the exact supremum at each finite horizon. No positivity hypothesis is used for the interface matrices. |

## Common quadratic bounds for weighted switching

For the step $T=(tI+A)/(t+2)$, a common quadratic bound controls every product, even when the Euclidean norm grows in one step. With unequal column weights the transpose may cost more than the original matrix. Reflections in the coordinate axes still preserve the admissible family.

| Passage | Scope of the comparison |
|---|---|
| [Parrilo and Jadbabaie (2008), Theorem 2.2](https://web.mit.edu/~jadbabai/www/papers/ParriloJadbabaie-JSR-LAAFInal.pdf#page=4) | For a finite family, a positive homogeneous polynomial of degree $2d$ with growth factor at most $\gamma^{2d}$ bounds the joint spectral radius by $\gamma$. For a quadratic form, the proof compares its minimum and maximum on the unit sphere. The same argument applies to an infinite family if every step satisfies the same inequality. |
| [Gatermann and Parrilo (2002), Theorem 3.3](https://arxiv.org/pdf/math/0211450v1#page=9) | A finite group average preserves the optimum of an invariant semidefinite program. For the planar family, fix the rate and set $D=\mathrm{diag}(1,-1)$. If $P$ certifies the rate for all admissible steps, so does $DPD$ because $DTD$ is admissible. Their average is diagonal. This argument applies separately to every constraint. |
| [Ahmadi et al. (2011), Example 4.1](https://web.mit.edu/~a_a_a/Public/Publications/jsr_path_complete_lyap_hscc11.pdf#page=9) | The two matrices have joint spectral radius one and best common quadratic bound $\sqrt{2}$. A quadratic certificate by itself need not identify a sharp stability threshold. |
| [Wirth (2002), Example 3.3](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/wirth/Publikationen/gsr.pdf#page=9) | Each matrix in the pair squares to zero, yet an alternating product fixes a coordinate vector. The example separates fixed and switched stability without a work constraint or a measurement budget. |
| [Rump (1999), Theorem 3.1](https://www.tuhh.de/ti3/paper/rump/Ru99.pdf#page=4) | If $\lvert Tx\rvert\ge r\lvert x\rvert$ componentwise for some $x\ne0$ and $r\ge0$, the sign-real spectral radius in (8) is at least $r$. Thus some diagonal sign matrix $D$ gives $DT$ a real eigenvalue of modulus at least $r$. Here $DTD$ is also admissible, so alternating $T$ and $DTD$ realizes the product $(DT)^2$ at the same column prices. |
| [Combettes and Vũ (2012), Definition 3.1](https://arxiv.org/pdf/1206.5705v2#page=4) | In (3.1), successive distances to each target are measured in uniformly positive metrics. The multiplicative excess is summable and common to all targets. The summable additive error may depend on the target. For a single equilibrium and squared distance, our finite product keeps the contraction and the change of metric as separate factors without a summability assumption. |

For the planar interface problem, $t\ge0$ and $g\ge[(t+2)(2t+1)]^2$ allow a common diagonal estimate below the squared budget $(2t+2)^2$. At the boundary the fixed discrepancy $\mathrm{diag}(-2t-2,0)$ gives a step eigenvalue of $-1$. This identifies the threshold in that range without asserting optimality of the decay estimate or of the restriction on $g$.

## Varying budgets and feedback

At each exchange the controller sees the current error, the full current discrepancy and the past trajectory before choosing the relaxation. The budget applies separately at each exchange and the fixed point is common to all steps.

| Passage | Scope of the comparison |
|---|---|
| [Wirth (2002), Definition 2.1](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/wirth/Publikationen/gsr.pdf#page=6) | A Barabanov norm gives an upper bound and, for every input and time, a map in the closure of the corresponding product set that attains it. An extremal norm requires only the upper bound. |
| [Kozyakin (2008), (18)](https://arxiv.org/pdf/0810.2154v4#page=8) | For a fixed finite family with a Barabanov norm, the maximum after $k$ steps in that norm is $\rho^k$ times the initial norm, where $\rho$ is the joint spectral radius. With varying isotropic budgets, the key step is to verify attainment in the same Euclidean norm for each family. |
| [Simonetto (2017), (23)](https://arxiv.org/pdf/1704.07338v3#page=7) | Theorem 3.1(b) treats averaged contractions with bounded motion of the fixed point. Setting the drift to zero gives the product of the contraction constants as an upper bound. The interface calculation also tests sharpness and allows individual gains of one or more. |
| [Kozyakin (2017), (9)](https://arxiv.org/pdf/1712.06805v3#page=6) | The two optimizations over alternating matrix products put one complete sequence inside the optimization over the other. A policy that selects a scalar after each observed prefix has different information. |
| [Asarin et al. (2015), 3.2 Matrix Multiplication Games](https://arxiv.org/pdf/1506.04885v3#page=5) | The second player sees the first player's current matrix as well as the history. The payoff measures asymptotic growth of a matrix product. Our terminal cost is the norm of the error at a prescribed finite horizon. |
| [Asarin et al. (2015), Theorem 13](https://arxiv.org/pdf/1506.04885v3#page=9) | Constant optimal strategies exist for compact sets of entrywise nonnegative matrices with independent row uncertainty. Nonnegative quadratic work permits signed entries, and the Frobenius budget couples the rows. The theorem therefore cannot justify the optimal relaxation schedule. |
| [Zhang et al. (2020), Theorem 2](https://arxiv.org/pdf/2009.11359v4#page=10) | Under sector constraints the gradient method with step $m/L^2$ gives the best rate certified by the authors' semidefinite program among finite-state linear time-invariant algorithms. Here the controller changes only the relaxation, can use the full history and faces a bound on the combined squared column lengths. |

At each exchange, an orthogonal change of coordinates aligns a maximizing input direction with any nonzero current error. Conjugating the discrepancy preserves the isotropic budget and the work inequality. This gives equality for prescribed relaxations. For feedback, a single supporting discrepancy at each current error gives a quadratic lower bound for every response to its disclosure. Repeating this construction proves optimality of the schedule computed from the budgets alone. A single fixed discrepancy or a budget shared across time would require a separate argument.

## Partial loss in a redundant tight frame

For a tight frame of bound $b$ in dimension at least two, let $\ell_i$ denote the fraction lost from the squared response of probe $w_i$. The damaged frame operator is $bI-\ell_i w_iw_i^\top$. Its extreme eigenvalues are $b-\ell_i\lVert w_i\rVert^2$ and $b$. This rank-one calculation connects the following results with [weighted interface tests](Spectral.md#weighted-measurements-in-higher-dimensions).

| Passage | Scope of the comparison |
|---|---|
| [Goyal, Kovačević and Kelner (2001), (25)](https://math.mit.edu/~kelner/publications/GKK_ACHA2001.pdf#page=18) | On printed p. 220 one complete erasure subtracts the outer product of a unit vector from the frame operator of a redundant unit-norm tight frame. Partial loss scales that outer product by the lost fraction of squared response. |
| [Bodmann and Paulsen (2004), Definition 3.1](https://arxiv.org/pdf/math/0406134v3#page=4) | The preceding polar decomposition relates the least singular value of the surviving analysis map to the minimum norm of a left inverse. The error operator in the definition instead uses the original Parseval decoder. |
| [Bodmann and Paulsen (2004), Proposition 3.4](https://arxiv.org/pdf/math/0406134v3#page=5) | For a single erased coefficient, the worst reconstruction error over a Parseval frame is its largest squared vector length. Equal lengths minimize this error. For an average with exponent one, every Parseval frame attains the same value. |
| [Wang (2014), (1.2)](https://arxiv.org/pdf/1403.5969v1#page=2) | The condition number of a surviving frame matrix is the ratio of extreme singular values. Its square is the condition number of the corresponding positive definite frame operator. |
| [Cahill et al. (2011), Theorem 2](https://arxiv.org/pdf/1106.0921v1#page=4) | The construction realizes prescribed eigensteps and vector lengths. By the majorization criterion below the theorem, a frame of $m\ge n$ vectors in dimension $n$ can have spectrum constant at $b$ and squared lengths $nb/m$. |

The [weighted single-erasure criterion](#frames-and-optimal-design-under-one-loss) already gives the statistic $d=\max_i\ell_i\lVert w_i\rVert^2$ after normalization. For a linear discrepancy $A$, summing the frame inequality over its rows gives a measured squared cost of at least $(b-d)\lVert A\rVert_F^2$. A rank-one map supported on the direction of a maximizing probe attains this bound when $d>0$.

The interface analysis asks how much measured discrepancy is necessary for either failure of one-step contraction or spectral instability of a fixed step. Equal-length optimality here compares tight frames of fixed bound under a common positive loss fraction. The comparisons do not establish priority.

## Scope of the comparison

The four-coordinate example fixes the primal space, leaves both diagonal blocks of each subdomain visible and varies the off-diagonal couplings. The loss is relative to the best scalar for each system. This comparison differs from lower bounds for a prescribed coefficient rule, minimization over matrix scalings, or enrichment of the coarse space. The comparisons above establish relevant precedents. The sharp comparison with scalar and matrix benchmarks is a result of this development. The search does not establish its priority.

The comparisons on probe design cover tight frames, reconstruction under erasure, inverse moments, design criteria, allocation and sensitivity. Qualitative finiteness follows from the semialgebraic argument above. The exact count uses the model assumptions in [the corner theorem](Corners.md). The sources listed here do not establish priority for that result.

The tables identify 203 passages in 137 PDF editions. Page numbers count from the first PDF page, including cover sheets. For arXiv, dates refer to first postings except for the January 2008 revision of the multispace paper and the March 2020 version of Dittmer et al. The links specify the versions used. Proceedings dates refer to publication. The Li and Widlund report carries a January 2005 title-page date and the identifier TR2004-857. The three publisher links in the opening discussion serve as bibliographic pointers. The report and journal version of the same work count as one study.

Run `python References/Interfaces/check_scaling.py` to compare the links, digests and data tables. The optional `--pdf-dir` argument accepts a directory of the recorded editions, with any filenames. The checker locates each PDF by SHA-256 and verifies its page marker. A match identifies the passage. Interpreting it requires reading the hypotheses.
