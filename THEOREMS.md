# Theorem register

This register preserves the original scope of the project. A family can contain both verified results and open tasks. Use the [declaration inventory](TheoremInventory.json) to check a particular result and the [research log](PROGRESS.md) for its history. Give each individual claim a statement, hypotheses, sources and dependencies before attempting its proof.

| Prefix | Family and targets |
|---|---|
| LA | Matrix products and blocks, positive definite principal submatrices, invertibility, spectral theorem, submultiplicative induced norms, decay of matrix powers for spectral radius below one, spectral equivalence for SPD preconditioners |
| SC | Block elimination and LU, Schur complement, symmetry, positive definiteness and its converse under block hypotheses, block inverse, energy minimization, equivalence of reduced systems, interior recovery, perturbation bounds and assembly |
| FA | Completeness, existence and uniqueness of orthogonal projections, nonexpansiveness, Riesz representation, contraction mapping, Lax–Milgram and equivalent energy norms |
| PDE | Poincaré and Korn inequalities, traces and extension, well-posedness of weak problems, energy minimization and gluing weak solutions under interface continuity and balance with explicit space and geometry assumptions |
| FE | Galerkin orthogonality, Céa's lemma, discrete well-posedness, SPD stiffness, static condensation, discrete harmonic extension and the DtN energy identity |
| AS | Stable decompositions, energy projections, subspace correction error propagation, multiplicative contraction, Xu–Zikatanov identity, additive spectral bounds, condition numbers and PCG convergence |
| OV | Classical alternating Schwarz convergence, overlap estimates, restricted additive Schwarz, coarse corrections and two-level and multilevel estimates |
| NODD | Interface equivalence, DtN and NtD properties, floating nullspaces, D–N error matrix, admissible and optimal weights, N–N, Robin–Robin, dual FETI system and BDDC spectral bounds |
| OS | Robin transmission, modal factors, parameter optimization and multiple subdomains |
| IE | Perturbed inverses, inexact recurrences, asymptotic bounds, summable and vanishing errors, contraction of approximate maps, fixed point bias and inexact local corrections |
| ML | Traction bounds, interface Jacobian perturbations, hybrid convergence, multisubdomain error propagation, relaxation, consistency across grids, energy consistency and training losses with verifiable conditions |

## From a block system to an interface iteration

The first target starts with a real symmetric positive definite matrix

```math
K=\begin{pmatrix}A&B\\ B^\top&D\end{pmatrix}.
```

Prove that $A$ is invertible and that $S=D-B^\top A^{-1}B$ is symmetric positive definite. Derive the equivalence

```math
K\binom{u}{v}=\binom{f}{g}
\iff
Sv=g-B^\top A^{-1}f,\qquad u=A^{-1}(f-Bv).
```

Show that $v^\top Sv$ is the minimum of the quadratic form of $K$ over the interior variable $u$ at fixed $v$. Assemble the interface operators and derive the D–N iteration.

Suppose $S_o$ is positive definite and $S_i$ is positive semidefinite, both symmetric. This permits rigid modes in the inner domain. For $(S_o+S_i)u=b$, study

```math
u^+=u+\omega S_o^{-1}\bigl(b-(S_o+S_i)u\bigr).
```

The spectral target is convergence in the $S_o$ energy norm for $0<\omega<2/\lambda_{\max}$, with optimal constant weight $2/(\lambda_{\min}+\lambda_{\max})$. Use the extremal eigenvalues of $I+S_o^{-1}S_i$ through a similar symmetric matrix. Check the hypotheses and formal status of each step individually.

## From an inexact solve to a learned response

Let $T$ be a contraction with factor $0\le q<1$ on a complete invariant set in a normed space, with fixed point $x^*$. If $x_{k+1}=T(x_k)+e_k$ remains in that set and $\|e_k\|\le\varepsilon$, the target estimate is

```math
\|x_k-x^*\|\le q^k\|x_0-x^*\|+\varepsilon\frac{1-q^k}{1-q}.
```

The approximate sequence may fail to converge. A fixed approximate self-map that is itself contractive has a unique fixed point. A uniform discrepancy at most $\varepsilon$ gives a bias bound of $\varepsilon/(1-q)$.

For a learned inner operator $N$ in D–N, set $E=N-S_i$. With $\omega>0$, compatible norms and Lipschitz bound $L_E$, a sufficient contraction estimate for the hybrid map is

```math
q+\omega\|S_o^{-1}\|L_E<1.
```

Verify invariance and completeness separately. Derivative estimates require precise domain, convexity, differentiability and norm assumptions. These perturbation arguments are research targets. Their inclusion here makes no claim about priority or formal completion.

## Classical results and next statements

The [source and code index](References/ClassicIndex.md) lists 49 verified groups. Two complete derivations are particularly useful.

- **OV-Rectangle**. [Boundary data and alternating solves](Blueprint/Rectangle.md) construct the iteration and prove uniform convergence for continuous, corner-compatible boundary data and a compatible initial trace. An exact mode exhibits premature stopping and supplies the necessary direction as the overlap shrinks. An estimate for arbitrary admissible data proves sufficiency.
- **NO-Flux**. [Two-material transmission](Blueprint/Layers.md) derives $1-\omega(1+k_L(L-c)/(k_R c))$ from continuous subproblems and weighted flux. The proof includes uniqueness of the solution pair, the exact relaxation interval, convergence of both fields and a counterexample to half relaxation.

The following targets are outside the verified count.

- **FA-ClosedSum**. For closed subspaces $U,W$ of a real Hilbert space, prove that $U+W$ is closed exactly when some $C>0$ allows each $x\in U+W$ to be written as $u+w$ with $\max(\|u\|,\|w\|)\le C\|x\|$. For this known result, try the open mapping theorem on the addition map, then a minimum-norm lift or a series argument for the converse.
- **OV-Limit**. Prove interior harmonicity of the limit of continuous real functions on a closed rectangle, harmonic in its interior, assuming uniform convergence on every closed ball compactly contained in the interior. [D6](DDM/Dirichlet.lean#L102) assumes uniform convergence on the whole closed rectangle. Localize the proof to a neighborhood of each interior point.
- **NO-Contrast**. For an unknown stiffness ratio $\mu\in[\mu_-,\mu_+]$, minimize the worst contraction factor using a single relaxation weight. Construct solutions realizing the bound at the extreme materials.
- **FA-Cyclic**. For finitely many closed subspaces, prove that powers of a fixed cyclic product of orthogonal projections converge strongly to the projection onto the intersection. Avoid assuming a positive angle or a uniform geometric rate. See the [historical sources on projections](References/Classical.md).
