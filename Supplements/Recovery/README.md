# Recoverability under interface transfer

[Lean-DDM](../../README.md) · [52 source passages](Sources.md) · [Source records](sources.json) · [Two-way transfer](TraceReturn.lean) · [Optimal recovery](NoisyTrace.lean) · [Verification](verification.txt) · [Numerical tests](recovery_test.py) · [40 direct citations](CitationPaths.md) · [BibTeX](references.bib)

An interface can conserve discrete work while losing almost all of a displacement mode. In a square array of $20\times20$ cells, reverse the diagonals in exactly half the cells. Alternating rows and a contiguous half have the same number of changes. With an additive error budget of $0.005$ in the target mass norm and a unit source ball, the smallest achievable worst-case error is about **0.01983** for the alternating rows and **1** for the contiguous half. In the latter example, two opposite unit displacements can produce the very same observation.

## Trace spaces and transfer operators

Use the [quadratic cell construction](../Localization/README.md). The two triangle meshes have identical nodal positions, with zero values prescribed along the horizontal boundaries. The target uses rising diagonals. The source reverses selected diagonals. Let $A$ and $B$ be the target and source mass matrices and let $C$ contain the mixed products with target tests on the left. Set

```math
\begin{aligned} T&=A^{-1}C,\quad R=B^{-1}C^\top,\\[7pt]
\beta&=\min_{x\ne0}\frac{\|Tx\|_A}{\|x\|_B},\\[7pt]
\|x\|_B^2&=x^\top Bx. \end{aligned}
```

The two mass matrices must be real symmetric positive definite on the same finite, nonempty index set. The algebra below permits any real square $C$, including a singular one. In the projection example $\beta\le1$. For arbitrary $C$ that upper bound need not hold.

For a vector of assembled target loads $f$, the source load is $T^\top f$. When the data instead represent a density $v$, the load is $Av$ and its source density is $B^{-1}T^\top Av=Rv$. This is the distinction between [transposed load transfer](Sources.md#uh) and [reverse mass projection](Sources.md#kp). Using the reverse operator on assembled loads without a change of representation can give an incorrect result.

## The weakest direction of a round trip

**Proposition 1.** For every integer $n\ge0$,

```math
\min_{x\ne0}\frac{\|(RT)^n x\|_B}{\|x\|_B}=\beta^{2n}.
```

**Proof.** The [work identity](TraceReturn.lean) gives $\langle y,RTx\rangle_B=\langle Ty,Tx\rangle_A$. Thus $G=BRT=C^\top A^{-1}C$ is positive semidefinite. The minimum of $x^\top Gx/(x^\top Bx)$ is $\beta^2$. It is attained by compactness after normalization. Since $G-\beta^2 B$ is positive semidefinite, a minimizer $u$ lies in its kernel. Thus $RTu=\beta^2u$. On every input,

```math
\beta^2\|x\|_B^2\le \langle x,RTx\rangle_B\le \|x\|_B\,\|RTx\|_B.
```

Iteration gives the bound. The same $u$ realizes equality for every $n$, including when $T$ has a kernel. In Lean, `TraceReturn.repeated` states a squared lower bound for all vectors and exhibits an attaining vector. The norm formula above follows by taking square roots.

[Halperin](Sources.md#h) studies convergence to the common subspace. [Lions](Sources.md#l1) and [Xu and Zikatanov](Sources.md#xz) analyze propagation of solution errors. [Knyazev, Jujunashvili and Argentati](Sources.md#kja) give the corresponding projection geometry. The smallest cosine, which quantifies information loss here, can be tiny while another cosine is one. A rate bound for the most persistent error after removal of the common subspace would answer a different question.

## Recovery from one noisy observation

Suppose the only observation is $y=Tx+e$, with $`\|x\|_B\le1`$ and $`\|e\|_A\le\delta`$. The source and target use absolute budgets, with $\delta\ge0$. Allow every deterministic function $D$ of this one observation. It can be nonlinear and can depend on the fixed matrices and the noise budget.

**Proposition 2.** The smallest possible uniform bound on the source error is

```math
\begin{aligned}
\min_D\ \sup_{\|x\|_B\le1,\ \|e\|_A\le\delta}
  \|D(Tx+e)-x\|_B\\[7pt]
=\begin{cases}
1 & \beta\le\delta,\\[0.55em]
\delta/\beta & \beta>\delta. \end{cases} \end{aligned}
```

This includes $\delta=\beta=0$. The unit ball is a substantive assumption. With an unbounded source and a nontrivial nullspace no finite guarantee of this kind is possible.

**Lower bound.** Choose a weakest unit vector $u$ from Proposition 1. Put $t=1$ if $\beta\le\delta$ and $t=\delta/\beta$ otherwise. For the two inputs $\pm tu$, choose errors $\mp tTu$. Both observations are zero and both errors satisfy the budget. The mean of the two squared errors of any decoder equals $`\|D(0)\|_B^2+t^2`$. At least one error is at least $t$.

**Attainment.** For $\beta\le\delta$, the constant zero decoder gives error at most one. For $\beta>\delta$, injectivity and equal dimensions give an inverse. Choosing $D(y)=T^{-1}y$ yields $`\|D(y)-x\|_B\le\|e\|_A/\beta`$. The inverse solves a different problem from work-preserving load transfer. In the saturated regime the zero decoder supplies a mathematical upper bound. It would be inappropriate to substitute zero for a physical boundary condition on that basis.

**Connection to prior work.** [Foucart and Liao, Lemma 11](Sources.md#fl) use indistinguishable opposite inputs. Their [two-ellipsoid result, Theorem 8](Sources.md#fl2) gives a broader formulation. In mass-normalized coordinates write $W=A^{1/2}TB^{-1/2}$. For identity output and positive budgets, their quadratic domination constraint becomes $cI+dW^\top W\succeq I$ with $c,d\ge0$. Testing the weakest mode reduces it exactly to $c+d\beta^2\ge1$. Minimizing $c+d\delta^2$ gives the square of Proposition 2. Our direct Lean proof also treats zero budgets and singular data. We make no claim of priority for this specialization.

## Calculating the threshold on the changed patch

[The local elimination theorem](../Localization/README.md#eliminating-the-unchanged-nodes) uses a common exterior block in all three matrices. Keep every free degree of freedom touched by a reversal and eliminate the unchanged exterior. Denote the three resulting Schur complements by $S_A,S_B,S_C$. If both index sets are nonempty, $S_A=LL^\top$, $S_B=UU^\top$ and

```math
\beta=\min\{1,\sigma_{\min}(L^{-1} S_C U^{-\top})\}.
```

`NoisyTrace.localized_minimax` proves that the reduced expression determines the optimal error for **the original full observations**, simultaneously for all noise budgets. It requires coverage of all free indices by the cell map and retention of every active free node. Exterior solves still enter the Schur complements. The theorem does not authorize discarding measured data outside the patch.

The [run-length inequality](../Localization/README.md#dependence-on-the-run-length) also suggests a sufficient design rule. If the projection is realized by those cell sums and there are at most $K$ vertically consecutive reversals, the recovery error is at most $\min(1,160K^2\delta)$. This follows on paper by substitution. The grid-array guarantee and the mass-matrix problem have different Lean representations. Connecting their coordinate maps is a remaining proof obligation.

## Computed checks

The table uses a unit source ball and $\delta=0.005$. All values use each space's own mass norm. The third column is the minimum amplitude after one forward transfer. The fourth is the amplitude after transfer in both directions along the weakest mode. All four layouts use the same boundary conditions.

| Grid | Reversed cells | Forward | Round trip | Minimax norm error |
| --- | --- | ---: | ---: | ---: |
| 12 | Alternate rows | 0.2556033 | 0.06533307 | 0.01956156 |
| 12 | Checkerboard | 0.4058735 | 0.1647333 | 0.01231911 |
| 12 | Left half | 0.007952541 | 6.324291e-05 | 0.6287298 |
| 12 | All cells | 0.003956326 | 1.565251e-05 | 1 |
| 20 | Alternate rows | 0.252183 | 0.06359625 | 0.01982687 |
| 20 | Checkerboard | 0.4055796 | 0.1644948 | 0.01232803 |
| 20 | Left half | 0.002883474 | 8.314419e-06 | 1 |
| 20 | All cells | 0.001424448 | 2.029051e-06 | 1 |

For $N=20$ the first three layouts each reverse 200 cells. The last reverses 400. The measurement budget is a chosen stress test. It is unrelated to any measured neural network accuracy. An upper bound of one is a worst-case statement over the full unit ball. A prior that excludes highly oscillatory traces could change the answer.

The [independent assembly](recovery_test.py) checks all 528 patterns for $N=2,3$, 16 larger layouts and four algebraic controls, including a singular map with exact observations. A Cholesky-normalized SVD finds a candidate, while separate solves in nodal coordinates apply the forward and reverse maps. Over the grid tests the largest absolute mass-norm discrepancy in the one- and two-cycle identities was below $5.2\times10^{-15}$. The tests also check dual work, indistinguishable data and inverse amplification. [Recorded values](results.json) use double precision. These numerical checks cannot establish a universal bound over decoders.

## Implications for hybrid solvers

In [overlapping FE–NO](Sources.md#ov), a subdomain solution carries displacement to another cut. In [nonoverlapping FE–NO](Sources.md#p2), the model accepts a displacement and returns stress, which is relaxed and used to compute traction. Neither complete iteration equals $RT$. A decoder with extra information such as a load, boundary history, a second sensor or an FE residual has a larger observation set. Such information may distinguish the opposite inputs. Even exact displacement recovery alone leaves the reaction law and global convergence to be established.

For an accuracy target $0<\tau<1$, Proposition 2 requires $\delta\le\tau\beta$ and $\beta>0$ for uniform recovery from this one observation. Checking this inequality needs a validated lower bound on the gain and a bound on data error. A computed singular value serves as a diagnostic. A rigorous lower bound also accounts for rounding error.

## Formal verification and reproduction

The Lean statements use squared quantities. `Safe` quantifies over all $x,y$ satisfying the budgets. `level` receives $s=\beta^2$ and $d=\delta^2$. `IsLeast` states both existence of a decoder meeting the squared bound and impossibility of a strictly smaller uniform bound.

| Claim | Declaration |
| --- | --- |
| Density adjoint and mixed Gram relation | [TraceReturn.work and equation](TraceReturn.lean) |
| Sharp one-cycle and repeated bound | [TraceReturn.minimum and repeated](TraceReturn.lean) |
| Antipodal obstruction and a scaled least mode | [NoisyTrace.opposite and witness](NoisyTrace.lean) |
| Optimal error over all decoders | [NoisyTrace.minimax](NoisyTrace.lean) |
| Optimal error from the reduced matrices | [NoisyTrace.localized_minimax](NoisyTrace.lean) |

Both new modules passed strict Lean compilation and individual `leanchecker -v` replays against the checked dependencies. The [audit](audit.json) covers 16 named theorems, 4 definitions and all 24 kernel declarations including generated helpers. Its 130 project links carry type and body flags. Only `propext`, `Classical.choice` and `Quot.sound` occur in the transitive axiom sets. The merged graph contains 2,883 declarations and 11,915 distinct non-self pairs. [Verification log](verification.txt). This uses the previous 69 supplement exports and the core snapshot. The default core CI has a separate scope.

To reproduce from the repository root, use the pinned Lean 4.36.0 and Mathlib revision, build the core and run the [Localization extraction](../Localization/README.md#extract-the-programs). Run these commands with Python assertions enabled.

```sh
lake build
lake env python run-local/check_local.py
```

Pass the directory printed after `Artifacts` to the following command. A fresh full Localization replay needs just one such directory. Individual earlier batch paths can follow it for an incremental replay.

```sh
lake env python Supplements/Recovery/check_recovery.py "ARTIFACTS"
```

The new directory contains `combined.json` and `combined.graphml`. The script checks the compiled statements, references, hashes and proof path through the extremal-mode argument. The [source register](Sources.md) is a separate comparison with literature. To check its links against the combined export, run the following from the root with the new directory.

```sh
python Supplements/Recovery/check_sources.py "RECOVERY_ARTIFACTS"
```

For the numerical checks use NumPy 2.3.5, SciPy 1.16.3 and SymPy 1.14.0. After extracting the programs as above, generate the rational tables, then run the test in the same directory.

```sh
cd run-local
python symbolic.py
python tables_check.py
python ../Supplements/Recovery/recovery_test.py
```

The script compares the recomputation to `results.json` with a tolerance for platform-dependent roundoff. The proof starts from finite matrices. Polynomial integration, index assembly, SVD and numerical solves are outside its trusted conclusions.
