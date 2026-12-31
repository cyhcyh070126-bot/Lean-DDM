# Nonlinear transmission across nonmatching subdomains

On nonmatching trace grids, the displacement transfer fixes the force transfer through discrete virtual work. This relation enters the existence proof for the assembled nonlinear problem and the test for recomputing individual subdomain responses.

We extend [the linear assembly theorem](../../DDM/Assembly.lean) and the [two-body stress certificate](../Reactions/README.md) to a finite family with different trace grids and nonlinear material laws. The 93 named Lean theorems are accompanied by tests in two loading directions. An incorrect force map changes the solution even when the local responses are exact.

[Transfer](#work-and-force-transfer) · [Local equilibrium](#a-nonlinear-subdomain-with-a-unique-interior-state) · [Assembly](#contraction-of-the-assembled-iteration) · [Stopping rule](#residual-tests-for-an-inexact-field) · [Example](#three-subdomains-with-two-shared-interfaces) · [Without an anchor](#load-support-by-the-subdomains) · [Sources](#theory-and-sources) · [Proof paths](#proof-dependencies) · [Replay](#reproduce-the-results) · [Main study](../../README.md)

<p align="center"><a href="grid.svg"><picture><source media="(max-width: 680px)" srcset="grid-mobile.svg"><img src="grid.svg" width="1080" alt="Three discrete spring networks with different edge nodes and the nodal errors on both interfaces for two load directions"></picture></a></p>

**Fig. 1.** Orange diamonds mark the shared trace variables, blue circles the local boundary samples, green circles the internal variables and black squares the fixed ends. The horizontal gaps separate trace representations. Vertical lines on the boundaries show the grids. Only horizontal links and the central vertical links within each strip are springs. Panels (b) and (c) use the same logarithmic scale. Each group of three values is indexed by the interface coordinate. The reference is the unreduced nonlinear system. The lower panels compare the nodal errors under the two opposite loads on the same networks. [Figure scripts](../../docs/FIGURES.md#supplementary-plots)

## Work and force transfer

Let $x$ be the vector of shared displacement coordinates and $P$ its map to a local boundary. Every matrix in the chapter is real. Write $Q_M(a)=a^TMa$. When $r$ is an integrated nodal reaction, virtual work against **every** test vector determines its unique assembled load $f_r$,

```math
\left[\ \forall a,\quad a^T f_r=(Pa)^T r\ \right]\quad\Longleftrightarrow\quad f_r=P^T r.
```

If the loads disagree, testing against their difference detects the error. For each reproduced displacement mode $Pa=b$, the corresponding generalized force satisfies $a^TP^Tr=b^Tr$. Constants give a resultant. A reproduced infinitesimal rotation gives the corresponding moment in a vector formulation. These statements require the relevant mode to be reproduced.

A **traction coefficient** vector $t$ first becomes $r=Mt$ using the local mass matrix. With shared mass $N$, the returned coefficient vector $g$ must satisfy

```math
Ng=P^TMt,\qquad g=N^{-1}P^TMt.
```

A coefficient vector represents a function in a basis. A nodal load describes its action on test functions. Mixing the two is the negative control in Figure 1. For $P=M^{-1}C$ with symmetric positive definite $M$, the coefficient return becomes $N^{-1}C^Tt$. This reverse projection is generally inappropriate for an already integrated nodal load.

### Projection on nonmatching meshes

Use a common quadrature grid. The matrices $A$ and $H$ evaluate the local and shared bases at its rows. Trace restrictions to an individual face may be included in $H$. For $W_q\succeq0$ define

```math
\begin{aligned} M&=A^TW_q A\succ0,\\[7pt] N&=H^TW_q H,\quad C=A^TW_q H,\\[7pt] P&=M^{-1}C. \end{aligned}
```

The normal equation $MPx=Cx$ implies that $Px$ uniquely minimizes the discrete least-squares error. The coefficient return above requires invertible $N$ on the shared face. The stability estimate below allows a semidefinite $N$, as occurs when $H$ vanishes on other faces. For any local coefficients $y$, the exact split is

```math
\begin{gathered} Q_{W_q}(Ay-Hx)+Q_M(Px)\\[7pt] =Q_N(x)+Q_M(y-Px). \end{gathered}
```

At $y=Px$, this gives $Q_M(Px)\le Q_N(x)$. If $W_q\succ0$, equality is equivalent to $APx=Hx$. For an affine patch, it suffices to check $Ca=Mb$ to establish reproduction and preservation of the corresponding load moment. `MortarWork` proves the algebraic transfer results. `MortarBounds` derives stability and the equality case from quadrature. These are discrete results. Mesh-uniform inf-sup stability of a continuum mortar method is a separate question.

## A nonlinear subdomain with a unique interior state

Take any finite index set of subdomains. The numbers of strain and interior coordinates may differ by subdomain. In trace coordinates with a normalized positive definite linear anchor, the equations are

```math
\begin{gathered} k_i=G_i u_i+B_i x,\\[7pt] B_i=T_iP_i,\\[7pt]
G_i^T\sigma_i(k_i)=0,\\[7pt]
x+\sum_i B_i^T\sigma_i(k_i)=f. \end{gathered}
```

Here $T_i$ maps boundary displacements into strains, and $G_i$ maps free interior displacements into strains. The stress variable is conjugate to these strains in discrete work. The leading $x$ in the last equation represents the identity anchor. A physical positive definite anchor can be put in these coordinates by a congruence transformation of the trace, loads and all $B_i$. The proof starts in the normalized coordinates. There are no interior body forces in this model.

For every pair of local strains let $d=k-k'$ and $h=\sigma_i(k)-\sigma_i(k')$. Assume $0<\alpha_i\le\beta_i$ and the two inequalities

```math
\alpha_i\|d\|^2\le d^Th,\qquad \|h\|^2\le\beta_i d^Th.
```

The first is strong monotonicity. The second is cocoercivity with constant $1/\beta_i$. They hold for componentwise scalar laws with all secant slopes in $[\alpha_i,\beta_i]$. `SecantLaw.diagonal` proves the passage from scalars to vectors. Two examples are proved with bounds $[1,2]$. They are given by

```math
\begin{aligned} s_1(t)&=t+\max(t,0),\\[7pt] s_2(t)&=t+\frac{t}{1+|t|}. \end{aligned}
```

The first has different stiffness on either side of zero. The second has a saturating increment. Neither example needs differentiation. The proof of the first example includes its failure of additivity.

Assume the interior frame bounds $`m_i\|v\|^2\le\|G_i v\|^2\le M_i\|v\|^2`$, where $0<m_i\le M_i$. For fixed $x$ the interior residual $F_i(u)=G_i^T\sigma_i(G_i u+B_i x)$ inherits the same two inequalities with constants $\alpha_i m_i$ and $\beta_i M_i$. This follows from virtual work and $`\|G_i^T p\|^2\le M_i\|p\|^2`$.

For a map with constants $a,b$ satisfying the two inequalities, the map $u\mapsto u-b^{-1}(F(u)-g)$ contracts squared distances by at most $1-a/b$. Lean constructs the limit using a geometric Cauchy estimate in Mathlib's finite Euclidean space. Thus each interior equilibrium exists uniquely for every imposed trace. Write it as $u_i(x)$ and denote its stress by $p_i(x)$.

## Contraction of the assembled iteration

Assume one joint upper bound on the trace couplings,

```math
\begin{gathered} \sum_i\beta_i\|B_i y\|^2\le\kappa\|y\|^2\\[7pt] \text{for every }y,\\[7pt] \kappa>0. \end{gathered}
```

The contributions may share coordinates. With $B_i=T_iP_i$, `MortarBounds.mortar_cover` gives one sufficient route. Check $`\beta_i\|T_i b\|^2\le c_i Q_{M_i^{\mathrm{face}}}(b)`$, $c_i\ge0$ and $`\sum_i c_i Q_{N_i}(y)\le\kappa\|y\|^2`$. Projection stability then proves the joint bound. A direct assembled matrix check can give a tighter constant.

Set $D(x)=\sum_i B_i^Tp_i(x)$. For any family $s_i$ and $t=\sum_iB_i^Ts_i$, weighted Young inequalities tested at $t$ give

```math
\begin{gathered} 2\kappa\|t\|^2\le\sum_i\beta_i\|B_i t\|^2+
\kappa^2\sum_i\frac{\|s_i\|^2}{\beta_i},\\[7pt]
\|t\|^2\le\kappa\sum_i\frac{\|s_i\|^2}{\beta_i}.
\end{gathered}
```

Take $e=x-z$, $s_i=p_i(x)-p_i(z)$ and $t=D(x)-D(z)$. The interior work vanishes by equilibrium. Summing the local cocoercivity inequalities gives

```math
\boxed{\begin{gathered} \|D(x)-D(z)\|^2\\[7pt] \le \kappa (x-z)^T(D(x)-D(z)). \end{gathered}}
```

Consider the exact iteration $T_f(x)=x-\omega(x+D(x)-f)$. Its difference is $(1-\omega)e-\omega t$. When $\omega=2/(2+\kappa)$, expanding its squared norm and inserting the boxed estimate cancels the mixed term. Thus

```math
\|T_f(x)-T_f(z)\|\le\frac{\kappa}{2+\kappa}\|x-z\|.
```

`TraceAssembly.coupled` proves existence and uniqueness of the trace. `full_solve` recovers a unique full tuple of all interior states and the trace. `exact_convergence` proves decay from any initial point. For the two scalar endpoint responses $D=0$ and $D(x)=\kappa x$, the worst one-step factor is $\max(|1-\omega|,|1-(1+\kappa)\omega|)$. `endpoint_lower` and `endpoint_equal` show the stated choice minimizes that worst case. This minimax statement concerns the two endpoint responses. For a particular network the best step may differ.

## Residual tests for an inexact field

Let $z$ be the exact trace, $`k_i^*`$ the exact strains and $`p_i^*`$ the exact stresses. A predictor supplies interior displacements $u_i$ and arbitrary stress vectors. Project each raw stress to $G_i^T p_i=0$ using the [equilibrium repair](../Equilibration/README.md). Form the compatible strain $k_i=G_i u_i+B_i x$ and compute

```math
\begin{gathered}g_i=\sigma_i(k_i)-p_i,\\[6pt]
v=x+\sum_i B_i^Tp_i-f,\\[0.95em]
J=\sum_i\frac{\|g_i\|^2}{\alpha_i},\quad V=\|v\|^2,\quad U=V+J.\end{gathered}
```

The test uses the nonlinear constitutive law and the proposed fields. It needs no reference solution or exact response at the current trace. A learned model or a numerical approximation can supply the proposal.

### Reliability of the field bound

For the proof only, let $e=x-z$, $`d_i=k_i-k_i^*`$, $`s_i=p_i-p_i^*`$, $`E=\|e\|^2`$ and $w=\sum_i d_i^T s_i=e^T(v-e)$. The difference between the two constitutive evaluations is $s_i+g_i$. Strong monotonicity and Young's inequality yield

```math
\alpha_i\|d_i\|^2\le 2d_i^Ts_i+\frac{\|g_i\|^2}{\alpha_i}.
```

Adding the trace error and using $`V=E+2w+\|v-e\|^2`$ proves the certificate

```math
\boxed{E\le W=E+\sum_i\alpha_i\|d_i\|^2\le U.}
```

Consequently $U\le\varepsilon^2$ bounds the trace error and the weighted error in all compatible strains. $W$ is a squared error measure in normalized coordinates. Pointwise stresses and the continuum discretization error require separate estimates.

### Convergence with imperfect responses

Write $`J_i=\|g_i\|^2/\alpha_i`$. The bound $\alpha_i\le\beta_i$, the squared triangle inequality and cocoercivity give

```math
\frac{\|s_i\|^2}{\beta_i}
\le 2d_i^T(s_i+g_i)+2J_i
\le 4(d_i^Ts_i+J_i).
```

For the last inequality use $`2d_i^Tg_i\le\alpha_i\|d_i\|^2+J_i`$ and the preceding reliability argument. The assembled dual bound gives $`\|v-e\|^2\le4\kappa(w+J)`$. Expanding $V$ then yields

```math
V+(1+4\kappa)E\le 2(1+2\kappa)e^Tv+4\kappa J.
```

Choose $\tau\ge0$ with $4\kappa\tau<1$. Accept fields satisfying equilibrium and $J\le\tau V$. With the guarded update $x^+=x-\omega v$, use

```math
\omega=\frac{1-4\kappa\tau}{1+2\kappa},\qquad
q=1-\frac{\omega(1+4\kappa)}{1+2\kappa}.
```

Substitution cancels the term in $V$, proving $E^+\le qE$ with $0\le q<1$. Since $`\omega^2 V=\|e-e^+\|^2\le4E`$, the selected certificate also satisfies $U\le4(1+\tau)E/\omega^2$. Both $E_n$ and $U_n$ tend to zero. `CoupledGuard.first_stop` gives a least certified index for every positive tolerance, with exact fallback whenever the whole proposal fails. `certified_history` covers arbitrary prediction histories that pass the test at each stored iterate. The guarded step is more conservative than the exact-response step.

### Selective recomputation

For a set $L$ of subdomains, recompute their exact states at the current trace. The other proposals stay fixed. The new gap is exactly the sum of the unrepaired local gaps,

```math
J_L=\sum_{i\notin L}J_i.
```

Use the residual $v_L$ of the **updated** stresses. The correct test is $`J_L\le\tau\|v_L\|^2`$. A test that holds the old denominator fixed can admit an invalid pair.

For example, take two scalar ports with identity laws, unit trace coefficients, $x=0$, $f=1/5$ and proposed reactions $1,1/5$. Set $\tau=1/16$. After replacing the first reaction by its exact value zero, the gap is $1/25$. The previous squared residual was one and would pass the new gap. The updated residual is zero, so the pair fails. This algebraic control is checked in `network.py`.

`MortarBounds.pass_iff` proves the updated criterion. `smallest` proves existence of a passing subset with minimum cardinality. `first_repair` proves that every schedule reaching the full set has a first passing prefix. `selective_stop` connects any passing sequence of subsets to the certified finite stop. Greedy choice by largest local gap is one operational rule. The proof makes no optimality claim for that ordering.

## Three subdomains with two shared interfaces

This is a scalar nonlinear spring benchmark with piecewise-linear interface traces. There are two master grids with nodes $0,1/2,1$. Three strips carry four, five and six levels, respectively. The middle strip uses the irregular grid $0,1/5,2/5,3/4,1$. The outer strips use uniform grids. Their far ends are fixed. The middle strip couples the two interfaces through its interior, and a linear identity anchor acts on the six shared coordinates.

For strip $i$, form local traces $l_i,r_i$ by exact mass projection of the respective master variables. Fixed ends have zero trace. The generalized spring strains are

```math
\begin{gathered} k_i=\begin{bmatrix}u_i-l_i/3\\ r_i/3-u_i\\ \Delta u_i/2\end{bmatrix},\\[7pt]
\sigma_i(k)=k+\max(k,0)\\[7pt] \text{componentwise}. \end{gathered}
```

$\Delta$ is the forward difference along the strip. The load in ascending node order is $f=(2,-1,1,-1,3,-2)^T$. We also apply $-f$. The trace variables are normalized. The factor $1/3$ converts them to the boundary displacement scale of this network.

The script integrates products of P1 shape functions on every interval of the union mesh. It independently checks a Simpson quadrature factorization, constant and affine reproduction and the exact loss matrix. Rational LDL checks give interior frame bounds 1 and 4 and the global inequality $\sum_i2B_i^TB_i\preceq I$. Thus $\kappa=1$. Exact transmission uses $\omega=2/3$. Guarded transmission uses $\tau=1/16$, $\omega=1/4$ and squared-error factor $q=7/12$. The four methods below start at zero and use $\varepsilon=10^{-6}$.

**Reference and approximation.** The unreduced solve includes all 21 unknowns. It uses the same assembled spring operators as the local solves and solves the full active-set system separately. Each final sign pattern, equilibrium and positive definiteness check uses exact rational arithmetic. The negative control replaces the nodal adjoint by the reverse coefficient projection in the global equations. Its equilibria are checked independently. The proof covers real matrices. The implementation and the finite active-set search itself are outside the Lean proof.

The inexpensive predictor reuses the last exact state of each strip and applies the unit-slope linearized displacement map to the trace increment. It evaluates the nonlinear stress and projects to static equilibrium. This is a deterministic approximation with no network training. The guarded methods refresh exact states either together or one at a time in order of decreasing local gap. Each repair recomputes the residual. The unchecked method stops on $V$ alone. The remaining methods stop on $U$.

<p align="center"><a href="traces.svg"><picture><source media="(max-width: 680px)" srcset="traces-mobile.svg"><img src="traces.svg" width="1080" alt="Residual, full error and certified bound on a common scale, with exact local solve indices"></picture></a></p>

**Fig. 2.** Positive load. The left panel records the unused bound and field error after each unchecked approximation. The right panel checks the selected pair. Each square in panel (c) is one exact local response, including any needed at the final check. The vertical axes in (a) and (b) are logarithmic. $k$ counts completed updates.

| Load | Method | Updates | Exact local evaluations | Full error $\sqrt W$ | Bound $\sqrt U$ |
|---|---|---:|---:|---:|---:|
| $f$ | Exact | 11 | 36 | 5.245e−7 | 5.582e−7 |
| $f$ | Residual only | 45 | 0 | 5.474e−2 | 8.098e−2 |
| $f$ | All strips on failure | 45 | 18 | 7.523e−7 | 8.005e−7 |
| $f$ | Selective | 45 | 16 | 7.567e−7 | 8.064e−7 |
| $-f$ | Exact | 11 | 36 | 4.575e−7 | 4.827e−7 |
| $-f$ | Residual only | 44 | 0 | 6.636e−2 | 8.077e−2 |
| $-f$ | All strips on failure | 44 | 15 | 7.404e−7 | 7.877e−7 |
| $-f$ | Selective | 44 | 13 | 7.531e−7 | 7.997e−7 |

With $f$, the unchecked residual is $7.43\times10^{-7}$ at termination. Its full error is about $5.47\times10^{-2}$. Selective repair calls the three exact solvers 6, 5 and 5 times. With $-f$ the counts are 4, 4 and 5. The exact method evaluates three responses at every stored point, including the final check. Selective repair saves two evaluations relative to recomputing all strips for each load. Its extra iterations, projection and repeated residual checks have costs. These counts do not measure elapsed-time savings.

The incorrect force map gives relative trace errors of **2.402%** and **3.534%** for $f$ and $-f$. The relative residuals measured with the correct transfer are 2.585% and 3.392%. For the correct system $`\|z(f)+z(-f)\|/\|z(f)\|`$ is 4.847%, confirming that load reversal changes the active response.

## Load support by the subdomains

Remove the identity anchor from the trace balance. Now the equation is $D(z)=f$. This changes the physical system and can change uniqueness. The previous test for the anchored problem cannot be reused unchanged.

### A lower bound that survives interior relaxation

Suppose $0<\mu\le\kappa$. For every trace increment $e$ and **every** family of interior increments $b_i$, require

```math
\mu\|e\|^2\le H(e,b)=\sum_i \alpha_i\|G_i b_i+B_i e\|^2 .
```

In `FreeTrace.Visible` this is written for differences of two states. There is a useful sufficient test that uses just geometry, stiffness bounds and equilibrium. For each $e$ construct stresses $r_i$ such that

```math
\begin{gathered} G_i^T r_i=0,\\[7pt] \sum_i B_i^T r_i=\mu e,\\[7pt]
\sum_i\frac{\|r_i\|^2}{\alpha_i}\le\mu\|e\|^2 . \end{gathered}
```

Indeed, $`2\mu\|e\|^2=2\sum_i (G_i b_i+B_i e)^T r_i`$ and this sum is at most $`H(e,b)+\mu\|e\|^2`$. This proves the lower bound (`lift_visible`). The test requires no nonlinear reference solve. For the exact equilibrium response, the work identity and strong monotonicity now give

```math
\begin{gathered} \mu\|x-z\|^2\le (x-z)^T(D(x)-D(z)),\\[7pt]
\|D(x)-D(z)\|^2\\[7pt] \le\kappa (x-z)^T(D(x)-D(z)). \end{gathered}
```

`solve_all` gives a unique trace and all interior states for every load. With $x^+=x-(D(x)-f)/\kappa$, expanding the square gives $E^+\le(1-\mu/\kappa)E$. This estimate is for **squared** distance.

### An error bound for imperfect subdomain fields

Keep the same compatible strains and static stress repair. Redefine $v=\sum_i B_i^Tp_i-f$, $`V=\|v\|^2`$, $w=e^Tv$, and write $`H=H(e,u-u^*)`$. The constitutive gap $J$ stays the same. Then $\mu E\le H\le 2w+J$. Apply $2w\le \mu E/2+2V/\mu$ to obtain the computable bound

```math
\boxed{E\le H/\mu\le C=\frac{4V}{\mu^2}+\frac{2J}{\mu}.}
```

For an update $x^+=x-\omega v$, combine $V/(4\kappa)\le w+J$ with $\mu E/2\le w+J/2$. Thus $2w\ge\mu E/2+V/(4\kappa)-3J/2$. The following conditions suffice for contraction,

```math
\begin{gathered} 0\le\tau,\quad J\le\tau V,\\[7pt]
0<\omega\le\frac{1}{4\kappa}-\frac{3\tau}{2}\\[7pt]
\Longrightarrow\quad E^+\le(1-\omega\mu/2)E. \end{gathered}
```

The exact local solutions always have $J=0$. For any history satisfying the test, $\omega^2 V\le4E$ bounds $C$ by a constant times $E$. `FreeTrace.stopping` proves convergence of both quantities and the existence of a first certified index with $C\le\varepsilon^2$. This theorem assumes the accepted fields satisfy the test with the new residual. The automatic subset search in `MortarBounds` uses the anchored residual.

## A null mode in the affine patch test

Suppose a nonzero shared displacement $a$ can be canceled by interior increments $b_i$, so $G_i b_i+B_i a=0$ for every $i$. Adding these increments to any recovered state leaves every strain and reaction unchanged. `hidden` proves $D(z+a)=D(z)$ for all $z$. Thus no load can have exactly one solution. In particular, when $P_i a=0$ on every affected face, choose $b_i=0$ (`lost_mode`).

Take one uniform four-node P1 trace and project it in $L^2$ onto uniform two-node and three-node traces. Both projections reproduce constants and affine displacements exactly. Yet the nonzero vector

```math
a=(-6,7,-7,6)^T,\qquad P_2 a=P_3 a=0
```

is invisible to both sides. For direct verification, with nodes ordered from left to right the two matrices are

```math
\begin{aligned}
P_2&=\frac{1}{9}\begin{bmatrix}5&6&0&-2\\-2&0&6&5\end{bmatrix},\\[7pt]
P_3&=\frac{1}{18}\begin{bmatrix}
15&7&-5&1\\-2&11&11&-2\\1&-5&7&15
\end{bmatrix}. \end{aligned}
```

`network.py` integrates the P1 basis functions with rational arithmetic. Starting from the resulting mass and cross-mass matrices, `PatchLoss` proves uniqueness of the two matrix solutions, reproduction of every affine function and loss of the indicated mode. `failure` then rules out a unique unanchored solution when every $B_i$ factors as $T_iP_2+U_iP_3$. The entries of the integration matrices are explicit data for Lean. This example explains why conservation of work alone cannot establish uniqueness.

<p align="center"><a href="visibility.svg"><picture><source media="(max-width: 680px)" srcset="visibility-mobile.svg"><img src="visibility.svg" width="1080" alt="A reproduced ramp, a nonzero shared displacement that both grids project to zero, and error histories on the separate three-strip problem without the identity anchor"></picture></a></p>

**Fig. 3.** Panels (a) and (b) use the small four-node counterexample. The projected curves coincide in both panels. Panels (c) and (d) return to the three strips of Figure 1 and remove the linear identity anchor while keeping the fixed outer ends. The numbers label the first certified update counts. $u$ is displacement on the shared trace and $k$ counts completed updates.

For those three strips $\alpha_i=1$. Stack the $B_i$ vertically into $B$ and use the block diagonal $G$ of all $G_i$. Write $Q=I-G(G^TG)^{-1}G^T$. With $K=B^TQB$, set

```math
\mu=3/40,\qquad L=\mu QBK^{-1},\qquad r=Le.
```

The script verifies $K-\mu I\succ0$, $G^TL=0$, $B^TL=\mu I$ and $\mu I-L^TL\succ0$ exactly. These are the hypotheses of the lifting argument. It solves the unreduced system without the anchor separately for each load and compares every exact local update against it. Here $\kappa=1$ and $J=0$.

| Load | First certified update | Trace error $\sqrt E$ | Scaled strain error $\sqrt{H/\mu}$ | Bound $\sqrt C$ |
|---|---:|---:|---:|---:|
| $f$ | 123 | 2.677e−7 | 2.959e−7 | 9.631e−7 |
| $-f$ | 164 | 3.555e−7 | 3.684e−7 | 9.197e−7 |

The anchored and unanchored rows solve different equations with different certificates. Comparing their iteration counts does not establish a speedup.

## Theory and sources

These are points of contact with the literature. The proofs above use the finite-dimensional assumptions stated here. They do not import the conclusions of the cited papers as axioms.

| Source | Question addressed here |
|---|---|
| Farhat, Lesoinne and Le Tallec (1998), [load and motion transfer](https://doi.org/10.1016/S0045-7825%2897%2900216-8) | How can a motion map and its load return preserve work on different grids? See `work_iff_adjoint` and `retained_moment`. |
| Wohlmuth (2000), [mortar elements with dual spaces](https://epubs.siam.org/doi/10.1137/S0036142999350929) | How is a discrete trace tied to another space? Our normal equation uses the full target test basis. A dual multiplier construction would require a separate analysis. |
| Arbogast, Pencheva, Wheeler and Yotov (2007), [multiscale mortar mixed FEM](https://epubs.siam.org/doi/10.1137/060662587), [manuscript, Assumption 2.1](https://www.mathematics.pitt.edu/sites/default/files/research-pdfs/0615.pdf#page=4) | A projected trace must remain detectable. Their condition (2.5) concerns mixed finite element spaces. `lost_mode` and the four-node example address a discrete displacement system. |
| Negrello, Gosselet, Rey and Pebrel (2016), [nonlinear substructuring](https://arxiv.org/pdf/1606.06310#page=8), section 4, equation (27) | How does an interior nonlinear Dirichlet solve enter interface balance? Their Newton formulation uses tangent Schur complements. Here secant bounds suffice even at a change in slope. |
| Deparis and Gervasio (2022), [conservation of forces and work](https://link.springer.com/article/10.1007/s10013-022-00560-9) | Which quantities are dual to the transmitted displacements? `density_iff` and `reverse_projection` distinguish coefficients from integrated loads. We use a mass projection in the benchmark. |
| Engström (2024 preprint), [semilinear Dirichlet–Neumann analysis](https://arxiv.org/pdf/2410.14339#page=15), equation (4.4) and Theorem 4.2 | How is a nonlinear boundary equation related to the original problem? Our reconstruction concerns discrete interior equilibrium and uses a relaxed residual update. |

The module names below identify results in this repository. The two counterexamples and bounds are presented without a priority claim. The proofs do not cover softening laws outside the stated sector, hysteresis, arbitrary contact, mesh-independent constants or convergence to a continuum PDE. The next questions are how the lower bound changes under mesh refinement and how to evaluate the gap when only reactions are available.

| Module | Named theorems | Named declarations | Kernel records | Direct references |
|---|---:|---:|---:|---:|
| `MortarWork` | 11 | 14 | 19 | 40 |
| `SecantLaw` | 10 | 15 | 17 | 26 |
| `NonlinearPorts` | 7 | 9 | 11 | 32 |
| `TraceAssembly` | 19 | 31 | 60 | 292 |
| `CoupledGuard` | 15 | 26 | 43 | 273 |
| `MortarBounds` | 13 | 16 | 21 | 125 |
| `FreeTrace` | 12 | 15 | 19 | 164 |
| `PatchLoss` | 6 | 13 | 37 | 142 |
| **This chapter** | **93** | **139** | **227** | **1,094** |

## Proof dependencies

The arrows in these diagrams lead from a result to a declaration in its Lean proof body. The replay checks every arrow. The export also distinguishes references appearing only in statements.

### MortarWork graph

<p id="chapter-route-13" align="center"><a href="../../Visualization/routes/chapter-route-13.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-13-mobile.svg"><img src="../../Visualization/routes/chapter-route-13.svg" width="1080" alt="Virtual work on a mortar interface"></picture></a></p><p><strong>Fig. A1.</strong> Virtual work on a mortar interface.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    unique_minimum --> excess --> mass_equation
    patch_moment --> patch_iff --> mass_equation
    patch_moment --> retained_moment
    density_iff --> work_iff_adjoint
    incompatible --> work_iff_adjoint
```</pre></details>

### SecantLaw graph

<p id="chapter-route-14" align="center"><a href="../../Visualization/routes/chapter-route-14.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-14-mobile.svg"><img src="../../Visualization/routes/chapter-route-14.svg" width="1080" alt="Secant bounds for interface laws"></picture></a></p><p><strong>Fig. A2.</strong> Secant bounds for interface laws.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    diagonal --> scalar_bounds
    saturation_sector --> saturate
    spring_sector --> spring
    law_solve --> fixed_of_squared --> metric_square
    law_solve --> step_square --> expand
```</pre></details>

### NonlinearPorts graph

<p id="chapter-route-15" align="center"><a href="../../Visualization/routes/chapter-route-15.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-15-mobile.svg"><img src="../../Visualization/routes/chapter-route-15.svg" width="1080" alt="Elimination at nonlinear interfaces"></picture></a></p><p><strong>Fig. A3.</strong> Elimination at nonlinear interfaces.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    solve_interior --> core_law --> adjoint_bound
    gap_bounds --> twice_sum
    gap_bounds --> young
```</pre></details>

### TraceAssembly graph

<p id="chapter-route-16" align="center"><a href="../../Visualization/routes/chapter-route-16.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-16-mobile.svg"><img src="../../Visualization/routes/chapter-route-16.svg" width="1080" alt="Trace assembly and contraction"></picture></a></p><p><strong>Fig. A4.</strong> Trace assembly and contraction. In the narrow layout, identical labels across panels refer to the same node.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    full_solve --> coupled --> contraction --> sector
    exact_convergence --> contraction
    full_solve --> full_iff --> exact_iff --> local_exists
    sector --> force_bound --> sum_work
    sector --> assemble_work
    sector --> balanced --> local_exists
    layered_work --> sum_work
```</pre></details>

### CoupledGuard graph

<p id="chapter-route-17" align="center"><a href="../../Visualization/routes/chapter-route-17.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-17-mobile.svg"><img src="../../Visualization/routes/chapter-route-17.svg" width="1080" alt="Stopping after a certified update"></picture></a></p><p><strong>Fig. A5.</strong> Stopping after a certified update. In the narrow layout, identical labels across panels refer to the same node.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    first_stop --> certified_history --> update_bounds
    first_stop --> selected --> cleaned_static
    selected --> exact_good
    update_bounds --> sector_defect --> gap_estimates
    update_bounds --> algebra_step
    certified_history --> reliable --> gap_estimates
```</pre></details>

### MortarBounds graph

<p id="chapter-route-18" align="center"><a href="../../Visualization/routes/chapter-route-18.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-18-mobile.svg"><img src="../../Visualization/routes/chapter-route-18.svg" width="1080" alt="Bounds from mortar measurements"></picture></a></p><p><strong>Fig. A6.</strong> Bounds from mortar measurements.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    mortar_cover --> stable --> mass_split --> residual_cost
    lossless --> mass_split
    first_repair --> pass_full
    smallest --> pass_full
    pass_iff --> remaining
    pass_iff --> splice_static
```</pre></details>

### FreeTrace graph

<p id="chapter-route-19" align="center"><a href="../../Visualization/routes/chapter-route-19.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-19-mobile.svg"><img src="../../Visualization/routes/chapter-route-19.svg" width="1080" alt="Observable modes of a free trace"></picture></a></p><p><strong>Fig. A7.</strong> Observable modes of a free trace.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    solve_all --> solve --> free_law --> strong
    exact_step --> strong
    lift_visible --> Lift
    lost_mode --> nonunique --> hidden
    stopping --> inexact_step
    stopping --> reliable_free
```</pre></details>

### PatchLoss graph

<p id="chapter-route-20" align="center"><a href="../../Visualization/routes/chapter-route-20.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-20-mobile.svg"><img src="../../Visualization/routes/chapter-route-20.svg" width="1080" alt="A lost patch mode"></picture></a></p><p><strong>Fig. A8.</strong> A lost patch mode.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    failure --> patch_failure --> affine
    patch_failure --> invisible --> a
```</pre></details>

### Paths through earlier proofs

The query tool prints paths in the same direction as the diagrams, from each result to its prerequisites. For example,

```text
PatchLoss.failure → FreeTrace.nonunique → FreeTrace.hidden

FreeTrace.stopping → FreeTrace.inexact_step
    → CoupledGuard.gap_estimates → NonlinearPorts.gap_bounds

FreeTrace.solve_all → FreeTrace.solve → SecantLaw.law_solve

MortarBounds.mortar_cover → MortarBounds.stable
    → MortarBounds.mass_split → MortarWork.mass_equation

MortarBounds.selective_stop → CoupledGuard.certified_history
    → FieldStop.geometric_stop

TraceAssembly.full_solve → TraceAssembly.recover → TraceAssembly.local_exists
    → NonlinearPorts.solve_interior → SecantLaw.law_solve
```

The replay covers 25 Markdown modules in seven chapters. It checks **496 named theorems** among 696 named declarations. With generated declarations, this gives 1,022 kernel records and 4,827 direct project references, including generated self-references. A type and body reference to the same declaration count once in this total.

The merge resolves 19 external project targets against the 1,051 records in the [core audit](../../Verification/kernel.json). The resulting snapshot contains **2,073 declarations and 7,767 distinct nonrecursive dependency pairs**. Of these pairs 7,250 occur in bodies and 3,533 in types, with 3,016 in both. There are 406 distinct links from core prerequisites into supplement modules. The merge stores 17 generated self-references separately and checks a topological ordering. The counts cover this core snapshot and the specified modules only. Historical citations and novelty are outside this count.

Following the [repository convention](../../docs/GRAPH_SPEC.md), the combined JSON points **from a prerequisite to its user**. It keeps separate `formal_type` and `formal_proof` edges. The GraphML view combines their flags and includes the recursive self-links. The query tool traverses proof edges backwards. The export leaves the core snapshot and the website unchanged.

## Reproduce the results

Use the pinned Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [verification guide](../../Verification/README.md) describes first-time setup. The Lean modules live in the Markdown blocks below and require a separate replay after building the core library.

From the root of a clean checkout, extract the four programs with Python. The following snippet writes the listed files in that directory.

```python
from pathlib import Path
import re
s = Path("Supplements/Interfaces/README.md").read_text(encoding="utf8")
for name in ("check30_full.py", "proofmap.py", "network.py", "figures.py"):
    delim = chr(96)*3
    part, = re.findall("^"+delim+"python "+re.escape(name)+"\\n(.*?)^"+delim+"$",s,re.S|re.M)
    Path(name).write_bytes(part.encode())
```

The replay and graph tools use the Python standard library. Run with assertions enabled.

```sh
lake build DDM.Assembly Mathlib.Analysis.InnerProductSpace.PiL2
lake env python check30_full.py
```

Replace `ARTIFACTS` with the directory printed by the replay. For the numerical example and plots the recorded environment used Python 3.13.9, SymPy 1.14.0, NumPy 2.3.5 and Matplotlib 3.10.6. Run these commands from the same repository root.

```sh
python proofmap.py "ARTIFACTS"
python proofmap.py "ARTIFACTS" DDM.PatchLoss.patch_failure
python proofmap.py "ARTIFACTS" DDM.FreeTrace.stopping DDM.NonlinearPorts.gap_bounds
python network.py
python figures.py
```

`check30_full.py` extracts one source block per module into a fresh directory. It checks SHA-256 hashes of sources and edge lists, compiles with `-DautoImplicit=false -DwarningAsError=true`, runs `leanchecker -v` on each module and invokes the [Lean environment audit](../../Verification/Scripts/Audit.lean). It checks the axiom closures of all declarations including generated helpers and prints the axioms of every named declaration. It tests every displayed diagram arrow against proof-body constants.

The replay produces `dependency_graph.json`, per-module JSON records, exact edge lists and the Lean files. The merge adds `combined.json` and `combined.graphml`. An incomplete query name searches by substring. The experiment writes `network.json` in the working directory. The plotting script writes SVG and 600 dpi PNG files for `grid`, `traces` and `visibility`. It prefers Times New Roman with Liberation Serif and DejaVu Serif as fallbacks. Font availability can affect image bytes.

### Verification record

The core audit matched the checked-in JSON. Each of the 51 mathematical core modules passed individual replay. All 25 extracted modules compiled and passed replay. The first 24 ran in a fresh directory. The last example was added to the same directory and the combined audit was regenerated. The supplied script runs all 25 in sequence. The observed axiom union was `propext`, `Classical.choice` and `Quot.sound`. No admitted proof or extra axiom was used. The graph checks preserved the original core dependencies. A separate extraction reproduced the numerical JSON, SVG and PNG files byte for byte on the recorded environment. The active-set equations, work checks and stopping comparisons use exact rationals. Values are converted to floating point for output. The chapter checks run separately from the core CI workflow.

<details>
<summary>Replay and extract the twenty-five proof graphs</summary>

```python check30_full.py
from pathlib import Path
import hashlib, json, os, re, subprocess, tempfile

if not __debug__:
    raise SystemExit("Use Python without -O")
root = Path.cwd()
main = (root/"docs/Proofs.md").read_text(encoding="utf8")
chapter = (root/"Supplements/Equilibration/README.md").read_text(encoding="utf8")
extra = (root/"Supplements/Acceleration/README.md").read_text(encoding="utf8")
addition = (root/"Supplements/Inexact/README.md").read_text(encoding="utf8")
current = (root/"Supplements/Defects/README.md").read_text(encoding="utf8")
new = (root/"Supplements/Reactions/README.md").read_text(encoding="utf8")
part = (root/"Supplements/Interfaces/README.md").read_text(encoding="utf8")
parent = (root/"Supplements/Schur/README.md").read_text(encoding="utf8")
out = Path(tempfile.mkdtemp(prefix="ddm-interfaces-replay-"))
print("Artifacts", out, flush=True)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)]+paths)
os.chdir(out)
template = (root/"Verification/Scripts/Audit.lean").read_text(encoding="utf8").split("#print axioms")[0]
def run(*args):
    subprocess.run(args,check=True)
graph = {}
def audit(module,ns,diagram,sha,counts,edge_sha):
    parts = re.findall(r"^```lean4 "+module+r"\n(.*?)^```$",parent if module=="Substructures" else chapter if module=="Equilibration" else extra if module in ("Directions","Outputs","Patches") else addition if module in ("InexactPatch","GuardedSchwarz","KrylovCheck") else current if module in ("DefectChain","SharedLine","LoadBudget","ConjugateCertificate") else new if module in ("WeakReaction","ReactionGuard","FieldStop","TrialGuard","FaceObstruction") else part,re.S|re.M)
    assert len(parts)==1
    src = parts[0].encode()
    assert hashlib.sha256(src).hexdigest()==sha
    assert not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b",src)
    Path(module+".lean").write_bytes(src)
    run("lean","-DautoImplicit=false","-DwarningAsError=true","-o",module+".olean",module+".lean")
    run("leanchecker","-v",module)
    job = template.replace("import DDM\n","import "+module+"\n")
    job = job.replace("mod == `DDM || mod.getRoot == `DDM","mod == `"+module)
    job = job.replace("Verification/kernel.json",module+".json")
    job = job.replace("in DDM modules","in "+module)
    names = [ns+"."+n for n in re.findall(r"^(?:theorem|def|structure|abbrev) ([\w.]+)",parts[0],re.M)]
    job += "".join("#print axioms "+n+"\n" for n in names)
    Path("Inspect"+module+".lean").write_bytes(job.encode())
    run("lean","Inspect"+module+".lean")
    data = json.loads(Path(module+".json").read_bytes())
    rec = {n["id"]:n for n in data}
    assert set(names) <= rec.keys()
    assert not graph.keys() & rec.keys()
    graph.update(rec)
    edges = sorted((n["id"],a) for n in data for a in set(n["typeRefs"]+n["bodyRefs"])
                   if a in rec or a.startswith(("DDM.","FEMNO.")))
    arrows = "".join(f"{u} -> {v}\n" for u,v in edges).encode()
    Path(module+".edges.txt").write_bytes(arrows)
    got = (sum(rec[n]["kind"]=="theorem" for n in names),len(names),len(data),len(edges))
    print(module,got,sha,flush=True)
    assert counts==got and hashlib.sha256(arrows).hexdigest()==edge_sha
    marked = diagram.split("```mermaid\n",1)[1].split("\n```",1)[0]
    assert " --> " in marked
    for line in marked.splitlines():
        chain = line.strip().split(" --> ")
        for a,b in zip(chain,chain[1:]):
            assert ns+"."+b in rec[ns+"."+a]["bodyRefs"],(module,a,b)
    print("All displayed proof dependencies checked")

audit("Substructures","DDM.Substructure",main.split("### Checking the assembled Schur proofs\n",1)[1],
      "5c02254e5bd7ae537c8e83309cf3a5a39befdd109d644bb8ffb5c6aff8a03fcb",(74,115,210,1065),
      "309ff2049a836ff0512c3d0367318fd13eb046a9c18106ac61039bb8e152b790")
audit("Equilibration","DDM.Equilibration",chapter.split("## Proof dependencies\n",1)[1],
      "019b27fdb4f49aa9d89fb718897fee6f1aaeb977d8816ef71f10bd8658ecd713",(82,102,118,407),
      "0b11c7e2678047ab357bb701582d992efa86db2c7d5df064f8814ae450730661")
audit("Directions","DDM.Directions",extra.split("### Directions graph\n",1)[1],
      "42532145a0b05765424fe748b4f2d7dff7bba26d90ccbdd37bf3aee868086d8d",(40,53,79,507),
      "b020b1ee94e90c7d6b8609b7208045769a0326d817ed516e58db30ad7e6731f9")
audit("Outputs","DDM.Output",extra.split("### Outputs graph\n",1)[1],
      "4974b70fe90baf3e32e8d04606de49e4f5d78f26b4535f63b66c918f034e6063",(18,22,26,111),
      "c4ec9810130ff84701288cb0abf99dce36135eca417825780e639155ef7ea914")
audit("Patches","DDM.Patches",extra.split("### Patches graph\n",1)[1],
      "0df03b7823f08b6eccf951f99c3b45c0a09d464b6e9f92f32bb4d04ac8a36fb6",(16,20,25,108),
      "145bb0c8601d5070d28c2854430000dd4df2da45a2f36781ea167f5007600caf")
audit("InexactPatch","DDM.InexactPatch",addition.split("### Inexact graph\n",1)[1],
      "d522009933e7c70d0206babdb860cbed2b41364ddd9ff1e6580c9477724321bd",(32,37,46,203),
      "86903a3b678c79e901d814ddee8a5c3dfb43ad65cb0a5b737b4befe978ab603b")
audit("GuardedSchwarz","DDM.GuardedSchwarz",addition.split("### Guarded graph\n",1)[1],
      "c51855bc5038165547c267a4c7ab25eacb2f048e64448b9bb7fa2dbdd6e585bd",(15,20,23,113),
      "eff2983a1639656a697590e0f66a3d4819b7f447a10b90f164df19283514bae8")
audit("KrylovCheck","DDM.KrylovCheck",addition.split("### Krylov graph\n",1)[1],
      "d49bf446a62d5ad8cb98fb786975471ac8c2cc1e1a468a18dfa59d9766bb6fd6",(18,26,38,164),
      "71249e7e642641808abd1f0b144103725b37dab8c59dc12b7466f7ed89c667a9")
audit("DefectChain","DDM.DefectChain",current.split("### DefectChain graph\n",1)[1],
      "1b74674ee6fa5d2ea0f27cdddb1db44e6921a91c89ea52a6d335b4ff98e99069",(19,31,51,214),
      "6a887299063b05c0e771bf0b7a6200ca14adf88a83535eacc40d3951660c22e7")
audit("SharedLine","DDM.SharedLine",current.split("### SharedLine graph\n",1)[1],
      "34d0e933c5820b5456f0e936da156250c48d2fe45c6748de3f535763ee7d14ba",(24,36,44,235),
      "c12d94fc91c4eb24042cf1be3e5292186f85ef8bfc8e02b61466ef5694baffe9")
audit("LoadBudget","DDM.LoadBudget",current.split("### LoadBudget graph\n",1)[1],
      "2c42a5d334e25f33f997679bc67dcd5af3b9f27d278cf8243daf8899e362a8c7",(11,16,22,114),
      "a16ef1187cf9287cf2006e60ddee7d93d4addc6fbae9b6f769fff849bdc9e003")
audit("ConjugateCertificate","DDM.ConjugateCertificate",current.split("### ConjugateCertificate graph\n",1)[1],
      "d5c144d8ee67c21b37a0a63db8ac10e4978ada0c035479115cedb3bf6e3af5ec",(13,18,27,131),
      "cbe446b13c63889b253adfab375b130ceca50c76c122f5b4a54c3907f65c06e4")
audit("WeakReaction","DDM.WeakReaction",new.split("### WeakReaction graph\n",1)[1],
      "305aa5ce05f293befbd3dfa53771c8848070e4222e411e7dca1ec4c267ff8270",(17,24,33,125),
      "04832373186149c20e79eed1924538c325a7f828bc32f1be298aa8489ea6aff1")
audit("ReactionGuard","DDM.ReactionGuard",new.split("### ReactionGuard graph\n",1)[1],
      "47090c956cf22032960b0b09c88fa8804903c8bdbe83ffaedabb2793a50ab6bb",(9,17,25,122),
      "a61ca1cedcf55d5c6fac97c2b03179ceb4e4e18a091fc9edfb496ae406e5128a")
audit("FieldStop","DDM.FieldStop",new.split("### FieldStop graph\n",1)[1],
      "a548083d2c16290bebce8a4fc6e3e748abb0fdebfb17144a3d30b0c3a8a54c4b",(2,3,9,39),
      "5ef1f1217a38e60517d60d3799ac7a8e4fb320e16ee6e9474bc60ffa8dcd55d0")
audit("TrialGuard","DDM.TrialGuard",new.split("### TrialGuard graph\n",1)[1],
      "e47e15cf57fada12794df63dab136f047bdb00f67f42aac57099cd33746cecf0",(4,5,6,35),
      "f7bcfe4d64c69700ee2bfadbd5e27c158d11379a1fb98ab753fba4b6c904ad1f")
audit("FaceObstruction","DDM.FaceObstruction",new.split("### FaceObstruction graph\n",1)[1],
      "2e795974c65f236ab126e2ae070129b11a02c835aa61467405a180a199eaa002",(9,12,13,40),
      "70f50be7bd2fcb77729cebe52896ac87d9cee35673452e7f8549036f0bdb112a")
audit("MortarWork","DDM.MortarWork",part.split("### MortarWork graph\n",1)[1],
      "17d68a93d004c914a2738a2a1d700cf1839d59bd14015d5f32e691c1bdafb6d6",(11,14,19,40),
      "85348aa879e4a8ab1d57cea012f094589ebc3545d9fa8b3232bd19ccad8dbc41")
audit("SecantLaw","DDM.SecantLaw",part.split("### SecantLaw graph\n",1)[1],
      "3915b6cd18d64f8d2b8dda1638f843ae010f207520de4fa0c5132e534c46cbaa",(10,15,17,26),
      "d16c81e87438747d3b500b0602e7520fc18c2e420c8d7b9c80591fafe3519030")
audit("NonlinearPorts","DDM.NonlinearPorts",part.split("### NonlinearPorts graph\n",1)[1],
      "38608124760f508f8542d8bdb0b7f3ca68308623c27d2ed6247b2d5ed0a2f5c7",(7,9,11,32),
      "0ac1dd9dad636ee85a64e2adc0b2d9a691c8ccb6c169727d12c396e726175e76")
audit("TraceAssembly","DDM.TraceAssembly",part.split("### TraceAssembly graph\n",1)[1],
      "7f40ce93a5c28729ddbbe3db47795f1256fbd9662ebb8e1f7bd4d0b0362558bc",(19,31,60,292),
      "637d85bcb9c91b50333d9894df08ea1a0bd67d43078808f24711f3b0bd5e664c")
audit("CoupledGuard","DDM.CoupledGuard",part.split("### CoupledGuard graph\n",1)[1],
      "fdfdfdddb315ccfdfd83d6045327bfe91646e09d32fac46944da3fadc7915b5f",(15,26,43,273),
      "74acf07a1361b765712dae7b76d29ef92307adff92b9755878e0eb0b1efa202b")
audit("MortarBounds","DDM.MortarBounds",part.split("### MortarBounds graph\n",1)[1],
      "cb245d6af2fb63721a84096bee31816564c5e65ea915cb9cdb10388d9f6c6eb4",(13,16,21,125),
      "719fc72c29008a292e81f284352edcd122ccb98d19aba05581839f84da40f49e")
audit("FreeTrace","DDM.FreeTrace",part.split("### FreeTrace graph\n",1)[1],
      "ff12f8ec8ba3cca6328778d8afa4a8600e68d66aae34652de17044deaf357a94",(12,15,19,164),
      "ae065689e86b02558416ae37b9f8a7c337a9a6646778446b971adfe0f4a972c4")
audit("PatchLoss","DDM.PatchLoss",part.split("### PatchLoss graph\n",1)[1],
      "f46e78ca1b67af6c2f98cd35eadc3ed204f29d751e7fe90623e09597fe6a225e",(6,13,37,142),
      "f9ea59f7d637e6bc87187c1c7543cd518e96126256601f4f8b3beb18c917b3ae")
edges = sorted((n,a) for n,r in graph.items() for a in set(r["typeRefs"]+r["bodyRefs"])
               if a in graph or a.startswith(("DDM.","FEMNO.")))
for u,v in [("Directions.solve_from_guess","Equilibration.rebalance"),
            ("Output.goal_circle","Equilibration.center_sphere"),
            ("Patches.patch_decision","Output.accept"),
            ("InexactPatch.output_decision","Output.reject"),
            ("GuardedSchwarz.safe_trial","InexactPatch.energy_bound"),
            ("KrylovCheck.signed_endpoints","InexactPatch.output_bound"),
            ("DefectChain.signed","InexactPatch.scalar_bound"),
            ("SharedLine.line_interval","DefectChain.nesting"),
            ("LoadBudget.robust_step","GuardedSchwarz.certified_step"),
            ("ConjugateCertificate.exact_pair","SharedLine.cross_excess"),
            ("ReactionGuard.reliable","WeakReaction.field_identity"),
            ("ReactionGuard.reliable","WeakReaction.split_error"),
            ("ReactionGuard.guarded_step","WeakReaction.defect_bound"),
            ("ReactionGuard.guarded_step","MatrixEnergy.matched_step"),
            ("ReactionGuard.equilibrate_unique","Equilibration.repair_unique"),
            ("FieldStop.closed_loop","ReactionGuard.guarded_step"),
            ("TrialGuard.arbitrary_history","FieldStop.geometric_stop"),
            ("TrialGuard.accelerated_step","ReactionGuard.reliable"),
            ("TraceAssembly.layered_work","MortarWork.staged_work"),
            ("TraceAssembly.local_exists","NonlinearPorts.solve_interior"),
            ("NonlinearPorts.solve_interior","SecantLaw.law_solve"),
            ("CoupledGuard.certified_history","FieldStop.geometric_stop"),
            ("CoupledGuard.gap_estimates","NonlinearPorts.gap_bounds"),
            ("MortarBounds.selective_stop","CoupledGuard.certified_history"),
            ("MortarBounds.mass_split","MortarWork.excess"),
            ("FreeTrace.inexact_step","CoupledGuard.gap_estimates"),
            ("FreeTrace.solve","SecantLaw.law_solve"),
            ("FreeTrace.stopping","FieldStop.geometric_stop"),
            ("PatchLoss.failure","FreeTrace.nonunique")]:
    assert "DDM."+v in graph["DDM."+u]["bodyRefs"],(u,v)
report = {"declarations":list(graph.values()),"edges":edges,
          "external":sorted(set(b for a,b in edges if b not in graph))}
Path("dependency_graph.json").write_text(json.dumps(report,ensure_ascii=False),encoding="utf8")
print(len(graph),"declarations,",len(edges),"project edges,",len(report["external"]),"external targets")
print("Replay complete.")
```

</details>

<details>
<summary>Merge the audit and trace proof dependencies</summary>

```python proofmap.py
"""Join checked declarations and export prerequisite -> user edges to JSON and GraphML."""
from collections import deque
from pathlib import Path
from xml.etree import ElementTree as ET
import json, sys
from graphlib import TopologicalSorter

root=Path.cwd()
out=Path(sys.argv[1])
core=json.loads((root/"Verification/kernel.json").read_bytes())
supp=json.loads((out/"dependency_graph.json").read_bytes())
records=core+supp["declarations"]
index={d["id"]:d for d in records}
assert len(records)==len(index)
assert set(supp["external"])<={r["id"] for r in core}
assert {a for r in records for a in r["axioms"]}<={"propext","Quot.sound","Classical.choice"}
edges=[]
users={n:[] for n in index}
uses={n:[] for n in index}
for dest,d in sorted(index.items()):
    ty,body=map(set,(d["typeRefs"],d["bodyRefs"]))
    for src in sorted((ty|body)&index.keys()):
        edges.append(dict(source=src,target=dest,in_type=src in ty,in_body=src in body))
        if src!=dest and src in body:
            uses[dest].append(src)
            users[src].append(dest)
cross={(a,b) for a,b in supp["edges"] if b in supp["external"]}
added={r["id"] for r in supp["declarations"]}
assert {(s["target"],s["source"]) for s in edges if s["target"] in added}==set(map(tuple,supp["edges"]))
dep={n:set() for n in index}
typed,recursion=[],[]
for e in edges:
    a,b=e["source"],e["target"]
    if a!=b:
        dep[b].add(a)
    for k,kind in [("in_type","formal_type"),("in_body","formal_proof")]:
        if e[k]:
            (typed if a!=b else recursion).append(dict(source=a,target=b,kind=kind,direct=True))
order=list(TopologicalSorter({n:sorted(dep[n]) for n in sorted(dep)}).static_order())
assert len(order)==len(index)
snapshot={"direction":"prerequisite_to_user","nodes":records,"edges":typed,
          "recursion":recursion,"topological_order":order}
(out/"combined.json").write_text(json.dumps(snapshot,ensure_ascii=False),encoding="utf8")
print("nodes",len(index),"pairs",sum(len(v) for v in dep.values()),
      "body",sum(e["kind"]=="formal_proof" for e in typed),
      "type",sum(e["kind"]=="formal_type" for e in typed),
      "self",len(recursion),"cross",len(cross))

doc=ET.Element("graphml",xmlns="http://graphml.graphdrawing.org/xmlns")
for key in ["name","module","kind","statement","in_type","in_body"]:
    is_edge=key.startswith("in_")
    ET.SubElement(doc,"key",{"id":key,"for":"edge" if is_edge else "node",
                            "attr.name":key,"attr.type":"boolean" if is_edge else "string"})
graph=ET.SubElement(doc,"graph",edgedefault="directed")
ids={key:"n"+str(i) for i,key in enumerate(sorted(index))}
for n,node_id in ids.items():
    obj=ET.SubElement(graph,"node",id=node_id)
    d=index[n]
    for key,value in zip(["name","module","kind","statement"],[n,d["module"],d["kind"],d["type"]]):
        ET.SubElement(obj,"data",key=key).text=value
for e in edges:
    obj=ET.SubElement(graph,"edge",source=ids[e["source"]],target=ids[e["target"]])
    for key in ("in_type","in_body"):
        ET.SubElement(obj,"data",key=key).text=str(e[key]).lower()
ET.ElementTree(doc).write(out/"combined.graphml",encoding="utf-8",xml_declaration=True)
ET.parse(out/"combined.graphml")

def route(origin,end):
    todo=deque([[origin]])
    seen={origin}
    while todo:
        p=todo.popleft()
        if p[-1]==end:
            return p
        for nxt in uses[p[-1]]:
            if nxt not in seen:
                seen.add(nxt)
                todo.append(p+[nxt])
    raise ValueError("No proof-body path between the supplied declarations")
for a,b in [("DDM.PatchLoss.failure","DDM.FreeTrace.hidden"),
            ("DDM.FreeTrace.solve_all","DDM.SecantLaw.law_solve"),
            ("DDM.FreeTrace.stopping","DDM.NonlinearPorts.gap_bounds"),
            ("DDM.MortarBounds.mortar_cover","DDM.MortarWork.mass_equation"),
            ("DDM.MortarBounds.selective_stop","DDM.FieldStop.geometric_stop"),
            ("DDM.CoupledGuard.first_stop","DDM.NonlinearPorts.gap_bounds"),
            ("DDM.TraceAssembly.full_solve","DDM.SecantLaw.law_solve"),
            ("DDM.TraceAssembly.layered_work","DDM.MortarWork.staged_work"),
            ("DDM.TrialGuard.arbitrary_history","DDM.MatrixEnergy.matched_step"),
            ("DDM.TrialGuard.arbitrary_history","DDM.Substructure.scatter"),
            ("DDM.FaceObstruction.cannot_converge","DDM.Equilibration.q_cauchy")]:
    print(" -> ".join(route(a,b)))
if len(sys.argv)>2:
    name=sys.argv[2]
    if len(sys.argv)>3:
        print(" -> ".join(route(name,sys.argv[3])))
    elif name in index:
        print(index[name]["type"])
        print("Proof prerequisites",uses[name])
        print("Direct proof users",users[name])
    else:
        print(*sorted(n for n in index if name.casefold() in n.casefold()),sep="\n")
```

</details>

## Lean sources

<details>
<summary>MortarWork.lean</summary>

```lean4 MortarWork
module
public import Equilibration

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
namespace DDM.MortarWork

variable {J S I : Type} [Fintype J] [Fintype S] [Fintype I]
variable {P : Matrix S J ℝ} {M : Matrix S S ℝ} {N : Matrix J J ℝ}
variable {C : Matrix S J ℝ} {r : S → ℝ} {f : J → ℝ}


theorem work_iff_adjoint (P : Matrix S J ℝ) (r : S → ℝ) (f : J → ℝ) :
    (∀ a, a ⬝ᵥ f = (P *ᵥ a) ⬝ᵥ r) ↔ f = Pᴴ *ᵥ r := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    rw [dotProduct_sub, scatter, h, sub_self]
  · rintro rfl a
    exact scatter P a r

theorem incompatible (h : f ≠ Pᴴ *ᵥ r) :
    ∃ a, a ⬝ᵥ f ≠ (P *ᵥ a) ⬝ᵥ r := by
  by_contra! h'
  exact h ((work_iff_adjoint _ _ _).mp h')

theorem staged_work (P : Matrix S J ℝ) (T : Matrix I S ℝ) (p : I → ℝ) (a : J → ℝ) :
    a ⬝ᵥ (Pᴴ *ᵥ (Tᴴ *ᵥ p)) = ((T * P) *ᵥ a) ⬝ᵥ p := by
  rw [scatter, scatter, mulVec_mulVec]

theorem retained_moment {a : J → ℝ} {b : S → ℝ} (h : P *ᵥ a = b) (r : S → ℝ) :
    a ⬝ᵥ (Pᴴ *ᵥ r) = b ⬝ᵥ r := by
  rw [scatter,h]

def project [DecidableEq S] (M : Matrix S S ℝ) (C : Matrix S J ℝ) := M⁻¹ * C

theorem mass_equation [DecidableEq S] (hm : M.PosDef) (C : Matrix S J ℝ) (x : J → ℝ) :
    M *ᵥ (project M C *ᵥ x) = C *ᵥ x := by
  rw [project, mulVec_mulVec, ← Matrix.mul_assoc,
    mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hm.isUnit), Matrix.one_mul]

theorem patch_iff [DecidableEq S] (hm : M.PosDef) (C : Matrix S J ℝ)
    (a : J → ℝ) (b : S → ℝ) : project M C *ᵥ a = b ↔ C *ᵥ a = M *ᵥ b := by
  rw [← mass_equation hm C a]
  exact hm.mulVec_injective.eq_iff.symm

theorem patch_moment [DecidableEq S] (hm : M.PosDef)
    {a : J → ℝ} {b : S → ℝ} (h : C *ᵥ a = M *ᵥ b) (r : S → ℝ) :
    a ⬝ᵥ ((project M C)ᴴ *ᵥ r) = b ⬝ᵥ r :=
  retained_moment ((patch_iff hm C a b).mpr h) r

def cost (M : Matrix S S ℝ) (C : Matrix S J ℝ) (x : J → ℝ) (y : S → ℝ) :=
  Q M y - 2 * (y ⬝ᵥ (C *ᵥ x))

theorem excess [DecidableEq S] (hm : M.PosDef) (C : Matrix S J ℝ)
    (x : J → ℝ) (y : S → ℝ) :
    cost M C x y - cost M C x (project M C *ᵥ x) = Q M (y-project M C *ᵥ x) := by
  rw [cost, cost, q_sub hm.posSemidef, mass_equation hm]
  have h : Q M (project M C *ᵥ x) = (project M C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    rw [Q, mass_equation hm]
  rw [h]
  ring

theorem unique_minimum [DecidableEq S] (hm : M.PosDef) (C : Matrix S J ℝ)
    (x : J → ℝ) (y : S → ℝ) :
    cost M C x y ≤ cost M C x (project M C *ᵥ x) ↔ y = project M C *ᵥ x := by
  rw [← sub_nonpos,excess hm]
  constructor
  · intro h
    have hz := (q_zero hm.posSemidef _).mp (le_antisymm h (MatrixEnergy.nonneg hm.posSemidef _))
    rw [mulVec_sub,sub_eq_zero] at hz
    exact hm.mulVec_injective hz
  · rintro rfl
    simp [Q]

def pullDensity [DecidableEq J] (N : Matrix J J ℝ) (P : Matrix S J ℝ)
    (M : Matrix S S ℝ) (r : S → ℝ) := N⁻¹ *ᵥ (Pᴴ *ᵥ (M *ᵥ r))

theorem density_iff [DecidableEq J] (hn : N.PosDef) (P : Matrix S J ℝ)
    (M : Matrix S S ℝ) (r : S → ℝ) (f : J → ℝ) :
    (∀ a, a ⬝ᵥ (N *ᵥ f) = (P *ᵥ a) ⬝ᵥ (M *ᵥ r)) ↔ f = pullDensity N P M r := by
  have h : N *ᵥ pullDensity N P M r = Pᴴ *ᵥ (M *ᵥ r) := by
    rw [pullDensity,mulVec_mulVec,mul_nonsing_inv N (N.isUnit_iff_isUnit_det.mp hn.isUnit),
      one_mulVec]
  rw [work_iff_adjoint, ← h, hn.mulVec_injective.eq_iff]

theorem reverse_projection [DecidableEq S] [DecidableEq J]
    (N : Matrix J J ℝ) (hm : M.PosDef) (C : Matrix S J ℝ) (r : S → ℝ) :
    pullDensity N (project M C) M r = project N Cᴴ *ᵥ r := by
  have h : M * project M C = C := by
    rw [project, ← Matrix.mul_assoc, mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp hm.isUnit),
      Matrix.one_mul]
  have hh := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul, hm.isHermitian.eq] at hh
  rw [pullDensity, mulVec_mulVec (M := (project M C)ᴴ), hh, project, ← mulVec_mulVec]

end DDM.MortarWork
```

</details>

<details>
<summary>SecantLaw.lean</summary>

```lean4 SecantLaw
module
public import Equilibration
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open Filter
namespace DDM.SecantLaw

variable {J : Type} [Fintype J]
variable {α β : ℝ} {F : (J → ℝ) → J → ℝ}


def Law (F : (J → ℝ) → J → ℝ) (α β : ℝ) : Prop :=
  0 < α ∧ α ≤ β ∧ ∀ x y,
    α * L2 (x-y) ≤ (x-y) ⬝ᵥ (F x-F y) ∧
    L2 (F x-F y) ≤ β * ((x-y) ⬝ᵥ (F x-F y))

def ScalarSector (φ : ℝ → ℝ) (α β : ℝ) : Prop :=
  ∀ x y, y ≤ x → α*(x-y) ≤ φ x-φ y ∧ φ x-φ y ≤ β*(x-y)

def applyLaw (φ : ℝ → ℝ) (x : J → ℝ) := fun j => φ (x j)

theorem scalar_bounds {φ : ℝ → ℝ} (h : ScalarSector φ α β) (ha : 0 < α) (x y : ℝ) :
    α*((x-y)*(x-y)) ≤ (x-y)*(φ x-φ y) ∧
    (φ x-φ y)*(φ x-φ y) ≤ β*((x-y)*(φ x-φ y)) := by
  have aux : ∀ a b, b ≤ a → α*((a-b)*(a-b)) ≤ (a-b)*(φ a-φ b) ∧
      (φ a-φ b)*(φ a-φ b) ≤ β*((a-b)*(φ a-φ b)) := by
    intro a b hab
    obtain ⟨hl,hu⟩ := h a b hab
    have hp := (mul_nonneg ha.le (sub_nonneg.mpr hab)).trans hl
    constructor
    · rw [← mul_assoc,mul_comm (a-b)]
      exact mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hab)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hu hp
  rcases le_total y x with hxy | hyx
  · exact aux x y hxy
  · rw [← neg_sub y x, ← neg_sub (φ y) (φ x)]
    simp only [neg_mul_neg]
    exact aux y x hyx

theorem diagonal {φ : ℝ → ℝ} (h : ScalarSector φ α β) (ha : 0 < α) (hab : α ≤ β) :
    Law (applyLaw (J := J) φ) α β := by
  refine ⟨ha,hab,?_⟩
  intro x y
  unfold L2 dotProduct
  simp only [Finset.mul_sum,Pi.sub_apply,applyLaw]
  exact ⟨Finset.sum_le_sum (fun i _ => (scalar_bounds h ha (x i) (y i)).1),
    Finset.sum_le_sum (fun i _ => (scalar_bounds h ha (x i) (y i)).2)⟩

def spring (x : ℝ) := x + max x 0

theorem spring_sector : ScalarSector spring 1 2 := by
  intro x y h
  unfold spring
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx,max_eq_right (h.trans hx)]
    constructor <;> linarith
  · rw [max_eq_left hx]
    rcases le_total y 0 with hy | hy
    · rw [max_eq_right hy]
      constructor <;> linarith
    · rw [max_eq_left hy]
      constructor <;> linarith

theorem spring_nonlinear : spring 1 + spring (-1) ≠ spring (1 + (-1)) := by
  norm_num [spring]

def saturate (x : ℝ) := x + x/(1+|x|)

theorem saturation_sector : ScalarSector saturate 1 2 := by
  intro x y h
  have hp : 0 < 1+|x| := by positivity
  have hq : 0 < 1+|y| := by positivity
  have H : 0 ≤ x/(1+|x|) - y/(1+|y|) ∧
      x/(1+|x|) - y/(1+|y|) ≤ x-y := by
    rw [div_sub_div _ _ hp.ne' hq.ne', le_div_iff₀ (mul_pos hp hq), zero_mul,
      div_le_iff₀ (mul_pos hp hq)]
    rcases le_total x 0 with hx | hx
    · have hy := h.trans hx
      rw [abs_of_nonpos hx,abs_of_nonpos hy]
      constructor
      · linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ -(x+y)+x*y by nlinarith [mul_nonneg_of_nonpos_of_nonpos hx hy])]
    · rw [abs_of_nonneg hx]
      rcases le_total y 0 with hy | hy
      · rw [abs_of_nonpos hy]
        constructor
        · nlinarith
        · nlinarith [mul_nonneg (sub_nonneg.mpr h) (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hx hy))]
      · rw [abs_of_nonneg hy]
        constructor
        · linarith
        · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+y+x*y by positivity)]
  unfold saturate
  constructor <;> linarith [H.1,H.2]

theorem metric_square (x y : EuclideanSpace ℝ J) :
    dist x y ^ 2 = L2 (x.ofLp-y.ofLp) := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq]
  unfold L2 dotProduct
  simp only [Pi.sub_apply,Real.norm_eq_abs,sq_abs]
  simp only [pow_two]
  rfl

theorem fixed_of_squared {q : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (h : ∀ x y, L2 (F x-F y) ≤ q*L2 (x-y)) :
    ∃! x, F x = x := by
  let g := fun x : EuclideanSpace ℝ J => WithLp.toLp 2 (F x.ofLp)
  let r := Real.sqrt q
  have hr : r < 1 := by
    unfold r
    exact (Real.sqrt_lt hq zero_le_one).mpr (by simpa)
  have H (x y : EuclideanSpace ℝ J) : dist (g x) (g y) ≤ r * dist x y := by
    have hs : dist (g x) (g y)^2 ≤ (r*dist x y)^2 := by
      rw [metric_square, mul_pow,metric_square, show r^2 = q from Real.sq_sqrt hq]
      exact h x.ofLp y.ofLp
    exact le_of_sq_le_sq hs (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
  have hL : LipschitzWith ⟨r,Real.sqrt_nonneg _⟩ g :=
    LipschitzWith.of_dist_le_mul H
  let u := fun n : ℕ => g^[n] 0
  have hu (n : ℕ) : u (n+1) = g (u n) := Function.iterate_succ_apply' g n 0
  have hC : CauchySeq u := by
    apply cauchySeq_of_le_geometric r (dist (u 0) (u 1)) hr
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        dist (u (n+1)) (u (n+1+1)) = dist (g (u n)) (g (u (n+1))) := by
          rw [← hu n,← hu (n+1)]
        _ ≤ r * dist (u n) (u (n+1)) := H _ _
        _ ≤ r * (dist (u 0) (u 1) * r^n) :=
          mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hC
  have hg : g z = z := by
    have hs : Tendsto (g ∘ u) atTop (nhds z) := by
      rw [show g ∘ u = (fun n => u (n+1)) from funext (fun i => (hu i).symm)]
      exact (tendsto_add_atTop_iff_nat 1).mpr hz
    exact tendsto_nhds_unique ((hL.continuous.tendsto z).comp hz) hs
  have hfix : F z.ofLp = z.ofLp := congrArg WithLp.ofLp hg
  refine ⟨z.ofLp,hfix,?_⟩
  intro y hy
  have t := h y z.ofLp
  rw [hy,hfix] at t
  exact sub_eq_zero.mp (l2_zero _ |>.mp (by nlinarith [l2_nn (y-z.ofLp)]))

theorem expand (x y : J → ℝ) (a b : ℝ) :
    L2 (a • x + b • y) = a^2 * L2 x + 2*a*b*(x ⬝ᵥ y) + b^2*L2 y := by
  simp only [L2,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm y x]
  ring

theorem step_square (x y : J → ℝ) (b : ℝ) :
    L2 (x-b • y) = L2 x - 2*b*(x ⬝ᵥ y) + b^2*L2 y := by
  have he := expand x y 1 (-b)
  rw [one_smul,neg_smul,← sub_eq_add_neg] at he
  rw [he]
  ring

theorem law_solve (h : Law F α β) (f : J → ℝ) : ∃! x, F x = f := by
  obtain ⟨ha,hab,hb⟩ := h
  have hp := ha.trans_le hab
  let T := fun x => x - β⁻¹ • (F x-f)
  have hc : ∀ x y, L2 (T x-T y) ≤ (1-α/β)*L2 (x-y) := by
    intro x y
    have ht : T x-T y = (x-y)-β⁻¹ • (F x-F y) := by
      unfold T
      rw [sub_sub_sub_comm, ← smul_sub, sub_sub_sub_cancel_right]
    rw [ht,step_square]
    have hl := mul_le_mul_of_nonneg_left (hb x y).1 (inv_pos.mpr hp).le
    have hu := mul_le_mul_of_nonneg_left (hb x y).2 (sq_nonneg β⁻¹)
    rw [← mul_assoc, show β⁻¹^2 * β = β⁻¹ by field_simp] at hu
    rw [div_eq_mul_inv]
    nlinarith only [hl,hu]
  obtain ⟨z,hz,hu⟩ := fixed_of_squared (sub_nonneg.mpr ((div_le_one hp).mpr hab))
    (sub_lt_self _ (div_pos ha hp)) hc
  have iffT (x) : T x = x ↔ F x = f := by
    unfold T
    rw [sub_eq_self,smul_eq_zero,
      or_iff_right (inv_ne_zero hp.ne'),sub_eq_zero]
  exact ⟨z,(iffT z).mp hz,fun y hy => hu y ((iffT y).mpr hy)⟩

end DDM.SecantLaw
```

</details>

<details>
<summary>NonlinearPorts.lean</summary>

```lean4 NonlinearPorts
module
public import SecantLaw
public import MortarWork
public import WeakReaction

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.WeakReaction
namespace DDM.NonlinearPorts

variable {J S I : Type} [Fintype J] [Fintype S] [Fintype I]
variable {G : Matrix S I ℝ} {B : Matrix S J ℝ}
variable {σ : (S → ℝ) → S → ℝ} {α β m M : ℝ}


theorem young {x y : S → ℝ} {a : ℝ} (ha : 0 < a) :
    2 * (x ⬝ᵥ y) ≤ a * L2 x + L2 y / a := by
  have h := l2_nn (y-a • x)
  rw [step_square,dotProduct_comm] at h
  rw [← sub_le_iff_le_add', le_div_iff₀ ha]
  nlinarith only [h]

theorem twice_sum (x y : S → ℝ) :
    L2 (x-y) ≤ 2*L2 x + 2*L2 y := by
  have h := l2_nn (x+y)
  simp only [L2,sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
    dotProduct_comm y x] at h ⊢
  linarith

theorem gap_bounds (hl : Law σ α β) (x y p : S → ℝ) :
    let d := x-y
    let s := p-σ y
    let j := L2 (σ x-p) / α
    α * L2 d ≤ 2*(d ⬝ᵥ s)+j ∧ L2 s / β ≤ 4*((d ⬝ᵥ s)+j) := by
  intro d s j
  let F := σ x-σ y
  let g := σ x-p
  have hs : s = F-g := by unfold F g s; abel
  have hj : 0 ≤ j := div_nonneg (l2_nn _) hl.1.le
  have hy : 2*(d ⬝ᵥ g) ≤ α*L2 d+j := young hl.1
  have hw : d ⬝ᵥ s = d ⬝ᵥ F - d ⬝ᵥ g := by rw [hs,dotProduct_sub]
  have ha : α*L2 d ≤ d ⬝ᵥ F := (hl.2.2 x y).1
  have hb := hl.1.trans_le hl.2.1
  have hf : L2 F / β ≤ d ⬝ᵥ F := by
    rw [div_le_iff₀ hb,mul_comm]
    exact (hl.2.2 x y).2
  have hg : L2 g / β ≤ j := div_le_div_of_nonneg_left (l2_nn _) hl.1 hl.2.1
  have ht : L2 s / β ≤ 2*(L2 F / β)+2*(L2 g / β) := by
    rw [hs, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (twice_sum F g) hb.le
  constructor <;> linarith

theorem adjoint_bound (hM : 0 < M) (hu : ∀ u, L2 (G *ᵥ u) ≤ M*L2 u) (p : S → ℝ) :
    L2 (Gᴴ *ᵥ p) ≤ M*L2 p := by
  let t := Gᴴ *ᵥ p
  have he : (G *ᵥ t) ⬝ᵥ p = L2 t := by rw [← scatter]; rfl
  have hc := l2_nn (G *ᵥ t - M • p)
  rw [step_square,he] at hc
  change L2 t ≤ M * L2 p
  apply le_of_mul_le_mul_left _ hM
  nlinarith only [hc,hu t]

def Frame (G : Matrix S I ℝ) (m M : ℝ) : Prop :=
  0 < m ∧ m ≤ M ∧ ∀ u, m * L2 u ≤ L2 (G *ᵥ u) ∧ L2 (G *ᵥ u) ≤ M * L2 u

def core (G : Matrix S I ℝ) (σ : (S → ℝ) → S → ℝ) (c : S → ℝ) (u : I → ℝ) :=
  Gᴴ *ᵥ σ (G *ᵥ u+c)

theorem core_law (hl : Law σ α β) (hg : Frame G m M) (c : S → ℝ) :
    Law (core G σ c) (α*m) (β*M) := by
  have hM := hg.1.trans_le hg.2.1
  refine ⟨mul_pos hl.1 hg.1, mul_le_mul hl.2.1 hg.2.1 hg.1.le
    (hl.1.trans_le hl.2.1).le, ?_⟩
  intro x y
  let s := σ (G *ᵥ x+c) - σ (G *ᵥ y+c)
  have h := hl.2.2 (G *ᵥ x+c) (G *ᵥ y+c)
  rw [add_sub_add_right_eq_sub,← mulVec_sub] at h
  have he : core G σ c x-core G σ c y = Gᴴ *ᵥ s := (mulVec_sub _ _ _).symm
  rw [he,scatter]
  constructor
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hg.2.2 _).1 hl.1.le).trans h.1
  · rw [mul_comm β M,mul_assoc]
    exact (adjoint_bound hM (fun u => (hg.2.2 u).2) s).trans
      (mul_le_mul_of_nonneg_left h.2 hM.le)

theorem solve_interior (hl : Law σ α β) (hg : Frame G m M)
    (B : Matrix S J ℝ) (x : J → ℝ) :
    ∃! u, Gᴴ *ᵥ σ (strain G B u x) = 0 :=
  law_solve (core_law hl hg (B *ᵥ x)) 0

theorem work_pair {p q : S → ℝ} (hp : Gᴴ *ᵥ p = 0) (hq : Gᴴ *ᵥ q = 0)
    (B : Matrix S J ℝ) (u b : I → ℝ) (x z : J → ℝ) :
    (strain G B u x - strain G B b z) ⬝ᵥ (p-q) =
      (x-z) ⬝ᵥ (Bᴴ *ᵥ (p-q)) := by
  have he : strain G B u x - strain G B b z = G *ᵥ (u-b) + B *ᵥ (x-z) := by
    rw [strain,strain,mulVec_sub,mulVec_sub]
    abel
  rw [he,add_dotProduct,← scatter G,mulVec_sub,hp,hq,sub_zero,dotProduct_zero,zero_add,scatter]

end DDM.NonlinearPorts
```

</details>

<details>
<summary>TraceAssembly.lean</summary>

```lean4 TraceAssembly
module
public import NonlinearPorts

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.WeakReaction
namespace DDM.TraceAssembly

structure Model (ι J : Type) (I S : ι → Type) [Fintype ι] [Fintype J]
    [∀ i, Fintype (I i)] [∀ i, Fintype (S i)] where
  G : ∀ i, Matrix (S i) (I i) ℝ
  B : ∀ i, Matrix (S i) J ℝ
  σ : ∀ i, (S i → ℝ) → S i → ℝ
  α : ι → ℝ
  β : ι → ℝ
  κ : ℝ
  law : ∀ i, Law (σ i) (α i) (β i)
  frame : ∀ i, ∃ m M, Frame (G i) m M
  pos : 0 < κ
  cover : ∀ y, (∑ i, β i * L2 (B i *ᵥ y)) ≤ κ * L2 y

variable {ι J : Type} {I S : ι → Type} [Fintype ι] [Fintype J]
variable [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
variable (A : Model ι J I S)


def staticField (p : ∀ i, S i → ℝ) : Prop := ∀ i, (A.G i)ᴴ *ᵥ p i = 0

def field (x : J → ℝ) (u : ∀ i, I i → ℝ) (i : ι) :=
  strain (A.G i) (A.B i) (u i) x

def force (p : ∀ i, S i → ℝ) := ∑ i, (A.B i)ᴴ *ᵥ p i

def dualSize (s : ∀ i, S i → ℝ) := ∑ i, L2 (s i) / A.β i

theorem sum_work (p : ∀ i, S i → ℝ) (y : J → ℝ) :
    y ⬝ᵥ force A p = ∑ i, (A.B i *ᵥ y) ⬝ᵥ p i := by
  rw [force,dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => scatter _ _ _

theorem layered_work {R : ι → Type} [∀ i, Fintype (R i)]
    (P : ∀ i, Matrix (R i) J ℝ) (T : ∀ i, Matrix (S i) (R i) ℝ)
    (h : ∀ i, A.B i = T i * P i) (p : ∀ i, S i → ℝ) :
    force A p = ∑ i, (P i)ᴴ *ᵥ ((T i)ᴴ *ᵥ p i) := by
  have hy (y : J → ℝ) : y ⬝ᵥ force A p = y ⬝ᵥ (∑ i, (P i)ᴴ *ᵥ ((T i)ᴴ *ᵥ p i)) := by
    rw [sum_work,dotProduct_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h, MortarWork.staged_work]
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [dotProduct_sub,hy,sub_self]

theorem force_sub (p q : ∀ i, S i → ℝ) : force A (p-q) = force A p-force A q := by
  simp only [force,Pi.sub_apply,mulVec_sub,Finset.sum_sub_distrib]

theorem force_bound (s : ∀ i, S i → ℝ) :
    L2 (force A s) ≤ A.κ * dualSize A s := by
  let t := force A s
  have h (i : ι) :
      2*A.κ*((A.B i *ᵥ t) ⬝ᵥ s i) ≤
        A.β i*L2 (A.B i *ᵥ t) + A.κ^2 * (L2 (s i)/A.β i) := by
    have hp := (A.law i).1.trans_le (A.law i).2.1
    have hw := young (x := A.B i *ᵥ t) (y := A.κ • s i) hp
    have he : L2 (A.κ • s i) = A.κ^2 * L2 (s i) := by
      simp only [L2,smul_dotProduct,dotProduct_smul,smul_eq_mul]
      ring
    rw [dotProduct_smul, smul_eq_mul, he] at hw
    rw [mul_assoc 2,← mul_div_assoc]
    exact hw
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum, ← sum_work, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  change 2*A.κ*L2 t ≤ (∑ i, A.β i * L2 (A.B i *ᵥ t)) + A.κ^2*dualSize A s at hs
  change L2 t ≤ A.κ * dualSize A s
  apply le_of_mul_le_mul_left _ A.pos
  nlinarith only [hs,A.cover t]

theorem assemble_work {p q : ∀ i, S i → ℝ} (hp : staticField A p) (hq : staticField A q)
    (x z : J → ℝ) (u b : ∀ i, I i → ℝ) :
    (x-z) ⬝ᵥ (force A p-force A q) =
      ∑ i, (field A x u i - field A z b i) ⬝ᵥ (p i - q i) := by
  rw [← force_sub,force,dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (work_pair (hp i) (hq i) (A.B i) (u i) (b i) x z).symm

theorem local_exists (x : J → ℝ) (i : ι) :
    ∃! u, (A.G i)ᴴ *ᵥ A.σ i (strain (A.G i) (A.B i) u x) = 0 := by
  obtain ⟨m,M,h⟩ := A.frame i
  exact solve_interior (A.law i) h (A.B i) x

def recover (x : J → ℝ) (i : ι) := Classical.choose (local_exists A x i)

def stress (x : J → ℝ) (i : ι) := A.σ i (field A x (recover A x) i)

def response (x : J → ℝ) := force A (stress A x)

theorem balanced (x : J → ℝ) : staticField A (stress A x) :=
  fun i => (Classical.choose_spec (local_exists A x i)).1

theorem exact_iff (x : J → ℝ) (u : ∀ i, I i → ℝ) :
    staticField A (fun i => A.σ i (field A x u i)) ↔ u = recover A x := by
  constructor
  · intro h
    funext i
    exact (Classical.choose_spec (local_exists A x i)).2 (u i) (h i)
  · rintro rfl
    exact balanced A x

theorem sector (x z : J → ℝ) :
    L2 (response A x-response A z) ≤ A.κ * ((x-z) ⬝ᵥ (response A x-response A z)) := by
  have h := force_bound A (stress A x-stress A z)
  rw [force_sub] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ A.pos.le
  unfold response
  rw [assemble_work A (balanced A x) (balanced A z) x z (recover A x) (recover A z)]
  apply Finset.sum_le_sum
  intro i _
  rw [div_le_iff₀ ((A.law i).1.trans_le (A.law i).2.1),mul_comm]
  exact ((A.law i).2.2 _ _).2

def relaxation (k : ℝ) := 2/(k+2)

def ratio (k : ℝ) := k/(k+2)

def iterateMap (f x : J → ℝ) := x - relaxation A.κ • (x + response A x - f)

theorem range_sq {k : ℝ} (hk : 0 < k) : (ratio k)^2 < 1 := by
  have hp : 0 < ratio k := div_pos hk (by linarith)
  have hl : ratio k < 1 := (div_lt_one (by linarith : 0 < k+2)).mpr (by linarith)
  nlinarith

theorem sector_step {k : ℝ} {e t : J → ℝ} (hk : 0 < k)
    (hs : L2 t ≤ k * (e ⬝ᵥ t)) :
    L2 (e-relaxation k • (e+t)) ≤ (ratio k)^2*L2 e := by
  have h : 1-relaxation k = ratio k := by
    unfold relaxation ratio
    have hq : 0 < k+2 := by linarith
    field_simp
    ring
  have he : e-relaxation k • (e+t) = ratio k • e + (-relaxation k) • t := by
    rw [← h, sub_smul, one_smul,neg_smul,smul_add]
    abel
  have hr : 2*ratio k = k*relaxation k := by unfold ratio relaxation; ring
  rw [he,SecantLaw.expand,hr]
  nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (relaxation k))]

theorem contraction (f x z : J → ℝ) :
    L2 (iterateMap A f x-iterateMap A f z) ≤ (ratio A.κ)^2 * L2 (x-z) := by
  have he : iterateMap A f x-iterateMap A f z =
      (x-z)-relaxation A.κ • ((x-z)+(response A x-response A z)) := by
    unfold iterateMap
    rw [sub_sub_sub_comm,← smul_sub,sub_sub_sub_cancel_right,add_sub_add_comm]
  rw [he]
  exact sector_step A.pos (sector A x z)

theorem fixed_iff (f x : J → ℝ) : iterateMap A f x = x ↔ x + response A x = f := by
  have hp : 0 < relaxation A.κ := div_pos (by norm_num) (by linarith [A.pos])
  rw [iterateMap,sub_eq_self,smul_eq_zero,or_iff_right hp.ne',sub_eq_zero]

theorem coupled (f : J → ℝ) : ∃! z, z + response A z = f := by
  obtain ⟨z,hz,hu⟩ := fixed_of_squared (sq_nonneg _) (range_sq A.pos) (contraction A f)
  exact ⟨z,(fixed_iff A f z).mp hz,fun y hy => hu y ((fixed_iff A f y).mpr hy)⟩

def Full (f x : J → ℝ) (u : ∀ i, I i → ℝ) : Prop :=
  staticField A (fun i => A.σ i (field A x u i)) ∧
  x + force A (fun i => A.σ i (field A x u i)) = f

theorem full_iff (f x : J → ℝ) (u : ∀ i, I i → ℝ) :
    Full A f x u ↔ x + response A x = f ∧ u = recover A x := by
  rw [Full, exact_iff]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨rfl,h⟩

theorem full_solve (f : J → ℝ) :
    ∃! s : (J → ℝ) × (∀ i, I i → ℝ), Full A f s.1 s.2 := by
  obtain ⟨z,hz,hu⟩ := coupled A f
  refine ⟨(z,recover A z),(full_iff A _ _ _).mpr ⟨hz,rfl⟩,?_⟩
  rintro ⟨y,b⟩ h
  obtain ⟨hy,hb⟩ := (full_iff A _ _ _).mp h
  have he : y = z := hu y hy
  exact Prod.ext he (hb.trans (congrArg (recover A) he))

theorem exact_convergence {f z : J → ℝ} (hz : z + response A z = f) (x : J → ℝ) :
    Filter.Tendsto (fun n => L2 ((iterateMap A f)^[n] x-z)) Filter.atTop (nhds 0) := by
  apply Error.exact_limit (sq_nonneg _) (range_sq A.pos) (fun _ => l2_nn _)
  intro n
  rw [Function.iterate_succ_apply']
  have h := contraction A f ((iterateMap A f)^[n] x) z
  rw [(fixed_iff A f z).mpr hz] at h
  exact h

theorem endpoint_lower {k : ℝ} (hk : 0 < k) (ω : ℝ) :
    ratio k ≤ max |1-ω| |1-ω*(1+k)| := by
  let r := max |1-ω| |1-ω*(1+k)|
  have h1 : 1-ω ≤ r := (le_abs_self _).trans (le_max_left _ _)
  have h2 : -(1-ω*(1+k)) ≤ r := (neg_le_abs _).trans (le_max_right _ _)
  change k/(k+2) ≤ r
  rw [div_le_iff₀ (by linarith : 0 < k+2)]
  nlinarith only [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1+k),h2]

theorem endpoint_equal {k : ℝ} (hk : 0 < k) :
    max |1-relaxation k| |1-relaxation k*(1+k)| = ratio k := by
  have hp : 0 < k+2 := by linarith
  have h1 : 1-relaxation k = ratio k := by unfold ratio relaxation; field_simp; ring
  have h2 : 1-relaxation k*(1+k) = -ratio k := by unfold ratio relaxation; field_simp; ring
  rw [h1,h2,abs_neg,max_self,abs_of_pos (show 0 < ratio k from div_pos hk hp)]

end DDM.TraceAssembly
```

</details>

<details>
<summary>CoupledGuard.lean</summary>

```lean4 CoupledGuard
module
public import TraceAssembly
public import FieldStop

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly
namespace DDM.CoupledGuard

variable {ι J : Type} {I S : ι → Type} [Fintype ι] [Fintype J]
variable [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
variable (A : Model ι J I S)

variable {τ ω : ℝ}


def residual (f x : J → ℝ) (p : ∀ i, S i → ℝ) := x + force A p-f

def mismatch (x : J → ℝ) (u : ∀ i, I i → ℝ) (p : ∀ i, S i → ℝ) :=
  ∑ i, L2 (A.σ i (field A x u i) - p i) / A.α i

def estimate (f x : J → ℝ) (u : ∀ i, I i → ℝ) (p : ∀ i, S i → ℝ) :=
  L2 (residual A f x p) + mismatch A x u p

def bulkError (z x : J → ℝ) (u : ∀ i, I i → ℝ) :=
  ∑ i, A.α i * L2 (field A x u i - field A z (recover A z) i)

def totalError (z x : J → ℝ) (u : ∀ i, I i → ℝ) :=
  L2 (x-z) + bulkError A z x u

theorem gap_nonneg (x : J → ℝ) (u : ∀ i, I i → ℝ) (p : ∀ i, S i → ℝ) :
    0 ≤ mismatch A x u p :=
  Finset.sum_nonneg fun i _ => div_nonneg (l2_nn _) (A.law i).1.le

theorem gap_estimates {p : ∀ i, S i → ℝ} (hp : staticField A p)
    (x z : J → ℝ) (u : ∀ i, I i → ℝ) :
    let w := (x-z) ⬝ᵥ (force A p-response A z)
    bulkError A z x u ≤ 2*w + mismatch A x u p ∧
    dualSize A (p-stress A z) ≤ 4*(w + mismatch A x u p) := by
  intro w
  have hw := assemble_work A hp (balanced A z) x z u (recover A z)
  unfold w response
  rw [hw]
  have h (i : ι) := gap_bounds (A.law i) (field A x u i)
    (field A z (recover A z) i) (p i)
  unfold mismatch
  constructor
  · rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (h i).1
  · rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).2

theorem link {f z : J → ℝ} (hz : z + response A z = f) (x : J → ℝ) (p : ∀ i, S i → ℝ) :
    residual A f x p = (x-z)+(force A p-response A z) := by
  rw [residual, ← hz, add_sub_add_comm]

theorem sum_square (a b : J → ℝ) : L2 (a+b) = L2 a + 2*(a ⬝ᵥ b)+L2 b := by
  simpa using SecantLaw.expand a b 1 1

theorem reliable {f z : J → ℝ} (hz : z + response A z = f)
    {p : ∀ i, S i → ℝ} (hp : staticField A p) (x : J → ℝ) (u : ∀ i, I i → ℝ) :
    L2 (x-z) ≤ totalError A z x u ∧ totalError A z x u ≤ estimate A f x u p := by
  rw [totalError,estimate,link A hz,sum_square]
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (A.law i).1.le (l2_nn _))
  · linarith only [(gap_estimates A hp x z u).1,l2_nn (force A p-response A z)]

def Good (τ : ℝ) (f x : J → ℝ) (u : ∀ i, I i → ℝ) (p : ∀ i, S i → ℝ) : Prop :=
  staticField A p ∧ mismatch A x u p ≤ τ * L2 (residual A f x p)

theorem exact_good (ht : 0 ≤ τ) (f x : J → ℝ) :
    Good A τ f x (recover A x) (stress A x) := by
  refine ⟨balanced A x,?_⟩
  have h : mismatch A x (recover A x) (stress A x) = 0 := by
    simp [mismatch,stress,L2]
  rw [h]
  exact mul_nonneg ht (l2_nn _)

theorem sector_defect {f z : J → ℝ} (hz : z + response A z = f)
    {p : ∀ i, S i → ℝ} (hp : staticField A p) (x : J → ℝ) (u : ∀ i, I i → ℝ) :
    let v := residual A f x p
    L2 v+(1+4*A.κ)*L2 (x-z) ≤
      2*(1+2*A.κ)*((x-z) ⬝ᵥ v) + 4*A.κ*mismatch A x u p := by
  intro v
  have h := (force_bound A (p-stress A z)).trans
    (mul_le_mul_of_nonneg_left (gap_estimates A hp x z u).2 A.pos.le)
  rw [force_sub] at h
  unfold v
  rw [link A hz,sum_square,dotProduct_add]
  change L2 (force A p-response A z) ≤ _ at h
  unfold L2 at *
  nlinarith only [h]

def rate (k w : ℝ) := 1-w*(1+4*k)/(1+2*k)

def quality (τ ω : ℝ) := 4*(1+τ)/ω^2

theorem rate_range {k : ℝ} (hk : 0 < k) (ht : 0 ≤ τ) (hw : 0 < ω)
    (hm : ω*(1+2*k) = 1-4*k*τ) : 0 ≤ rate k ω ∧ rate k ω < 1 := by
  have hd : 0 < 1+2*k := by positivity
  unfold rate
  constructor
  · rw [sub_nonneg,div_le_one hd]
    apply le_of_mul_le_mul_left _ hd
    have he : ω*(1+2*k) ≤ 1 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1+4*k),sq_nonneg k]
  · exact sub_lt_self _ (by positivity)

theorem algebra_step {e v : J → ℝ} {j k : ℝ} (hk : 0 < k) (hw : 0 < ω)
    (hm : ω*(1+2*k) = 1-4*k*τ)
    (hs : L2 v+(1+4*k)*L2 e ≤ 2*(1+2*k)*(e ⬝ᵥ v) + 4*k*j)
    (hg : j ≤ τ*L2 v) :
    L2 (e-ω • v) ≤ rate k ω * L2 e := by
  have hh : (ω*(1+2*k))*L2 v+(1+4*k)*L2 e ≤ 2*(1+2*k)*(e ⬝ᵥ v) := by
    rw [hm]
    nlinarith only [hs,mul_le_mul_of_nonneg_left hg hk.le]
  have hd : 0 < 1+2*k := by positivity
  rw [step_square,rate,sub_mul,div_mul_eq_mul_div,le_sub_comm,div_le_iff₀ hd]
  nlinarith only [mul_le_mul_of_nonneg_left hh hw.le]

theorem update_bounds {f z x : J → ℝ} (hz : z + response A z = f)
    {p : ∀ i, S i → ℝ} {u : ∀ i, I i → ℝ}
    (ht : 0 ≤ τ) (hw : 0 < ω) (hm : ω*(1+2*A.κ) = 1-4*A.κ*τ)
    (hg : Good A τ f x u p) :
    L2 (x-ω • residual A f x p-z) ≤ rate A.κ ω * L2 (x-z) ∧
    estimate A f x u p ≤ quality τ ω * L2 (x-z) := by
  let e := x-z
  let v := residual A f x p
  have hs : L2 (e-ω • v) ≤ rate A.κ ω * L2 e :=
    algebra_step A.pos hw hm (sector_defect A hz hg.1 x u) hg.2
  rw [sub_right_comm]
  refine ⟨hs,?_⟩
  have he : L2 (e-ω • v) ≤ L2 e :=
    hs.trans (mul_le_of_le_one_left (l2_nn e) (rate_range A.pos ht hw hm).2.le)
  have hv : ω^2 * L2 v ≤ 4*L2 e := by
    have H := twice_sum e (e-ω • v)
    rw [sub_sub_cancel,show L2 (ω • v) = ω^2*L2 v by
      simp only [L2,smul_dotProduct,dotProduct_smul,smul_eq_mul];ring] at H
    linarith
  calc
    estimate A f x u p ≤ (1+τ)*L2 v := by
      rw [estimate,add_mul,one_mul]
      exact add_le_add_right hg.2 _
    _ ≤ quality τ ω * L2 e := by
      rw [quality,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1+τ)]

def cleaned (r : ∀ i, S i → ℝ) (i : ι) :=
  Classical.choose (repair_exists (B := (A.G i)ᴴ) (g := 0) ⟨0,mulVec_zero _⟩ (r i))

theorem cleaned_static (r : ∀ i, S i → ℝ) : staticField A (cleaned A r) :=
  fun i => (Classical.choose_spec (repair_exists (B := (A.G i)ᴴ)
    (g := 0) ⟨0,mulVec_zero _⟩ (r i))).1

theorem cleaned_eq (r p : ∀ i, S i → ℝ) (hp : ∀ i, Repair (A.G i)ᴴ 0 (r i) (p i)) :
    cleaned A r = p := by
  funext i
  exact repair_unique (Classical.choose_spec (repair_exists
    (B := (A.G i)ᴴ) (g := 0) ⟨0,mulVec_zero _⟩ (r i))) (hp i)

def choosePair (τ : ℝ) (f x : J → ℝ) (u : ∀ i, I i → ℝ) (r : ∀ i, S i → ℝ) :=
  let p := cleaned A r
  if mismatch A x u p ≤ τ*L2 (residual A f x p) then (u,p)
  else (recover A x,stress A x)

theorem selected (ht : 0 ≤ τ) (f x : J → ℝ) (u : ∀ i, I i → ℝ) (r : ∀ i, S i → ℝ) :
    let a := choosePair A τ f x u r
    Good A τ f x a.1 a.2 := by
  simp only [choosePair]
  split
  · exact ⟨cleaned_static A r,by assumption⟩
  · exact exact_good A ht f x

theorem certified_history {f z : J → ℝ} (hz : z + response A z = f)
    (ht : 0 ≤ τ) (hw : 0 < ω) (hm : ω*(1+2*A.κ) = 1-4*A.κ*τ)
    (X : ℕ → J → ℝ) (U : ℕ → ∀ i, I i → ℝ) (P : ℕ → ∀ i, S i → ℝ)
    (hg : ∀ n, Good A τ f (X n) (U n) (P n))
    (hr : ∀ n, X (n+1) = X n - ω • residual A f (X n) (P n))
    {ε : ℝ} (hε : 0 < ε) :
    let E := fun n => L2 (X n-z)
    let C := fun n => estimate A f (X n) (U n) (P n)
    Filter.Tendsto E Filter.atTop (nhds 0) ∧ Filter.Tendsto C Filter.atTop (nhds 0) ∧
    (∀ n, E n ≤ (rate A.κ ω)^n * E 0) ∧
    ∃ n, (∀ j < n, ε^2 < C j) ∧ C n ≤ ε^2 ∧
      totalError A z (X n) (U n) ≤ ε^2 ∧ E n ≤ ε^2 := by
  intro E C
  obtain ⟨hl,hu⟩ := rate_range A.pos ht hw hm
  refine FieldStop.geometric_stop (K := quality τ ω) hl hu (fun n => l2_nn _)
    (fun n => reliable A hz (hg n).1 (X n) (U n)) ?_ hε
  intro n
  unfold E
  rw [hr]
  exact update_bounds A hz ht hw hm (hg n)

def loop (τ ω : ℝ) (f x₀ : J → ℝ)
    (predict : ℕ → (J → ℝ) → (∀ i, I i → ℝ) × (∀ i, S i → ℝ)) : ℕ → J → ℝ
  | 0 => x₀
  | n+1 =>
    let x := loop τ ω f x₀ predict n
    let a := predict n x
    let b := choosePair A τ f x a.1 a.2
    x - ω • residual A f x b.2

theorem first_stop (ht : 0 ≤ τ) (hw : 0 < ω) (hm : ω*(1+2*A.κ) = 1-4*A.κ*τ)
    (f x₀ : J → ℝ) (predict : ℕ → (J → ℝ) → (∀ i, I i → ℝ) × (∀ i, S i → ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    let X := loop A τ ω f x₀ predict
    let a := fun n => predict n (X n)
    let b := fun n => choosePair A τ f (X n) (a n).1 (a n).2
    let C := fun n => estimate A f (X n) (b n).1 (b n).2
    ∃! z, z + response A z = f ∧ ∃ n, (∀ j < n, ε^2 < C j) ∧ C n ≤ ε^2 ∧
      totalError A z (X n) (b n).1 ≤ ε^2 ∧ L2 (X n-z) ≤ ε^2 := by
  intro X a b C
  obtain ⟨z,hz,hu⟩ := coupled A f
  refine ⟨z,⟨hz,?_⟩,fun y h => hu y h.1⟩
  have hr (n : ℕ) : X (n+1) = X n - ω • residual A f (X n) (b n).2 := by
    change loop A τ ω f x₀ predict (n+1) = _
    rw [loop]
  exact (certified_history A hz ht hw hm X (fun n => (b n).1) (fun n => (b n).2)
    (fun n => selected A ht f (X n) (a n).1 (a n).2) hr hε).2.2.2

end DDM.CoupledGuard
```

</details>

<details>
<summary>MortarBounds.lean</summary>

```lean4 MortarBounds
module
public import CoupledGuard

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration
open DDM.Substructure (scatter q_zero)
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly
open DDM.MortarWork DDM.CoupledGuard
namespace DDM.MortarBounds

variable {T R J : Type} [Fintype T] [Fintype R] [Fintype J]
variable {W : Matrix T T ℝ} {A : Matrix T R ℝ} {H : Matrix T J ℝ}


theorem gram_energy (W : Matrix T T ℝ) (H : Matrix T J ℝ) (x : J → ℝ) :
    Q (Hᴴ * W * H) x = Q W (H *ᵥ x) := by
  rw [Q,← mulVec_mulVec,← mulVec_mulVec,scatter,Q]

theorem residual_cost (hw : W.PosSemidef) (A : Matrix T R ℝ) (H : Matrix T J ℝ)
    (x : J → ℝ) (y : R → ℝ) :
    Q W (A *ᵥ y-H *ᵥ x) =
      cost (Aᴴ * W * A) (Aᴴ * W * H) x y + Q W (H *ᵥ x) := by
  rw [q_sub hw,cost,gram_energy,← mulVec_mulVec,← mulVec_mulVec,scatter]

theorem mass_split [DecidableEq R] (hw : W.PosSemidef)
    (hm : (Aᴴ * W * A).PosDef) (H : Matrix T J ℝ) (x : J → ℝ) (y : R → ℝ) :
    let M := Aᴴ * W * A
    let p := project M (Aᴴ * W * H) *ᵥ x
    Q W (A *ᵥ y-H *ᵥ x) + Q M p = Q W (H *ᵥ x) + Q M (y-p) := by
  intro M p
  have he := excess hm (Aᴴ * W * H) x y
  have hp : cost M (Aᴴ * W * H) x p = -Q M p := by
    have hh : M *ᵥ p = (Aᴴ * W * H) *ᵥ x := mass_equation hm _ _
    rw [cost, Q, hh]
    ring
  rw [residual_cost hw]
  change cost M (Aᴴ * W * H) x y - cost M (Aᴴ * W * H) x p = Q M (y-p) at he
  rw [hp] at he
  change cost M (Aᴴ * W * H) x y + _ + _ = _
  linarith

theorem stable [DecidableEq R] (hw : W.PosSemidef)
    (hm : (Aᴴ * W * A).PosDef) (H : Matrix T J ℝ) (x : J → ℝ) :
    let M := Aᴴ * W * A
    Q M (project M (Aᴴ * W * H) *ᵥ x) ≤ Q (Hᴴ * W * H) x := by
  intro M
  let p := project M (Aᴴ * W * H) *ᵥ x
  have he : Q W (A *ᵥ p-H *ᵥ x) + Q M p = Q W (H *ᵥ x) + Q M (p-p) :=
    mass_split hw hm H x p
  rw [sub_self,show Q M 0 = 0 by simp [Q],add_zero] at he
  rw [gram_energy W H x,← he]
  exact le_add_of_nonneg_left (MatrixEnergy.nonneg hw _)

theorem lossless [DecidableEq R] (hw : W.PosDef)
    (hm : (Aᴴ * W * A).PosDef) (H : Matrix T J ℝ) (x : J → ℝ) :
    let M := Aᴴ * W * A
    let p := project M (Aᴴ * W * H) *ᵥ x
    Q M p = Q (Hᴴ * W * H) x ↔ A *ᵥ p = H *ᵥ x := by
  intro M p
  have he : Q W (A *ᵥ p-H *ᵥ x) + Q M p = Q W (H *ᵥ x) + Q M (p-p) :=
    mass_split hw.posSemidef hm H x p
  rw [sub_self,show Q M 0 = 0 by simp [Q],add_zero] at he
  rw [gram_energy W H x,← he,eq_comm,add_eq_right,q_zero hw.posSemidef,mulVec_sub,
    sub_eq_zero,hw.mulVec_injective.eq_iff]

section Assembly

variable {ι : Type} [Fintype ι] {U V S : ι → Type} [∀ i,Fintype (U i)]
variable [∀ i,Fintype (V i)] [∀ i,DecidableEq (V i)] [∀ i,Fintype (S i)]

theorem mortar_cover (W : ∀ i, Matrix (U i) (U i) ℝ)
    (A : ∀ i, Matrix (U i) (V i) ℝ) (H : ∀ i, Matrix (U i) J ℝ)
    (D : ∀ i, Matrix (S i) (V i) ℝ)
    (c β : ι → ℝ) (κ : ℝ)
    (hw : ∀ i, (W i).PosSemidef)
    (hm : ∀ i, ((A i)ᴴ * W i * A i).PosDef) (hc : ∀ i, 0 ≤ c i)
    (hd : ∀ i y, β i * L2 (D i *ᵥ y) ≤ c i * Q ((A i)ᴴ * W i * A i) y)
    (hcover : ∀ x, (∑ i, c i * Q ((H i)ᴴ * W i * H i) x) ≤ κ * L2 x) (x : J → ℝ) :
    (∑ i, β i * L2 ((D i * project ((A i)ᴴ * W i * A i) ((A i)ᴴ * W i * H i)) *ᵥ x))
      ≤ κ * L2 x := by
  apply le_trans _ (hcover x)
  apply Finset.sum_le_sum
  intro i _
  rw [← mulVec_mulVec]
  exact (hd i _).trans (mul_le_mul_of_nonneg_left (stable (hw i) (hm i) (H i) x) (hc i))

end Assembly

section Selective
variable {ι : Type} {I S : ι → Type} [Fintype ι]
variable [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
variable (D : Model ι J I S)

def spliceU (x : J → ℝ) (u : ∀ i, I i → ℝ) (L : Finset ι) (i : ι) :=
  if i ∈ L then recover D x i else u i

def spliceP (x : J → ℝ) (p : ∀ i, S i → ℝ) (L : Finset ι) (i : ι) :=
  if i ∈ L then stress D x i else p i

theorem splice_static {p : ∀ i, S i → ℝ} (hp : staticField D p)
    (x : J → ℝ) (L : Finset ι) : staticField D (spliceP D x p L) := by
  intro i
  unfold spliceP
  split
  · exact balanced D x i
  · exact hp i

theorem remaining (x : J → ℝ) (u : ∀ i, I i → ℝ) (p : ∀ i, S i → ℝ) (L : Finset ι) :
    mismatch D x (spliceU D x u L) (spliceP D x p L) =
      ∑ i, if i ∈ L then 0 else L2 (D.σ i (field D x u i)-p i)/D.α i := by
  unfold mismatch
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ L
  · simp [field,spliceU,spliceP,hi,stress,L2]
  · simp [field,spliceU,spliceP,hi]

def Pass (τ : ℝ) (f x : J → ℝ) (u : ∀ i, I i → ℝ) (p : ∀ i, S i → ℝ) (L : Finset ι) :=
  Good D τ f x (spliceU D x u L) (spliceP D x p L)

theorem pass_iff {p : ∀ i, S i → ℝ} (hp : staticField D p)
    (τ : ℝ) (f x : J → ℝ) (u : ∀ i, I i → ℝ) (L : Finset ι) :
    Pass D τ f x u p L ↔
    (∑ i, if i ∈ L then 0 else L2 (D.σ i (field D x u i)-p i)/D.α i)
      ≤ τ*L2 (residual D f x (spliceP D x p L)) := by
  rw [Pass,Good,remaining,and_iff_right (splice_static D hp x L)]

theorem pass_full {τ : ℝ} (ht : 0 ≤ τ) (f x : J → ℝ) (u : ∀ i, I i → ℝ)
    (p : ∀ i, S i → ℝ) : Pass D τ f x u p Finset.univ := by
  have hu : spliceU D x u Finset.univ = recover D x := by funext i; simp [spliceU]
  have hp : spliceP D x p Finset.univ = stress D x := by funext i; simp [spliceP]
  rw [Pass,hu,hp]
  exact exact_good D ht f x

theorem smallest {τ : ℝ} (ht : 0 ≤ τ) (f x : J → ℝ) (u : ∀ i, I i → ℝ)
    (p : ∀ i, S i → ℝ) :
    ∃ L, Pass D τ f x u p L ∧ ∀ K, Pass D τ f x u p K → L.card ≤ K.card := by
  have hex : ∃ n : ℕ, ∃ L, Pass D τ f x u p L ∧ L.card = n :=
    ⟨_,Finset.univ,pass_full D ht f x u p,rfl⟩
  obtain ⟨L,hL,hc⟩ := Nat.find_spec hex
  exact ⟨L,hL,fun K hK => hc.le.trans (Nat.find_min' hex ⟨K,hK,rfl⟩)⟩

theorem first_repair {τ : ℝ} (ht : 0 ≤ τ) (f x : J → ℝ) (u : ∀ i, I i → ℝ)
    (p : ∀ i, S i → ℝ) (sets : ℕ → Finset ι) {m : ℕ} (hall : sets m = Finset.univ) :
    ∃ n ≤ m, Pass D τ f x u p (sets n) ∧ ∀ k < n, ¬ Pass D τ f x u p (sets k) := by
  have hm : Pass D τ f x u p (sets m) := hall.symm ▸ pass_full D ht f x u p
  have hex : ∃ n, Pass D τ f x u p (sets n) := ⟨m,hm⟩
  exact ⟨Nat.find hex,Nat.find_min' hex hm,Nat.find_spec hex,fun _ hk => Nat.find_min hex hk⟩

theorem selective_stop {τ ω : ℝ} {f z : J → ℝ} (hz : z + response D z = f)
    (ht : 0 ≤ τ) (hw : 0 < ω) (hm : ω*(1+2*D.κ) = 1-4*D.κ*τ)
    (X : ℕ → J → ℝ) (U : ℕ → ∀ i, I i → ℝ) (P : ℕ → ∀ i, S i → ℝ)
    (sets : ℕ → Finset ι) (hg : ∀ n, Pass D τ f (X n) (U n) (P n) (sets n))
    (hr : ∀ n, X (n+1) = X n - ω • residual D f (X n) (spliceP D (X n) (P n) (sets n)))
    {ε : ℝ} (hε : 0 < ε) :
    let V := fun n => spliceU D (X n) (U n) (sets n)
    let Qs := fun n => spliceP D (X n) (P n) (sets n)
    let C := fun n => estimate D f (X n) (V n) (Qs n)
    ∃ n, (∀ j < n, ε^2 < C j) ∧ C n ≤ ε^2 ∧
      totalError D z (X n) (V n) ≤ ε^2 ∧ L2 (X n-z) ≤ ε^2 := by
  intro V Qs C
  exact (certified_history D hz ht hw hm X V Qs hg hr hε).2.2.2

end Selective

end DDM.MortarBounds
```

</details>

<details>
<summary>FreeTrace.lean</summary>

```lean4 FreeTrace
module
public import MortarBounds

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.SecantLaw DDM.NonlinearPorts DDM.TraceAssembly DDM.CoupledGuard
namespace DDM.FreeTrace

variable {ι J : Type} {I S : ι → Type} [Fintype ι] [Fintype J]
variable [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
variable (A : Model ι J I S)
variable {μ ω τ : ℝ}

def Lift (μ : ℝ) : Prop :=
  ∀ e : J → ℝ, ∃ p, staticField A p ∧ force A p = μ • e ∧
    (∑ i, L2 (p i) / A.α i) ≤ μ * L2 e

def Visible (μ : ℝ) : Prop :=
  ∀ x z u b, μ * L2 (x-z) ≤
    ∑ i, A.α i * L2 (field A x u i - field A z b i)

theorem lift_visible (hl : Lift A μ) : Visible A μ := by
  intro x z u b
  obtain ⟨p,hp,hf,hs⟩ := hl (x-z)
  have h0 : staticField A 0 := fun i => mulVec_zero _
  have hw := assemble_work A hp h0 x z u b
  have hz : force A 0 = 0 := by simp [force]
  simp only [hf,hz,sub_zero,dotProduct_smul,smul_eq_mul,Pi.zero_apply] at hw
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    young (x := field A x u i - field A z b i) (y := p i) (A.law i).1)
  rw [← Finset.mul_sum, ← hw, Finset.sum_add_distrib] at ht
  change 2 * (μ * L2 (x-z)) ≤ _ at ht
  linarith only [ht,hs]

theorem strong (hg : Visible A μ) (x z : J → ℝ) :
    μ * L2 (x-z) ≤ (x-z) ⬝ᵥ (response A x-response A z) := by
  apply (hg x z (recover A x) (recover A z)).trans
  unfold response
  rw [assemble_work A (balanced A x) (balanced A z) x z (recover A x) (recover A z)]
  exact Finset.sum_le_sum fun i _ => ((A.law i).2.2 _ _).1

theorem free_law (hg : Visible A μ) (hm : 0 < μ) (hu : μ ≤ A.κ) :
    Law (response A) μ A.κ :=
  ⟨hm, hu, fun x z => ⟨strong A hg x z, sector A x z⟩⟩

theorem solve (hg : Visible A μ) (hm : 0 < μ) (hu : μ ≤ A.κ) (f : J → ℝ) :
    ∃! z, response A z = f :=
  law_solve (free_law A hg hm hu) f

theorem solve_all (hg : Visible A μ) (hm : 0 < μ) (hu : μ ≤ A.κ) (f : J → ℝ) :
    ∃! s : (J → ℝ) × (∀ i, I i → ℝ),
      let p := fun i => A.σ i (field A s.1 s.2 i)
      staticField A p ∧ force A p = f := by
  obtain ⟨z,hz,huq⟩ := solve A hg hm hu f
  refine ⟨(z,recover A z), ⟨balanced A z,hz⟩,?_⟩
  rintro ⟨x,u⟩ ⟨hp,hf⟩
  have he := (exact_iff A x u).mp hp
  subst u
  have h := huq x hf
  exact Prod.ext h (congrArg (recover A) h)

theorem hidden (a : J → ℝ) (b : ∀ i, I i → ℝ) (h : ∀ i, field A a b i = 0)
    (z : J → ℝ) : response A (z+a) = response A z := by
  have he (i : ι) : field A (z+a) (recover A z+b) i = field A z (recover A z) i := by
    calc
      _ = field A z (recover A z) i + field A a b i := by
        simp only [field,WeakReaction.strain,Pi.add_apply,mulVec_add]
        abel
      _ = _ := by rw [h, add_zero]
  have hs : staticField A (fun i => A.σ i (field A (z+a) (recover A z+b) i)) := by
    simp only [he]
    exact balanced A z
  have hr := (exact_iff A (z+a) _).mp hs
  unfold response
  apply congrArg (force A)
  funext i
  rw [stress,← hr,he]
  rfl

theorem nonunique {a : J → ℝ} (ha : a ≠ 0) (b : ∀ i, I i → ℝ)
    (h : ∀ i, field A a b i = 0) (f : J → ℝ) : ¬ ∃! z, response A z = f := by
  rintro ⟨z,hz,hu⟩
  have hn := hu (z+a) ((hidden A a b h z).trans hz)
  exact ha (add_left_cancel (hn.trans (add_zero z).symm))

theorem lost_mode {R : ι → Type} [∀ i, Fintype (R i)]
    (P : ∀ i, Matrix (R i) J ℝ) (T : ∀ i, Matrix (S i) (R i) ℝ)
    (h : ∀ i, A.B i = T i * P i) {a : J → ℝ} (ha : a ≠ 0)
    (hp : ∀ i, P i *ᵥ a = 0) (f : J → ℝ) :
    ¬ ∃! z, response A z = f := by
  apply nonunique A ha 0 _ f
  intro i
  simp [field,WeakReaction.strain,h,← mulVec_mulVec,hp]

def bound (μ : ℝ) (f x : J → ℝ) (u : ∀ i, I i → ℝ) (p : ∀ i, S i → ℝ) :=
  (2/(μ/2) * L2 (force A p-f) + 2*mismatch A x u p)/μ

theorem reliable_free (hg : Visible A μ) (hm : 0 < μ) {z f : J → ℝ}
    (hz : response A z = f) {p : ∀ i, S i → ℝ} (hp : staticField A p)
    (x : J → ℝ) (u : ∀ i, I i → ℝ) :
    L2 (x-z) ≤ bulkError A z x u / μ ∧
    bulkError A z x u / μ ≤ bound A μ f x u p := by
  constructor
  · rw [le_div_iff₀ hm,mul_comm]
    exact hg x z u (recover A z)
  · rw [bound,div_le_div_iff_of_pos_right hm,div_mul_eq_mul_div, mul_div_assoc]
    have h := (gap_estimates A hp x z u).1
    rw [hz] at h
    have he : μ*L2 (x-z) ≤ bulkError A z x u := hg x z u (recover A z)
    linarith only [young (x := x-z) (y := force A p-f) (half_pos hm), h, he]

theorem exact_step (hg : Visible A μ) {z f : J → ℝ} (hz : response A z = f) (x : J → ℝ) :
    L2 (x-A.κ⁻¹ • (response A x-f)-z) ≤ (1-μ/A.κ)*L2 (x-z) := by
  rw [sub_right_comm,← hz,step_square]
  have hk := A.pos
  have hl := mul_le_mul_of_nonneg_left (strong A hg x z) (inv_pos.mpr hk).le
  have hu := mul_le_mul_of_nonneg_left (sector A x z) (sq_nonneg A.κ⁻¹)
  rw [← mul_assoc, show A.κ⁻¹^2 * A.κ = A.κ⁻¹ by field_simp] at hu
  rw [div_eq_mul_inv]
  nlinarith only [hl,hu]

theorem inexact_step (hg : Visible A μ) (hw : 0 < ω)
    (hs : ω + 3*τ/2 ≤ 1/(4*A.κ)) {z f x : J → ℝ} (hz : response A z = f)
    {p : ∀ i, S i → ℝ} {u : ∀ i, I i → ℝ} (hp : staticField A p)
    (ht : mismatch A x u p ≤ τ*L2 (force A p-f)) :
    L2 (x-ω • (force A p-f)-z) ≤ (1-ω*μ/2)*L2 (x-z) := by
  have he : μ*L2 (x-z) ≤ bulkError A z x u := hg x z u (recover A z)
  have hb := he.trans (gap_estimates A hp x z u).1
  have hv := (force_bound A (p-stress A z)).trans
    (mul_le_mul_of_nonneg_left (gap_estimates A hp x z u).2 A.pos.le)
  rw [force_sub] at hv
  change L2 (force A p-response A z) ≤ _ at hv
  rw [hz] at hv hb
  have hk := A.pos
  have hd : 1/(4*A.κ)*L2 (force A p-f) ≤
      (x-z) ⬝ᵥ (force A p-f)+mismatch A x u p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hv]
  have hx : μ/2*L2 (x-z)+ω*L2 (force A p-f) ≤ 2*((x-z) ⬝ᵥ (force A p-f)) := by
    linarith only [hb,ht,(mul_le_mul_of_nonneg_right hs (l2_nn _)).trans hd]
  rw [sub_right_comm,step_square]
  nlinarith only [mul_le_mul_of_nonneg_left hx hw.le]

theorem stopping (hg : Visible A μ) (hm : 0 < μ) (hu : μ ≤ A.κ)
    (hw : 0 < ω) (ht : 0 ≤ τ) (hs : ω+3*τ/2 ≤ 1/(4*A.κ))
    {z f : J → ℝ} (hz : response A z = f)
    (X : ℕ → J → ℝ) (U : ℕ → ∀ i, I i → ℝ) (P : ℕ → ∀ i, S i → ℝ)
    (hp : ∀ n, staticField A (P n))
    (htest : ∀ n, mismatch A (X n) (U n) (P n) ≤ τ*L2 (force A (P n)-f))
    (hr : ∀ n, X (n+1) = X n - ω • (force A (P n)-f))
    {ε : ℝ} (hε : 0 < ε) :
    let E := fun n => L2 (X n-z)
    let C := fun n => bound A μ f (X n) (U n) (P n)
    Filter.Tendsto E Filter.atTop (nhds 0) ∧ Filter.Tendsto C Filter.atTop (nhds 0) ∧
    (∀ n, E n ≤ (1-ω*μ/2)^n * E 0) ∧
    ∃ n, (∀ j < n, ε^2 < C j) ∧ C n ≤ ε^2 ∧
      bulkError A z (X n) (U n)/μ ≤ ε^2 ∧ E n ≤ ε^2 := by
  intro E C
  have hk := A.pos
  have hwr : ω ≤ 1/(4*A.κ) := by linarith
  rw [le_div_iff₀ (by positivity)] at hwr
  have hl : 0 ≤ 1-ω*μ/2 := by nlinarith
  have hh : 1-ω*μ/2 < 1 := by nlinarith
  refine FieldStop.geometric_stop (K := ((2/(μ/2)+2*τ)*(4/ω^2))/μ) hl hh
    (fun _ => l2_nn _) (fun n => reliable_free A hg hm hz (hp n) (X n) (U n)) ?_ hε
  intro n
  let e := X n-z
  let v := force A (P n)-f
  have he : L2 (X n-ω • v-z) ≤ (1-ω*μ/2)*E n :=
    inexact_step A hg hw hs hz (hp n) (htest n)
  constructor
  · unfold E
    rw [hr]
    exact he
  · rw [sub_right_comm] at he
    have hj : L2 (e-ω • v) ≤ L2 e :=
      he.trans (mul_le_of_le_one_left (l2_nn e) hh.le)
    have hv : L2 v ≤ 4/ω^2*L2 e := by
      have H := twice_sum e (e-ω • v)
      rw [sub_sub_cancel,show L2 (ω • v) = ω^2*L2 v by
        simp only [L2,smul_dotProduct,dotProduct_smul,smul_eq_mul];ring] at H
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith only [hj,H]
    unfold C bound E
    conv_rhs => rw [div_mul_eq_mul_div,mul_assoc]
    rw [div_le_div_iff_of_pos_right hm]
    apply le_trans _ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2/(μ/2)+2*τ))
    unfold v
    linarith only [htest n]

end DDM.FreeTrace
```

</details>

<details>
<summary>PatchLoss.lean</summary>

```lean4 PatchLoss
module
public import FreeTrace

@[expose] public section
noncomputable section
open Matrix DDM.TraceAssembly
open scoped Classical
namespace DDM.PatchLoss

def P₂ : Matrix (Fin 2) (Fin 4) ℝ :=
  !![5/9, 2/3, 0, -2/9; -2/9, 0, 2/3, 5/9]

def P₃ : Matrix (Fin 3) (Fin 4) ℝ :=
  !![5/6, 7/18, -5/18, 1/18; -1/9, 11/18, 11/18, -1/9; 1/18, -5/18, 7/18, 5/6]

def M₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1/3, 1/6; 1/6, 1/3]

def M₃ : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/6, 1/12, 0; 1/12, 1/3, 1/12; 0, 1/12, 1/6]

def C₂ : Matrix (Fin 2) (Fin 4) ℝ :=
  !![4/27, 2/9, 1/9, 1/54; 1/54, 1/9, 2/9, 4/27]

def C₃ : Matrix (Fin 3) (Fin 4) ℝ :=
  !![7/54, 25/216, 1/216, 0; 1/27, 23/108, 23/108, 1/27; 0, 1/216, 25/216, 7/54]

def a : Fin 4 → ℝ := ![-6,7,-7,6]

theorem projection₂ : M₂ * P₂ = C₂ ∧ ∀ R : Matrix (Fin 2) (Fin 4) ℝ,
    M₂ * R = C₂ → R = P₂ := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M₂,P₂,C₂,mul_apply,Fin.sum_univ_succ]
  · intro R hr
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![4,-2;-2,4]
    have h : L * M₂ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [L,M₂,mul_apply,Fin.sum_univ_succ,one_apply]
    rw [← Matrix.one_mul R,← h,Matrix.mul_assoc,hr]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L,P₂,C₂,mul_apply,Fin.sum_univ_succ]

theorem projection₃ : M₃ * P₃ = C₃ ∧ ∀ R : Matrix (Fin 3) (Fin 4) ℝ,
    M₃ * R = C₃ → R = P₃ := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M₃,P₃,C₃,mul_apply,Fin.sum_univ_succ]
  · intro R hr
    let L : Matrix (Fin 3) (Fin 3) ℝ := !![7,-2,1;-2,4,-2;1,-2,7]
    have h : L * M₃ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [L,M₃,mul_apply,Fin.sum_univ_succ,one_apply]
    rw [← Matrix.one_mul R,← h,Matrix.mul_assoc,hr]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L,P₃,C₃,mul_apply,Fin.sum_univ_succ]

theorem affine (c d : ℝ) :
    let x : Fin 4 → ℝ := ![c,c+d/3,c+2*d/3,c+d]
    P₂ *ᵥ x = ![c,c+d] ∧ P₃ *ᵥ x = ![c,c+d/2,c+d] := by
  intro x
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [P₂,P₃,x,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem invisible : a ≠ 0 ∧ P₂ *ᵥ a = 0 ∧ P₃ *ᵥ a = 0 := by
  refine ⟨fun h => ?_,?_,?_⟩
  · have hv := congrFun h 0
    norm_num [a] at hv
  · funext i
    fin_cases i <;> norm_num [P₂,a,mulVec,dotProduct,Fin.sum_univ_succ]
  · funext i
    fin_cases i <;> norm_num [P₃,a,mulVec,dotProduct,Fin.sum_univ_succ]

theorem patch_failure {R : Matrix (Fin 2) (Fin 4) ℝ} {S : Matrix (Fin 3) (Fin 4) ℝ}
    (hr : M₂ * R = C₂) (hs : M₃ * S = C₃) :
    (∀ c d : ℝ, let x : Fin 4 → ℝ := ![c,c+d/3,c+2*d/3,c+d]
      R *ᵥ x = ![c,c+d] ∧ S *ᵥ x = ![c,c+d/2,c+d]) ∧
    a ≠ 0 ∧ R *ᵥ a = 0 ∧ S *ᵥ a = 0 := by
  rw [projection₂.2 R hr,projection₃.2 S hs]
  exact ⟨affine,invisible⟩

theorem failure {ι : Type} {I S : ι → Type} [Fintype ι]
    [∀ i, Fintype (I i)] [∀ i, Fintype (S i)]
    (A : Model ι (Fin 4) I S)
    (T : ∀ i, Matrix (S i) (Fin 2) ℝ) (U : ∀ i, Matrix (S i) (Fin 3) ℝ)
    (h : ∀ i, A.B i = T i * P₂ + U i * P₃) (f : Fin 4 → ℝ) :
    ¬ ∃! z, response A z = f := by
  obtain ⟨ha,h₂,h₃⟩ := (patch_failure projection₂.1 projection₃.1).2
  apply FreeTrace.nonunique A ha 0 _ f
  intro i
  simp [field,WeakReaction.strain,h,add_mulVec,← mulVec_mulVec,h₂,h₃]

end DDM.PatchLoss
```

</details>

## Exact computations and figures

<details>
<summary>network.py · integrate P1 traces, solve a nonlinear network and audit</summary>

```python network.py
"""Nonmatching traces, nonlinear spring networks and exact rational stopping tests."""
from pathlib import Path
import json
from sympy import Matrix, Rational as R, eye, zeros, diag

if not __debug__:
    raise RuntimeError("Assertions are required")

def grid(n):
    return tuple(R(i,n-1) for i in range(n))

def shape(t,s):
    v=zeros(len(t),1)
    for i,(a,b) in enumerate(zip(t,t[1:])):
        if a<=s<=b:
            v[i]=(b-s)/(b-a)
            v[i+1]=(s-a)/(b-a)
            return v
    raise ValueError(s)

def mass(target,source):
    # Exact integral of each product on the union of breakpoints.
    knots=sorted(set(target+source))
    C=zeros(len(target),len(source))
    for a,b in zip(knots,knots[1:]):
        L=Matrix.hstack(shape(target,a),shape(target,b))
        Rm=Matrix.hstack(shape(source,a),shape(source,b))
        C+=L*Matrix([[2,1],[1,2]])*Rm.T*((b-a)/6)
    return C

def norm2(y):
    return (y.T*y)[0]

def dot(y,z):
    return (y.T*z)[0]

def positive(A):
    assert A==A.T
    L,d=A.LDLdecomposition(hermitian=False)
    assert A==L*d*L.T and all(a>0 for a in d.diagonal())

def law(e):
    return e.applyfunc(lambda s:s+max(s,0))

def signs(e):
    return tuple(2 if a>0 else 1 for a in e)

def act(K,s):
    return diag(*s)*K

master=grid(3)
knots=[grid(4),(R(0),R(1,5),R(2,5),R(3,4),R(1)),grid(6)]
ntrace=2*len(master)
Ns=mass(master,master)
positive(Ns)
scale=R(1,3)
class Piece:
    def __init__(self,i,t):
        n=len(t)
        self.n=n
        M=mass(t,t)
        C=mass(t,master)
        positive(M)
        # Simpson rows on the union mesh give a second, positive quadrature factorization.
        nodes=sorted(set(master+t))
        q=[(x,c*(b-a)/6) for a,b in zip(nodes,nodes[1:])
           for x,c in [(a,1),((a+b)/2,4),(b,1)]]
        H=Matrix.vstack(*(shape(master,x).T for x,w in q))
        F=Matrix.vstack(*(shape(t,x).T for x,w in q))
        W=diag(*(w for x,w in q))
        assert F.T*W*F==M and F.T*W*H==C and H.T*W*H==Ns
        P=M.inv()*C
        reverse=Ns.inv()*C.T
        loss=H-F*P
        assert Ns-P.T*M*P==loss.T*W*loss
        assert M*P==C and Ns*reverse==P.T*M
        for degree in (0,1):
            a=Matrix([x**degree for x in master])
            b=Matrix([x**degree for x in t])
            assert P*a==b and reverse*b==a
            assert a.T*P.T==b.T
        self.P=P
        left=zeros(n,ntrace)
        right=zeros(n,ntrace)
        wrongL=zeros(ntrace,n)
        wrongR=zeros(ntrace,n)
        if i>0:
            left[:,3*(i-1):3*i]=P
            wrongL[3*(i-1):3*i,:]=reverse
        if i<2:
            right[:,3*i:3*(i+1)]=P
            wrongR[3*i:3*(i+1),:]=reverse
        D=zeros(n-1,n)
        for j in range(n-1):
            D[j,j],D[j,j+1]=-R(1,2),R(1,2)
        self.G=Matrix.vstack(eye(n),-eye(n),D)
        self.B=scale*Matrix.vstack(-left,right,zeros(n-1,ntrace))
        self.bad=scale*Matrix.hstack(-wrongL,wrongR,zeros(ntrace,n-1))
        A=self.G.T*self.G
        positive(A-eye(n))
        positive(4*eye(n)-A)
        self.predict=-A.inv()*self.G.T*self.B
        self.project=eye(self.G.rows)-self.G*A.inv()*self.G.T
        assert self.G.T*self.project==zeros(n,self.G.rows)
        self.laws={}
    def exact(self,x):
        s=(1,)*self.G.rows
        for _ in range(30):
            if s not in self.laws:
                Gt=self.G.T*diag(*s)
                self.laws[s]=-(Gt*self.G).inv()*Gt*self.B
            u=self.laws[s]*x
            k=self.G*u+self.B*x
            if s==signs(k):
                return u,law(k)
            s=signs(k)
        raise ArithmeticError("local active-set limit")

parts=[Piece(i,t) for i,t in enumerate(knots)]
cover=sum((2*a.B.T*a.B for a in parts),zeros(ntrace))
kappa=R(1)
positive(kappa*eye(ntrace)-cover)
tau=R(1,16)
omega=(1-4*kappa*tau)/(1+2*kappa)
rho=1-omega*(1+4*kappa)/(1+2*kappa)
fast=2/(2+kappa)
factor=kappa/(kappa+2)
eps=R(1,10**6)
load=Matrix([2,-1,1,-1,3,-2])

def monolithic(f,bad=False,anchored=True):
    # Unknowns are the six master values followed by all internal unknowns.
    G=diag(*(a.G for a in parts))
    B=Matrix.vstack(*(a.B for a in parts))
    D=Matrix.hstack(*(a.bad for a in parts)) if bad else B.T
    H=Matrix.hstack(B,G)
    test=Matrix.vstack(D,G.T)
    anchor=diag(eye(ntrace),zeros(G.cols)) if anchored else zeros(H.cols)
    rhs=f.col_join(zeros(G.cols,1))
    s=(1,)*G.rows
    for _ in range(30):
        K=anchor+test*act(H,s)
        w=K.inv()*rhs
        e=H*w
        if signs(e)==s:
            if not bad:
                positive(K)
            assert anchor*w+test*law(e)==rhs
            z=w[:ntrace,:]
            offset=ntrace
            states=[]
            for a in parts:
                u=w[offset:offset+a.n,:]
                offset+=a.n
                p=law(a.G*u+a.B*z)
                assert a.G.T*p==zeros(a.n,1)
                states.append((u,p))
            return z,states
        s=signs(e)
    raise ArithmeticError("global active-set limit")

def residual(x,states,f):
    return x+sum((a.B.T*p for a,(u,p) in zip(parts,states)),zeros(ntrace,1))-f

def select(x,policy,anchors,f):
    states=[]
    for a,(b,h) in zip(parts,anchors):
        u=h+a.predict*(x-b)
        p=a.project*law(a.G*u+a.B*x)
        states.append((u,p))
    def inspect():
        gap=[norm2(law(a.G*u+a.B*x)-p) for a,(u,p) in zip(parts,states)]
        v=residual(x,states,f)
        return gap,v
    before,v=inspect()
    g=before
    used=[]
    if policy=="exact":
        states=[a.exact(x) for a in parts]
        used=[0,1,2]
        g,v=inspect()
    elif policy!="unchecked":
        while sum(g)>tau*norm2(v):
            todo=range(3) if policy=="all" else [max(range(3),key=g.__getitem__)]
            for i in todo:
                assert i not in used
                used.append(i)
                states[i]=parts[i].exact(x)
                anchors[i]=(x,states[i][0])
            g,v=inspect()
            assert len(used)<=3
    assert all(a.G.T*p==zeros(a.n,1) for a,(u,p) in zip(parts,states))
    return states,v,sum(g),used

def simulate(policy,f):
    x=zeros(ntrace,1)
    anchors=[(x,zeros(a.n,1)) for a in parts]
    rows=[]
    for _ in range(120):
        states,v,j,used=select(x,policy,anchors,f)
        V=norm2(v)
        rows.append((x,states,v,j,V,used))
        indicator=V if policy=="unchecked" else V+j
        if indicator<=eps**2:
            return rows
        x=x-(fast if policy=="exact" else omega)*v
    raise ArithmeticError("iteration limit")


def scalar(x):
    return float(x)**0.5

def coordinates(col):
    return [float(x) for x in col]

def audit(rows,policy,f,z,truth):
    history=[]
    calls=[0]*3
    for n,(x,states,v,j,V,used) in enumerate(rows):
        e=x-z
        E=norm2(e)
        U=V+j
        bulk,w,S,gap=0,0,0,0
        assert v==residual(x,states,f)
        for i,(a,(u,p),(ue,pe)) in enumerate(zip(parts,states,truth)):
            k=a.G*u+a.B*x
            d=k-(a.G*ue+a.B*z)
            s=p-pe
            delta=law(k)-pe
            assert norm2(d)<=dot(d,delta) and norm2(delta)<=2*dot(d,delta)
            assert dot(d,s)==dot(e,a.B.T*s)
            if i in used:
                calls[i]+=1
                assert p==law(k)
            assert a.G.T*p==zeros(a.n,1)
            bulk+=norm2(d)
            w+=dot(d,s)
            S+=norm2(s)/2
            gap+=norm2(law(k)-p)
        assert j==gap and V==norm2(v)
        assert w==dot(e,v-e) and norm2(v-e)<=kappa*S
        assert bulk<=2*w+j and S<=4*(w+j)
        assert E<=E+bulk<=U
        assert V+(1+4*kappa)*E<=2*(1+2*kappa)*dot(e,v)+4*kappa*j
        last=n==len(rows)-1
        if policy=="unchecked":
            assert bool(V<=eps**2)==last
        else:
            assert bool(U<=eps**2)==last
            assert j<=tau*V
            assert U<=4*(1+tau)*E/omega**2
            if last:
                assert E+bulk<=eps**2
        if not last:
            nxt=rows[n+1][0]
            assert nxt==x-(fast if policy=="exact" else omega)*v
            if policy=="exact":
                assert j==0 and S<=w
                assert norm2(nxt-z)<=factor**2*E
            elif policy!="unchecked":
                assert norm2(nxt-z)<=rho*E
        history.append(dict(n=n,trace=scalar(E),field=scalar(E+bulk),
            bound=scalar(U),residual=scalar(V),gap=scalar(j),calls=used))
    if policy=="unchecked":
        assert E+bulk>eps**2
    return dict(updates=len(rows)-1,calls=calls,x=coordinates(x),steps=history)

def unanchored():
    # A common invisible mode persists despite passing both affine tests.
    hidden=Matrix([-6,7,-7,6])
    affine=12*Matrix(grid(4))-6*Matrix.ones(4,1)
    patches=[dict(x=coordinates(grid(4)),ramp=coordinates(affine),mode=coordinates(hidden))]
    for n in (2,3):
        M=mass(grid(n),grid(n))
        P=M.inv()*mass(grid(n),grid(4))
        assert P*hidden==zeros(n,1)
        assert P*Matrix(grid(4))==Matrix(grid(n))
        assert P*Matrix.ones(4,1)==Matrix.ones(n,1)
        patches.append(dict(x=coordinates(grid(n)),ramp=coordinates(P*affine),mode=coordinates(P*hidden)))
    # Check an equilibrated lifting on the original three strips.
    mu=R(3,40)
    B=Matrix.vstack(*(a.B for a in parts))
    G=diag(*(a.G for a in parts))
    Q=diag(*(a.project for a in parts))
    K=B.T*Q*B
    positive(K-mu*eye(ntrace))
    L=mu*Q*B*K.inv()
    assert G.T*L==zeros(G.cols,ntrace) and B.T*L==mu*eye(ntrace)
    positive(mu*eye(ntrace)-L.T*L)
    records={"patches":patches}
    for key,f in [("forward",load),("reverse",-load)]:
        z,truth=monolithic(f,anchored=False)
        assert truth==[a.exact(z) for a in parts]
        assert residual(z,truth,f)==z
        x=zeros(ntrace,1)
        history=[]
        for n in range(256):
            states=[a.exact(x) for a in parts]
            v=residual(x,states,f)-x
            E=norm2(x-z)
            H=sum(norm2(a.G*(u-b)+a.B*(x-z))
                  for a,(u,p),(b,q) in zip(parts,states,truth))
            cert=4*norm2(v)/mu**2
            assert E<=H/mu<=cert
            history.append([scalar(E),scalar(H/mu),scalar(cert)])
            if cert<=eps**2:
                records[key]=dict(updates=n,history=history,reference=coordinates(z),trace=scalar(E),
                                  scaledBulk=scalar(H/mu),bound=scalar(cert))
                print("unanchored",key,n,scalar(E),scalar(H/mu),scalar(cert))
                break
            y=x-v/kappa
            assert norm2(y-z)<=(1-mu/kappa)*E
            x=y
        else:
            raise ArithmeticError("unanchored limit")
    return records

def main():
    # Two identical scalar ports. Replacing port one makes the old denominator invalid.
    f=R(1,5)
    p1,p2=R(1),R(1,5)
    old=(p1+p2-f)**2
    new=(p2-f)**2
    assert p1**2+p2**2>tau*old and p2**2<=tau*old and p2**2>tau*new
    policies=["exact","unchecked","all","selective"]
    experiments={}
    for f in (load,-load):
        experiments[tuple(f)]={s:simulate(s,f) for s in policies}
    results={}
    for key,f in [("forward",load),("reverse",-load)]:
        z,truth=monolithic(f)
        assert residual(z,truth,f)==zeros(ntrace,1)
        assert truth==[a.exact(z) for a in parts]
        y,wrong=monolithic(f,True)
        defect=residual(y,wrong,f)
        assert y!=z and norm2(defect)>0
        states=experiments[tuple(f)]
        cases={s:audit(states[s],s,f,z,truth) for s in policies}
        results[key]=dict(reference=coordinates(z),wrong=coordinates(y),
            badTrace=scalar(norm2(y-z)/norm2(z)),badResidual=scalar(norm2(defect)/norm2(f)),
            cases=cases)
        print(key,"relative trace and residual of the wrong transfer",
              results[key]["badTrace"],results[key]["badResidual"])
        for s,d in cases.items():
            last=d["steps"][-1]
            print(s,d["updates"],d["calls"],"%.9g %.9g %.9g %.9g"%(
                last["trace"],last["field"],last["bound"],last["residual"]))
    z=monolithic(load)[0]
    reverse=monolithic(-load)[0]
    assert norm2(z+reverse)>0
    results["asymmetry"]=scalar(norm2(z+reverse)/norm2(z))
    results["grids"]=[coordinates(t) for t in knots]
    results["master"]=coordinates(master)
    print("relative load-reversal defect",results["asymmetry"])
    results["unanchored"]=unanchored()
    Path("network.json").write_text(json.dumps(results,indent=2,allow_nan=False)+"\n",encoding="utf8")

if __name__=="__main__":
    main()
```

</details>

<details>
<summary>figures.py · reproduce all three figures</summary>

```python figures.py
"""Plot saved values using the same scale for both load directions and all error histories."""
from pathlib import Path
import json
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import LogFormatterMathtext,NullLocator
import numpy as np

data=json.loads(Path("network.json").read_bytes())
ink,teal,rust,blue,gray="#15354c","#007a69","#b44419","#2b65a1","#8298a8"
mpl.rcParams.update({"font.family":"serif","font.serif":["Times New Roman","Liberation Serif","DejaVu Serif"],
    "mathtext.fontset":"stix","font.size":9,"axes.titlesize":9.5,"axes.linewidth":.65,
    "xtick.labelsize":8.5,"ytick.labelsize":8.5,"svg.hashsalt":"grid-30","svg.fonttype":"path",
    "text.color":ink,"axes.edgecolor":ink,"axes.labelcolor":ink,"xtick.color":ink,"ytick.color":ink})

def finish(fig,name):
    # Keep axes and headings black. Explicitly tagged data labels follow their series.
    for pane in fig.axes:
        pane.tick_params(axis="both", which="both", colors="black")
        for spine in pane.spines.values():
            spine.set_edgecolor("black")
    for text in fig.findobj(mpl.text.Text):
        if (text.get_gid() or "").startswith("data-label-"):
            continue
        if mpl.colors.to_hex(text.get_color()) != "#ffffff":
            text.set_color("black")
    fig.savefig(name+".svg",metadata={"Date":None})
    fig.savefig(name+".png",dpi=600)
    plt.close(fig)

def setup(ax):
    ax.set_axisbelow(True)
    ax.grid(axis="y",lw=.45,color="#c2d0d9",alpha=.68)
    ax.spines[["top","right"]].set_visible(False)
    ax.tick_params(width=.68,length=2.5,pad=3)

def log(ax):
    setup(ax)
    ax.set_yscale("log")
    ax.yaxis.set_major_formatter(LogFormatterMathtext())
    ax.yaxis.set_minor_locator(NullLocator())

fig=plt.figure(figsize=(7.55,5.27),facecolor="white")
top=fig.add_axes([.05,.607,.90,.355])
top.set(xlim=(-.2,9.2),ylim=(-.28,1.69))
top.set_axis_off()
top.text(4.5,1.55,"(a)  Three nonlinear spring networks on two shared traces",ha="center",fontsize=9.5)
for i,t in enumerate(data["grids"]):
    t=np.asarray(t)
    l=3*i+.34
    r=l+2.32
    center=(l+r)/2
    top.text(center,1.19,r"$\Omega_"+str(i+1)+"$   ·   "+str(len(t))+" levels",ha="center",fontsize=9)
    top.plot([l,r],[t,t],color=gray,lw=.77)
    top.plot([center]*len(t),t,"o-",color=teal,ms=4.1,lw=.95)
    for k,x in enumerate([l,r]):
        clamp=(i,k) in [(0,0),(2,1)]
        top.plot([x]*len(t),t,"s-" if clamp else "o-",mfc=ink if clamp else "white",
                 color=ink if clamp else blue,ms=3.6,lw=.73,mew=.88)
for i,x in enumerate([3,6]):
    top.plot([x]*3,data["master"],"D-",mfc=rust,color=rust,lw=1.2,ms=4.4)
    top.text(x,-.17,r"$\Gamma_"+str(i+1)+"$",color=rust,ha="center",va="center",fontsize=9.5)
top.text(.34,-.17,"Fixed",ha="center",va="center",fontsize=8.4)
top.text(8.66,-.17,"Fixed",ha="center",va="center",fontsize=8.4)
for i,key in enumerate(["forward","reverse"]):
    ax=fig.add_axes([.088+i*.49,.209,.379,.32])
    log(ax)
    d=data[key]
    z=np.array(d["reference"])
    ax.set(xlim=(.7,6.3),ylim=(1e-10,1),xticks=range(1,7),yticks=10.**np.arange(-10,1,2))
    ax.set_xticklabels(["0","½","1"]*2)
    ax.axvline(3.5,lw=.65,ls=":",color=gray)
    ax.text(.232,-.225,r"$\Gamma_1$",ha="center",transform=ax.transAxes)
    ax.text(.768,-.225,r"$\Gamma_2$",ha="center",transform=ax.transAxes)
    for v,c,m,ls,label in [(d["wrong"],rust,"s","--","Wrong force map"),
          (d["cases"]["unchecked"]["x"],blue,"o",":","Residual only"),
          (d["cases"]["selective"]["x"],teal,"D","-","Selective repair")]:
        vals=np.abs(np.array(v)-z)
        assert np.all(vals>1e-10)
        for j in range(2):
            ax.plot(np.arange(1,4)+j*3,vals[3*j:3*j+3],color=c,lw=1.05,ls=ls,marker=m,
                mfc=teal if c==teal else "white",ms=4,mew=.85,label=label if j==0 else None)
    ax.set_title(["(b)  Absolute nodal error under $f$","(c)  Absolute nodal error under $-f$"][i],pad=8)
fig.legend(*ax.get_legend_handles_labels(),loc="lower center",bbox_to_anchor=(.5,.012),
           ncol=3,columnspacing=2.3,frameon=False,fontsize=8.8)
finish(fig,"grid")

fig=plt.figure(figsize=(7.55,5.0),facecolor="white")
cases=data["forward"]["cases"]
for i,key in enumerate(["unchecked","selective"]):
    ax=fig.add_axes([.088+.49*i,.527,.378,.39])
    log(ax)
    h=cases[key]["steps"]
    ax.set(xlim=(-1,46),ylim=(1e-7,10),xticks=[0,10,20,30,40,45],
           yticks=10.**np.arange(-6,1,2),xlabel="Completed updates")
    ax.axhspan(1e-7,1e-6,color="#e8f5ee",lw=0)
    ax.axhline(1e-6,ls=(0,(3,2)),lw=.8,color=ink,label="Tolerance")
    for q,c,m,ls,size,label in [("bound",blue,"s","-",4.7,r"Bound $\sqrt{U}$"),
        ("residual",rust,"o","--",3.6,r"Residual $\sqrt{V}$"),("field",teal,"D","-",2.5,r"Full error $\sqrt{W}$")]:
        ax.plot([r[q] for r in h],ls=ls,lw=1.07,c=c,marker=m,ms=size,markevery=3,
                mfc=teal if c==teal else "white",mew=.85,label=label)
    ax.set_title(["(a)  Residual test","(b)  Guard with selective repair"][i],pad=7)
lines,labels=ax.get_legend_handles_labels()
ev=fig.add_axes([.09,.195,.869,.146])
ev.set(xlim=(-1,46),ylim=(.5,3.5),xticks=range(0,46,5),yticks=[1,2,3])
ev.set_yticklabels([r"$\Omega_3$",r"$\Omega_2$",r"$\Omega_1$"])
setup(ev)
ev.set_title("(c)  Exact local solves during selective repair",pad=7)
ev.set_xlabel("Completed updates",labelpad=2)
for i in range(3):
    x=[r["n"] for r in cases["selective"]["steps"] if i in r["calls"]]
    ev.scatter(x,[3-i]*len(x),s=21,c=ink,marker="s",linewidths=0)
fig.legend(lines,labels,loc="lower center",bbox_to_anchor=(.5,.007),ncol=4,frameon=False,
           handletextpad=.55,columnspacing=1.6,fontsize=8.8)
finish(fig,"traces")

fig=plt.figure(figsize=(7.55,5.53),facecolor="white")
free=data["unanchored"]
for i,key in enumerate(["ramp","mode"]):
    ax=fig.add_axes([.088+.49*i,.684,.378,.235])
    setup(ax)
    ax.set(xlim=(-.055,1.055),ylim=(-8.4,8.4),yticks=[-6,-3,0,3,6],
           xticks=[0,1/3,1/2,2/3,1],xlabel="Interface coordinate")
    ax.set_xticklabels(["0","⅓","½","⅔","1"])
    if i==0:
        ax.set_ylabel("Displacement")
    for j,(label,c,m,ls,size) in enumerate([
            ("Shared trace (4 nodes)",rust,"D","-",4.1),
            ("Projection (2 nodes)",ink,"s","--",8.3),
            ("Projection (3 nodes)",teal,"o",":",5.9)]):
        p=free["patches"][j]
        ax.plot(p["x"],p[key],color=c,marker=m,ms=size,mfc=c if j==0 else "none",
                ls=ls,lw=1.15,mew=1.02,label=label)
    ax.set_title(["(a)  Affine displacement","(b)  A common invisible mode"][i],pad=8)
fig.legend(*ax.get_legend_handles_labels(),loc="center",bbox_to_anchor=(.5,.548),
           ncol=3,columnspacing=1.9,frameon=False,fontsize=8.7)
for i,key in enumerate(["forward","reverse"]):
    ax=fig.add_axes([.088+.49*i,.171,.378,.258])
    log(ax)
    h=np.asarray(free[key]["history"])
    ax.set(xlim=(-4,170),ylim=(1e-7,1e3),xticks=[0,40,80,120,160],
           yticks=10.**np.arange(-6,4,2),xlabel="Completed updates")
    ax.axhspan(1e-7,1e-6,color="#e8f5ee",lw=0)
    ax.axhline(1e-6,ls=(0,(3,2)),lw=.8,color=ink,label="Tolerance")
    for j,c,m,ls,size,label in [(2,blue,"s","-",4.2,r"Bound $\sqrt{C}$"),
            (1,rust,"o","--",3.8,r"Strain error $\sqrt{H/\mu}$"),
            (0,teal,"D","-",2.5,r"Trace error $\sqrt{E}$")]:
        ax.plot(h[:,j],ls=ls,lw=1.04,c=c,marker=m,ms=size,markevery=(j*3,15),
                mfc=teal if c==teal else "white",mew=.82,label=label)
    ax.plot(len(h)-1,h[-1,2],"s",color=blue,ms=4)
    ax.annotate(str(len(h)-1),xy=(len(h)-1,h[-1,2]),xytext=(0,15),
                textcoords="offset points",ha="center",color=blue,fontsize=8.4,
                gid=f"data-label-step-{i}")
    ax.set_title(["(c)  No added support under $f$","(d)  No added support under $-f$"][i],pad=8)
fig.legend(*ax.get_legend_handles_labels(),loc="lower center",bbox_to_anchor=(.5,.007),ncol=4,
           frameon=False,handletextpad=.45,columnspacing=1.52,fontsize=8.7)
finish(fig,"visibility")
```

</details>
