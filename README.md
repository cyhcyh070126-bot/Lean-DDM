# Formalizing Schwarz Domain Decomposition in Lean 4

Can two local solves recover the same field as one global finite element solve? How small must an interface update be before we can trust that field?

**Lean-DDM** develops the mathematics of Schwarz iteration, transmission conditions and subspace correction in Lean 4 and Mathlib. We start with a numerical comparison on one mesh. The proofs below explain how the interface controls the error and why a small update can be misleading.

[Full-field comparison](#three-reconstructions-against-one-global-solve) · [Stopping theorem](#a-stopping-rule-that-accounts-for-overlap) · [Proof atlas](#from-classical-sources-to-lean-declarations) · [Verification](Verification/README.md)

## One Poisson problem on a common mesh

Solve $-\Delta u=f$ on $[0,2]\times[0,1]$ with zero Dirichlet data on every side. We choose $f=-\Delta u_{\rm ex}$ from the smooth solution

```math
u_{\rm ex}(x,y)=
\sin(\pi x/2)\big[\sin(\pi y)+0.22\sin(2\pi y)\big]
+0.16\sin(\pi x)\sin(\pi y).
```

![Geometry, full P1 mesh, global FEM solution and elementwise flux magnitude](assets/readme/reference.png)

**Figure 1.** (a) The shaded strip is the overlap. The centerline is the cut for the two nonoverlapping methods. (b) The unpartitioned mesh has 4,096 linear triangles and 1,953 free nodes. (c) A direct solve of the full stiffness system gives $U_h$. (d) The flux magnitude $|\nabla U_h|$ is constant on each triangle.

Each square of side $h=1/32$ has a southwest-to-northeast diagonal. We use nodal quadrature, so an interior load is $h^2f(x_i,y_j)$. The maximum nodal difference between $U_h$ and $u_{\rm ex}$ is about $1.20\times10^{-3}$. The much smaller errors below measure how closely a decomposition reproduces **the same discrete solution**.

## Three reconstructions against one global solve

![Full FEM solution, converged reconstructed field and absolute nodal error for overlapping Schwarz, Dirichlet–Neumann and Robin–Robin](assets/readme/comparison.png)

**Figure 2.** Each row repeats the same global solve at left. The center shows the reconstructed field after $k$ sweeps. The right column interpolates the absolute nodal differences, with **one error scale for all three methods**. The largest discrepancies are near the internal cuts.

| Method | Parameters | First sweep below tolerance | Maximum absolute nodal error |
|---|---|---:|---:|
| Overlapping Schwarz | Width $1/8$ | 24 | 9.27e−9 |
| Dirichlet–Neumann | New-trace weight $1/4$ | 27 | 8.05e−9 |
| Robin–Robin | Impedance $p=2.5$ | 11 | 2.11e−9 |

Every method starts from a zero trace. We report the first completed sweep with $\max_i |U^{(k)}_i-U_{h,i}|\le10^{-8}$. This diagnostic needs the reference solution. The [stopping theorem](#a-stopping-rule-that-accounts-for-overlap) addresses what can be certified from an update alone. Sweep counts depend on the chosen parameters and the excited modes. They do not measure wall time.

### Overlapping Schwarz transfers two Dirichlet traces

Let $a=17/16$ and $b=15/16$. The left solve takes a trace at $a$ and passes its value at $b$ to the right solve. The right solve returns the new trace at $a$.

![Left and right local fields and their weighted reconstruction at sweeps 1, 4 and 24](assets/readme/schwarz.png)

**Figure 3.** Read each column from top to bottom. The dashed lines in the local fields mark the outgoing traces. In the bottom row they bound the strip where we blend the two fields at the nodes.

```math
U^{(k)}=\chi U_L^{(k)}+(1-\chi)U_R^{(k)},\qquad
\chi(x)=\min\!\left(1,\max\!\left(0,\frac{a-x}{a-b}\right)\right).
```

Outside the overlap we use the available field. Inside it the local solutions can still disagree. At sweep 24 the **unblended** maximum local error is $1.30\times10^{-8}$, slightly above the tolerance met by the reconstruction.

### Dirichlet–Neumann reduces the interface imbalance

Cut at $x=1$. Each side receives half the interface load. After eliminating the interior nodes, write the two outward reactions as $D\lambda-g_L$ and $N\lambda-g_R$. Put $S=D+N$ and $g=g_L+g_R$. Balancing the reactions gives $S\lambda=g$.

```math
\lambda_{k+1}=\lambda_k+\omega N^{-1}(g-S\lambda_k).
```

![Reconstructed fields at two updates, the common trace and the signed residual at the interface nodes](assets/readme/transmission.png)

**Figure 4.** (a, b) Both subdomains are solved at the same updated trace to recover one continuous finite element field. (c, d) The interface trace approaches its limit as the imbalance per unit mesh spacing tends to zero. The quantity in (d) is a scaled nodal reaction residual.

For both nonoverlapping methods we recover interior values with the original load. The difference of two such solutions with identical interior loads is a discrete harmonic extension. With $K$ the global free-node stiffness and $\lambda_*$ the reference trace, [Schur energy splitting](DDM/Schur.lean#L38) and [harmonic extension](DDM/Schur.lean#L46) give

```math
(U^{(k)}-U_h)^\top K(U^{(k)}-U_h)
=(\lambda_k-\lambda_*)^\top S(\lambda_k-\lambda_*).
```

### Robin exchange and the decay of individual modes

For sequential Robin exchange set $\tau=ph$. From the current right trace we solve first for a left trace $\ell$, then for the next right trace. We reconstruct both interiors at $\lambda_{k+1}$ for the comparison.

```math
\begin{aligned}
(D+\tau I)\ell &=g+(\tau I-N)\lambda_k,\\
(N+\tau I)\lambda_{k+1} &=g+(\tau I-D)\ell.
\end{aligned}
```

![Modal trace predictions against measured traces, and maximum error in each reconstructed field](assets/readme/rates.png)

**Figure 5.** (a) Lines predict the relative Euclidean trace error from two sine modes. Symbols sample the computed traces, at $x=a$ for overlapping Schwarz and $x=1$ otherwise. (b) Maximum absolute nodal errors of the reconstructions. The dashed line is the comparison tolerance.

The symmetric halves have $D=N$. The chosen D–N weight gives a factor $1/2$ per sweep. A half weight would solve this particular trace in one update. Robin damps the first mode much faster than the second, which explains the two lobes of its final error in Figure 2.

<details>
<summary>Reproduce Figures 1–5 numerically with NumPy and the discrete sine expansion</summary>

The plots use assembled local finite element systems. This independent check exploits the five-point interior stencil on this mesh. For mode $m$, let $\gamma_m=2\operatorname{arsinh}(\sin(m\pi h/2))$ and $s_m=\sinh(\gamma_m)\coth(\gamma_m/h)$. The horizontal amplitude satisfies $v_{i+1}-2\cosh(\gamma_m)v_i+v_{i-1}=0$ for the error. A zero outer value gives a hyperbolic sine profile. Its outgoing nodal reaction at the center cut is $s_m$ times the trace amplitude.

The three full-sweep multipliers are

```math
\left(\frac{\sinh(30\gamma_m)}{\sinh(34\gamma_m)}\right)^2,\qquad
1-2\omega,\qquad
\left(\frac{ph-s_m}{ph+s_m}\right)^2.
```

The snippet recovers the global nodal solution and each reconstructed field. Across all 62 sweeps, the maximum difference between this independent reconstruction and the local numerical solves was below $10^{-12}$. This is a numerical cross-check. The linked Lean results cover the algebraic identities and the hypotheses of the specific theorems. The mesh assembly, plots and floating-point calculations remain outside the proof.

```python
import numpy as np

M = 32
h = 1/M
x = np.arange(2*M + 1)[:, None] * h
y = np.arange(M + 1) * h
U = np.zeros((2*M + 1, M + 1))
for i, j, c in [(1, 1, 1), (1, 2, .22), (2, 1, .16)]:
    r, t = i*np.pi/2, j*np.pi
    eig = 4*(np.sin(h*r/2)**2 + np.sin(h*t/2)**2)/h**2
    U += c*(r*r+t*t)/eig * np.sin(r*x)*np.sin(t*y)

m = np.array([1, 2])
V = np.sin(np.pi*m[:, None]*y)
gamma = 2*np.arcsinh(np.sin(np.pi*m*h/2))
s = np.sinh(gamma)/np.tanh(M*gamma)
A, B = M+2, M-2
q = np.sinh(B*gamma)/np.sinh(A*gamma)
weights = np.clip((A-x/h)/(A-B), 0, 1)
def H(distance, width):
    return np.sinh(distance*gamma/h)/np.sinh(width*gamma)

for name, rate in [('Schwarz', q**2), ('DN', .5+0*m),
                   ('Robin', ((2.5*h-s)/(2.5*h+s))**2)]:
    coeff = 2*h*V @ U[A if name == 'Schwarz' else M]
    for k in range(1, 100):
        if name == 'Schwarz':
            modes = (weights*H(x,A) + (1-weights)*H(2-x,A)*q)
            err = (modes*(coeff*rate**(k-1))) @ V
        else:
            err = (H(np.minimum(x,2-x), M)*(coeff*rate**k)) @ V
        reconstructed = U-err
        if np.max(np.abs(err)) <= 1e-8:
            print(name, k, np.max(np.abs(err)))
            break
```

</details>

## A stopping rule that accounts for overlap

For the Laplace equation on $[0,L]\times[0,H]$, let $0<b<a<L$ and prescribe continuous exterior values that agree at the corners. Start with a continuous trace at $x=a$ compatible with those values. [The rectangle theorem](DDM/Rectangle.lean#L96) constructs the iteration. Here $n=0$ denotes the first pair of solves, while Figure 3 counts completed sweeps from one.

Let $D_n$ be the maximum absolute change between successive incoming traces at $x=a$. Let $E_n$ be the larger of the two uniform field errors. For exact harmonic solves, linear barriers yield the [a posteriori bound](DDM/Stopping.lean#L34)

```math
q=\frac{b(L-a)}{a(L-b)},\qquad
E_{n+k}\le\frac{q^k}{1-q}D_n,\qquad k\ge0.
```

Thus **stop when $D_n\le(1-q)\tau$** to guarantee $E_n\le\tau$. As the overlap shrinks, $q$ approaches one. A fixed tolerance on $D_n$ alone loses its force.

### The first harmonic mode exposes premature stopping

Take $L=2$, $H=\pi$, $a=1+d$, $b=1-d$ and zero exterior values. With initial trace $\sin(my)$ for a positive integer $m$, the exact solution is zero and the two local fields are

```math
\begin{aligned}
r_m&=\frac{\sinh(m(1-d))}{\sinh(m(1+d))},\\
U_n(x,y)&=r_m^{2n}\frac{\sinh(mx)}{\sinh(ma)}\sin(my),\\
V_n(x,y)&=r_m^{2n+1}\frac{\sinh(m(2-x))}{\sinh(ma)}\sin(my).
\end{aligned}
```

Hence $E_n=r_m^{2n}$ and $D_n=(1-r_m^2)E_n$. At $m=1$, $d=10^{-5}$ and $n=5$, the change is **0.000052506** and the error is **0.999737**. [Lean proves the underlying counterexample](DDM/Thin.lean#L89) for every fixed index and every positive tolerance by choosing a sufficiently thin overlap.

[![The field error remains near one as the change vanishes. Three sweep budgets give distinct limits. Seven samples miss a sixth harmonic.](Figures/stopping.png)](Figures/stopping.svg)

**Figure 6.** (a) compares error and change at $n=5$. (b) follows the first mode along $d_j=4^{-j}$. Only the fastest of these three schedules drives the error to zero. (c, d) show the sixth mode at $d=10^{-5}$ and $n=5$. Each circle sits at a zero of the trace. The peaks lie between samples.

### Uniform accuracy requires more than an inverse-overlap budget

Let $0<d_j<1$ tend to zero and bound the initial trace error by one. The [necessary and sufficient condition](DDM/Budget.lean#L88) holds uniformly over all compatible data on the symmetric rectangles of height $\pi$.

```math
\sup_{\text{admissible data}} E_{n_j}(d_j)\longrightarrow0
\quad\Longleftrightarrow\quad n_jd_j\longrightarrow+\infty .
```

The barrier estimate gives sufficiency. One sine mode gives necessity. [Derivation and numerical values](Blueprint/ResearchAudit.md).

### A sampling grid can miss every change

On the grid $y=j\pi/m$, the trace $\sin(my)$ vanishes at **every sample on every sweep**. The data here depend on the grid. For sufficiently thin overlap, two consecutive errors at $y=\pi/(2m)$ can both approach one. [The sampled stopping theorem](DDM/Samples.lean) also gives a remedy. If every point lies within $h_s$ of a sample, $M$ bounds the sampled changes and $K$ independently bounds the Lipschitz constant of the change, then $M+Kh_s\le(1-q)\tau$ suffices.

<details>
<summary>Mesh refinement and overlap width for a second boundary-value problem</summary>

### A separate harmonic benchmark at four overlap widths

Solve $\Delta u=0$ on $[0,L]\times[0,H]$ with continuous boundary values that agree at the corners. Choose $0<b<a<L$. The left subdomain takes a trace at $x=a$ and passes its solution at $x=b$ to the right. The right subdomain returns a new trace at $x=a$. These two solves make one sweep.

The [rectangle theorem](DDM/Rectangle.lean#L96) constructs the iteration for every continuous initial trace compatible with the exterior values at its endpoints. It also gives existence and uniqueness of the global solution. We index the first pair of local fields by $n=0$.

On $[0,2]\times[0,1]$ prescribe $u=xy$ on the outer boundary. The exact harmonic solution is $xy$. Let $a=1+d$ and $b=1-d$. Perturb the incoming trace by two sine modes,

```math
t_0(y)=ay+\sin(\pi y)+0.2\sin(3\pi y).
```

We assemble linear triangular elements on three meshes and solve both Dirichlet problems at every sweep. All three meshes first reach a maximum nodal error of $10^{-8}$ or less at the same sweep counts.

| Overlap width $2d$ | $1/16$ | $1/8$ | $1/4$ | $1/2$ |
|---|---:|---:|---:|---:|
| Completed sweeps $n+1$ | 48 | 25 | 13 | 7 |

[![Two finite element error fields, convergence histories for four widths and the first-mode factor under mesh refinement](Figures/overlap.png)](Figures/overlap.svg)

**Supplementary Figure S1.** (a, b) show the two local error fields after the first sweep at $h=1/64$ and $2d=1/4$ on a common color scale. White dashed lines mark where each solve transfers data. (c) compares the four widths on that mesh. (d) uses the same legend to compare the discrete first-mode factor with its continuum value. Halving $h$ reduces this difference by about four on the meshes tested.

The [solver](Figures/overlap.py) checks every returned trace against an independent discrete sine expansion. The [279 recorded sweeps](Figures/overlap.csv) measure nodal error. The continuum theorem above concerns the entire field.

</details>

## Dirichlet–Neumann relaxation across a material interface

Split an interval at $0<c<L$ with positive coefficients $k_L,k_R$, fixed endpoint values and continuous normalized sources on each side. Enforce continuity of the field and the physical flux. The left solve receives a Dirichlet value. The right solve receives the corresponding flux. Assign weight $\omega$ to the new value.

[Solving the transmission problem](DDM/Layers.lean#L65) gives an exact scalar error recurrence. Both fields [converge uniformly from every start](DDM/Layers.lean#L123) precisely in the range

```math
\mu=\frac{k_L(L-c)}{k_Rc},\qquad
e_{n+1}=[1-\omega(1+\mu)]e_n,\qquad
0<\omega<\frac{2}{1+\mu}.
```

For two equal lengths with $k_L=3k_R$, $\omega=1/2$ produces a two-cycle. At $\omega=1/4$ the interface value is exact after one update. We then reconstruct both fields at that value. When only $0<\mu_-\le\mu\le\mu_+$ is known, [the unique minimax weight](DDM/Contrast.lean) is $2/(2+\mu_-+\mu_+)$.

[![Signed errors for two rods, the minimax relaxation weight, an energy ellipse and the squared norms of successive interface errors](Figures/relaxation.png)](Figures/relaxation.svg)

**Figure 7.** (a) uses interface stiffnesses 3 and 1 from [two rods with seven and five elements](Experiments/check.py). (b) locates the minimax weight at $1/3$ for $1\le\mu\le3$. (c) shows a step into the energy ellipse and out of the Euclidean unit circle. (d) follows both squared norms through eight steps.

### The optimal step can increase Euclidean error

Let $N$ be real symmetric positive definite and $D$ real symmetric positive semidefinite on a finite nonzero interface. For $(N+D)z=f+g$, the error evolves by $Ne_{n+1}=[N-\omega(N+D)]e_n$. Let $\alpha,\beta$ be the minimum and maximum of $x^\top(N+D)x/(x^\top Nx)$ over nonzero $x$.

[The sharp matrix theorem](DDM/SharpDN.lean#L269) gives convergence from every start exactly when $0<\omega<2/\beta$. The optimal weight and the smallest worst-case factor in the $N$ norm are

```math
\omega_*=\frac{2}{\alpha+\beta},\qquad
\rho_*=\frac{\beta-\alpha}{\beta+\alpha}.
```

In the [two-coordinate example](DDM/MetricExample.lean), $N=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)$ and every entry of $D$ equals 4. The optimal weight $1/3$ sends $(1,0)$ to $(2/3,-4/3)$. The squared energy norm drops from $2$ to $8/9$ while the squared Euclidean norm rises from $1$ to $20/9$.

## Subspace geometry determines the Schwarz rate

For closed subspaces $V_1,\ldots,V_s$ of a real Hilbert space $H$, let $P_i$ be the orthogonal projection onto $V_i$. One multiplicative sweep removes these projections in order, giving $T=(I-P_s)\cdots(I-P_1)$.

* [Convergence for every initial error](DDM/Cyclic.lean) holds exactly when the sum of the subspaces is dense in $H$.
* [Uniform contraction](DDM/XZ.lean) holds exactly when the sum equals $H$.

For a nonzero space in the second case, the [Xu–Zikatanov identity](DDM/XZ.lean#L333) gives the exact factor. The [proof](Blueprint/XZ.md) constructs a minimizing splitting.

```math
\|T\|^2=1-\frac{1}{1+c_0},\qquad
c_0=\sup_{\|u\|=1}\min_{\sum_i v_i=u,\ v_i\in V_i}
\sum_i\left\|P_i\sum_{j>i}v_j\right\|^2.
```

### Two fixed spaces admit arbitrarily slow orbits

In a real sequence space with orthonormal pairs $(e_k,f_k)$, take $U$ and $W$ to be the closed spans of $e_k$ and $ke_k+f_k$, respectively. Their sum is dense and proper. For **every** real sequence $a_n\to0$, [one initial vector](DDM/Planes.lean#L85) satisfies both $T^n x\to0$ and $\|T^n x\|>a_n$ for **every** $n\ge0$. The spaces stay fixed. The vector depends on the requested sequence.

[![Two-plane correction geometry, normalized finite mixtures, first-sweep energy loss and decay for four modes](Figures/projections.png)](Figures/projections.svg)

**Figure 8.** (a) shows the correction of $f_2$. (b) uses normalized sums of $f_k/k$ over the first $K$ planes. (c) shows how the loss of squared norm in one sweep tends to zero as the lines approach each other. (d) follows four initial errors $f_k$ identified by the shared legend. These finite curves illustrate the mechanism. The [infinite-dimensional proof](DDM/Slow.lean#L135) constructs a single orbit for all indices.

### A missing direction in a published decomposition

Step 3 of [Theorem 5.7.16, p. 32 (1997)](https://people.orie.cornell.edu/aslewis/publications/97-method.ps) uses a decomposition later challenged by [Bauschke, Deutsch and Hundal, §4](https://arxiv.org/pdf/0710.2387#page=12). They supplied another proof of the rate conclusion.

Our [formal check](DDM/Obstruction.lean#L144) exhibits the missing vector $3u_6+u_5$ in the standard sequence basis. A [second check](DDM/Threshold.lean#L103) shows that the preceding pairwise conditions still allow failure for any prescribed sequence of correlation thresholds below one. The [proof notes](Blueprint/Obstruction.md) spell out the disputed equality and its scope.

## Replacing one finite element solve with a neural operator

**Separate numerical experiment.** The following study changes the load, coefficient and mesh. Split a diffusion problem at $x=1$ on a fixed triangular mesh with seven free interface nodes. A small DeepONet learns the left reaction $Dz$ from 1,536 training traces. Its relative error on 512 held-out traces is 1.656%. We then put the model inside the iteration and evaluate the true FE residual at every step.

[![Reference finite element field, nodal reaction errors, residual histories of four methods and stagnation of direct FE–NO](Figures/learned.png)](Figures/learned.svg)

**Figure 9.** (a) shows the reference field on all 256 triangles. The seven white markers identify the free interface nodes. (b) evaluates the learned reaction at that solution. (c) compares four coupling rules. (d) shows the direct FE–NO update shrinking to machine precision while the true relative residual stays near **1.44%**.

| Coupling | Updates | Final relative residual | Outcome |
|---|---:|---:|---|
| FE–FE | 15 | 4.74e−11 | Reached tolerance |
| Direct FE–NO | 32 | 1.44e−2 | Hit iteration limit |
| Guarded prediction | 15 | 5.57e−11 | 13 exact fallbacks |
| Cached increments | 16 | 2.74e−11 | 8 exact refreshes |

The [training protocol and histories](Experiments/README.md) cover one mesh, load, distribution and seed. The Lean results on [energy decrease](DDM/MatrixEnergy.lean) and [cached corrections](DDM/Refresh.lean) require explicit hypotheses. The trained weights, floating-point implementation and any speedup remain uncertified.

## From classical sources to Lean declarations

<p align="center">
  <img src="Website/atlas.svg" width="720" alt="The Lean-DDM proof atlas groups 643 named declarations by module">
</p>
<p align="center"><em>Each branch follows a module import. Each leaf represents one theorem or definition.</em></p>

[Eight proofs in detail](Verification/ProofPaths.md) · [Interactive explorer](Website/index.html) · [Additional figures and data](Figures/README.md) · [Historical sources](References/Classical.md) · [Build and replay](Verification/README.md)

| Mathematical question | Proofs and derivations |
|---|---|
| How do sequential and parallel sweeps differ? | [Poisson solves](DDM/Poisson.lean) · [Sequential](DDM/Schwarz.lean) · [Parallel](DDM/Parallel.lean) |
| Which data cross a nonoverlapping interface? | [Transmission](DDM/Transmission.lean) · [Dual flux](DDM/Dual.lean) · [Robin](DDM/Robin.lean) · [Sign conventions](DDM/Conventions.lean) |
| How does a decomposition control the error? | [Alternating projections](DDM/VonNeumann.lean) · [Stable splitting](DDM/Stable.lean) · [Several spaces](Blueprint/Many.md) |
| Which approximations preserve convergence? | [Schur elimination](Blueprint/Derivation.md) · [Sensitivity](Blueprint/Sensitivity.md) · [Modal bounds](Blueprint/Extensions.md) · [Multisecant updates](DDM/Multisecant.lean) |

The [inventory](TheoremInventory.json) lists 457 named theorems and 186 definitions across 51 modules. The [classical index](References/ClassicIndex.md) groups 302 theorems and 105 definitions. The [dependency graph](dependency_graph.json) records references in Lean types and proof terms. The [historical bibliography](References/Classical.md) and [citation audit](References/Identifiers.md) track sources separately.

Download [the offline explorer](Website/index.html) and open the file in a browser. Select **Stopping test** to vary the overlap and sweep count. See the [graph conventions](GRAPH_SPEC.md) and [mathematical blueprints](Blueprint/README.md) for the meaning of each link.

## Replaying the proofs and rebuilding the figures

The project pins Lean 4.36.0 and [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With elan and Python installed, run the kernel checks from the repository root.

```sh
python Scripts/verify.py --cache
```

For Figures 6–9 and Supplementary Figure S1, use a Python 3.13 virtual environment. The independent calculation for Figures 1–5 is embedded above. The commands assemble the meshes, check the rational cases, retrain the network and produce PNG and SVG files.

```sh
python -m pip install -r Figures/requirements.txt
python Experiments/check.py --check
python Figures/render.py
```

[Figure formulas and data checks](Figures/README.md) · [Build log](Verification/build.txt) · [Module replay](Verification/replay.txt) · [CI](https://github.com/cyhcyh070126-bot/Lean-DDM/actions) · [Research log](PROGRESS.md)

## Geometries and algorithms still open in Lean-DDM

The continuous geometric proofs cover intervals and rectangles. Schwarz's original disk-and-square geometry, general trace spaces, mesh-independent decompositions, FETI and BDDC remain on the [roadmap](ROADMAP.md). The repository makes no claim of mathematical priority.

The [MIT LAMM project](https://github.com/lamm-mit/multiscale-fracture-lean) inspired the module tree and the separation of mathematical statements from numerical checks. See the [visualization notice](ThirdParty/LAMM/NOTICE). [Lean-PF](https://github.com/dazhizhao/Lean-PF) inspired the pairing of each result with its formula and figure. The scientific figures use Lean-DDM's own models and computations.
