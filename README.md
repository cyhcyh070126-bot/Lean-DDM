# Formalizing Schwarz Domain Decomposition in Lean 4

How do we know that local solves recover the global finite element field? On one Poisson problem we compare three classical methods, change the overlap and loading, then replace one interface reaction with a trained neural operator.

**Lean-DDM** develops the mathematics of Schwarz iteration, transmission conditions and subspace correction in Lean 4 and Mathlib. The proofs specify the assumptions behind convergence and stopping tests. The numerical experiments check what happens on a given mesh when those assumptions or the measured quantities change.

[Full-field comparison](#three-reconstructions-against-one-global-solve) · [Refinement and modes](#when-the-sweep-counts-change) · [Stopping theorem](#a-stopping-rule-that-accounts-for-overlap) · [Matched FE–NO test](#a-learned-reaction-on-the-same-poisson-problem) · [Inexact fields](#what-the-interface-test-can-miss) · [Accept or fall back](#accepting-a-learned-field-or-taking-an-fe-step) · [Sharp rate](#the-exact-rate-with-a-common-subspace) · [Assembled Schur system](#when-local-stiffness-matrices-are-singular) · [Sharp residual bound](#a-sharp-bound-using-the-uncondensed-residuals) · [Local checks](#checking-the-bound-without-forming-a-schur-matrix) · [Four pieces](#four-pieces-and-one-curvature-measurement) · [FETI](#floating-subdomains-and-the-feti-projection) · [BDDC](#bddc-and-feti-dp-at-eigenvalue-one) · [Additional proofs](#replaying-the-additional-proofs) · [Disk and square](#schwarz-on-a-disk-and-a-square) · [Interface losses](#which-interface-losses-detect-a-wrong-field) · [Switching test](#when-stable-robin-steps-become-unstable) · [Transmission proofs](#replaying-the-transmission-proofs) · [Coarse correction](#what-one-coarse-function-changes) · [Many subdomains](#why-more-subdomains-need-a-coarse-solve) · [Five mesh sizes](#global-fem-and-two-reconstructions) · [Inexact XZ](#when-approximate-local-solves-still-contract) · [Mesh and XZ proofs](#replaying-the-mesh-and-inexact-proofs) · [Interface weights](#how-interface-weights-affect-three-solvers) · [Two-square test](#a-two-dimensional-interface-check) · [Weight proofs](#replaying-the-interface-weight-proofs) · [Proof atlas](#from-classical-sources-to-lean-declarations) · [Verification](Verification/README.md)

**Why check the whole exchange?** [Two exact subdomain solves](#two-stable-choices-that-diverge-in-alternation) can satisfy their transmitted conditions at every step and still diverge. The [disk and square](#schwarz-on-a-disk-and-a-square) give a complementary example where geometry alone yields a uniform contraction. Both results include the derivations and [replayable Lean proofs](#replaying-the-transmission-proofs).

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

## When the sweep counts change

Two choices affect the comparison in Figure 2. Refining a grid can shrink the physical overlap. Changing the load can excite a mode that a fixed Robin impedance damps slowly. We vary each in turn.

![Nodal discretization and iteration errors, sweeps under refinement, modal factors and a high-frequency load test](assets/readme/stress.png)

**Figure 6.** (a) With a fixed overlap of $1/8$, halving $h$ reduces the nodal discretization error by about four. The iteration error stays near its prescribed tolerance. (b) A strip two cells wide becomes physically narrower with every refinement. (c) A single Robin impedance gives very different decay factors across vertical modes. (d) The modified problem retains the original mesh, cut, relaxation weight and impedance.

### Holding width fixed in physical units or in cells

Let $M=1/h$. In both columns of sweep counts the stopping test uses the reconstructed field against the full solution **on that mesh**. The first error column instead compares that full solution with the prescribed smooth solution at the nodes.

| $M$ | Maximum nodal discretization error | Sweeps at width $1/8$ | Sweeps at width $2h$ |
|---:|---:|---:|---:|
| 16 | 4.83e−3 | 24 | 24 |
| 32 | 1.20e−3 | 24 | 48 |
| 64 | 3.01e−4 | 24 | 94 |
| 128 | 7.53e−5 | 24 | 188 |

The two columns coincide at $M=16$ because they describe the same cut. At $M=128$ they differ by **164 sweeps**. The 24-sweep result concerns this domain, data and tolerance. It gives no general mesh-independent complexity estimate.

### A small change in the solution reverses the ranking

At $M=32$ add $0.001\sin(\pi x/2)\sin(15\pi y)$ to $u_{\rm ex}$ and recompute $f=-\Delta u_{\rm ex}$. The amplitude 0.001 describes the solution perturbation. The corresponding forcing amplitude is $0.001\pi^2(15^2+1/4)$.

| Sweep count | Original solution | With mode 15 |
|---|---:|---:|
| Overlapping Schwarz | 24 | 24 |
| Dirichlet–Neumann | 27 | 27 |
| Robin–Robin | 11 | **61** |

At $p=2.5$ the Robin factors for modes 1, 2 and 15 are approximately 0.0134, 0.1866 and **0.8242**. The new component decays slowly enough to dominate the last sweeps. The two-mode comparison alone would have missed this dependence.

<details>
<summary>Reproduce the refinement and frequency tests with NumPy</summary>

The expansion below uses the global five-point stencil and the same reconstruction as Figures 1–5. We also assembled the P1 systems independently. At every tested sweep the two computations of the maximum error agreed within $2\times10^{-12}$. This tolerance concerns floating-point agreement between implementations.

```python
import numpy as np

def study(M,w,rough=False):
    h = 1/M
    x = np.arange(2*M+1)[:,None]*h
    y = np.arange(M+1)*h
    exact = np.zeros((2*M+1,M+1))
    U = np.zeros_like(exact)
    terms = [(1,1,1),(1,2,.22),(2,1,.16)]
    if rough:
        terms.append((1,15,.001))
    for i,j,c in terms:
        r,t = i*np.pi/2,j*np.pi
        v = c*np.sin(r*x)*np.sin(t*y)
        exact += v
        U += v*(r*r+t*t)*h**2/(4*(np.sin(h*r/2)**2+np.sin(h*t/2)**2))
    A,B = M+w,M-w
    m = np.array([1,2,15] if rough else [1,2])
    V = np.sin(np.pi*m[:,None]*y)
    gamma = 2*np.arcsinh(np.sin(np.pi*m*h/2))
    s = np.sinh(gamma)/np.tanh(M*gamma)
    def H(d,L):
        return np.sinh(d*gamma)/np.sinh(L*gamma)
    q = H(B,A)
    wt = np.clip((A-x/h)/(2*w),0,1)
    def errors(i):
        phi = (wt*H(x/h,A)+(1-wt)*q*H(2*M-x/h,A) if i==0
               else H(np.minimum(x,2-x)/h,M))
        rate = (q*q,.5+0*m,((2.5*h-s)/(2.5*h+s))**2)[i]
        coeff = 2*h*V @ U[A if i==0 else M]
        out = []
        for k in range(1,400):
            field = (phi*(coeff*rate**(k-(i==0)))) @ V
            out.append(np.max(np.abs(field)))
            if out[-1] <= 1e-8: return np.array(out)
        raise ArithmeticError
    return np.max(abs(U-exact)), [errors(i) for i in range(3)]

for M in [16,32,64,128]:
    eh,a = study(M,M//16)
    _,b = study(M,1)
    print(M, eh, len(a[0]), len(b[0]), a[0][-1], b[0][-1])
for rough in [False,True]:
    print(rough, [len(t) for t in study(32,2,rough)[1]])
```

</details>

## A stopping rule that accounts for overlap

**Continuous theorem.** We now change to exact harmonic subdomain solves. The bound below controls the larger local error. Figures 2–6 measured an error on a reconstructed grid field.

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

**Figure 7.** (a) compares error and change at $n=5$. (b) follows the first mode along $d_j=4^{-j}$. Only the fastest of these three schedules drives the error to zero. (c, d) show the sixth mode at $d=10^{-5}$ and $n=5$. Each circle sits at a zero of the trace. The peaks lie between samples.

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

## A learned reaction on the same Poisson problem

Return to the **original load and the same 4,096 triangles** of Figure 1. We keep the 31 free interface nodes, zero initial trace, exact right solve and $\omega=1/4$. Only the linear part of the left reaction changes. A fixed-grid DeepONet predicts $D\lambda$ while the load term $g_L$ stays exact. All field plots recover both interiors using the FE equations at the computed trace.

![Full reference, reconstruction and absolute error at update 27 for exact, direct learned and guarded reactions](assets/readme/matched.png)

**Figure 8.** We freeze all three methods at update 27, when the FE–FE baseline first reaches the measured field tolerance. The first two columns share a linear scale. The right column uses one logarithmic scale for absolute nodal errors, displayed with a floor of $10^{-10}$. For seed 617 the three maxima are $8.05\times10^{-9}$, $1.33\times10^{-2}$ and $1.04\times10^{-8}$, respectively. The learned model supplies interface reactions only.

### How to check the field without the reference solution

For a common trace $t$, set $r=St-g$. With the interior equations solved exactly, the error relative to the full discrete solution is harmonic in each half and its interface values are $S^{-1}r$. The [block energy identity](DDM/Schur.lean#L46) therefore yields

```math
\|U(t)-U_h\|_K^2=r^\top S^{-1}r.
```

On **this mesh** an interior error is the average of its four neighbors and the outer boundary error is zero. The largest absolute nodal error is attained on the interface. Consequently,

```math
E(t)=\max_i |U_i(t)-U_{h,i}|=\|S^{-1}r\|_\infty
\le \underbrace{\|S^{-1}\|_\infty\|r\|_\infty}_{B(t)}.
```

Here $\|S^{-1}\|_\infty\approx5.910154$. We precompute it as the largest absolute row sum of the inverse of the 31 × 31 interface matrix. A stop at $B(t)\le10^{-8}$ uses the **true FE residual**, without access to $U_h$. The discrete maximum principle is specific to this stencil. A different mesh or an inexact interior solve requires a separate argument. The computed bound uses ordinary floating point. [The supplement derives the comparison principle and an inexact-field bound](#what-the-interface-test-can-miss).

### A small learned update can conceal a persistent residual

For the proposed reaction defect $d=\widehat r_L(t)-Dt$, the direct iteration uses $t^+=t-\omega N^{-1}(r+d)$. A small step controls the sum $r+d$. The defect can cancel the true residual.

We test a second rule against the [Lean acceptance condition](DDM/MatrixEnergy.lean#L141). Use the learned reaction only if

```math
\|d\|_{N^{-1}}\le\tfrac14\|r+d\|_{N^{-1}},
\qquad \|v\|_{N^{-1}}^2=v^\top N^{-1}v.
```

Otherwise, use $d=0$ for that update. Here $D=N$, so $S=2N$. With $\Lambda=2$ and $\eta=\omega=1/4$, the [conditional energy estimate](DDM/MatrixEnergy.lean#L156) gives a squared energy factor at most 0.84. We checked that inequality at every guarded update. The bound also applies after fallback. The proof assumes the stated matrix conditions and the acceptance test at each step.

![Direct update stagnation, the relative defect test, full-field error and the residual upper bound on the same mesh](assets/readme/decisions.png)

**Figure 9.** Seed 617. (a) The relative step approaches machine precision while the true relative residual remains near 5.45%. The normalizers are the Euclidean norms of the reference trace and interface right-hand side, respectively. (b) The first five proposals pass. Every later one triggers an exact correction. (c, d) The measured error and its upper bound use the same vertical scale. The direct trajectory is truncated at update 29 in these two panels.

### Five training runs and two stopping decisions

We train with seeds 617–621. Each fit uses 1,536 independent Gaussian traces, 512 held-out traces and 3,000 Adam updates. The relative test error is a Frobenius norm ratio over the held-out reactions. The cap is 64 interface updates. We log the first measured hit of $E\le10^{-8}$ and keep going until $B\le10^{-8}$ or the cap.

| Seed | Test error | Direct $E$ at 64 | Guarded first $E$ hit | Guarded first $B$ hit | Accepted / fallback |
|---|---:|---:|---:|---:|---:|
| 617 | 2.77% | 0.01331 | 28 | 29 | 5 / 24 |
| 618 | 2.73% | 0.00772 | 27 | 29 | 5 / 24 |
| 619 | 2.72% | 0.00912 | 27 | 29 | 5 / 24 |
| 620 | 2.84% | 0.01280 | 28 | 29 | 5 / 24 |
| 621 | 2.63% | 0.01538 | 28 | 29 | 5 / 24 |

The exact FE–FE baseline reaches the two thresholds at 27 and 28 updates. In all five direct runs an **absolute interface step** below $10^{-8}$ would first stop at update 27, while the maximum field error still lies between 0.0077 and 0.0154. All five guarded runs meet the residual bound at update 29. The guard evaluates the exact reaction to measure the defect. These runs test accuracy and fallback behavior. They establish no speedup or guarantee for other loads, grids or networks.

<details>
<summary>Reproduce the matched experiment and recover the fields in Figures 8–9</summary>

Run from the repository root with the [existing Python dependencies](Figures/requirements.txt). This uses the repository's [forward map and loss gradient](Experiments/trace_operator.py) with a 48-unit branch and 31 trunk channels. The sine basis diagonalizes both half-domain Schur matrices for this grid. The training targets and audit residuals use that exact discrete operator.

In each history a row contains the measured maximum error, the bound, the current trace and the nodal error array with the two fixed horizontal boundaries omitted. Add zero columns to that error and add it to `U` to recover the whole field. We separately checked the extension against assembled finite element solves to absolute tolerance $10^{-12}$. Last digits can vary with the numerical libraries.

```python
from Experiments import trace_operator as net
import numpy as np
from numpy.linalg import norm, solve

M = 32
h = 1/M
n = M-1
j = np.arange(1,M)
F = np.sqrt(2*h)*np.sin(np.pi*h*np.outer(j,j))
gamma = 2*np.arcsinh(np.sin(np.pi*j*h/2))
s = np.sinh(gamma)/np.tanh(M*gamma)
D = (F*s) @ F.T

def fit(seed):
    rng = np.random.default_rng(seed)
    X = rng.normal(size=(1536,n)) @ F.T
    Z = rng.normal(size=(512,n)) @ F.T
    Y = X @ D.T
    P = [rng.normal(0,.08,(n,48)), np.zeros(48),
         rng.normal(0,.15,(48,n)), rng.normal(0,.45,(n,n)), np.zeros(n)]
    avg, var = [[np.zeros_like(p) for p in P] for _ in range(2)]
    for k in range(1,3001):
        i = rng.integers(len(X),size=128)
        grad = net.objective(P,X[i],Y[i],F)[1]
        lr = .007 if k <= 1500 else (.002 if k <= 2600 else .0005)
        for p,m,v,d in zip(P,avg,var,grad):
            m *= .9
            m += .1*d
            v *= .999
            v += .001*d*d
            p -= lr*(m/(1-.9**k))/(np.sqrt(v/(1-.999**k))+1e-8)
    predict = lambda x: net.forward(P,x,F)
    return predict, norm(predict(Z)-Z@D.T)/norm(Z@D.T)

x = np.arange(2*M + 1)[:, None] * h
y = np.arange(M + 1) * h
U = np.zeros((2*M + 1, M + 1))
for i, j, c in [(1, 1, 1), (1, 2, .22), (2, 1, .16)]:
    r, t = i*np.pi/2, j*np.pi
    eig = 4*(np.sin(h*r/2)**2 + np.sin(h*t/2)**2)/h**2
    U += c*(r*r+t*t)/eig * np.sin(r*x)*np.sin(t*y)

z = U[M,1:M]
g = 2*D@z
H = np.sinh(np.minimum(x,2-x)*gamma/h)/np.sinh(M*gamma)
C = norm(solve(2*D,np.eye(n)),np.inf)
def dual(r):
    return np.sqrt(r@solve(D,r))

def run(predict, guard):
    t = np.zeros(n)
    hist, accepted = [], []
    for k in range(65):
        r = 2*D@t-g
        error = (H*((t-z)@F)) @ F.T
        E = np.max(np.abs(error))
        B = C*norm(r,np.inf)
        assert E <= B+1e-13
        hist.append((E,B,t.copy(),error))
        if B <= 1e-8 or k == 64: break
        d = predict(t)-D@t
        take = not guard or dual(d) <= .25*dual(r+d)
        accepted.append(take)
        t -= .25*solve(D,r+d if take else r)
    return hist, sum(accepted)

baseline = run(lambda t: D@t,False)[0]
runs = {}
for seed in range(617,622):
    predict, test = fit(seed)
    direct,_ = run(predict,False)
    safe,count = run(predict,True)
    runs[seed] = (direct,safe,predict)
    first = next(k for k,row in enumerate(safe) if row[0] <= 1e-8)
    print(seed, test, direct[-1][0], first, len(safe)-1, count, safe[-1][0])
```

</details>

<details>
<summary>Separate seven-node experiment with cached corrections</summary>

### A variable-coefficient problem on a coarser grid

**Separate numerical experiment.** The following study changes the load, coefficient and mesh. Split a diffusion problem at $x=1$ on a fixed triangular mesh with seven free interface nodes. A small DeepONet learns the left reaction $Dz$ from 1,536 training traces. Its relative error on 512 held-out traces is 1.656%. We then put the model inside the iteration and evaluate the true FE residual at every step.

[![Reference finite element field, nodal reaction errors, residual histories of four methods and stagnation of direct FE–NO](Figures/learned.png)](Figures/learned.svg)

**Supplementary Figure S2.** (a) shows the reference field on all 256 triangles. The seven white markers identify the free interface nodes. (b) evaluates the learned reaction at that solution. (c) compares four coupling rules. (d) shows the direct FE–NO update shrinking to machine precision while the true relative residual stays near **1.44%**.

| Coupling | Updates | Final relative residual | Outcome |
|---|---:|---:|---|
| FE–FE | 15 | 4.74e−11 | Reached tolerance |
| Direct FE–NO | 32 | 1.44e−2 | Hit iteration limit |
| Guarded prediction | 15 | 5.57e−11 | 13 exact fallbacks |
| Cached increments | 16 | 2.74e−11 | 8 exact refreshes |

The [training protocol and histories](Experiments/README.md) cover one mesh, load, distribution and seed. The Lean results on [energy decrease](DDM/MatrixEnergy.lean) and [cached corrections](DDM/Refresh.lean) require explicit hypotheses. The trained weights, floating-point implementation and any speedup remain uncertified.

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

**Figure 10.** (a) uses interface stiffnesses 3 and 1 from [two rods with seven and five elements](Experiments/check.py). (b) locates the minimax weight at $1/3$ for $1\le\mu\le3$. (c) shows a step into the energy ellipse and out of the Euclidean unit circle. (d) follows both squared norms through eight steps.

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

**Figure 11.** (a) shows the correction of $f_2$. (b) uses normalized sums of $f_k/k$ over the first $K$ planes. (c) shows how the loss of squared norm in one sweep tends to zero as the lines approach each other. (d) follows four initial errors $f_k$ identified by the shared legend. These finite curves illustrate the mechanism. The [infinite-dimensional proof](DDM/Slow.lean#L135) constructs a single orbit for all indices.

### A missing direction in a published decomposition

Step 3 of [Theorem 5.7.16, p. 32 (1997)](https://people.orie.cornell.edu/aslewis/publications/97-method.ps) uses a decomposition later challenged by [Bauschke, Deutsch and Hundal, §4](https://arxiv.org/pdf/0710.2387#page=12). They supplied another proof of the rate conclusion.

Our [formal check](DDM/Obstruction.lean#L144) exhibits the missing vector $3u_6+u_5$ in the standard sequence basis. A [second check](DDM/Threshold.lean#L103) shows that the preceding pairwise conditions still allow failure for any prescribed sequence of correlation thresholds below one. The [proof notes](Blueprint/Obstruction.md) spell out the disputed equality and its scope.

## What the interface test can miss

The current DeepONet predicts a reaction. A model that also supplies the interior field changes what we have to check. Let $K=\begin{pmatrix}A&B\\B^\top&D\end{pmatrix}$ be a real symmetric positive definite stiffness matrix with exact solution $(u,v)$ for load $(f,g)$. Use a conforming trial field $(U,t)$. Define

```math
\begin{aligned}
S&=D-B^\top A^{-1}B, & p&=AU+Bt-f,\\
q&=B^\top U+Dt-g, & r&=q-B^\top A^{-1}p=St-(g-B^\top A^{-1}f).
\end{aligned}
```

The complete energy error is

```math
\boxed{\left\|\binom{U-u}{t-v}\right\|_K^2
=p^\top A^{-1}p+r^\top S^{-1}r.}
```

**Derivation.** Subtraction gives $S(t-v)=r$ and $U-u+A^{-1}B(t-v)=A^{-1}p$. Insert both in the [Schur energy splitting](DDM/Schur.lean#L46) and use symmetry to move to dual energies. With exact interiors, $p=0$ and $q=r$. At the exact trace $t=v$, every wrong interior $U\ne u$ has positive energy error even though $r=0$. This last statement concerns the **condensed** residual. The raw interface row $q$ can still detect an error.

### A stopping test for an inexact field

Suppose $A$ has nonpositive off-diagonal entries, $B\le 0$ entrywise and $A\mathbf1+B\mathbf1\ge0$. Let the measured residual be $\widehat r=r+W x$, with $x$ the error of a predicted quantity and $W$ its linear assembly map. Let $a,s,w$ bound the maximum absolute row sums of $A^{-1}, S^{-1}, W$, respectively. With nonnegative budgets $\|p\|_\infty\le e$, $\|\widehat r\|_\infty\le\rho$ and $\|x\|_\infty\le d$,

```math
\boxed{\max\{\|U-u\|_\infty,\|t-v\|_\infty\}
\le a e+s(\rho+w d).}
```

To see why, take the negative part $z=(-y)_+$ when $Ay\ge0$. The off-diagonal signs give $z^\top A(y+z)\le0$ since $z$ and $y+z$ have disjoint supports. Positive definiteness forces $z=0$. Apply this comparison to the upper and lower constant barriers for $U-u-A^{-1}p$, whose trace is $t-v$. The remaining terms follow by row sums. Compare [Barrenechea, John and Knobloch, Theorem 3.12](https://arxiv.org/pdf/2204.07480#page=12) on monotonicity and the discrete maximum principle. The proof here derives a sufficient matrix condition directly.

For an exact lift and a fresh FE residual, choose the two error budgets $e=d=0$. This recovers the [nodal test above](#how-to-check-the-field-without-the-reference-solution). A test-set average cannot certify $d$ on a new input. If only the raw row is measured, correct it by $B^\top A^{-1}p$ first. A stress-to-force assembly is one possible $W$. No trained stress model, floating-point enclosure, or elasticity maximum principle is assumed verified.

## Accepting a learned field or taking an FE step

Can we make a decision without a bound on the network error? On the fixed mesh, evaluate **both** blocks of the true residual $R(x)=Kx-f$ for a conforming trial field. This requires access to the full FE operator. A sparse matrix application suffices. No subdomain inverse or reference solution enters the decision.

Choose weights $w_i>0$, a damping $a>0$ and $0\le q<1$. Check once that $\sum_j|(I-aK)_{ij}|w_j\le q w_i$ for every row. Define $s(x)=\max_i |R_i(x)|/w_i$. With $0\le\theta<1$ take

```math
x_{n+1}=\begin{cases}
y_n & s(y_n)\le\theta s(x_n),\\
x_n-aR(x_n) & \text{otherwise}.
\end{cases}
```

The proposal $y_n$ may come from a network, a domain decomposition sweep or an accelerated update. The fallback is **one damped FE residual step**. Its residual is $(I-aK)R(x_n)$. The weighted row test therefore gives

```math
s(x_n)\le\max(q,\theta)^n s(x_0),\qquad
\max_i \frac{|x_i-z_i|}{w_i}\le\frac{a}{1-q}s(x),\qquad Kz=f.
```

The second inequality follows by splitting $x-z=(I-aK)(x-z)+aR(x)$ and absorbing the first term. Together these prove convergence to $z$ for any proposal sequence. The theorem concerns the guarded iteration. The bare proposal may diverge. Compare [Heaton et al. (2023), Safe-L2O, Algorithm 2](https://ojs.aaai.org/index.php/AAAI/article/download/25950/25722#page=3) for the residual check and fallback idea. Here the row condition supplies an explicit factor.

### A missed interior error on the common mesh

For the original unscaled five-point stiffness, use $w_{ij}=j(32-j)$ on the free nodes and $a=1/4$. The diagonal is four, so the fallback averages the free neighbors with zero boundary error. The vertical second difference gives $Kw\ge2\mathbf1$. Omitting neighbors at the left and right boundaries only increases this lower bound. Since $w\le256$, the largest weighted row factor is $511/512$. This is a conservative guarantee.

A simpler absolute stopping criterion on this mesh is

```math
\boxed{\|x-z\|_\infty\le128\,\|Kx-f\|_\infty.}
```

For $b=\|Kx-f\|_\infty$, compare both signs of $x-z$ with $bw/2$ using the earlier matrix comparison lemma. This argument uses positive definiteness, nonpositive off-diagonals and the two barrier inequalities. The constant depends on the stiffness scaling and mesh. No analogous constant for an arbitrary elasticity discretization follows.

**Exact-arithmetic check.** For a separate zero-load test on the same 1,953 free nodes, start with one unit error at $(10,16)$. Both the displacement and the raw residual vanish on the cut $i=32$. The true full residual has maximum four. At $\theta=3/4$, the following two trials start from that same field.

| Trial | Decision | New weighted residual divided by the initial one |
|---|---|---:|
| Double the error | Take the FE step | $64/255$ |
| Halve the error | Accept the proposal | $1/2$ |

<details>
<summary>Reproduce all row checks and both decisions with Python fractions</summary>

```python
from fractions import Fraction
nodes = [(i, j) for i in range(1, 64) for j in range(1, 32)]
w = {(i, j): j*(32-j) for i, j in nodes}
rows = {}
for i, j in nodes:
    nbr = [(i-1,j), (i+1,j), (i,j-1), (i,j+1)]
    s = sum(w.get(k, 0) for k in nbr)
    rows[i,j] = 4*w[i,j] - s, Fraction(s, 4*w[i,j])
assert len(rows) == 1953 and min(w.values()) == 31 and max(w.values()) == 256
assert min(v[0] for v in rows.values()) == 2
assert max(v[1] for v in rows.values()) == Fraction(511, 512)
print(len(rows), min(w.values()), max(w.values()), min(v[0] for v in rows.values()),
      max(v[1] for v in rows.values()))

def K(x):
    return {(i,j): 4*x[i,j] - sum(x.get(k, 0) for k in
            [(i-1,j), (i+1,j), (i,j-1), (i,j+1)]) for i,j in nodes}

def size(x):
    return max(Fraction(abs(x[k]), w[k]) for k in nodes)

# Zero load. Neither the interface displacement nor the raw interface row detects this error.
x = {k: int(k == (10,16)) for k in nodes}
r = K(x)
assert all(x[32,j] == r[32,j] == 0 for j in range(1,32))
assert max(map(abs, r.values())) == 4
assert size(r) == Fraction(1,64)
for factor in [2, Fraction(1,2)]:
    y = {k: factor * x[k] for k in nodes}
    accept = size(K(y)) <= Fraction(3,4) * size(r)
    actual = y if accept else {k: x[k] - Fraction(r[k],4) for k in nodes}
    ratio = size(K(actual)) / size(r)
    assert accept == (factor < 1) and ratio <= Fraction(511,512)
    print(factor, accept, ratio)
```

</details>

The finite row enumeration and the two synthetic proposals are Python checks. Lean proves the conditional matrix theorems, including the absolute bound and convergence. These trials do not measure trained-model speed or generalization.

## The exact rate with a common subspace

Let $A,B$ be closed subspaces of a real Hilbert space, $C=A\cap B$, and $P,Q,R$ their orthogonal projections, respectively. Define $c$ as the least nonnegative constant satisfying

```math
|\langle x,y\rangle|\le c\|x\|\|y\|,\quad
x\in A\cap C^\perp,\quad y\in B\cap C^\perp .
```

This is the Friedrichs cosine. The definition also gives $c=0$ if a reduced space vanishes. For every integer $k\ge1$,

```math
\boxed{\|(QP)^k-R\|=c^{2k-1}.}
```

**Why the exponent is odd.** Write $X=P-R$, $Y=Q-R$, $T=YX$, $G=T^*T$. Absorption gives $(QP)^k-R=T^k=T G^{k-1}$. The squared norm is $\|G^{2k-1}\|$. The Lean proof derives the power identity for a symmetric operator from the inner product, submultiplicativity and $\|T^*T\|=\|T\|^2$. Testing on $Xx,YXx$ proves minimality of $\|T\|=c$. No maximizing vector is required.

If $A+B$ is closed, a bounded decomposition with constant $K$ gives $\|u\|\le K\|u-Qu\|$ for $u\in A\cap C^\perp$. Pythagoras yields $c\le K/\sqrt{1+K^2}<1$. Conversely, $(1-c)\|u\|\le\|u+v\|$ for every $v\in B$. The [reduced closed-sum criterion](DDM/ClosedSum.lean) finishes the converse.

For multiplicative Schwarz use the **orthogonal complements** of the two correction spaces. Uniform convergence to the projection onto their common uncorrected directions holds exactly when the sum of the correction spaces is closed. At cosine one, the worst-case norm stays one at every finite sweep even though [every fixed orbit converges](DDM/VonNeumann.lean). If the sum is dense as well as closed, the limit projection vanishes.

The sharp constant goes back to [Kayalar and Weinert (1988)](https://doi.org/10.1007/BF02551235). See [Bauschke, Deutsch and Hundal, §1, including Lemma 1.3](https://arxiv.org/pdf/0710.2387#page=2) for the angle criterion and [Ciaramella and Gander (2018), Part III, Theorem 2.6](https://etna.ricam.oeaw.ac.at/vol.49.2018/pp210-243.dir/pp210-243.pdf#page=11) for closed sums.

## When local stiffness matrices are singular

**Can every subdomain move freely on its own while the assembled problem has a unique solution?** Yes. Three pieces of a clamped bar give a small example. The same bar shows why balanced interface forces alone can miss arbitrarily large field errors. The [sharp residual bound](#a-sharp-bound-using-the-uncondensed-residuals) tells us how to check the two sets of equilibrium equations together.

### From local equilibrium to one interface solve

For each piece $i$, let $R_i$ map a shared trace $x$ to local coordinates. Scatter forces by $R_i^\top$ so that their work is preserved. Interior and trace sizes may differ across pieces. Use real matrices with

```math
K_i=\begin{pmatrix}A_i&B_i\\B_i^\top&D_i\end{pmatrix},
\quad A_i\succ0,\quad K_i\succeq0,\qquad
S_i=D_i-B_i^\top A_i^{-1}B_i,\quad c_i=g_i-B_i^\top A_i^{-1}f_i .
```

Here $f_i,g_i$ are interior and trace loads. For any trial interiors $v_i$ and common trace $y$, the uncondensed equilibrium residuals are

```math
p_i=A_i v_i+B_iR_i y-f_i,\qquad
q=\sum_i R_i^\top(B_i^\top v_i+D_iR_i y-g_i).
```

Solve the first row for $v_i$ while retaining $p_i$. Substitution into the second gives the **corrected** residual

```math
\begin{aligned}
S&=\sum_i R_i^\top S_i R_i,\quad c=\sum_i R_i^\top c_i,\quad H_i=B_iR_i,\\
d(p)&=\sum_i H_i^\top A_i^{-1}p_i,\qquad
\boxed{q-d(p)=Sy-c.}
\end{aligned}
```

Thus $p=0$ and $q=0$ hold exactly when $Sy=c$ and $v_i=A_i^{-1}(f_i-H_i y)$ for every piece. The equivalence only uses $A_i\succ0$. Positivity of the full local blocks enters in the next step.

### Which motions survive assembly?

Minimizing the local quadratic form over the interior gives $S_i\succeq0$. Since $z^\top S z$ is a sum of nonnegative terms, its vanishing forces **each** local energy to vanish. Define $h_i(z)=-A_i^{-1}H_i z$. Then

```math
Sz=0\ \Longleftrightarrow\ \forall i,\ S_iR_i z=0
\ \Longleftrightarrow\ \forall i,\ K_i\binom{h_i(z)}{R_i z}=0.
```

* **Uniqueness.** There is exactly one full equilibrium if and only if the only such $z$ is zero. No individual contribution needs to control the whole trace.
* **Compatibility.** A solution exists if and only if $\sum_i(h_i(z)^\top f_i+(R_i z)^\top g_i)=0$ for every surviving mode $z$. This sum is $z^\top c$. Symmetry gives necessity. For sufficiency, a linear functional separating $c$ from the range of $S$ would produce a kernel vector with nonzero work.
* **All solutions.** Given one solution $(u,x)$, add $((h_i(z))_i,z)$ for any surviving mode. This parametrizes every equilibrium.

With $Q_M(w)=w^\top M w$, define $E^2$ as the sum of the local $K_i$ quadratic forms on $(v_i-u_i,R_i(y-x))$. Completing each square gives

```math
a(p)=\sum_i Q_{A_i^{-1}}(p_i),\qquad
\boxed{E^2=a(p)+Q_S(y-x)=a(p)+w^\top(q-d(p))}
\quad\text{for any }Sw=q-d(p).
```

The last equality uses symmetry and $S(y-x)=q-d(p)$. It is independent of the chosen correction even for singular $S$. In that case the energy cannot detect a surviving mode. For $S\succ0$, the interface term is $Q_{S^{-1}}(q-d(p))$. Evaluating this identity directly can cost another interface solve.

### A sharp bound using the uncondensed residuals

For $S\succ0$, fix any equilibrium and positive numbers $r,s$. Put $C=\sum_i H_i^\top A_i^{-1}H_i$. The following two statements are **equivalent** ([Lean source and replay](#checking-the-assembled-schur-proofs), `sharp_budget`).

```math
\begin{aligned}
&\text{Before solving} && S-rC-sI\succeq0,\\
&\text{For every trial field} && E^2\le (1+1/r)\,a(p)+\|q\|_2^2/s.
\end{aligned}
```

**Why sufficiency holds.** Write $e=y-x$. Using $Se=q-d(p)$, expand the gap between the proposed bound and the error.

```math
\begin{aligned}
(1+1/r)a(p)+\|q\|_2^2/s-E^2
&=\frac{1}{r}\sum_i Q_{A_i^{-1}}(p_i+rH_i e)\\
&\quad+\frac{1}{s}\|q-se\|_2^2+Q_{S-rC-sI}(e).
\end{aligned}
```

**Why necessity holds.** For any $z$, prescribe $p_i=-rH_i z$ and $q=sz$. These are attainable. Solve $Sy=c+q-d(p)$ and take $v_i=A_i^{-1}(p_i+f_i-H_i y)$. Then $Se=(rC+sI)z$. The assumed bound implies $Q_S(e)\le Q_{rC+sI}(z)$. Expanding $0\le Q_S(e-z)$ gives $Q_S(z)\ge Q_{rC+sI}(z)$. A direction violating the matrix inequality therefore constructs an actual failing field.

**Use during a solve.** If proven local bounds $A_i\succeq m_i I$ with $m_i>0$ are available, `online_bound` gives a sufficient test without applying any inverse to a residual. Accept a conforming field to energy tolerance $\varepsilon\ge0$ whenever

```math
(1+1/r)\sum_i\|p_i\|_2^2/m_i+\|q\|_2^2/s\le\varepsilon^2 .
```

A failed sufficient test is inconclusive. The sharp equivalence uses the exact $a(p)$. The matrix condition must be established for the actual stiffness and trace maps. An FE or neural candidate must supply a conforming field, and both residuals must be evaluated with the actual FE rows. A predicted reaction alone cannot run this check. This bounds algebraic error relative to the same discrete problem. It gives no pointwise stress estimate or automatic guarantee for a changing tangent matrix.

### A bar with balanced reactions and an incorrect field

Clamp both ends of six springs of stiffness two. Group consecutive pairs into three pieces. The physical node order is $(0,u,a,v,b,w,0)$. Each piece has one interior node and two trace slots. Its unrestricted stiffness and its restriction of the common trace are

```math
K_i=\begin{pmatrix}4&-2&-2\\-2&2&0\\-2&0&2\end{pmatrix},
\qquad R_1z=(0,a),\ R_2z=(a,b),\ R_3z=(b,0),\quad z=(a,b).
```

Every $K_i$ admits a translation. All three contributions to $S$ have rank one. Their sum has eigenvalues 1 and 3.

```math
S=\begin{pmatrix}2&-1\\-1&2\end{pmatrix},
\quad C=\begin{pmatrix}2&1\\1&2\end{pmatrix},
\quad S-rC-sI\succeq0\ \Longleftrightarrow\ 3r+s\le1 .
```

The symmetric mode gives $1-3r-s$. The antisymmetric mode gives $3-r-s$, larger for $r>0$. For zero load, the exact field vanishes. If all five free values equal $t$, the two interface rows vanish, while $p=(2t,0,2t)$ and $E^2=4t^2$. Lean checks this full family in `hidden_error`.

| Trial $(u,v,w,\ a,b)$ | $(r,s)$ | Raw $q$ | Corrected $q-d(p)$ | $E^2$ | Proposed bound |
|---|---|---|---|---:|---:|
| $(1,1,1,\ 1,1)$ | $(1/4,1/4)$ | $(0,0)$ | $(1,1)$ | 4 | 10 |
| $(5/8,5/4,5/8,\ 1,1)$ | $(1/4,1/4)$ | $(1/4,1/4)$ | $(1,1)$ | 19/8 | 19/8 |
| $(3/4,3/2,3/4,\ 5/4,5/4)$ | $(1/4,1/2)$ | $(1/2,1/2)$ | $(5/4,5/4)$ | 7/2 | **23/8, invalid** |

For $t=3r+s$, choose $(u,v,w)=((t+r)/2,t+r,(t+r)/2)$ and $a=b=t$. The signed margin is $2t(1-t)$. The Lean theorem `spring_budget_iff` proves the exact threshold directly from the five residual rows and the six spring energies, independently of the abstract proof. SymPy performs the assembly check connecting those coordinates to the matrices.

<details>
<summary>Reproduce the exact table, a heterogeneous bar and a free bar in SymPy</summary>

The second bar has stiffnesses $(2,3,5,7,11,13)$ and nonzero interior and trace loads. Independent full assembly and condensation give the trace $(27489,-8020)/40361$, unchanged by rotating the middle piece's trace coordinates and transforming its stiffness consistently. Releasing the ends leaves a translation. The last two rank checks compare work 0 (solvable) and 6 (incompatible).

```python
# Python 3 with SymPy 1.14.0. All checks use exact arithmetic.
from sympy import Matrix, Rational as R, diag, eye, zeros, ones, symbols, factor

def chain(k, fixed=True, rotate=False):
    n = 2 if fixed else 4
    Z = zeros(1, n)
    traces = [eye(n)[i, :] for i in range(n)]
    if fixed:
        traces = [Z] + traces + [Z]
    L = Matrix([[1,-1,0],[1,0,-1]])
    H, S = zeros(3+n), zeros(n)
    for i in range(3):
        K = L.T * diag(*k[2*i:2*i+2]) * L
        T = traces[i].col_join(traces[i+1])
        if rotate and i == 1:
            U = Matrix([[0,-1],[1,0]])
            W = diag(1,U)
            K, T = W*K*W.T, U*T
        assert K.rank() == 2 and K.is_positive_semidefinite
        B = K[:1,1:]
        Si = K[1:,1:] - B.T*B/K[0,0]
        assert Si.rank() == 1 and (T.T*Si*T).rank() == 1
        P = diag(eye(3)[i,:], T)
        H += P.T*K*P
        S += T.T*Si*T
    # Independent reference assembled in physical node order.
    D = eye(7)[:6,:] - eye(7)[1:,:]
    N = D.T*diag(*k)*D
    order = [1,3,5] + ([2,4] if fixed else [0,2,4,6])
    assert H == N.extract(order,order)
    A, B = H[:3,:3], H[:3,3:]
    C = B.T*A.inv()*B
    assert S == H[3:,3:] - C
    return H,A,B,S,C

H,A,B,S,C = chain([2]*6)
assert H.is_positive_definite and S == Matrix([[2,-1],[-1,2]])
r,s = symbols("r s", positive=True)
M = S - r*C - s*eye(2)
for z in [ones(2,1),Matrix([1,-1])]:
    lam = factor((M*z)[0])
    assert M*z == lam*z
    print("slack eigenvalue", lam)

def check(w,r,s):
    F = H*w
    p,q = F[:3,:], F[3:,:]
    a = p.dot(A.inv()*p)
    t = q-B.T*A.inv()*p
    E = w.dot(F)
    assert t == S*w[3:,:] and E == a + t.dot(S.inv()*t)
    U = (1+1/r)*a + q.dot(q)/s
    print("p, q, corrected, E^2, budget", list(p),list(q),list(t),E,U)
    return E,U

r = R(1,4)
assert check(ones(5,1),r,r) == (4,10)
for s,expected in [(r,(R(19,8),R(19,8))), (R(1,2),(R(7,2),R(23,8)))]:
    z = ones(2,1)
    w = H.inv()*((-r*B*z).col_join(s*z))
    assert check(w,r,s) == expected

k = [2,3,5,7,11,13]
G,A,B,S,C = chain(k)
assert chain(k,rotate=True) == (G,A,B,S,C)
f,g = Matrix([3,-1,4]), Matrix([2,-5])
x = S.inv()*(g-B.T*A.inv()*f)
u = A.inv()*(f-B*x)
assert u.col_join(x) == G.inv()*f.col_join(g)
print("heterogeneous trace", list(x))
G,A,B,S,C = chain(k,False)
assert G.rank()==6 and S.rank()==3 and G*ones(7,1)==zeros(7,1)
for g,ok in [(Matrix([-6,0,0,0]),True), (zeros(4,1),False)]:
    b,c = f.col_join(g), g-B.T*A.inv()*f
    assert sum(c)==sum(b)
    assert (G.row_join(b).rank()==6) == (S.row_join(c).rank()==3) == ok
    print("work, solvable",sum(c),ok)
```

</details>

### Checking the bound without forming a Schur matrix

For $r>0$ set $F_i=R_i^\top D_i R_i$. Work with the uncondensed blocks

```math
\begin{gathered}
G_i=\begin{pmatrix}(1+r)A_i&(1+r)H_i\\(1+r)H_i^\top&F_i\end{pmatrix},\\
S-rC\succeq sI\quad\Longleftrightarrow\quad
\sum_i Q_{G_i}\left(\binom{u_i}{z}\right)\ge s\|z\|_2^2\quad\forall u,z .
\end{gathered}
```

Completing the squares leaves $(1+r)\sum_i Q_{A_i}(u_i+A_i^{-1}H_i z)$ above $Q_{S-rC}(z)$. The squares can vanish simultaneously. This proves the equivalence (`sparse_iff`). The following sufficient check avoids applying an inverse.

**Extract shared terms.** Choose a small set of shared linear measurements $Lz$. Remove $L^\top J_i L$ from the trace block of $G_i$, leaving a symmetric matrix $M_i$. Choosing all $J_i=0$ gives the plain row check.

**Check the rows.** Choose any positive scaling vector $h_i$ per piece. For $M=M_i$ and $h=h_i$ compute

```math
b_j=M_{jj}-\sum_{k\ne j}|M_{jk}|\,h_k/h_j .
```

Pairing the two off-diagonal terms gives $Q_M(x)\ge\sum_j b_j x_j^2$ by a weighted square inequality. This uses [scaled diagonal dominance, Boman et al. (2005), Definition 7](https://www.cs.tau.ac.il/research/doron.chen/Pubs/factorwidth.pdf#page=4).

**Assemble.** Require nonnegative interior rows. Sum the trace contributions across pieces, retaining any lower bounds $w_j$ on these sums. Restore the shared energy and verify

```math
\boxed{\operatorname{diag}(w)+L^\top\Big(\sum_i J_i\Big)L\succeq sI.}
```

Summing the row bounds proves `coarse_test`. The final test still lives on the trace. Its diagonal plus low-rank structure can make a short proof possible even when some $w_j$ are negative. Finding good scalings and shared measurements remains problem dependent.

### Four pieces and one curvature measurement

Clamp both ends of eight springs of stiffness two. Group them in pairs with physical node order $(0,u_1,a,u_2,b,u_3,c,u_4,0)$. At zero load, add $(a-2b+c)^2$ to the quadratic energy, counted once in the first piece. This is a discrete model. Fix $r=1/16$.

**Why every plain row check fails.** Keep the diagonal of each $G_i$ and replace its off-diagonals by negative absolute values. All row bounds stay unchanged. At $z=(1,1,1)$ and $u=(1/2,1,1,1/2)$ these comparison matrices give total energy $-21/8$. Thus no positive local scalings can pass even at $s=0$ (`bar_obstruction`).

**Retain the curvature energy.** Extract $L=(1,-2,1)$ with $J_1=1$ and the other shares zero. Use trace scaling $(8,9,8)$ and interior averages $(4,17/2,17/2,4)$. The interior rows give zero and the trace sums give $w=(87/128,-1/72,87/128)$. At $s=43/100$ the final quadratic slack equals

```math
\frac{799}{6400}(a-c)^2+
\frac{(7199(a+c)-12800b)^2}{46073600}
+\frac{799}{7199\cdot1800}b^2 .
```

Hence the row check certifies $s=43/100$. The negative middle entry in $w$ would preclude any positive bound if we dropped the shared energy with this scaling.

**How close is this to optimal?** For every trial field let $p$ collect the four interior rows and $q$ the three raw trace rows. Lean proves the uniform bound below holds for $s>0$ exactly up to $t$.

```math
E^2\le\frac{17}{4}\|p\|_2^2+\frac1s\|q\|_2^2,\qquad
s\le t=\frac{78-\sqrt{5058}}{16}.
```

| Check | Coefficient on squared trace residual |
|---|---:|
| Plain rows on the original blocks | No certificate |
| Restore one shared scalar (`raw_stop`) | $100/43\approx2.325581$ |
| Best possible at this interior weight (`bar_sharp`) | $1/t\approx2.325452$ |

The certified coefficient is within 0.006% of the optimum. For $d=47/8-t$, `bar_identity` completes the squares. At the minimizing interiors, $d$ times the slack in the sparse test at $t$ is

```math
\frac{d(15/8-t)}{2}(a-c)^2+
\left(db-\frac{49}{16}(a+c)\right)^2.
```

It vanishes at $z=(d,49/8,d)$. To saturate the **residual bound**, use that trace with interiors $-(1+r)A^{-1}Bz$, where $A,B$ are the stacked interior and coupling blocks. The next check verifies equality directly.

<details>
<summary>SymPy 1.14.0 · exact spectrum, trial energy and equality case</summary>

For trace $(8,9,8)$ with equilibrium interiors the squared error is 134 and the certified bound is 200. Near-optimal coefficients need not imply a tight bound for every field.

```python
from sympy import Matrix, Rational as R, eye, diag, sqrt, simplify, symbols
T = Matrix([[1,0,0],[1,1,0],[0,1,1],[0,0,1]])
L = Matrix([[1,-2,1]])
A, B, D = 4*eye(4), -2*T, 4*eye(3)+L.T*L
H = A.row_join(B).col_join(B.T.row_join(D))
r, s = R(1,16), R(43,100)
M = D-(1+r)*B.T*A.inv()*B
t = (78-sqrt(5058))/16
assert set(M.eigenvals()) == {t,R(15,8),(78+sqrt(5058))/16}
z = Matrix([8,9,8])
u = -A.inv()*B*z
p, q = A*u+B*z, B.T*u+D*z
v = u.col_join(z)
assert p.is_zero_matrix and v.dot(H*v)==134 and q.dot(q)/s==200
print(t.evalf(),1/s,v.dot(H*v),q.dot(q)/s)
w = diag(R(87,128),-R(1,72),R(87,128))
assert (w + L.T*L - s*eye(3)).is_positive_definite
a,b,c = symbols("a b c")
x = Matrix([a,b,c])
gap = R(799,6400)*(a-c)**2+(7199*(a+c)-12800*b)**2/46073600+R(799,7199*1800)*b**2
assert simplify(x.dot((w+L.T*L-s*eye(3))*x)-gap)==0
d = R(47,8)-t
z = Matrix([d,R(49,8),d])
v = (-(1+r)*A.inv()*B*z).col_join(z)
p,q = (H*v)[:4,:],(H*v)[4:,:]
assert (q-t*z).applyfunc(simplify).is_zero_matrix
assert simplify(v.dot(H*v)-R(17,4)*p.dot(p)-q.dot(q)/t)==0
```

</details>

### Checking the assembled Schur proofs

**Sources and scope.** [Bjørstad and Widlund (1986)](https://epubs.siam.org/doi/10.1137/0723075) study local solves with iteration on the interfaces. [Gosselet and Rey, arXiv version (2012), §2.4.3, equations (13)–(18)](https://arxiv.org/pdf/1208.4209#page=12) give local condensation and kernel transfer. [Equation (31)](https://arxiv.org/pdf/1208.4209#page=16) gives the assembled primal equation. [Boyd and Vandenberghe, Appendix A.5.5](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf#page=664) explain the underlying block factorization and quadratic minimization. [Rey, Gosselet and Rey (2016)](https://arxiv.org/abs/1606.06662) separate algebraic and discretization errors in a different estimation problem.

The extension here replaces the single definite contribution in [Assembly](DDM/Assembly.lean) with an exact common-kernel criterion, then proves both directions of the residual bound and constructs violating fields. The bound can also be understood as a block matrix inequality. We make no priority claim.

**Verification.** The self-contained supplement below imports [DDM.Assembly](DDM/Assembly.lean) and Mathlib. It has **74 named theorems, 40 definitions and one structure**. With generated declarations the audit covers 210 entries. It records 1,065 direct references from types and bodies to declarations in the supplement or project. Only `propext`, `Classical.choice` and `Quot.sound` occur in the axiom reports. This separate replay leaves the core inventory and graph counts unchanged.

Each arrow below goes from a theorem to a declaration used directly in its proof. The replay checks these arrows and exports the complete supplement graph.

```mermaid
flowchart LR
  compatible_iff --> exists_iff --> full_iff --> corrected --> off_equilibrium
  compatible_iff --> work_iff
  unique_iff --> positive_iff --> kernel_iff --> energy_sum
  sharp_budget --> positive_iff
  sharp_budget --> test_of_budget --> realize
  sharp_budget --> budget_of_test --> error_split --> local_split
  online_bound --> budget_of_test
  spring_budget_iff --> witness
  spring_budget_iff --> margin_split
  raw_stop --> scaled_stop --> bar_test --> coarse_test --> glue_rows --> floor_bound
  bar_obstruction --> no_rows --> glue_rows
  bar_sharp --> bar_endpoint --> bar_identity
  bar_endpoint --> sparse_iff --> tilt_split
  coarse_test --> sparse_iff
```

<details>
<summary>Lean 4 source · Substructures.lean</summary>

```lean4 Substructures
module
public import Mathlib.Tactic.FinCases
public import DDM.Assembly
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
open Matrix
namespace DDM.Substructure
open DDM.MatrixEnergy DDM.Schur

section Elimination
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq I]
variable {A : Matrix I I ℝ} {B : Matrix I J ℝ} {D : Matrix J J ℝ}

theorem inner_iff (ha : A.PosDef) (f u : I → ℝ) (v : J → ℝ) :
    A *ᵥ u + B *ᵥ v = f ↔ u = recover A B f v := by
  have hr : A *ᵥ recover A B f v = f - B *ᵥ v := by
    rw [recover, mulVec_mulVec, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp ha.isUnit),
      one_mulVec]
  rw [← eq_sub_iff_add_eq, ← hr]
  exact ha.mulVec_injective.eq_iff

omit [Fintype J] in
theorem schur_psd (ha : A.PosDef) (hk : (fromBlocks A B Bᴴ D).PosSemidef) :
    (S A B D).PosSemidef := by
  let _ := ha.isUnit.invertible
  exact (Matrix.PosDef.fromBlocks₁₁ B D ha).mp hk

theorem local_split (ha : A.PosDef) (B : Matrix I J ℝ) (D : Matrix J J ℝ)
    (u : I → ℝ) (v : J → ℝ) :
    Q (fromBlocks A B Bᴴ D) (Sum.elim u v) =
      Q A (u + (A⁻¹ * B) *ᵥ v) + Q (S A B D) v := by
  let _ := ha.isUnit.invertible
  unfold Q S
  simpa only [star_trivial, dotProduct_mulVec] using
    (Matrix.schur_complement_eq₁₁ B D u v ha.1)

theorem local_zero (ha : A.PosDef) (B : Matrix I J ℝ) (D : Matrix J J ℝ)
    (u : I → ℝ) (v : J → ℝ) :
    (fromBlocks A B Bᴴ D) *ᵥ Sum.elim u v = 0 ↔
      u = -((A⁻¹ * B) *ᵥ v) ∧ S A B D *ᵥ v = 0 := by
  have hi : A *ᵥ u + B *ᵥ v = 0 ↔ u = -((A⁻¹ * B) *ᵥ v) := by
    rw [inner_iff ha]
    rw [recover,zero_sub,mulVec_neg,mulVec_mulVec]
  rw [fromBlocks_mulVec]
  constructor
  · intro he
    have hu := hi.mp (funext fun j => congrFun he (Sum.inl j))
    have hv : Bᴴ *ᵥ u + D *ᵥ v = 0 := funext fun j => congrFun he (Sum.inr j)
    rw [hu,mulVec_neg,neg_add_eq_sub] at hv
    exact ⟨hu, by simpa only [S,sub_mulVec,mulVec_mulVec,Matrix.mul_assoc] using hv⟩
  · rintro ⟨hu,hv⟩
    funext j
    cases j with
    | inl j => exact congrFun (hi.mpr hu) j
    | inr j =>
      have ht : Bᴴ *ᵥ u + D *ᵥ v = 0 := by
        rw [hu,mulVec_neg,neg_add_eq_sub]
        simpa only [S,sub_mulVec,mulVec_mulVec,Matrix.mul_assoc] using hv
      exact congrFun ht j

theorem off_equilibrium (ha : A.PosDef) (B : Matrix I J ℝ) (D : Matrix J J ℝ)
    (u f : I → ℝ) (v g : J → ℝ) :
    Bᴴ *ᵥ u + D *ᵥ v - g =
    (S A B D *ᵥ v - rhs A B f g) + Bᴴ *ᵥ (A⁻¹ *ᵥ (A *ᵥ u + B *ᵥ v - f)) := by
  rw [S,rhs,sub_mulVec,mulVec_sub,mulVec_add,mulVec_mulVec u,
    A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp ha.isUnit),one_mulVec,
    mulVec_sub,mulVec_add]
  simp only [mulVec_mulVec,Matrix.mul_assoc]
  abel

end Elimination

section QuadraticForms
variable {V J : Type} [Fintype V] [Fintype J] {M : Matrix V V ℝ}

theorem scatter (R : Matrix J V ℝ) (x : V → ℝ) (y : J → ℝ) :
    x ⬝ᵥ (Rᴴ *ᵥ y) = (R *ᵥ x) ⬝ᵥ y := by
  rw [conjTranspose_eq_transpose_of_trivial,dotProduct_transpose_mulVec,dotProduct_comm]

theorem q_zero (h : M.PosSemidef) (x : V → ℝ) : Q M x = 0 ↔ M *ᵥ x = 0 := by
  simpa only [Q,star_trivial] using h.dotProduct_mulVec_zero_iff (x := x)

theorem work_iff (h : M.PosSemidef) (b : V → ℝ) :
    (∃ x, M *ᵥ x = b) ↔ ∀ z, M *ᵥ z = 0 → z ⬝ᵥ b = 0 := by
  classical
  constructor
  · rintro ⟨x,rfl⟩ z hz
    have ht : Mᵀ = M := by simpa using h.1.eq
    simpa only [ht,hz,dotProduct_zero] using dotProduct_transpose_mulVec M z x
  · intro hw
    by_contra hn
    have nb : b ∉ LinearMap.range M.mulVecLin := hn
    obtain ⟨f,hfb,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem nb inferInstance
    let z : V → ℝ := fun i => f (Pi.single i 1)
    have rep (v : V → ℝ) : f v = z ⬝ᵥ v := by
      have hex : ∑ i, v i • (Pi.single i 1 : V → ℝ) = v := by
        funext j
        simp [Finset.sum_apply,Pi.single_apply]
      calc
        f v = f (∑ i, v i • (Pi.single i 1 : V → ℝ)) := congrArg f hex.symm
        _ = z ⬝ᵥ v := by simp [map_sum,dotProduct,z,mul_comm]
    have hmem : f (M *ᵥ z) ∈ (LinearMap.range M.mulVecLin).map f := ⟨_,⟨z,rfl⟩,rfl⟩
    rw [hf,Submodule.mem_bot,rep] at hmem
    exact hfb ((rep b).trans (hw z ((q_zero h z).mp hmem)))

theorem definite_iff (h : M.PosSemidef) :
    M.PosDef ↔ ∀ z, M *ᵥ z = 0 → z = 0 := by
  classical
  constructor
  · intro hd z hz
    exact hd.mulVec_injective (hz.trans (mulVec_zero M).symm)
  · intro hk
    refine PosDef.of_dotProduct_mulVec_pos h.1 ?_
    intro z hn
    rw [star_trivial]
    exact lt_of_le_of_ne (nonneg h z) (fun he => hn (hk z ((q_zero h z).mp he.symm)))

theorem inverse_work [DecidableEq V] (h : M.PosDef) (p : V → ℝ) :
    Q M (M⁻¹ *ᵥ p) = Q M⁻¹ p := by
  rw [Q,Q,mulVec_mulVec,M.mul_nonsing_inv (M.isUnit_iff_isUnit_det.mp h.isUnit),
    one_mulVec,dotProduct_comm]

theorem square_gap (h : M.PosDef) {t : ℝ} (ht : 0 < t) (a b : V → ℝ) :
    2 * (b ⬝ᵥ (M *ᵥ a)) =
    t⁻¹ * Q M a + t * Q M b - t⁻¹ * Q M (a - t • b) := by
  rw [expand h]
  apply mul_left_cancel₀ ht.ne'
  rw [mul_sub,mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne',
      ← mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne']
  ring

theorem weighted_pair (h : M.PosDef) {t : ℝ} (ht : 0 < t) (a b : V → ℝ) :
    2 * (b ⬝ᵥ (M *ᵥ a)) ≤ t⁻¹ * Q M a + t * Q M b := by
  rw [square_gap h ht]
  exact sub_le_self _ (mul_nonneg (inv_pos.mpr ht).le (nonneg h.posSemidef _))

theorem squared_pair {t : ℝ} (ht : 0 < t) (a b : V → ℝ) :
    2 * (b ⬝ᵥ a) ≤ t⁻¹ * (a ⬝ᵥ a) + t * (b ⬝ᵥ b) := by
  classical
  simpa only [Q,one_mulVec] using
    weighted_pair (M := (1 : Matrix V V ℝ)) PosDef.one ht a b

theorem neg_pair (h : M.PosDef) {t : ℝ} (ht : 0 < t) (a b : V → ℝ) :
    -(2 * (b ⬝ᵥ (M *ᵥ a))) ≤ t⁻¹ * Q M a + t * Q M b := by
  simpa only [Q,neg_dotProduct,mulVec_neg,dotProduct_neg,neg_neg,mul_neg] using
    weighted_pair h ht a (-b)

theorem saturated (h : M.PosDef) {t : ℝ} (ht : 0 < t) (a : V → ℝ) :
    -(2 * (a ⬝ᵥ (M *ᵥ ((-t) • a)))) =
    t⁻¹ * Q M ((-t) • a) + t * Q M a := by
  have he := square_gap h ht ((-t) • a) (-a)
  rw [smul_neg,neg_smul,sub_self] at he
  simpa only [Q,neg_smul,neg_dotProduct,mulVec_neg,dotProduct_neg,neg_neg,mul_neg,
    zero_dotProduct,mul_zero,sub_zero] using he

theorem sat_sq {t : ℝ} (ht : 0 < t) (b : V → ℝ) :
    2 * (b ⬝ᵥ (t • b)) = t⁻¹ * ((t • b) ⬝ᵥ (t • b)) + t * (b ⬝ᵥ b) := by
  classical
  have he := square_gap (M := (1 : Matrix V V ℝ)) PosDef.one ht (t • b) b
  rw [sub_self] at he
  simpa only [Q,one_mulVec,zero_dotProduct,mul_zero,sub_zero] using he

end QuadraticForms

structure Piece (I J V : Type) where
  A : Matrix I I ℝ
  B : Matrix I J ℝ
  D : Matrix J J ℝ
  R : Matrix J V ℝ
  f : I → ℝ
  g : J → ℝ

variable {T V : Type} {I J : T → Type}
variable [Fintype T] [Fintype V] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
variable [∀ i, DecidableEq (I i)]
variable (P : ∀ i, Piece (I i) (J i) V)

def Interior := ∀ i, (P i).A.PosDef

def Stable := ∀ i, (fromBlocks (P i).A (P i).B (P i).Bᴴ (P i).D).PosSemidef

def block (i : T) := S (P i).A (P i).B (P i).D

def assembled := ∑ i, (P i).Rᴴ * block P i * (P i).R

def load := ∑ i, (P i).Rᴴ *ᵥ rhs (P i).A (P i).B (P i).f (P i).g

def liftField (x : V → ℝ) (i : T) :=
  recover (P i).A (P i).B (P i).f ((P i).R *ᵥ x)

def bulk (u : ∀ i, I i → ℝ) (x : V → ℝ) (i : T) :=
  (P i).A *ᵥ u i + (P i).B *ᵥ ((P i).R *ᵥ x) - (P i).f

def reaction (u : ∀ i, I i → ℝ) (x : V → ℝ) :=
  ∑ i, (P i).Rᴴ *ᵥ ((P i).Bᴴ *ᵥ u i + (P i).D *ᵥ ((P i).R *ᵥ x) - (P i).g)

def defect (u : ∀ i, I i → ℝ) (x : V → ℝ) :=
  ∑ i, (P i).Rᴴ *ᵥ ((P i).Bᴴ *ᵥ ((P i).A⁻¹ *ᵥ bulk P u x i))

def Full (u : ∀ i, I i → ℝ) (x : V → ℝ) :=
  bulk P u x = 0 ∧ reaction P u x = 0

def Reduced (x : V → ℝ) := assembled P *ᵥ x = load P

theorem corrected (ha : Interior P) (u : ∀ i, I i → ℝ) (x : V → ℝ) :
    reaction P u x - defect P u x = assembled P *ᵥ x - load P := by
  rw [reaction,defect,assembled,load,sum_mulVec,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bulk
  rw [off_equilibrium (ha i) _ _ _ (P i).f,mulVec_add,add_sub_cancel_right,mulVec_sub]
  simp only [block,mulVec_mulVec,Matrix.mul_assoc]

omit [Fintype T] in
theorem recover_iff (ha : Interior P) (u : ∀ i, I i → ℝ) (x : V → ℝ) :
    bulk P u x = 0 ↔ u = liftField P x := by
  rw [funext_iff,funext_iff (f := u)]
  exact forall_congr' fun i => sub_eq_zero.trans (inner_iff (ha i) _ _ _)

theorem full_iff (ha : Interior P) (u : ∀ i, I i → ℝ) (x : V → ℝ) :
    Full P u x ↔ u = liftField P x ∧ Reduced P x := by
  rw [Full,← recover_iff P ha,Reduced]
  conv_rhs => rhs; rw [← sub_eq_zero,← corrected P ha u x]
  refine and_congr_right fun h => ?_
  have hz : defect P u x = 0 := by simp [defect,h]
  rw [hz,sub_zero]

theorem exists_iff (ha : Interior P) :
    (∃ u x, Full P u x) ↔ ∃ x, Reduced P x := by
  constructor
  · rintro ⟨u,x,h⟩
    exact ⟨x,((full_iff P ha u x).mp h).2⟩
  · rintro ⟨x,h⟩
    exact ⟨_,x,(full_iff P ha _ x).mpr ⟨rfl,h⟩⟩

def Mode (z : V → ℝ) := ∀ i, block P i *ᵥ ((P i).R *ᵥ z) = 0

def Fixed := ∀ z, Mode P z → z = 0

def extension (z : V → ℝ) (i : T) := -(((P i).A⁻¹ * (P i).B) *ᵥ ((P i).R *ᵥ z))

omit [Fintype T] in
theorem mode_iff (ha : Interior P) (z : V → ℝ) :
    Mode P z ↔ ∀ i, fromBlocks (P i).A (P i).B (P i).Bᴴ (P i).D *ᵥ
      Sum.elim (extension P z i) ((P i).R *ᵥ z) = 0 := by
  refine forall_congr' fun i => ?_
  rw [local_zero (ha i),extension,and_iff_right rfl]
  rfl

omit [Fintype V] in
theorem assembled_psd (ha : Interior P) (hk : Stable P) : (assembled P).PosSemidef :=
  posSemidef_sum _ fun i _ => (schur_psd (ha i) (hk i)).conjTranspose_mul_mul_same (P i).R

theorem energy_sum (x : V → ℝ) :
    Q (assembled P) x = ∑ i, Q (block P i) ((P i).R *ᵥ x) := by
  rw [Q,assembled,sum_mulVec,dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mulVec_mulVec,← mulVec_mulVec,scatter]
  rfl

theorem kernel_iff (ha : Interior P) (hk : Stable P) (z : V → ℝ) :
    assembled P *ᵥ z = 0 ↔ Mode P z := by
  rw [← q_zero (assembled_psd P ha hk),energy_sum]
  have hp (i : T) : (block P i).PosSemidef := schur_psd (ha i) (hk i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg (hp i) _)]
  simp only [Finset.mem_univ,forall_const,Mode,q_zero (hp _)]

theorem positive_iff (ha : Interior P) (hk : Stable P) :
    (assembled P).PosDef ↔ Fixed P := by
  simp only [definite_iff (assembled_psd P ha hk),kernel_iff P ha hk,Fixed]

theorem difference (ha : Interior P) (hk : Stable P) {x : V → ℝ}
    (h : Reduced P x) (y : V → ℝ) : Reduced P y ↔ Mode P (y - x) := by
  rw [Reduced,← kernel_iff P ha hk,mulVec_sub,sub_eq_zero,show assembled P *ᵥ x = _ from h]

omit [Fintype T] in
theorem piece_work (ha : Interior P) (z : V → ℝ) (i : T) :
    ((P i).R *ᵥ z) ⬝ᵥ rhs (P i).A (P i).B (P i).f (P i).g =
    extension P z i ⬝ᵥ (P i).f + ((P i).R *ᵥ z) ⬝ᵥ (P i).g := by
  rw [rhs,dotProduct_sub,scatter,cross (ha i).inv,extension,neg_dotProduct,
    ← mulVec_mulVec,dotProduct_comm (P i).f,neg_add_eq_sub]

theorem load_work (ha : Interior P) (z : V → ℝ) :
    z ⬝ᵥ load P = ∑ i, (extension P z i ⬝ᵥ (P i).f + ((P i).R *ᵥ z) ⬝ᵥ (P i).g) := by
  rw [load,dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => (scatter _ _ _).trans (piece_work P ha z i)

theorem compatible_iff (ha : Interior P) (hk : Stable P) :
    (∃ u x, Full P u x) ↔ ∀ z, Mode P z →
      (∑ i, (extension P z i ⬝ᵥ (P i).f + ((P i).R *ᵥ z) ⬝ᵥ (P i).g)) = 0 := by
  rw [exists_iff P ha]
  unfold Reduced
  rw [work_iff (assembled_psd P ha hk)]
  simp only [kernel_iff P ha hk,load_work P ha]

theorem all_solutions (ha : Interior P) (hk : Stable P) {u : ∀ i, I i → ℝ} {x : V → ℝ}
    (h : Full P u x) (v : ∀ i, I i → ℝ) (y : V → ℝ) :
    Full P v y ↔ v - u = extension P (y - x) ∧ Mode P (y - x) := by
  obtain ⟨hu,hx⟩ := (full_iff P ha u x).mp h
  have hs : liftField P y - liftField P x = extension P (y - x) := by
    funext i
    simp only [Pi.sub_apply,liftField,recover,extension,mulVec_sub,mulVec_mulVec,Matrix.mul_assoc]
    abel
  rw [full_iff P ha,difference P ha hk hx,hu,← hs,sub_left_inj]

theorem unique_iff (ha : Interior P) (hk : Stable P) :
    (∃! w : (∀ i, I i → ℝ) × (V → ℝ), Full P w.1 w.2) ↔ Fixed P := by
  classical
  constructor
  · rintro ⟨⟨u,x⟩,h,hu⟩ z hz
    have hx := ((full_iff P ha u x).mp h).2
    have hs : Reduced P (z + x) := (difference P ha hk hx _).mpr (by simpa using hz)
    have he : (liftField P (z + x), z + x) = (u,x) :=
      hu _ ((full_iff P ha _ _).mpr ⟨rfl,hs⟩)
    exact add_right_cancel (show z + x = 0 + x by rw [zero_add]; exact congrArg Prod.snd he)
  · intro hf
    have hp := (positive_iff P ha hk).mpr hf
    let x := (assembled P)⁻¹ *ᵥ load P
    have hx : Reduced P x := by
      unfold Reduced x
      rw [mulVec_mulVec,
        (assembled P).mul_nonsing_inv ((assembled P).isUnit_iff_isUnit_det.mp hp.isUnit),
        one_mulVec]
    refine ⟨(liftField P x,x),(full_iff P ha _ _).mpr ⟨rfl,hx⟩,?_⟩
    rintro ⟨v,y⟩ h
    obtain ⟨hv,hy⟩ := (full_iff P ha v y).mp h
    have he : y = x := sub_eq_zero.mp (hf _ ((difference P ha hk hx y).mp hy))
    exact Prod.ext (hv.trans (congrArg (liftField P) he)) he

def fieldEnergy (u : ∀ i, I i → ℝ) (x : V → ℝ) :=
  ∑ i, Q (fromBlocks (P i).A (P i).B (P i).Bᴴ (P i).D) (Sum.elim (u i) ((P i).R *ᵥ x))

def bulkCost (u : ∀ i, I i → ℝ) (x : V → ℝ) :=
  ∑ i, Q (P i).A⁻¹ (bulk P u x i)

omit [Fintype T] in
theorem interior_error (ha : Interior P) {u : ∀ i, I i → ℝ} {x : V → ℝ}
    (h : bulk P u x = 0) (v : ∀ i, I i → ℝ) (y : V → ℝ) (i : T) :
    (v - u) i + ((P i).A⁻¹ * (P i).B) *ᵥ ((P i).R *ᵥ (y - x)) =
    (P i).A⁻¹ *ᵥ bulk P v y i := by
  have he := congrFun ((recover_iff P ha u x).mp h) i
  rw [Pi.sub_apply,he,liftField,recover,bulk,mulVec_sub (P i).A⁻¹,
    mulVec_sub (P i).A⁻¹,mulVec_add,mulVec_mulVec (v i),
    (P i).A.nonsing_inv_mul ((P i).A.isUnit_iff_isUnit_det.mp (ha i).isUnit),one_mulVec]
  simp only [mulVec_sub,mulVec_mulVec,Matrix.mul_assoc]
  abel

theorem error_split (ha : Interior P) {u : ∀ i, I i → ℝ} {x : V → ℝ}
    (h : bulk P u x = 0) (v : ∀ i, I i → ℝ) (y : V → ℝ) :
    fieldEnergy P (v - u) (y - x) = bulkCost P v y + Q (assembled P) (y - x) := by
  rw [fieldEnergy,bulkCost,energy_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [local_split (ha i),interior_error P ha h,inverse_work (ha i)]
  rfl

theorem residual_eq (ha : Interior P) {u : ∀ i, I i → ℝ} {x : V → ℝ} (h : Full P u x)
    (v : ∀ i, I i → ℝ) (y : V → ℝ) :
    reaction P v y - defect P v y = assembled P *ᵥ (y - x) := by
  rw [corrected P ha,mulVec_sub,show assembled P *ᵥ x = load P from
    ((full_iff P ha u x).mp h).2]

theorem correction_work (ha : Interior P) (hk : Stable P)
    {u : ∀ i, I i → ℝ} {x : V → ℝ} (h : Full P u x)
    (v : ∀ i, I i → ℝ) (y w : V → ℝ)
    (hw : assembled P *ᵥ w = reaction P v y - defect P v y) :
    fieldEnergy P (v - u) (y - x) =
      bulkCost P v y + w ⬝ᵥ (reaction P v y - defect P v y) := by
  have ht : (assembled P)ᵀ = assembled P := by simpa using (assembled_psd P ha hk).1.eq
  rw [error_split P ha h.1,Q,residual_eq P ha h]
  rw [residual_eq P ha h] at hw
  have hc := dotProduct_transpose_mulVec (assembled P) w (y - x)
  rw [ht,hw] at hc
  rw [hc]

theorem inverse_certificate [DecidableEq V] (ha : Interior P) (hk : Stable P) (hf : Fixed P)
    {u : ∀ i, I i → ℝ} {x : V → ℝ} (h : Full P u x)
    (v : ∀ i, I i → ℝ) (y : V → ℝ) :
    fieldEnergy P (v - u) (y - x) =
      bulkCost P v y + Q (assembled P)⁻¹ (reaction P v y - defect P v y) := by
  have hp := (positive_iff P ha hk).mpr hf
  rw [error_split P ha h.1,residual_eq P ha h,← inverse_work hp,mulVec_mulVec,
    (assembled P).nonsing_inv_mul ((assembled P).isUnit_iff_isUnit_det.mp hp.isUnit),
    one_mulVec]

def couplingLoad (z : V → ℝ) (i : T) := (P i).B *ᵥ ((P i).R *ᵥ z)

def cost (p : ∀ i, I i → ℝ) := ∑ i, Q (P i).A⁻¹ (p i)

def transfer (p : ∀ i, I i → ℝ) :=
  ∑ i, (P i).Rᴴ *ᵥ ((P i).Bᴴ *ᵥ ((P i).A⁻¹ *ᵥ p i))

def Test (r s : ℝ) := ∀ z, r * cost P (couplingLoad P z) + s * (z ⬝ᵥ z) ≤ Q (assembled P) z

def Budget (u : ∀ i, I i → ℝ) (x : V → ℝ) (r s : ℝ) :=
  ∀ v y, fieldEnergy P (v - u) (y - x) ≤
    (1 + r⁻¹) * bulkCost P v y + s⁻¹ * (reaction P v y ⬝ᵥ reaction P v y)

theorem transfer_pair (p : ∀ i, I i → ℝ) (z : V → ℝ) :
    -(2 * (z ⬝ᵥ transfer P p)) =
    ∑ i, -(2 * (couplingLoad P z i ⬝ᵥ ((P i).A⁻¹ *ᵥ p i))) := by
  rw [transfer,dotProduct_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scatter,scatter,couplingLoad]

theorem transfer_le (ha : Interior P) {r : ℝ} (hr : 0 < r)
    (p : ∀ i, I i → ℝ) (z : V → ℝ) :
    -(2 * (z ⬝ᵥ transfer P p)) ≤ r⁻¹ * cost P p + r * cost P (couplingLoad P z) := by
  rw [transfer_pair,cost,cost,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => neg_pair (ha i).inv hr _ _

theorem transfer_eq (ha : Interior P) {r : ℝ} (hr : 0 < r) (z : V → ℝ) :
    -(2 * (z ⬝ᵥ transfer P ((-r) • couplingLoad P z))) =
    r⁻¹ * cost P ((-r) • couplingLoad P z) + r * cost P (couplingLoad P z) := by
  rw [transfer_pair,cost,cost,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => saturated (ha i).inv hr _

theorem budget_of_test (ha : Interior P) {u : ∀ i, I i → ℝ} {x : V → ℝ}
    (h : Full P u x) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : Test P r s) :
    Budget P u x r s := by
  intro v y
  let e := y - x
  have he : Q (assembled P) e = e ⬝ᵥ reaction P v y - e ⬝ᵥ transfer P (bulk P v y) := by
    rw [Q,← residual_eq P ha h v y,dotProduct_sub]
    rfl
  rw [error_split P ha h.1]
  change cost P (bulk P v y) + Q (assembled P) e ≤
    (1 + r⁻¹) * cost P (bulk P v y) + s⁻¹ * (reaction P v y ⬝ᵥ reaction P v y)
  linarith only [he,ht e,transfer_le P ha hr (bulk P v y) e,squared_pair hs (reaction P v y) e]

theorem realize (ha : Interior P) (hp : (assembled P).PosDef)
    (p : ∀ i, I i → ℝ) (q : V → ℝ) : ∃ v y, bulk P v y = p ∧ reaction P v y = q := by
  classical
  let y := (assembled P)⁻¹ *ᵥ (q - transfer P p + load P)
  let v := fun i => recover (P i).A (P i).B (p i + (P i).f) ((P i).R *ᵥ y)
  have hb : bulk P v y = p := by
    funext i
    rw [bulk,sub_eq_iff_eq_add,inner_iff (ha i)]
  refine ⟨v,y,hb,?_⟩
  have hc := corrected P ha v y
  change reaction P v y - transfer P (bulk P v y) = _ at hc
  unfold y at hc
  rw [hb,mulVec_mulVec,
    (assembled P).mul_nonsing_inv ((assembled P).isUnit_iff_isUnit_det.mp hp.isUnit),
    one_mulVec,add_sub_cancel_right] at hc
  exact sub_left_inj.mp hc

theorem test_of_budget (ha : Interior P) (hp : (assembled P).PosDef)
    {u : ∀ i, I i → ℝ} {x : V → ℝ} (h : Full P u x)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hb : Budget P u x r s) : Test P r s := by
  intro z
  let p := (-r) • couplingLoad P z
  let q := s • z
  obtain ⟨v,y,hv,hy⟩ := realize P ha hp p q
  have bound := hb v y
  rw [error_split P ha h.1,hy] at bound
  change cost P (bulk P v y) + _ ≤ (1 + r⁻¹) * cost P (bulk P v y) + _ at bound
  rw [hv] at bound
  have ht := nonneg hp.posSemidef (y - x - z)
  have he := residual_eq P ha h v y
  change reaction P v y - transfer P (bulk P v y) = _ at he
  rw [hy,hv] at he
  rw [diff hp,← he,dotProduct_sub] at ht
  have hq : 2 * (z ⬝ᵥ q) = s⁻¹ * (q ⬝ᵥ q) + s * (z ⬝ᵥ z) := sat_sq hs z
  have hc : -(2 * (z ⬝ᵥ transfer P p)) =
      r⁻¹ * cost P p + r * cost P (couplingLoad P z) := transfer_eq P ha hr z
  linarith only [bound,ht,hq,hc]

theorem sharp_budget (ha : Interior P) (hk : Stable P) (hf : Fixed P)
    {u : ∀ i, I i → ℝ} {x : V → ℝ} (h : Full P u x)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : Budget P u x r s ↔ Test P r s :=
  ⟨test_of_budget P ha ((positive_iff P ha hk).mpr hf) h hr hs,
    budget_of_test P ha h hr hs⟩

theorem local_cost {W : Type} [Fintype W] [DecidableEq W] {A : Matrix W W ℝ}
    (ha : A.PosDef) {m : ℝ} (hm : 0 < m) (hl : ∀ w, m * (w ⬝ᵥ w) ≤ Q A w)
    (p : W → ℝ) : Q A⁻¹ p ≤ m⁻¹ * (p ⬝ᵥ p) := by
  have ht := hl (A⁻¹ *ᵥ p)
  rw [inverse_work ha] at ht
  have hy := squared_pair hm p (A⁻¹ *ᵥ p)
  rw [dotProduct_comm (A⁻¹ *ᵥ p) p] at hy
  unfold Q at ht ⊢
  linarith only [ht,hy]

theorem online_bound (ha : Interior P) {u : ∀ i, I i → ℝ} {x : V → ℝ}
    (h : Full P u x) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : Test P r s)
    (m : T → ℝ) (hm : ∀ i, 0 < m i) (hl : ∀ i w, m i * (w ⬝ᵥ w) ≤ Q (P i).A w)
    (v : ∀ i, I i → ℝ) (y : V → ℝ) :
    fieldEnergy P (v - u) (y - x) ≤
    (1 + r⁻¹) * (∑ i, (m i)⁻¹ * (bulk P v y i ⬝ᵥ bulk P v y i)) +
    s⁻¹ * (reaction P v y ⬝ᵥ reaction P v y) := by
  refine le_trans (budget_of_test P ha h hr hs ht v y) (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => local_cost (ha i) (hm i) (hl i) _)
    (add_nonneg zero_le_one (inv_pos.mpr hr).le)

theorem three_piece_test {r s : ℝ} (hr : 0 < r) :
    (∀ a b : ℝ, r * (2*a^2 + 2*a*b + 2*b^2) + s * (a^2 + b^2) ≤
      2*a^2 - 2*a*b + 2*b^2) ↔ 3*r + s ≤ 1 := by
  constructor
  · intro h
    linarith only [h 1 1]
  · intro h a b
    have h₁ := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (sq_nonneg a) (sq_nonneg b))
    have h₂ := mul_nonneg (add_nonneg zero_le_one hr.le) (sq_nonneg (a-b))
    linarith only [h₁,h₂]

def springs (u v w a b : ℝ) :=
  2 * (u^2 + (u-a)^2 + (a-v)^2 + (v-b)^2 + (b-w)^2 + w^2)

def rawSq (u v w a b : ℝ) := (4*a-2*(u+v))^2 + (4*b-2*(v+w))^2

def innerSq (u v w a b : ℝ) :=
  (4*u-2*a)^2 + (4*v-2*(a+b))^2 + (4*w-2*b)^2

def margin (r s u v w a b : ℝ) :=
  (1+r⁻¹) * innerSq u v w a b / 4 + s⁻¹ * rawSq u v w a b - springs u v w a b

theorem hidden_error (t : ℝ) :
    rawSq t t t t t = 0 ∧ innerSq t t t t t = 8*t^2 ∧ springs t t t t t = 4*t^2 := by
  unfold rawSq innerSq springs
  constructor
  · ring
  · constructor <;> ring

theorem margin_split {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u v w a b : ℝ) :
    margin r s u v w a b =
      ((4*u-2*a-2*r*a)^2 + (4*v-2*(a+b)-2*r*(a+b))^2 + (4*w-2*b-2*r*b)^2)/(4*r) +
      ((4*a-2*(u+v)-s*a)^2 + (4*b-2*(v+w)-s*b)^2)/s +
      ((1-(3*r+s))*(a^2+b^2) + (1+r)*(a-b)^2) := by
  unfold margin innerSq rawSq springs
  field_simp
  ring

theorem witness {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    margin r s ((4*r+s)/2) (4*r+s) ((4*r+s)/2) (3*r+s) (3*r+s) =
    2*(3*r+s)*(1-(3*r+s)) := by
  unfold margin innerSq rawSq springs
  field_simp
  ring

theorem spring_budget_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∀ u v w a b, 0 ≤ margin r s u v w a b) ↔ 3*r+s ≤ 1 := by
  constructor
  · intro h
    have hn := h ((4*r+s)/2) (4*r+s) ((4*r+s)/2) (3*r+s) (3*r+s)
    rw [witness hr hs] at hn
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (by positivity))
  · intro h u v w a b
    rw [margin_split hr hs]
    have h₀ := sub_nonneg.mpr h
    positivity

theorem boundary_examples :
    margin (1/4) (1/4) (5/8) (5/4) (5/8) 1 1 = 0 ∧
    springs (5/8) (5/4) (5/8) 1 1 = 19/8 ∧
    margin (1/4) (1/2) (3/4) (3/2) (3/4) (5/4) (5/4) = -5/8 ∧
    springs (3/4) (3/2) (3/4) (5/4) (5/4) = 7/2 := by
  norm_num [margin,innerSq,rawSq,springs]

def tilt (r : ℝ) (i : T) :=
  let H := (P i).B * (P i).R
  fromBlocks ((1+r) • (P i).A) ((1+r) • H) ((1+r) • Hᴴ) ((P i).Rᴴ * (P i).D * (P i).R)

omit [Fintype T] [∀ i, DecidableEq (I i)] in
theorem tilt_energy (r : ℝ) (i : T) (u : I i → ℝ) (z : V → ℝ) :
    Q (tilt P r i) (Sum.elim u z) =
    (1+r) * Q (fromBlocks (P i).A (P i).B (P i).Bᴴ (P i).D)
        (Sum.elim u ((P i).R *ᵥ z)) - r * Q (P i).D ((P i).R *ᵥ z) := by
  simp only [tilt,Q,fromBlocks_mulVec,sumElim_dotProduct_sumElim,smul_mulVec,
    Sum.elim_comp_inr,Sum.elim_comp_inl,
    dotProduct_add,dotProduct_smul,smul_eq_mul,conjTranspose_mul,← mulVec_mulVec,scatter]
  ring

omit [Fintype T] in
theorem tilt_split (ha : Interior P) (r : ℝ) (i : T) (u : I i → ℝ) (z : V → ℝ) :
    Q (tilt P r i) (Sum.elim u z) =
    (1+r) * Q (P i).A (u - extension P z i) + Q (block P i) ((P i).R *ᵥ z)
      - r * Q (P i).A⁻¹ (couplingLoad P z i) := by
  rw [tilt_energy,local_split (ha i),extension,sub_neg_eq_add]
  have he : Q (block P i) ((P i).R *ᵥ z) =
      Q (P i).D ((P i).R *ᵥ z) - Q (P i).A⁻¹ (couplingLoad P z i) := by
    simp only [block,S,Q,sub_mulVec,dotProduct_sub,← mulVec_mulVec,scatter,couplingLoad]
  rw [show S (P i).A (P i).B (P i).D = block P i from rfl,he]
  ring

def Sparse (r s : ℝ) := ∀ (u : ∀ i, I i → ℝ) (z : V → ℝ),
  s * (z ⬝ᵥ z) ≤ ∑ i, Q (tilt P r i) (Sum.elim (u i) z)

theorem sparse_iff (ha : Interior P) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    Sparse P r s ↔ Test P r s := by
  have eqn (u : ∀ i, I i → ℝ) (z : V → ℝ) :
      (∑ i, Q (tilt P r i) (Sum.elim (u i) z)) =
      (1+r) * (∑ i, Q (P i).A (u i - extension P z i)) + Q (assembled P) z -
      r * cost P (couplingLoad P z) := by
    simp only [tilt_split P ha,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,energy_sum,cost]
  constructor
  · intro h z
    have he := h (extension P z) z
    rw [eqn] at he
    simp only [sub_self,show ∀ i, Q (P i).A 0 = 0 from fun i => by simp [Q],
      Finset.sum_const_zero,mul_zero,zero_add] at he
    linarith only [he]
  · intro h u z
    rw [eqn]
    have hn := mul_nonneg (add_nonneg zero_le_one hr.le)
      (Finset.sum_nonneg (s := Finset.univ) fun i _ =>
        nonneg (ha i).posSemidef (u i - extension P z i))
    linarith only [hn,h z]

section Scaling
variable {N : Type} [Fintype N] [DecidableEq N]

def charge (M : Matrix N N ℝ) (h : N → ℝ) (i j : N) :=
  if i = j then M i j else -|M i j| * h j / h i

def floorRow (M : Matrix N N ℝ) (h : N → ℝ) (i : N) := ∑ j, charge M h i j

theorem pair_floor (a b m u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    -|m| * v / u * a^2 + -|m| * u / v * b^2 ≤ 2*a*(m*b) := by
  have h₁ : 2 * |a| * |b| ≤ v / u * a^2 + u / v * b^2 := by
    have hx := sq_nonneg (v * |a| - u * |b|)
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at hx
    field_simp
    linarith only [hx]
  have h₂ := neg_abs_le (a*(m*b))
  rw [abs_mul,abs_mul] at h₂
  simp only [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg m),h₂]

theorem floor_bound {M : Matrix N N ℝ} (hm : M.IsHermitian)
    {h : N → ℝ} (hh : ∀ i, 0 < h i) (x : N → ℝ) :
    (∑ i, floorRow M h i * (x i)^2) ≤ Q M x := by
  let g := fun i j => charge M h i j * (x i)^2
  have hpair (i j : N) : g i j + g j i ≤ 2 * x i * (M i j * x j) := by
    have hs : M j i = M i j := by simpa using congrArg (fun A => A i j) hm.eq
    by_cases he : i = j
    · subst j
      simp only [g,charge,ite_true]
      exact le_of_eq (by ring)
    · simp only [g,charge,ite_eq_right he,ite_eq_right (Ne.symm he),hs]
      exact pair_floor _ _ _ _ _ (hh i) (hh j)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair i j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc] at ht
  rw [Finset.sum_comm (f := fun i j => g j i)] at ht
  simp only [g,← Finset.sum_mul] at ht
  simp only [floorRow,Q,mulVec,dotProduct]
  linarith only [ht]

end Scaling

variable [DecidableEq V] {W : Type} [Fintype W]

def stripped (r : ℝ) (L : Matrix W V ℝ) (C : T → Matrix W W ℝ) (i : T) :=
  tilt P r i - fromBlocks 0 0 0 (Lᴴ * C i * L)

omit [Fintype T] [∀ i, DecidableEq (I i)] [DecidableEq V] in
theorem restore (r : ℝ) (L : Matrix W V ℝ) (C : T → Matrix W W ℝ)
    (i : T) (u : I i → ℝ) (z : V → ℝ) :
    Q (tilt P r i) (Sum.elim u z) =
    Q (stripped P r L C i) (Sum.elim u z) + Q (C i) (L *ᵥ z) := by
  rw [stripped,Q,Q,sub_mulVec,dotProduct_sub]
  simp only [fromBlocks_mulVec,Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,
    add_zero,zero_add,sumElim_dotProduct_sumElim,dotProduct_zero,
    ← mulVec_mulVec,scatter,Q,sub_add_cancel]

def Rows (K : ∀ i, Matrix (I i ⊕ V) (I i ⊕ V) ℝ) (w : V → ℝ)
    (h : ∀ i, I i ⊕ V → ℝ) :=
  (∀ i, (K i).IsHermitian) ∧
  (∀ i j, 0 < h i j) ∧
  (∀ i j, 0 ≤ floorRow (K i) (h i) (Sum.inl j)) ∧
  (∀ j, w j ≤ ∑ i, floorRow (K i) (h i) (Sum.inr j))

theorem glue_rows {K : ∀ i, Matrix (I i ⊕ V) (I i ⊕ V) ℝ} {w : V → ℝ}
    {h : ∀ i, I i ⊕ V → ℝ} (hh : Rows K w h) (u : ∀ i, I i → ℝ) (z : V → ℝ) :
    (∑ j, w j * (z j)^2) ≤ ∑ i, Q (K i) (Sum.elim (u i) z) := by
  obtain ⟨hs,hp,hi,hb⟩ := hh
  let b := fun i j => floorRow (K i) (h i) (Sum.inr j) * (z j)^2
  have piece (i : T) : ∑ j, b i j ≤ Q (K i) (Sum.elim (u i) z) := by
    refine le_trans ?_ (floor_bound (hs i) (hp i) _)
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => mul_nonneg (hi i j) (sq_nonneg _))
  have trace : (∑ j, w j * (z j)^2) ≤ ∑ i, ∑ j, b i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [b,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hb j) (sq_nonneg _)
  exact trace.trans (Finset.sum_le_sum fun i _ => piece i)

theorem coarse_test (ha : Interior P) {r s : ℝ} (hr : 0 < r)
    {L : Matrix W V ℝ} {C : T → Matrix W W ℝ} {w : V → ℝ}
    {h : ∀ i, I i ⊕ V → ℝ} (hh : Rows (stripped P r L C) w h)
    (hc : ∀ z, s * (z ⬝ᵥ z) ≤ (∑ j, w j * (z j)^2) + Q (∑ i, C i) (L *ᵥ z)) : Test P r s := by
  apply (sparse_iff P ha hr s).mp
  intro u z
  have hn := hc z
  simp only [Q,sum_mulVec,dotProduct_sum] at hn
  simp only [restore P r L C,Finset.sum_add_distrib]
  exact hn.trans (add_le_add_left (glue_rows hh u z) _)

def comparison {N : Type} [DecidableEq N] (M : Matrix N N ℝ) : Matrix N N ℝ :=
  Matrix.of fun i j => if i = j then M i j else -|M i j|

theorem same_rows {N : Type} [Fintype N] [DecidableEq N] (M : Matrix N N ℝ)
    (h : N → ℝ) (i : N) : floorRow (comparison M) h i = floorRow M h i := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : i = j <;> simp [charge,comparison,he]

theorem no_rows (K : ∀ i, Matrix (I i ⊕ V) (I i ⊕ V) ℝ) (s : ℝ)
    (u : ∀ i, I i → ℝ) (z : V → ℝ)
    (hw : ∑ i, Q (comparison (K i)) (Sum.elim (u i) z) < s * (z ⬝ᵥ z)) :
    ¬ ∃ h, Rows K (fun _ => s) h := by
  rintro ⟨h,hs,hp,hi,hb⟩
  apply (not_le.mpr hw)
  rw [dotProduct,Finset.mul_sum]
  simp only [← sq]
  refine glue_rows (w := fun _ => s) (K := fun i => comparison (K i)) (h := h) ⟨?_,hp,?_,?_⟩ u z
  · intro i
    ext j k
    have he : K i k j = K i j k := by simpa using congrArg (fun A => A j k) (hs i).eq
    simp [comparison,he,eq_comm]
  · simpa only [same_rows] using hi
  · simpa only [same_rows] using hb

def inc4 : Fin 4 → Fin 3 → ℝ :=
  ![![1,0,0],![1,1,0],![0,1,1],![0,0,1]]

def bend : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ => ![1,-2,1]

def share (i : Fin 4) : Matrix (Fin 1) (Fin 1) ℝ := if i = 0 then 1 else 0

def bar4 (i : Fin 4) : Piece (Fin 1) (Fin 3) (Fin 3) := {
  A := (4:ℝ) • 1
  B := Matrix.of fun _ j => -2 * inc4 i j
  D := (2:ℝ) • diagonal (inc4 i) + bendᴴ * share i * bend
  R := 1
  f := 0
  g := 0 }

def scales4 (i : Fin 4) : Fin 1 ⊕ Fin 3 → ℝ :=
  Sum.elim (fun _ => ![4,17/2,17/2,4] i) ![8,9,8]

def panel (i : Fin 4) :=
  let H := Matrix.of fun (_ : Fin 1) j => (-17/8:ℝ) * inc4 i j
  fromBlocks ((17/4:ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) H Hᴴ
    ((2:ℝ) • diagonal (inc4 i))

theorem strip_panel (i : Fin 4) :
    stripped bar4 (1/16) bend share i = panel i := by
  ext j k
  cases j <;> cases k <;>
    simp [stripped,tilt,bar4,panel,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
          fromBlocks_apply₂₁,fromBlocks_apply₂₂] <;> ring

theorem panel_sym (i : Fin 4) : (panel i).IsHermitian := by
  unfold panel
  apply IsHermitian.fromBlocks
  · simp [IsHermitian]
  · rfl
  · simp [IsHermitian]

theorem bar_interior : Interior bar4 := by
  intro i
  exact PosDef.smul (PosDef.one) (show (0:ℝ) < 4 by norm_num)

set_option maxHeartbeats 1000000 in
theorem bar_rows : Rows (stripped bar4 (1/16) bend share) ![87/128,-1/72,87/128] scales4 := by
  unfold Rows
  simp only [strip_panel]
  refine ⟨panel_sym,?_,?_,?_⟩
  · intro i j
    cases j with
    | inl j => fin_cases i <;> norm_num [scales4]
    | inr j => fin_cases j <;> norm_num [scales4]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [floorRow,charge,scales4,panel,inc4,Fintype.sum_sum_type,Fin.sum_univ_succ]
  · intro j
    fin_cases j <;>
      norm_num [floorRow,charge,scales4,panel,inc4,Fintype.sum_sum_type,Fin.sum_univ_succ,
        diagonal_apply]

theorem curvature (a b c : ℝ) :
    43/100 * (a*a+b*b+c*c) ≤
      87/128*a^2 - 1/72*b^2 + 87/128*c^2 + (a-2*b+c)^2 := by
  linarith only [sq_nonneg (a-c),sq_nonneg (7199*(a+c)-12800*b),sq_nonneg b]

theorem bar_test : Test bar4 (1/16) (43/100) := by
  refine coarse_test bar4 bar_interior (by norm_num) bar_rows ?_
  intro z
  have hs : (∑ i, share i) = 1 := by simp [share]
  rw [hs,Q,one_mulVec]
  norm_num [bend,mulVec,dotProduct,Fin.sum_univ_succ]
  linarith only [curvature (z 0) (z 1) (z 2)]

set_option maxHeartbeats 1800000 in
theorem bar_obstruction {s : ℝ} (hs : 0 ≤ s) : ¬ ∃ h, Rows (tilt bar4 (1/16)) (fun _ => s) h := by
  let u : Fin 4 → Fin 1 → ℝ := fun i _ => ![1/2,1,1,1/2] i
  let z : Fin 3 → ℝ := fun _ => 1
  refine no_rows _ _ u z ?_
  have h (i : Fin 4) : tilt bar4 (1/16) i =
      panel i + fromBlocks 0 0 0 (bendᴴ * share i * bend) := sub_eq_iff_eq_add.mp (strip_panel i)
  have val : (∑ i, Q (comparison (tilt bar4 (1/16) i)) (Sum.elim (u i) z)) = -21/8 := by
    simp only [h]
    norm_num [u,z,Q,dotProduct,mulVec,comparison,panel,inc4,Fintype.sum_sum_type,
      Fin.sum_univ_succ,diagonal_apply,one_apply,share,bend,Matrix.mul_apply,Function.swap]
  rw [val]
  exact lt_of_lt_of_le (by norm_num : (-21/8:ℝ) < 0) (mul_nonneg hs (by norm_num [z,dotProduct,Fin.sum_univ_succ]))

theorem zero_bar : Full bar4 0 0 := by
  constructor
  · funext i
    simp [bulk,bar4]
  · simp [reaction,bar4]

theorem scaled_stop (v : Fin 4 → Fin 1 → ℝ) (y : Fin 3 → ℝ) :
    fieldEnergy bar4 v y ≤
      17 * bulkCost bar4 v y + (100/43) * (reaction bar4 v y ⬝ᵥ reaction bar4 v y) := by
  have ht := budget_of_test bar4 bar_interior zero_bar (by norm_num : (0:ℝ) < 1/16)
    (by norm_num : (0:ℝ) < 43/100) bar_test v y
  norm_num at ht
  exact ht

theorem raw_stop (v : Fin 4 → Fin 1 → ℝ) (y : Fin 3 → ℝ) :
    fieldEnergy bar4 v y ≤
      (17/4) * (∑ i, bulk bar4 v y i ⬝ᵥ bulk bar4 v y i) +
      (100/43) * (reaction bar4 v y ⬝ᵥ reaction bar4 v y) := by
  have he (i : Fin 4) (p : Fin 1 → ℝ) : Q (bar4 i).A⁻¹ p = (1/4) * (p ⬝ᵥ p) := by
    have hm : (bar4 i).A⁻¹ *ᵥ p = (1/4:ℝ) • p := by
      apply (bar_interior i).mulVec_injective
      rw [mulVec_mulVec,(bar4 i).A.mul_nonsing_inv
        ((bar4 i).A.isUnit_iff_isUnit_det.mp (bar_interior i).isUnit),one_mulVec]
      simp only [bar4,smul_mulVec,one_mulVec,smul_smul]
      norm_num
    rw [Q,hm,dotProduct_smul,smul_eq_mul]
  have hb := scaled_stop v y
  simp only [bulkCost,he,← Finset.mul_sum] at hb
  linarith only [hb]

def limit4 : ℝ := (78 - Real.sqrt 5058) / 16

def rem4 (z : Fin 3 → ℝ) :=
  let d := 47/8 - limit4
  d * (15/8-limit4) * (z 0-z 2)^2 / 2 + (d*z 1 - 49/16*(z 0+z 2))^2

set_option maxHeartbeats 2200000 in
theorem bar_identity (u : Fin 4 → Fin 1 → ℝ) (z : Fin 3 → ℝ) :
    (47/8-limit4) * ((∑ i, Q (tilt bar4 (1/16) i) (Sum.elim (u i) z)) -
      limit4 * (z ⬝ᵥ z)) = rem4 z + (47/8-limit4) * (17/16) *
      ((2*u 0 0-z 0)^2 + (2*u 1 0-z 0-z 1)^2 +
       (2*u 2 0-z 1-z 2)^2 + (2*u 3 0-z 2)^2) := by
  have h (i : Fin 4) : tilt bar4 (1/16) i =
      panel i + fromBlocks 0 0 0 (bendᴴ * share i * bend) := sub_eq_iff_eq_add.mp (strip_panel i)
  simp only [h]
  norm_num [Q,dotProduct,mulVec,panel,inc4,Fintype.sum_sum_type,Fin.sum_univ_succ,
    diagonal_apply,one_apply,share,bend,Matrix.mul_apply,Function.swap,rem4,limit4]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5058 by norm_num)
  linarith only [congrArg (fun k => k*(z 0+z 2)^2) hs]

theorem bar_endpoint (s : ℝ) : Test bar4 (1/16) s ↔ s ≤ limit4 := by
  have hl : 0 < 15/8-limit4 := by
    unfold limit4
    have h := Real.sqrt_nonneg 5058
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5058 by norm_num)]
  let d : ℝ := 47/8-limit4
  have hd : 0 < d := by unfold d; linarith
  rw [← sparse_iff bar4 bar_interior (by norm_num : (0:ℝ) < 1/16)]
  constructor
  · intro h
    let z : Fin 3 → ℝ := ![d,49/8,d]
    let u : Fin 4 → Fin 1 → ℝ := fun i _ => ![d/2,(d+49/8)/2,(d+49/8)/2,d/2] i
    have he := bar_identity u z
    have hz : rem4 z = 0 := by norm_num [rem4,z,d]; ring
    rw [hz,zero_add] at he
    have hzero : (∑ i, Q (tilt bar4 (1/16) i) (Sum.elim (u i) z)) = limit4 * (z ⬝ᵥ z) := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp _).resolve_left hd.ne'
      rw [show d = 47/8-limit4 from rfl,he]
      norm_num [u,z]
      right
      ring
    have hn : 0 < z ⬝ᵥ z := by norm_num [z,dotProduct,Fin.sum_univ_succ]; positivity
    exact (mul_le_mul_iff_left₀ hn).mp ((h u z).trans_eq hzero)
  · intro hs u z
    have hn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    apply le_trans (mul_le_mul_of_nonneg_right hs hn)
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hd
    rw [show d = 47/8-limit4 from rfl,bar_identity]
    unfold rem4
    dsimp only
    unfold d at hd
    positivity

theorem bar_sharp {s : ℝ} (hs : 0 < s) :
    Budget bar4 0 0 (1/16) s ↔ s ≤ limit4 := by
  have hp : (assembled bar4).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · unfold assembled IsHermitian
      rw [conjTranspose_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold block S
      by_cases hi : i = 0 <;> simp [bar4,share,Matrix.mul_assoc,hi]
    · intro z hz
      have hn : 0 < z ⬝ᵥ z := by simpa using dotProduct_self_star_pos_iff.mpr hz
      have hc : 0 ≤ cost bar4 (couplingLoad bar4 z) :=
        Finset.sum_nonneg fun i _ => nonneg (bar_interior i).inv.posSemidef _
      rw [star_trivial]
      exact lt_of_lt_of_le (by positivity) (bar_test z)
  rw [← bar_endpoint]
  exact ⟨test_of_budget bar4 bar_interior hp zero_bar (by norm_num) hs,
    budget_of_test bar4 bar_interior zero_bar (by norm_num) hs⟩

end DDM.Substructure
```

</details>

<details>
<summary>Compile, replay, audit axioms and export direct dependencies</summary>

Run `lake build` at the repository root with the pinned toolchain. Save this block as `check_schur.py`, then run `lake env python check_schur.py` from that root. The temporary directory printed by the script contains the exact source, `substructures.json` with separate type and body references, and `edges10.txt` with the sorted edges. The script checks both source and edge digests.

```python
from pathlib import Path
import hashlib, json, os, re, subprocess, tempfile
if not __debug__:
    raise SystemExit("Run Python without -O")
root = Path.cwd()
md = (root / "README.md").read_text(encoding="utf-8")
out = Path(tempfile.mkdtemp(prefix="ddm-schur-"))
print("Artifacts", out)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)] + paths)
os.chdir(out)
modules = [
    ("Substructures", "lean4 Substructures", "5c02254e5bd7ae537c8e83309cf3a5a39befdd109d644bb8ffb5c6aff8a03fcb"),
]
for module, tag, digest in modules:
    parts = re.findall(r"^```" + re.escape(tag) + r"\n(.*?)^```$", md, re.M | re.S)
    assert len(parts) == 1
    src = parts[0].encode()
    assert hashlib.sha256(src).hexdigest() == digest
    assert not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b", src)
    Path(module + ".lean").write_bytes(src)
    subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                    "-o", module+".olean", module+".lean"], check=True)
    subprocess.run(["leanchecker", "-v", module], check=True)
    print(module, digest)
audit = (root / "Scripts/Audit.lean").read_text(encoding="utf-8").split("#print axioms")[0]
audit = audit.replace("import DDM\n", "import Substructures\n")
audit = audit.replace("mod == `DDM || mod.getRoot == `DDM", "mod == `Substructures")
audit = audit.replace("Verification/kernel.json", "substructures.json")
audit = audit.replace("in DDM modules", "in the substructures")
ns, names = "", []
for line in src.decode().splitlines():
    if line.startswith("namespace "):
        ns = line.split()[1]
    m = re.match(r"(theorem|def|structure) ([\w.]+)", line)
    if m:
        names.append(ns + "." + m[2])
audit += "".join("#print axioms " + name + "\n" for name in names)
Path("InspectSubstructures.lean").write_bytes(audit.encode())
subprocess.run(["lean", "InspectSubstructures.lean"], check=True)
nodes = json.loads(Path("substructures.json").read_bytes())
records = {n["id"]: n for n in nodes}
assert set(names) <= records.keys()
counts = [sum(records[n]["kind"] == k for n in names) for k in ("theorem","definition","inductive")]
assert counts == [74,40,1]
print(*counts, "theorems / definitions / structures")
arcs = sorted((n["id"], ref) for n in nodes
              for ref in set(n["typeRefs"] + n["bodyRefs"])
              if ref in records or ref.startswith(("DDM.", "FEMNO.")))
Path("edges10.txt").write_bytes("".join(f"{s} -> {t}\n" for s, t in arcs).encode())
print(len(names), "named declarations,", len(nodes), "total,", len(arcs), "direct edges")
digest = hashlib.sha256(Path("edges10.txt").read_bytes()).hexdigest()
print("Edge SHA-256", digest)
assert (len(names), len(nodes), len(arcs)) == (115, 210, 1065)
assert digest == "309ff2049a836ff0512c3d0367318fd13eb046a9c18106ac61039bb8e152b790"
lines = md.split("### Checking the assembled Schur proofs\n",1)[1].split("```mermaid\n",1)[1].split("\n```",1)[0]
ns = "DDM.Substructure."
for line in lines.splitlines():
    if " --> " in line:
        path = line.strip().split(" --> ")
        for a,b in zip(path,path[1:]):
            assert ns+b in records[ns+a]["bodyRefs"], (a,b)
print("All displayed arrows checked against proof terms")
```

</details>

## Floating subdomains and the FETI projection

A free subdomain may move without changing its energy. Let $S$ be a symmetric positive semidefinite operator on a finite-dimensional real inner product space, $N=\ker S$, $J$ the jump map and $L=J^*$. The energy pairing $\langle Sx,y\rangle$ descends to a positive definite form on $V/N$. The local equation $Su=b$ is solvable exactly for $b\perp N$, and all its solutions define one class.

**Where constraints enter.** The load space $S(\ker J)+\operatorname{range}L$ has orthogonal complement $N\cap\ker J$. Indeed, any vector orthogonal to the load space has zero jump, so it can test against its own image under $S$ and must have zero energy. To prove zero energy implies membership in $N$, test positivity at $y-tx$ for arbitrary $y,t$.

Consequently $Su+L\mu=f,\ Ju=0$ admits a solution exactly for $f\perp(N\cap\ker J)$. Displacement differences lie in $N\cap\ker J$ and multiplier differences lie in $\ker L$. Triviality of both gives existence and uniqueness for every load.

Take any linear $H$ with $SHS=S$. Lean constructs one. With $P$ the orthogonal projection onto $(JN)^\perp$, a given multiplier belongs to a solution exactly when

```math
f-L\mu\perp N,\qquad PJHL\mu=PJHf.
```

A compatible particular solution is $H(f-L\mu)$. The second condition says its jump is $Jz$ for some $z\in N$. Subtracting $z$ restores continuity. The projected response to compatible loads is independent of the generalized inverse. For admissible increments $\eta\perp JN$ the dual form is symmetric and nonnegative, with zero energy exactly when $L\eta=0$.

This treats the algebraic reduction in [Stefanica and Klawonn (1998), §3, starting at (3)](https://cs.nyu.edu/media/publications/TR1998-773.pdf#page=4). The formulation keeps redundant constraints and free modes explicit. It leaves the choice of preconditioner and a projected CG iteration estimate separate.

## BDDC and FETI-DP at eigenvalue one

**Which space is larger?** In the abstract setting that question decides which method can have more unit eigenvalues. Compare [Mandel and Sousedík, arXiv:0708.4031, assumptions (3)–(7)](https://arxiv.org/pdf/0708.4031#page=3), [operators (26)–(27)](https://arxiv.org/pdf/0708.4031#page=6) and [Theorem 4.2(b)](https://arxiv.org/pdf/0708.4031#page=8). The following calculation concerns the preprint's finite-dimensional hypotheses.

Write the energy on the intermediate space as a real SPD matrix $A$. Let $P$ inject $p$ assembled coordinates and let $L$ average back to them. Let $B$ compute $d$ independent jumps and $Q$ lift them. Assume $LP=I_p$, $BQ=I_d$, $PL+QB=I$. Thus $PL$ is a projection onto $\operatorname{range}P=\ker B$, and $B$ is onto. The correspondence with the paper is $P=R$, $L=E$ in assembled coordinates and $Q=B_D^\top$.

```math
\begin{aligned}
M_P&=(LA^{-1}L^\top)(P^\top A P),\\
M_D&=(Q^\top A Q)(B A^{-1}B^\top).
\end{aligned}
```

**The shifted products.** Put $X=-LA^{-1}B^\top$ and $Y=Q^\top A P$. Substituting $L^\top P^\top=I-B^\top Q^\top$ and $QB=I-PL$ gives $M_P-I=XY$ and $M_D-I=YX$. For their characteristic polynomials, the rectangular product identity in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean) now gives

```math
(z-1)^d\chi_{M_P}(z)=(z-1)^p\chi_{M_D}(z).
```

Write $m_P,m_D$ for algebraic multiplicities. All real roots away from one have equal multiplicities. At one,

```math
d+m_P(1)=p+m_D(1),\qquad
\boxed{m_D(1)\le m_P(1)\ \Longleftrightarrow\ d\le p.}
```

**A three-coordinate test.** Take $A=I_3$, $P=e_1$, $L=P^\top$, $Q=[e_2\ e_3]$, $B=Q^\top$. The assembled space is the first coordinate axis. The remaining coordinates are the two jumps. All three matrix identities hold, yet $M_P=I_1$ and $M_D=I_2$. The multiplicities are **1 and 2**, respectively. Lean checks both characteristic polynomials. The direction of the final inequality in Theorem 4.2(b) therefore needs a dimension condition in this abstract setting. The example makes no assertion about a particular FE partition, later versions, or priority.

**The eigenvalue bounds survive.** Suppose $\|PLy\|_A^2\le C_P\|y\|_A^2$ and $\|QBy\|_A^2\le C_D\|y\|_A^2$ for all $y$. Each real eigenpair satisfies $1\le\lambda_P\le C_P$ or $1\le\lambda_D\le C_D$ on its corresponding side, as in (36). For a primal eigenvector $x$ set $u=Px$, $y=A^{-1}(PL)^\top Au$. Then $PLy=\lambda u$ and $\langle v,y\rangle_A=\langle PLv,u\rangle_A$. Expanding the energy of $y-u$ gives $(\lambda-1)\|u\|_A^2\ge0$. Applying the bound on $PL$ to $y$ gives $\lambda^2\le C_P\lambda$. For the dual case, $BA^{-1}B^\top$ maps the eigenvector to a nonzero eigenvector of the reversed product. Apply the primal argument with $Q,B$.

**The same sharp bound on both sides.** If $p,d>0$, the two projections admit exactly the same squared energy bounds, giving (37). Put $u=PLx$, $v=QBx$ and denote their energies by $a,b$, with $t=\langle u,v\rangle_A$. A bound $C$ on $PL$ satisfies $C\ge1$. For $a,b>0$ test it at $u-(t/b)v$ to obtain $ab\le C(ab-t^2)$. Adding $C(a+t)^2$ to the nonnegative difference gives $a(C\|x\|_A^2-b)\ge0$. The zero cases are immediate. Interchanging the projections proves the reverse implication.

## Replaying the additional proofs

These five derivations are a **literate Lean supplement**. The code below is the complete source of `Companion.lean`. It imports the pinned core and has a separate audit. The module inventory, website graph and the existing CI numbers describe the core only. Each namespace gives the proof steps for one argument.

| Question | Entry points in the Lean block |
|---|---|
| Can an exact trace conceal an interior error? | `FieldError.full_energy`, `exact_lift`, `invisible` |
| When can we certify every nodal value? | `Nodal.comparison`, `maximum`, `certificate` |
| Can an arbitrary proposal be accepted safely? | `FullGuard.barrier`, `uniform_stop`, `geometric`, `convergence` |
| What is the sharp rate after removing the intersection? | `Sharp.friedrichs`, `schwarz`, `schwarz_uniform_iff` |
| How does a singular local operator enter FETI? | `Floating.pairing_positive`, `solvable`, `projected`, `dual_independent`, `unique_saddle` |
| Which spectral claims need dimension information? | `Complement.polynomial_identity`, `away`, `unit_iff`, `three_coordinates`, `identical_bounds` |

**Local verification, 2026-12-15.** Lean 4.36.0, pinned Mathlib, implicit variables disabled, warnings treated as errors. The module compiled and `leanchecker -v Companion` exited successfully. The auditor traversed 123 declarations including generated helpers, with 83 named theorems and 16 definitions. It found no axiom outside `propext`, `Classical.choice` and `Quot.sound`. The source digest covers UTF-8 with LF endings and one final newline.

| Artifact | SHA-256 |
|---|---|
| `Companion.lean` | `f2e142220813ea68c2d85443fcfcca8454faedcae43baedc365509e71a8caef6` |
| `arcs.txt` | `78a93d51a9982d0796c74c1db3e95f111573d3e26b6b8967330bb659b8bfbbbe` |

**Selected direct dependencies.** An arrow points from a result to a declaration it uses. The example computes both multiplicities independently, so there is no arrow from the example to the general dimension criterion.

```mermaid
flowchart TB
  A["certificate"] --> B["lifted"]
  B --> C["maximum"]
  A --> D["assembly"]
  T["convergence"] --> U["step"]
  U --> V["contracts"]
  W["uniform_stop"] --> Y["upper"]
  Y --> Z["comparison"]
  E["schwarz_uniform_iff"] --> F["uniform_iff"]
  F --> G["friedrichs"]
  G --> H["rate"]
  I["projected"] --> J["dual_reduction"]
  J --> K["compatible"]
  L["unit_iff"] --> M["balance"]
  M --> N["polynomial_identity"]
  N --> O["shifted"]
```

<details>
<summary>Direct dependency list from the compiled module (298 edges)</summary>

The source is on the left. Each row combines references in the declaration type and proof body. Generated helper names are retained. The list includes links into the core. The audit JSON also records references to Lean and Mathlib.

```text
DDM.Complement.Controls -> DDM.MatrixEnergy.Q
DDM.Complement.at_least_one -> DDM.Complement.Controls, DDM.MatrixEnergy.Q
DDM.Complement.away -> DDM.Complement.balance, DDM.Complement.dual, DDM.Complement.primal
DDM.Complement.balance -> DDM.Complement.dual, DDM.Complement.polynomial_identity, DDM.Complement.primal
DDM.Complement.dual.congr_simp -> DDM.Complement.dual
DDM.Complement.dual.eq_1 -> DDM.Complement.dual
DDM.Complement.dual_interval -> DDM.Complement.Controls, DDM.Complement.dual, DDM.Complement.primal, DDM.Complement.primal_interval, _private.Companion.0.DDM.Complement.dual_interval._simp_1_1, _private.Companion.0.DDM.Complement.dual_interval._simp_1_2
DDM.Complement.identical_bounds -> DDM.Complement.Controls, DDM.Complement.at_least_one, DDM.Complement.projection_data, DDM.Complement.transfer
DDM.Complement.polynomial_identity -> DDM.Complement.dual, DDM.Complement.primal, DDM.Complement.shift_char, DDM.Complement.shifted
DDM.Complement.primal.congr_simp -> DDM.Complement.primal
DDM.Complement.primal.eq_1 -> DDM.Complement.primal
DDM.Complement.primal_interval -> DDM.Complement.Controls, DDM.Complement.primal, DDM.MatrixEnergy.Q, DDM.MatrixEnergy.Q.eq_1, DDM.MatrixEnergy.diff, DDM.MatrixEnergy.nonneg, _private.Companion.0.DDM.Complement.primal_interval._simp_1_2
DDM.Complement.projection_data -> _private.Companion.0.DDM.Complement.projection_data._simp_1_1, _private.Companion.0.DDM.Complement.projection_data._simp_1_2
DDM.Complement.shifted -> DDM.Complement.dual, DDM.Complement.primal
DDM.Complement.three_coordinates -> DDM.Complement.dual, DDM.Complement.primal
DDM.Complement.transfer -> DDM.Complement.Controls, DDM.MatrixEnergy.Q, DDM.MatrixEnergy.Q.eq_1, DDM.MatrixEnergy.expand, DDM.MatrixEnergy.nonneg
DDM.Complement.unit_iff -> DDM.Complement.balance, DDM.Complement.dual, DDM.Complement.primal, _private.Companion.0.DDM.Complement.unit_iff._proof_1_3
DDM.FieldError.correction -> DDM.FieldError.undo, DDM.Schur.S, DDM.Schur.interior_pos, DDM.Schur.rhs, _private.Companion.0.DDM.FieldError.correction._abel_1_2, _private.Companion.0.DDM.FieldError.correction._simp_1_1
DDM.FieldError.dual -> DDM.FieldError.undo, DDM.Schur.energy, DDM.Schur.energy.eq_1
DDM.FieldError.exact_lift -> DDM.FieldError.correction, DDM.FieldError.full_energy, DDM.Schur.S, DDM.Schur.energy, DDM.Schur.rhs
DDM.FieldError.full_energy -> DDM.FieldError.dual, DDM.FieldError.interior_error, DDM.FieldError.trace_error, DDM.Schur.S, DDM.Schur.energy, DDM.Schur.energy_split, DDM.Schur.interior_pos, DDM.Schur.interior_unit, DDM.Schur.positive, DDM.Schur.rhs
DDM.FieldError.interior_error -> DDM.FieldError.undo, DDM.Schur.S, DDM.Schur.condensation, DDM.Schur.interior_pos, DDM.Schur.recover, DDM.Schur.rhs, _private.Companion.0.DDM.FieldError.interior_error._abel_1_2, _private.Companion.0.DDM.FieldError.interior_error._simp_1_1
DDM.FieldError.invisible -> DDM.Schur.S, DDM.Schur.condensation, DDM.Schur.energy, DDM.Schur.recover, DDM.Schur.rhs
DDM.FieldError.trace_error -> DDM.Schur.S, DDM.Schur.condensation, DDM.Schur.recover, DDM.Schur.rhs
DDM.Floating.ambiguity -> DDM.Floating.PSD, DDM.Floating.Sym, DDM.Floating.Transpose, DDM.Floating.zero_energy
DDM.Floating.compatible -> DDM.Floating.Sym, DDM.Floating.orthogonal_range
DDM.Floating.dual_energy -> DDM.Floating.InverseOnRange, DDM.Floating.PSD, DDM.Floating.Sym, DDM.Floating.Transpose, DDM.Floating.solve, DDM.Floating.variations, DDM.Floating.zero_energy
DDM.Floating.dual_independent -> DDM.Floating.InverseOnRange, DDM.Floating.Sym, DDM.Floating.solve
DDM.Floating.dual_reduction -> DDM.Floating.Balanced, DDM.Floating.InverseOnRange, DDM.Floating.Sym, DDM.Floating.compatible, DDM.Floating.solve
DDM.Floating.dual_symmetry -> DDM.Floating.InverseOnRange, DDM.Floating.Sym, DDM.Floating.Transpose, DDM.Floating.solve, DDM.Floating.variations
DDM.Floating.inverse_exists -> DDM.Floating.InverseOnRange
DDM.Floating.orthogonal_range -> DDM.Floating.Sym
DDM.Floating.pairing -> DDM.Floating.Sym, DDM.Floating.pairing._proof_1
DDM.Floating.pairing._proof_1 -> DDM.Floating.Sym
DDM.Floating.pairing_linear -> DDM.Floating.Sym, DDM.Floating.pairing
DDM.Floating.pairing_positive -> DDM.Floating.PSD, DDM.Floating.Sym, DDM.Floating.pairing, DDM.Floating.zero_energy
DDM.Floating.pairing_symm -> DDM.Floating.Sym, DDM.Floating.pairing
DDM.Floating.projected -> DDM.Floating.Balanced, DDM.Floating.InverseOnRange, DDM.Floating.Sym, DDM.Floating.dual_reduction
DDM.Floating.saddle_range -> DDM.Floating.PSD, DDM.Floating.Sym, DDM.Floating.Transpose, DDM.Floating.zero_energy
DDM.Floating.solvable -> DDM.Floating.Balanced, DDM.Floating.PSD, DDM.Floating.Sym, DDM.Floating.Transpose, DDM.Floating.saddle_range
DDM.Floating.solve -> DDM.Floating.InverseOnRange, DDM.Floating.Sym, DDM.Floating.compatible
DDM.Floating.unique_saddle -> DDM.Floating.Balanced, DDM.Floating.PSD, DDM.Floating.Sym, DDM.Floating.Transpose, DDM.Floating.ambiguity, DDM.Floating.solvable
DDM.Floating.variations -> DDM.Floating.Transpose
DDM.Floating.zero_energy -> DDM.Floating.PSD, DDM.Floating.Sym
DDM.FullGuard.barrier -> DDM.FullGuard.Weighted
DDM.FullGuard.component -> DDM.FullGuard.scale, DDM.FullGuard.scale.eq_1
DDM.FullGuard.contracts -> DDM.FullGuard.Weighted, DDM.FullGuard.component, DDM.FullGuard.scale
DDM.FullGuard.convergence -> DDM.Error.exact_limit, DDM.FullGuard.Weighted, DDM.FullGuard.component, DDM.FullGuard.pick, DDM.FullGuard.posterior, DDM.FullGuard.residual, DDM.FullGuard.scale, DDM.FullGuard.step
DDM.FullGuard.geometric -> DDM.FullGuard.Weighted, DDM.FullGuard.pick, DDM.FullGuard.residual, DDM.FullGuard.scale, DDM.FullGuard.step
DDM.FullGuard.pick -> DDM.FullGuard.residual, DDM.FullGuard.scale
DDM.FullGuard.posterior -> DDM.FullGuard.Weighted, DDM.FullGuard.contracts, DDM.FullGuard.residual, DDM.FullGuard.scale
DDM.FullGuard.residual.eq_1 -> DDM.FullGuard.residual
DDM.FullGuard.scale.eq_1 -> DDM.FullGuard.scale
DDM.FullGuard.step -> DDM.FullGuard.Weighted, DDM.FullGuard.contracts, DDM.FullGuard.pick, DDM.FullGuard.residual, DDM.FullGuard.scale, _private.Companion.0.DDM.FullGuard.step._abel_1_2
DDM.FullGuard.stop -> DDM.FullGuard.Weighted, DDM.FullGuard.component, DDM.FullGuard.posterior, DDM.FullGuard.residual, DDM.FullGuard.scale
DDM.FullGuard.uniform_stop -> DDM.FullGuard.residual, DDM.FullGuard.residual.eq_1, DDM.FullGuard.upper
DDM.FullGuard.upper -> DDM.Nodal.comparison
DDM.Nodal.assembly -> DDM.Nodal.Rows, DDM.Nodal.row_bound
DDM.Nodal.certificate -> DDM.Nodal.Rows, DDM.Nodal.assembly, DDM.Nodal.interface_budget, DDM.Nodal.lifted, DDM.Schur.S, DDM.Schur.rhs
DDM.Nodal.interface_budget -> DDM.FieldError.trace_error, DDM.FieldError.undo, DDM.Nodal.Rows, DDM.Nodal.row_bound, DDM.Schur.S, DDM.Schur.positive, DDM.Schur.rhs
DDM.Nodal.lifted -> DDM.Nodal.Rows, DDM.Nodal.maximum, DDM.Nodal.row_bound, DDM.Schur.S, DDM.Schur.condensation, DDM.Schur.inner_row, DDM.Schur.interior_pos, DDM.Schur.interior_unit, DDM.Schur.recover, DDM.Schur.rhs, _private.Companion.0.DDM.Nodal.lifted._abel_1_1
DDM.Nodal.maximum -> DDM.Nodal.one_side
DDM.Nodal.one_side -> DDM.Nodal.comparison, DDM.Nodal.negative_rows
DDM.Nodal.row_bound -> DDM.Nodal.Rows
DDM.Sharp.Pair.bound -> DDM.Sharp.Pair, DDM.Sharp.cancel_norm
DDM.Sharp.Pair.exact_power -> DDM.Sharp.Pair, DDM.Sharp.Pair.power, DDM.Sharp.Pair.square, _private.Companion.0.DDM.Sharp.Pair.exact_power._proof_1_1, _private.Companion.0.DDM.Sharp.Pair.exact_power._proof_1_2
DDM.Sharp.Pair.flip -> DDM.Sharp.Pair
DDM.Sharp.Pair.power -> DDM.Sharp.Pair, DDM.Sharp.Pair.prod
DDM.Sharp.Pair.prod -> DDM.Sharp.Pair
DDM.Sharp.Pair.square -> DDM.Sharp.Pair, DDM.Sharp.Pair.bound, DDM.Sharp.Pair.flip
DDM.Sharp.friedrichs -> DDM.Sharp.Bounds, DDM.Sharp.least, DDM.Sharp.rate, DDM.VonNeumann.projectable
DDM.Sharp.geometric_iff -> DDM.ClosedSum.BoundedSplit, DDM.ClosedSum.lift, DDM.ClosedSum.reduced, DDM.Sharp.nonexpansive, DDM.Sharp.range_reduced, DDM.Sharp.reduce, DDM.VonNeumann.projectable
DDM.Sharp.idempotent -> DDM.Sharp.absorb, DDM.Sharp.reduce
DDM.Sharp.least -> DDM.Sharp.Bounds, DDM.Sharp.cancel_norm, DDM.Sharp.fix_reduced, DDM.Sharp.nonexpansive, DDM.Sharp.pythagoras, DDM.Sharp.range_reduced, DDM.Sharp.reduce, DDM.Sharp.reduced_pair
DDM.Sharp.nonexpansive -> DDM.Sharp.cancel_norm, DDM.Sharp.pythagoras
DDM.Sharp.odd_power -> DDM.Sharp.Pair, DDM.Sharp.Pair.exact_power, DDM.Sharp.Pair.flip, DDM.Sharp.Pair.power, DDM.Sharp.Pair.prod, DDM.Sharp.Pair.square, _private.Companion.0.DDM.Sharp.odd_power._proof_1_1, _private.Companion.0.DDM.Sharp.odd_power._proof_1_2
DDM.Sharp.pythagoras -> DDM.Sharp.fix_reduced, DDM.Sharp.range_reduced, DDM.Sharp.reduced_pair
DDM.Sharp.range_reduced -> DDM.Sharp.absorb
DDM.Sharp.rate -> DDM.Sharp.Pair.prod, DDM.Sharp.idempotent, DDM.Sharp.odd_power, DDM.Sharp.reduce, DDM.Sharp.reduced_pair, DDM.Sharp.remove_power
DDM.Sharp.reduce -> DDM.Sharp.absorb
DDM.Sharp.reduced_pair -> DDM.Sharp.Pair
DDM.Sharp.remove_power -> DDM.Sharp.absorb
DDM.Sharp.schwarz -> DDM.Sharp.Bounds, DDM.Sharp.friedrichs, DDM.VonNeumann.projectable
DDM.Sharp.schwarz_uniform_iff -> DDM.ClosedSum.orthogonal_iff, DDM.Sharp.geometric_iff, DDM.Sharp.least, DDM.Sharp.uniform_iff, DDM.VonNeumann.projectable
DDM.Sharp.uniform_iff -> DDM.Sharp.Bounds, DDM.Sharp.friedrichs, DDM.VonNeumann.projectable, _private.Companion.0.DDM.Sharp.uniform_iff._proof_1_1
_private.Companion.0.DDM.Complement.unit_iff._proof_1_3 -> DDM.Complement.dual, DDM.Complement.primal
```

</details>

<details>
<summary>Complete Lean source · Companion.lean</summary>

```lean
module
public import DDM.Schur
public import DDM.ClosedSum
public import DDM.XZ
public import DDM.MatrixEnergy
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section
noncomputable section

namespace DDM.FieldError
open Matrix DDM.Schur
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I] [DecidableEq J]
variable {A : Matrix I I ℝ} {B : Matrix I J ℝ} {D : Matrix J J ℝ}

theorem undo [DecidableEq L] {M : Matrix L L ℝ} (hm : M.PosDef) (x : L → ℝ) :
    M⁻¹ *ᵥ (M *ᵥ x) = x := by
  rw [mulVec_mulVec, M.nonsing_inv_mul (M.isUnit_iff_isUnit_det.mp hm.isUnit), one_mulVec]

theorem dual [DecidableEq L] {M : Matrix L L ℝ} (hm : M.PosDef) (x : L → ℝ) :
    energy M x = energy M⁻¹ (M *ᵥ x) := by
  rw [energy, energy, undo hm, star_trivial, star_trivial, dotProduct_comm]

variable (hk : (fromBlocks A B Bᴴ D).PosDef)
  {f u : I → ℝ} {g v : J → ℝ}
  (hs : (fromBlocks A B Bᴴ D) *ᵥ Sum.elim u v = Sum.elim f g)
include hk

omit [DecidableEq J] in
theorem correction (U : I → ℝ) (t : J → ℝ) (f : I → ℝ) (g : J → ℝ) :
    S A B D *ᵥ t - rhs A B f g =
    Bᴴ *ᵥ U + D *ᵥ t - g - Bᴴ *ᵥ (A⁻¹ *ᵥ (A *ᵥ U + B *ᵥ t - f)) := by
  simp only [S, rhs, sub_mulVec, mulVec_sub, mulVec_add, ← mulVec_mulVec, undo (interior_pos hk)]
  abel

include hs
omit [DecidableEq J] in
theorem interior_error (U : I → ℝ) (t : J → ℝ) :
    U - u + (A⁻¹ * B) *ᵥ (t - v) = A⁻¹ *ᵥ (A *ᵥ U + B *ᵥ t - f) := by
  rw [((condensation hk f u g v).mp hs).1]
  simp only [recover, ← mulVec_mulVec, mulVec_sub, mulVec_add, undo (interior_pos hk)]
  abel

omit [DecidableEq J] in
theorem trace_error (t : J → ℝ) :
    S A B D *ᵥ (t - v) = S A B D *ᵥ t - rhs A B f g := by
  rw [mulVec_sub, ((condensation hk f u g v).mp hs).2]

theorem full_energy (U : I → ℝ) (t : J → ℝ) :
    energy (fromBlocks A B Bᴴ D) (Sum.elim (U - u) (t - v)) =
    energy A⁻¹ (A *ᵥ U + B *ᵥ t - f) + energy (S A B D)⁻¹ (S A B D *ᵥ t - rhs A B f g) := by
  rw [energy_split hk, interior_error hk hs, dual (positive hk), trace_error hk hs,
    dual (interior_pos hk), mulVec_mulVec, A.mul_nonsing_inv
      (A.isUnit_iff_isUnit_det.mp (interior_unit hk)), one_mulVec]

theorem exact_lift (U : I → ℝ) (t : J → ℝ) (hi : A *ᵥ U + B *ᵥ t = f) :
    energy (fromBlocks A B Bᴴ D) (Sum.elim (U - u) (t - v)) =
    energy (S A B D)⁻¹ (Bᴴ *ᵥ U + D *ᵥ t - g) := by
  rw [full_energy hk hs, correction hk, hi, sub_self]
  simp [energy]


omit [DecidableEq J] in
theorem invisible (U : I → ℝ) (hu : U ≠ u) :
    S A B D *ᵥ v - rhs A B f g = 0 ∧
    0 < energy (fromBlocks A B Bᴴ D) (Sum.elim (U - u) (v - v)) := by
  refine ⟨sub_eq_zero.mpr ((condensation hk f u g v).mp hs).2, ?_⟩
  apply hk.dotProduct_mulVec_pos
  intro he
  exact hu (sub_eq_zero.mp (funext fun i => congrFun he (Sum.inl i)))

end DDM.FieldError

namespace DDM.Nodal
open Matrix DDM.Schur DDM.FieldError
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]

def Rows {I J : Type*} [Fintype J] (M : Matrix I J ℝ) (a : ℝ) : Prop :=
  ∀ i, ∑ j, |M i j| ≤ a

omit [Fintype I] in
theorem row_bound {M : Matrix I J ℝ} {a e : ℝ} (h : Rows M a) (he : 0 ≤ e)
    {x : J → ℝ} (hx : ∀ j, |x j| ≤ e) (i : I) : |(M *ᵥ x) i| ≤ a * e := by
  change |∑ j, M i j * x j| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (h i) he)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

variable {A : Matrix I I ℝ} {B : Matrix I J ℝ} {D : Matrix J J ℝ}

theorem comparison (ha : A.PosDef) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    {x : I → ℝ} (hx : ∀ i, 0 ≤ (A *ᵥ x) i) : ∀ i, 0 ≤ x i := by
  let w := fun i => max (-x i) 0
  have hw (i : I) : 0 ≤ w i := le_max_right _ _
  have hc : w ⬝ᵥ (A *ᵥ (x + w)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    change w i * (∑ j, A i j * (x j + w j)) ≤ 0
    rw [Finset.mul_sum]
    apply Finset.sum_nonpos
    intro j _
    by_cases h : i = j
    · subst j
      rcases le_total 0 (x i) with h | h
      · simp [w, max_eq_right (neg_nonpos.mpr h)]
      · simp [w, max_eq_left (neg_nonneg.mpr h)]
    · exact mul_nonpos_of_nonneg_of_nonpos (hw i)
        (mul_nonpos_of_nonpos_of_nonneg (hoff i j h)
          (neg_le_iff_add_nonneg.mp (neg_le.mp (le_max_left (-x j) 0))))
  have he : w = 0 := by
    by_contra hn
    have hp := ha.dotProduct_mulVec_pos hn
    rw [star_trivial] at hp
    rw [mulVec_add, dotProduct_add] at hc
    have hz : 0 ≤ w ⬝ᵥ (A *ᵥ x) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hx i)
    exact (not_lt.mpr hc) (add_pos_of_nonneg_of_pos hz hp)
  intro i
  have hi := congrFun he i
  exact neg_nonpos.mp ((le_max_left (-x i) 0).trans_eq hi)

omit [Fintype I] in
theorem negative_rows (hb : ∀ i j, B i j ≤ 0) {x y : J → ℝ} (hle : ∀ j, x j ≤ y j)
    (i : I) : (B *ᵥ y) i ≤ (B *ᵥ x) i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonpos_left (hle j) (hb i j)

theorem one_side (ha : A.PosDef) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hb : ∀ i j, B i j ≤ 0) (hrows : ∀ i, 0 ≤ (A *ᵥ 1 + B *ᵥ 1) i)
    {a : I → ℝ} {b : J → ℝ} (heq : A *ᵥ a + B *ᵥ b = 0)
    {e : ℝ} (he : 0 ≤ e) (h : ∀ j, b j ≤ e) (i : I) : a i ≤ e := by
  have hp : ∀ k, 0 ≤ (A *ᵥ (e • (1 : I → ℝ) - a)) k := by
    intro k
    have hf := congrFun heq k
    have hg := mul_nonneg he (hrows k)
    have ht := negative_rows hb (x := b) (y := e • (1 : J → ℝ))
      (fun j => by simpa using h j) k
    simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, mul_add] at ht hg hf ⊢
    linarith only [ht, hg, hf]
  simpa using comparison ha hoff hp i

theorem maximum (ha : A.PosDef) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hb : ∀ i j, B i j ≤ 0) (hrows : ∀ i, 0 ≤ (A *ᵥ 1 + B *ᵥ 1) i)
    {a : I → ℝ} {b : J → ℝ} (heq : A *ᵥ a + B *ᵥ b = 0)
    {e : ℝ} (he : 0 ≤ e) (h : ∀ j, |b j| ≤ e) (i : I) : |a i| ≤ e := by
  have hn : A *ᵥ (-a) + B *ᵥ (-b) = 0 := by
    rw [mulVec_neg, mulVec_neg, ← neg_add, heq, neg_zero]
  apply abs_le.mpr
  refine ⟨neg_le.mp ?_, one_side ha hoff hb hrows heq he (fun j => (abs_le.mp (h j)).2) i⟩
  exact one_side ha hoff hb hrows hn he (fun j => neg_le.mp (abs_le.mp (h j)).1) i

omit [Fintype J] in
theorem assembly {W : Matrix J L ℝ} {w e p : ℝ} (hw : Rows W w)
    (he : 0 ≤ e) {x : L → ℝ} (hx : ∀ l, |x l| ≤ e)
    {r : J → ℝ} (hp : ∀ j, |(r + W *ᵥ x) j| ≤ p) (j : J) :
    |r j| ≤ p + w * e := by
  calc
    |r j| = |(r + W *ᵥ x) j - (W *ᵥ x) j| := by rw [Pi.add_apply, add_sub_cancel_right]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add (hp j) (row_bound hw he hx j))

variable [DecidableEq I] [DecidableEq J]
    (hk : (fromBlocks A B Bᴴ D).PosDef)
    {f u : I → ℝ} {g v : J → ℝ}
    (hs : (fromBlocks A B Bᴴ D) *ᵥ Sum.elim u v = Sum.elim f g)
include hk hs

theorem interface_budget {t : J → ℝ} {s p : ℝ} (hS : Rows (S A B D)⁻¹ s)
    (hp : 0 ≤ p) (hr : ∀ j, |(S A B D *ᵥ t - rhs A B f g) j| ≤ p)
    (j : J) : |(t - v) j| ≤ s * p := by
  rw [← trace_error hk hs] at hr
  have h := row_bound hS hp hr j
  rw [undo (positive hk)] at h
  exact h

omit [DecidableEq J] in
theorem lifted {a e : ℝ} (hA : Rows A⁻¹ a)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hb : ∀ i j, B i j ≤ 0)
    (hrows : ∀ i, 0 ≤ (A *ᵥ 1 + B *ᵥ 1) i)
    {U : I → ℝ} {t : J → ℝ} (he : 0 ≤ e)
    (hi : ∀ i, |(A *ᵥ U + B *ᵥ t - f) i| ≤ e)
    {b : ℝ} (hn : 0 ≤ b) (ht : ∀ j, |(t - v) j| ≤ b)
    (i : I) : |(U - u) i| ≤ a * e + b := by
  let z := A⁻¹ *ᵥ (A *ᵥ U + B *ᵥ t - f)
  have ha := (inner_row hk f u v).mpr ((condensation hk f u g v).mp hs).1
  have heq : A *ᵥ (U - u - z) + B *ᵥ (t - v) = 0 := by
    simp only [mulVec_sub]
    have hz : A *ᵥ z = A *ᵥ U + B *ᵥ t - f := by
      unfold z
      rw [mulVec_mulVec, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp (interior_unit hk)),
        one_mulVec]
    rw [hz, ← ha]
    abel
  have hbnd := maximum (interior_pos hk) hoff hb hrows heq hn ht i
  calc
    |(U - u) i| = |z i + (U - u - z) i| := by rw [Pi.sub_apply (U - u), add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (row_bound hA he hi i) hbnd)

theorem certificate {a s w e p d : ℝ} (hA : Rows A⁻¹ a) (hS : Rows (S A B D)⁻¹ s)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hb : ∀ i j, B i j ≤ 0)
    (hrows : ∀ i, 0 ≤ (A *ᵥ 1 + B *ᵥ 1) i)
    {U : I → ℝ} {t : J → ℝ} (he : 0 ≤ e)
    (hi : ∀ i, |(A *ᵥ U + B *ᵥ t - f) i| ≤ e)
    {W : Matrix J L ℝ} {x : L → ℝ} (hw : Rows W w) (hd : 0 ≤ d)
    (hx : ∀ l, |x l| ≤ d)
    (hr : ∀ j, |(S A B D *ᵥ t - rhs A B f g + W *ᵥ x) j| ≤ p)
    (ha : 0 ≤ a) (hn : 0 ≤ s) (hp : 0 ≤ p) (hw0 : 0 ≤ w)
    (k : I ⊕ J) : |Sum.elim (U - u) (t - v) k| ≤ a * e + s * (p + w * d) := by
  have hq := add_nonneg hp (mul_nonneg hw0 hd)
  have ht := interface_budget hk hs hS hq (assembly hw hd hx hr)
  cases k with
  | inl i => exact lifted hk hs hA hoff hb hrows he hi (mul_nonneg hn hq) ht i
  | inr j => exact (ht j).trans (le_add_of_nonneg_left (mul_nonneg ha he))

end DDM.Nodal

namespace DDM.Sharp
open Submodule
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {T W G H : V →L[ℝ] V}

def Pair (T W : V →L[ℝ] V) : Prop := ∀ x y, inner ℝ (T x) y = inner ℝ x (W y)

theorem Pair.flip (h : Pair T W) : Pair W T := by
  intro x y
  rw [real_inner_comm, ← h, real_inner_comm]

theorem Pair.prod (h : Pair T W) (g : Pair G H) : Pair (T * G) (H * W) := by
  intro x y
  change inner ℝ (T (G x)) y = inner ℝ x (H (W y))
  rw [h, g]

theorem Pair.power (h : Pair G G) (n : ℕ) : Pair (G ^ n) (G ^ n) := by
  induction n with
  | zero => rw [pow_zero]; intro _ _; rfl
  | succ n ih =>
    rw [pow_succ]
    have e := ih.prod h
    rw [← pow_succ', pow_succ] at e
    exact e

omit [InnerProductSpace ℝ V] in
theorem cancel_norm {x : V} {b : ℝ} (hb : 0 ≤ b)
    (h : ‖x‖ ^ 2 ≤ b * ‖x‖) : ‖x‖ ≤ b := by
  by_cases hx : x = 0
  · simpa [hx] using hb
  rw [sq] at h
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp h

theorem Pair.bound (h : Pair T W) : ‖T‖ ≤ ‖W‖ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
  intro x hx
  apply cancel_norm (norm_nonneg _)
  calc
    ‖T x‖ ^ 2 = inner ℝ x (W (T x)) := by rw [← h, real_inner_self_eq_norm_sq]
    _ ≤ ‖x‖ * ‖W (T x)‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖W‖ * ‖T x‖ := by rw [hx, one_mul]; exact W.le_opNorm _

theorem Pair.square (h : Pair T W) : ‖W * T‖ = ‖T‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h.flip.bound (norm_nonneg _))
  have hu : ‖T‖ ≤ Real.sqrt ‖W * T‖ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro x hx
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
    calc
      ‖T x‖ ^ 2 = inner ℝ x ((W * T) x) := by
        change _ = inner ℝ x (W (T x))
        rw [← h, real_inner_self_eq_norm_sq]
      _ ≤ ‖x‖ * ‖(W * T) x‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖W * T‖ := by
        have hl := (W * T).le_opNorm x
        simpa only [hx, mul_one, one_mul] using
          (mul_le_mul_of_nonneg_left hl (norm_nonneg x))
  exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq (Real.sq_sqrt (norm_nonneg _))

theorem Pair.exact_power (h : Pair G G) (n : ℕ) : ‖G ^ (n + 1)‖ = ‖G‖ ^ (n + 1) := by
  rcases subsingleton_or_nontrivial V with ht | ht
  · have he : G = 0 := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
    simp [he]
  by_cases hz : G = 0
  · simp [hz]
  induction n with
  | zero => simp
  | succ n ih =>
    refine (norm_pow_le _ _).antisymm ?_
    apply (mul_le_mul_iff_left₀ (pow_pos (norm_pos_iff.mpr hz) n)).mp
    calc
      ‖G‖ ^ (n + 1 + 1) * ‖G‖ ^ n = (‖G‖ ^ (n + 1)) ^ 2 := by
        rw [← pow_add, ← pow_mul, show n + 1 + 1 + n = (n + 1) * 2 by omega]
      _ = ‖G ^ (n + 1 + 1) * G ^ n‖ := by
        rw [← ih, ← (h.power (n + 1)).square, ← pow_add, ← pow_add,
          show n + 1 + 1 + n = n + 1 + (n + 1) by omega]
      _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le G n)
        (norm_nonneg _))

theorem odd_power (h : Pair T W) (hstep : T * (W * T) = T * T) (n : ℕ) :
    ‖T ^ (n + 1)‖ = ‖T‖ ^ (2 * n + 1) := by
  have hword : T ^ (n + 1) = T * (W * T) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ih, ← mul_assoc, ← hstep, mul_assoc, ← pow_succ']
  have hg := h.flip.prod h
  have ha := (h.prod (hg.power n)).square
  rw [mul_assoc, ← mul_assoc W, ← pow_succ', ← pow_add,
    show n + (n + 1) = n + n + 1 by omega, hg.exact_power (n + n), h.square] at ha
  rw [hword]
  apply (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).mp
  rw [← ha, ← pow_mul, ← pow_mul, show 2 * (n + n + 1) = (2 * n + 1) * 2 by omega]

variable {A B C : Submodule ℝ V}
  [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] [C.HasOrthogonalProjection]

theorem absorb (h : C ≤ A) : A.starProjection * C.starProjection = C.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  exact starProjection_eq_self_iff.mpr (h (C.starProjection_apply_mem x))

theorem reduce (ha : C ≤ A) (hb : C ≤ B) :
    (B.starProjection - C.starProjection) * (A.starProjection - C.starProjection) =
    B.starProjection * A.starProjection - C.starProjection := by
  have e : C.starProjection * A.starProjection = C.starProjection :=
    starProjection_comp_starProjection_of_le ha
  rw [sub_mul, mul_sub, mul_sub, absorb hb, e, absorb (le_refl C), sub_self, sub_zero]

theorem reduced_pair (A C : Submodule ℝ V)
    [A.HasOrthogonalProjection] [C.HasOrthogonalProjection] :
    Pair (A.starProjection - C.starProjection) (A.starProjection - C.starProjection) := by
  intro x y
  simp only [sub_apply, inner_sub_left, inner_sub_right,
    inner_starProjection_left_eq_right]

theorem idempotent (ha : C ≤ A) :
    (A.starProjection - C.starProjection) * (A.starProjection - C.starProjection) =
    A.starProjection - C.starProjection := by
  rw [reduce ha ha, absorb (le_refl A)]

theorem remove_power (ha : C ≤ A) (hb : C ≤ B) (n : ℕ) :
    (B.starProjection * A.starProjection) ^ (n + 1) - C.starProjection =
    (B.starProjection * A.starProjection - C.starProjection) ^ (n + 1) := by
  have e : C.starProjection * (B.starProjection * A.starProjection) = C.starProjection := by
    have eb : C.starProjection * B.starProjection = C.starProjection :=
      starProjection_comp_starProjection_of_le hb
    rw [← mul_assoc, eb]
    exact starProjection_comp_starProjection_of_le ha
  have d : ∀ k : ℕ, (B.starProjection * A.starProjection) ^ k * C.starProjection =
      C.starProjection := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, mul_assoc, absorb ha, absorb hb]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n + 1), pow_succ _ (n + 1), ← ih, sub_mul, mul_sub, mul_sub,
      e, absorb (le_refl C), d, sub_self, sub_zero]

theorem rate (ha : C ≤ A) (hb : C ≤ B) (n : ℕ) :
    ‖(B.starProjection * A.starProjection) ^ (n + 1) - C.starProjection‖ =
    ‖B.starProjection * A.starProjection - C.starProjection‖ ^ (2 * n + 1) := by
  rw [remove_power ha hb, ← reduce ha hb]
  apply odd_power ((reduced_pair B C).prod (reduced_pair A C))
  generalize hx : A.starProjection - C.starProjection = X
  generalize hy : B.starProjection - C.starProjection = Y
  have x2 := idempotent ha
  have y2 := idempotent hb
  rw [hx] at x2
  rw [hy] at y2
  rw [← mul_assoc, ← mul_assoc (Y * X) X Y, mul_assoc Y X X, x2,
    mul_assoc (Y * X) Y, ← mul_assoc Y Y X, y2]

theorem range_reduced (ha : C ≤ A) (x : V) :
    (A.starProjection - C.starProjection) x ∈ A ⊓ Cᗮ := by
  constructor
  · exact A.sub_mem (A.starProjection_apply_mem x) (ha (C.starProjection_apply_mem x))
  have e : C.starProjection * A.starProjection = C.starProjection :=
    starProjection_comp_starProjection_of_le ha
  apply (starProjection_apply_eq_zero_iff C).mp
  rw [sub_apply, map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (e.trans (absorb (le_refl C)).symm) x)

theorem fix_reduced {x : V} (hx : x ∈ A ⊓ Cᗮ) :
    (A.starProjection - C.starProjection) x = x := by
  rw [sub_apply, starProjection_eq_self_iff.mpr hx.1,
    (starProjection_apply_eq_zero_iff C).mpr hx.2, sub_zero]

theorem pythagoras (ha : C ≤ A) (x : V) :
    inner ℝ x ((A.starProjection - C.starProjection) x) =
    ‖(A.starProjection - C.starProjection) x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, reduced_pair A C, fix_reduced (range_reduced ha x)]

theorem nonexpansive (ha : C ≤ A) (x : V) :
    ‖(A.starProjection - C.starProjection) x‖ ≤ ‖x‖ := by
  apply cancel_norm (norm_nonneg _)
  rw [← pythagoras ha]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

def Bounds (A B C : Submodule ℝ V) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ x ∈ A ⊓ Cᗮ, ∀ y ∈ B ⊓ Cᗮ, |inner ℝ x y| ≤ c * ‖x‖ * ‖y‖}

theorem least (ha : C ≤ A) (hb : C ≤ B) :
    IsLeast (Bounds A B C) ‖B.starProjection * A.starProjection - C.starProjection‖ := by
  rw [← reduce ha hb]
  let X := A.starProjection - C.starProjection
  let Y := B.starProjection - C.starProjection
  constructor
  · refine ⟨norm_nonneg _, ?_⟩
    intro x hx y hy
    have e : inner ℝ ((Y * X) x) y = inner ℝ x y := by
      change inner ℝ (Y (X x)) y = _
      rw [reduced_pair B C, fix_reduced hx, fix_reduced hy]
    rw [← e]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((Y * X).le_opNorm x) (norm_nonneg _))
  · rintro c ⟨hc, h⟩
    apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro x
    apply cancel_norm (mul_nonneg hc (norm_nonneg x))
    have e := h (X x) (range_reduced ha x) (Y (X x)) (range_reduced hb _)
    rw [pythagoras hb, abs_of_nonneg (sq_nonneg _)] at e
    exact e.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (nonexpansive ha x) hc) (norm_nonneg _))

variable [CompleteSpace V]
attribute [local instance] DDM.VonNeumann.projectable

theorem friedrichs (A B : Submodule ℝ V) [A.HasOrthogonalProjection]
    [B.HasOrthogonalProjection] :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, IsLeast (Bounds A B (A ⊓ B)) c ∧
      ∀ n : ℕ, ‖(B.starProjection * A.starProjection) ^ (n + 1) -
        (A ⊓ B).starProjection‖ = c ^ (2 * n + 1) := by
  have ha : A ⊓ B ≤ A := inf_le_left
  have hb : A ⊓ B ≤ B := inf_le_right
  refine ⟨_, ⟨norm_nonneg _, (least ha hb).2 ?_⟩, least ha hb, rate ha hb⟩
  refine ⟨zero_le_one, fun x _ y _ => ?_⟩
  rw [one_mul]
  exact abs_real_inner_le_norm _ _

theorem schwarz (A B : Submodule ℝ V) [A.HasOrthogonalProjection]
    [B.HasOrthogonalProjection] :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, IsLeast (Bounds Aᗮ Bᗮ (Aᗮ ⊓ Bᗮ)) c ∧
      ∀ n : ℕ, ‖((1 - B.starProjection) * (1 - A.starProjection)) ^ (n + 1) -
        (Aᗮ ⊓ Bᗮ).starProjection‖ = c ^ (2 * n + 1) := by
  have h := friedrichs Aᗮ Bᗮ
  rw [starProjection_orthogonal B, starProjection_orthogonal A] at h
  exact h

open Filter Topology

theorem uniform_iff (A B : Submodule ℝ V) [A.HasOrthogonalProjection]
    [B.HasOrthogonalProjection] {c : ℝ} (hc : IsLeast (Bounds A B (A ⊓ B)) c) :
    Tendsto (fun n : ℕ => ‖(B.starProjection * A.starProjection) ^ (n + 1) -
      (A ⊓ B).starProjection‖) atTop (𝓝 0) ↔ c < 1 := by
  obtain ⟨d, hd, hmin, hrate⟩ := friedrichs A B
  have he := hc.unique hmin
  subst d
  simp_rw [hrate]
  constructor
  · intro h
    by_contra! hn
    have hh : c = 1 := le_antisymm hd.2 hn
    have hh' : Tendsto (fun n : ℕ => c ^ (2 * n + 1)) atTop (𝓝 1) := by
      simp only [hh, one_pow]
      exact tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique h hh')
  · intro h
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one hd.1 h).comp
    exact tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id

theorem geometric_iff (A B : Submodule ℝ V) [A.HasOrthogonalProjection]
    [B.HasOrthogonalProjection] :
    IsClosed (↑(A ⊔ B) : Set V) ↔
      ‖B.starProjection * A.starProjection - (A ⊓ B).starProjection‖ < 1 := by
  let C := A ⊓ B
  have ha : C ≤ A := inf_le_left
  have hb : C ≤ B := inf_le_right
  let T := B.starProjection * A.starProjection - C.starProjection
  constructor
  · intro h
    obtain ⟨K, hk, hs⟩ := ClosedSum.lift A B h
    have hr : 0 ≤ K ^ 2 / (K ^ 2 + 1) := by positivity
    have hl : Real.sqrt (K ^ 2 / (K ^ 2 + 1)) < 1 := by
      exact (Real.sqrt_lt_sqrt hr (show K ^ 2 / (K ^ 2 + 1) < 1 from
        (div_lt_one (by positivity)).mpr (by linarith))).trans_eq Real.sqrt_one
    apply lt_of_le_of_lt _ hl
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro x hx
    let u := (A.starProjection - C.starProjection) x
    have hu : u ∈ A ⊓ Cᗮ := range_reduced ha x
    have hq : ‖u‖ ≤ 1 := (nonexpansive ha x).trans_eq hx
    let q := B.starProjection u
    have hmem : q ∈ B := B.starProjection_apply_mem u
    have hd : ‖u‖ ≤ K * ‖u - q‖ := by
      obtain ⟨a, ha', b, hb', e, hm⟩ := hs (u - q)
        (mem_sup.mpr ⟨u, hu.1, -q, B.neg_mem hmem, (sub_eq_add_neg _ _).symm⟩)
      have he : a - u = -q - b := by
        rw [sub_eq_add_neg] at e
        rw [sub_eq_sub_iff_add_eq_add, add_comm (-q)]
        exact e
      have hi : a - u ∈ C := ⟨A.sub_mem ha' hu.1, he.symm ▸ B.sub_mem (B.neg_mem hmem) hb'⟩
      have hz := (mem_orthogonal _ _).mp hu.2 _ hi
      have heq := norm_add_sq_real (a - u) u
      rw [sub_add_cancel, hz, mul_zero, add_zero] at heq
      apply le_trans _ (max_le_iff.mp hm).1
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), heq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have heq : ‖u‖ ^ 2 = ‖q‖ ^ 2 + ‖u - q‖ ^ 2 := by
      simpa only [starProjection_orthogonal_val] using B.norm_sq_eq_add_norm_sq_starProjection u
    have htx : T x = q := by
      unfold T
      rw [← reduce ha hb]
      change (B.starProjection - C.starProjection) u = _
      rw [sub_apply, (starProjection_apply_eq_zero_iff C).mpr hu.2, sub_zero]
    change ‖T x‖ ≤ _
    rw [htx, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hr,
      le_div_iff₀ (by positivity)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [mul_pow] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
    rw [one_pow] at h2
    have h3 : ‖q‖ ^ 2 + ‖u - q‖ ^ 2 ≤ 1 := heq ▸ h2
    linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg K), h1, heq, sq_nonneg ‖u - q‖]
  · intro hc
    have hp : 0 < 1 - ‖T‖ := sub_pos.mpr hc
    apply ClosedSum.reduced A B (inv_pos.mpr hp)
    intro u hu hj v hv
    have htx : T u = B.starProjection u := by
      change B.starProjection (A.starProjection u) - C.starProjection u = _
      rw [starProjection_eq_self_iff.mpr hu, (starProjection_apply_eq_zero_iff C).mpr hj,
        sub_zero]
    have h1 := T.le_opNorm u
    rw [htx] at h1
    have h2 := Bᗮ.norm_starProjection_apply_le (u + v)
    rw [starProjection_orthogonal_val, map_add, starProjection_eq_self_iff.mpr hv,
      add_sub_add_right_eq_sub] at h2
    have h3 := norm_add_le (u - B.starProjection u) (B.starProjection u)
    rw [sub_add_cancel] at h3
    rw [← div_eq_inv_mul, le_div_iff₀ hp]
    linarith only [h1, h2, h3]

theorem schwarz_uniform_iff (A B : Submodule ℝ V) [A.HasOrthogonalProjection]
    [B.HasOrthogonalProjection] :
    Tendsto (fun n : ℕ => ‖((1 - B.starProjection) * (1 - A.starProjection)) ^ (n + 1) -
      (Aᗮ ⊓ Bᗮ).starProjection‖) atTop (𝓝 0) ↔ IsClosed (↑(A ⊔ B) : Set V) := by
  have h := uniform_iff Aᗮ Bᗮ (least inf_le_left inf_le_right)
  rw [← geometric_iff, ← ClosedSum.orthogonal_iff, starProjection_orthogonal B,
      starProjection_orthogonal A] at h
  exact h

end DDM.Sharp

namespace DDM.Floating
open Submodule
variable {V M : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {S H : V →ₗ[ℝ] V} {J : V →ₗ[ℝ] M} {L : M →ₗ[ℝ] V}

def Sym (S : V →ₗ[ℝ] V) : Prop := ∀ x y, inner ℝ (S x) y = inner ℝ x (S y)
def PSD (S : V →ₗ[ℝ] V) : Prop := ∀ x, 0 ≤ inner ℝ (S x) x
def InverseOnRange (S H : V →ₗ[ℝ] V) : Prop := ∀ x, S (H (S x)) = S x

theorem inverse_exists (S : V →ₗ[ℝ] V) : ∃ H, InverseOnRange S H := by
  obtain ⟨R, hr⟩ := S.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict S)
  obtain ⟨P, hp⟩ := S.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.range.subtype_injective)
  refine ⟨R.comp P, fun x => ?_⟩
  have he : P (S x) = S.rangeRestrict x :=
    DFunLike.congr_fun hp (S.rangeRestrict x)
  rw [LinearMap.comp_apply, he]
  exact congrArg Subtype.val (DFunLike.congr_fun hr (S.rangeRestrict x))

theorem orthogonal_range (hs : Sym S) : S.rangeᗮ = S.ker := by
  ext z
  rw [mem_orthogonal, LinearMap.mem_ker]
  constructor
  · intro h
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← hs]
    exact h _ ⟨S z, rfl⟩
  · rintro hz _ ⟨x, rfl⟩
    rw [hs, hz, inner_zero_right]

theorem compatible [FiniteDimensional ℝ V] (hs : Sym S) (b : V) :
    (∃ u, S u = b) ↔ b ∈ S.kerᗮ := by
  rw [← orthogonal_range hs, orthogonal_orthogonal]
  rfl

theorem zero_energy (hs : Sym S) (hp : PSD S) (x : V) :
    inner ℝ (S x) x = 0 ↔ S x = 0 := by
  refine ⟨fun hx => ?_, fun he => by rw [he, inner_zero_left]⟩
  have ha : ∀ y, inner ℝ (S x) y = 0 := by
    intro y
    by_contra hn
    let t := (inner ℝ (S y) y + 1) / (2 * inner ℝ (S x) y)
    have ht : t * (2 * inner ℝ (S x) y) = inner ℝ (S y) y + 1 :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hn)
    have e : inner ℝ (S y) x = inner ℝ (S x) y := (hs y x).trans (real_inner_comm _ _)
    have hz := hp (y - t • x)
    rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left, inner_sub_right,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right, hx, e] at hz
    linarith only [hz, ht]
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (ha (S x))

def pairing (hs : Sym S) (p q : V ⧸ S.ker) : ℝ :=
  Quotient.liftOn₂ p q (fun x y => inner ℝ (S x) y) (by
    intro x y x' y' hx hy
    have h1 : x - x' ∈ S.ker := (quotientRel_def _).mp hx
    have h2 : y - y' ∈ S.ker := (quotientRel_def _).mp hy
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h1 h2
    rw [h1, hs, h2, hs])

theorem pairing_symm (hs : Sym S) (p q : V ⧸ S.ker) :
    pairing hs p q = pairing hs q p := by
  induction p using Submodule.Quotient.induction_on with
  | H x =>
    induction q using Submodule.Quotient.induction_on with
    | H y => exact (hs x y).trans (real_inner_comm _ _)

theorem pairing_linear (hs : Sym S) (p q r : V ⧸ S.ker) (a : ℝ) :
    pairing hs (a • p + q) r = a * pairing hs p r + pairing hs q r := by
  refine Submodule.Quotient.induction_on _ p fun x => ?_
  refine Submodule.Quotient.induction_on _ q fun y => ?_
  refine Submodule.Quotient.induction_on _ r fun z => ?_
  change inner ℝ (S (a • x + y)) z = a * inner ℝ (S x) z + inner ℝ (S y) z
  rw [map_add, map_smul, inner_add_left, real_inner_smul_left]

theorem pairing_positive (hs : Sym S) (hp : PSD S) (p : V ⧸ S.ker) (hn : p ≠ 0) :
    0 < pairing hs p p := by
  revert hn
  refine Submodule.Quotient.induction_on _ p fun x hx => ?_
  apply lt_of_le_of_ne (hp x)
  intro he
  exact hx ((Submodule.Quotient.mk_eq_zero _).mpr ((zero_energy hs hp x).mp he.symm))

theorem same_class (S : V →ₗ[ℝ] V) (u v : V) :
    (Submodule.Quotient.mk u : V ⧸ S.ker) = Submodule.Quotient.mk v ↔ S u = S v := by
  rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero]

def Transpose (J : V →ₗ[ℝ] M) (L : M →ₗ[ℝ] V) : Prop :=
  ∀ x y, inner ℝ (J x) y = inner ℝ x (L y)

def Balanced (S : V →ₗ[ℝ] V) (J : V →ₗ[ℝ] M) (L : M →ₗ[ℝ] V) (f : V) (μ : M) : Prop :=
  ∃ u, S u + L μ = f ∧ J u = 0

theorem variations (ht : Transpose J L) (S : V →ₗ[ℝ] V) (η : M) :
    η ∈ (S.ker.map J)ᗮ ↔ L η ∈ S.kerᗮ := by
  rw [mem_orthogonal, mem_orthogonal]
  constructor
  · intro h x hx
    rw [← ht]
    exact h _ (mem_map.mpr ⟨x, hx, rfl⟩)
  · rintro h _ ⟨x, hx, rfl⟩
    rw [ht]
    exact h _ hx

theorem saddle_range (hs : Sym S) (hp : PSD S) (ht : Transpose J L) :
    (J.ker.map S ⊔ L.range)ᗮ = S.ker ⊓ J.ker := by
  ext x
  rw [mem_orthogonal]
  constructor
  · intro h
    have hj : J x = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [ht, real_inner_comm]
      exact h _ (mem_sup_right (show L (J x) ∈ L.range from ⟨_, rfl⟩))
    exact ⟨(zero_energy hs hp x).mp (h _ (mem_sup_left (mem_map.mpr ⟨x, hj, rfl⟩))), hj⟩
  · intro hx y hy
    have h1 : S x = 0 := hx.1
    have h2 : J x = 0 := hx.2
    obtain ⟨_, ⟨u, _, rfl⟩, _, ⟨η, rfl⟩, rfl⟩ := mem_sup.mp hy
    rw [inner_add_left, hs, h1, inner_zero_right, zero_add, real_inner_comm, ← ht, h2,
      inner_zero_left]

theorem solvable [FiniteDimensional ℝ V] (hs : Sym S) (hp : PSD S)
    (ht : Transpose J L) (f : V) :
    (∃ μ, Balanced S J L f μ) ↔ f ∈ (S.ker ⊓ J.ker)ᗮ := by
  rw [← saddle_range hs hp ht, orthogonal_orthogonal, mem_sup]
  constructor
  · rintro ⟨μ, u, he, hj⟩
    exact ⟨_, ⟨u, hj, rfl⟩, _, ⟨μ, rfl⟩, he⟩
  · rintro ⟨_, ⟨u, hj, rfl⟩, _, ⟨μ, rfl⟩, he⟩
    exact ⟨μ, u, he, hj⟩

theorem ambiguity (hs : Sym S) (hp : PSD S) (ht : Transpose J L)
    (u v : V) (μ ν : M) (he : S u + L μ = S v + L ν) (hj : J u = J v) :
    u - v ∈ S.ker ⊓ J.ker ∧ μ - ν ∈ L.ker := by
  have h1 : J (u - v) = 0 := by rw [map_sub, hj, sub_self]
  have h2 : S (u - v) = L (ν - μ) := by
    rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, add_comm (L ν)]
    exact he
  have h3 : S (u - v) = 0 := by
    apply (zero_energy hs hp _).mp
    rw [h2, real_inner_comm, ← ht, h1, inner_zero_left]
  exact ⟨⟨h3, h1⟩, by rw [LinearMap.mem_ker, ← neg_sub, map_neg, ← h2, h3, neg_zero]⟩

theorem solve [FiniteDimensional ℝ V] (hs : Sym S) (hh : InverseOnRange S H)
    {b : V} (hb : b ∈ S.kerᗮ) : S (H b) = b := by
  obtain ⟨x, rfl⟩ := (compatible hs b).mpr hb
  exact hh x

theorem dual_reduction [FiniteDimensional ℝ V] (hs : Sym S) (hh : InverseOnRange S H)
    (J : V →ₗ[ℝ] M) (L : M →ₗ[ℝ] V) (f : V) (μ : M) :
    Balanced S J L f μ ↔ f - L μ ∈ S.kerᗮ ∧ J (H (f - L μ)) ∈ S.ker.map J := by
  constructor
  · rintro ⟨u, hu, hj⟩
    have e : S u = f - L μ := eq_sub_iff_add_eq.mpr hu
    have hc := (compatible hs _).mp ⟨u, e⟩
    refine ⟨hc, mem_map.mpr ⟨H (f - L μ) - u, ?_, ?_⟩⟩
    · rw [LinearMap.mem_ker, map_sub, solve hs hh hc, e, sub_self]
    · rw [map_sub, hj, sub_zero]
  · rintro ⟨hc, z, hz, he⟩
    refine ⟨H (f - L μ) - z, ?_, ?_⟩
    · rw [map_sub, solve hs hh hc, LinearMap.mem_ker.mp hz, sub_zero, sub_add_cancel]
    · rw [map_sub, he, sub_self]

theorem projected [FiniteDimensional ℝ V] [FiniteDimensional ℝ M]
    (hs : Sym S) (hh : InverseOnRange S H)
    (J : V →ₗ[ℝ] M) (L : M →ₗ[ℝ] V) (f : V) (μ : M) :
    Balanced S J L f μ ↔ f - L μ ∈ S.kerᗮ ∧
      (S.ker.map J)ᗮ.starProjection (J (H (L μ))) =
      (S.ker.map J)ᗮ.starProjection (J (H f)) := by
  rw [dual_reduction hs hh, eq_comm (a := (S.ker.map J)ᗮ.starProjection (J (H (L μ)))), ← sub_eq_zero, ← map_sub,
    ← map_sub, ← map_sub, starProjection_apply_eq_zero_iff, orthogonal_orthogonal]

theorem dual_energy [FiniteDimensional ℝ V] (hs : Sym S) (hp : PSD S)
    (ht : Transpose J L) (hh : InverseOnRange S H) {η : M} (hη : η ∈ (S.ker.map J)ᗮ) :
    0 ≤ inner ℝ (J (H (L η))) η ∧ (inner ℝ (J (H (L η))) η = 0 ↔ L η = 0) := by
  have h := solve hs hh ((variations ht S η).mp hη)
  have e : inner ℝ (J (H (L η))) η = inner ℝ (S (H (L η))) (H (L η)) := by
    rw [ht, h, real_inner_comm]
  rw [e]
  exact ⟨hp _, (zero_energy hs hp _).trans (by rw [h])⟩

theorem dual_symmetry [FiniteDimensional ℝ V] (hs : Sym S)
    (ht : Transpose J L) (hh : InverseOnRange S H) {η ξ : M}
    (hη : η ∈ (S.ker.map J)ᗮ) (hξ : ξ ∈ (S.ker.map J)ᗮ) :
    inner ℝ (J (H (L η))) ξ = inner ℝ η (J (H (L ξ))) := by
  have a := solve hs hh ((variations ht S η).mp hη)
  have b := solve hs hh ((variations ht S ξ).mp hξ)
  have t := hs (H (L η)) (H (L ξ))
  rw [a, b] at t
  rw [ht, real_inner_comm _ η, ht, real_inner_comm _ (H (L ξ)), t]

theorem dual_independent [FiniteDimensional ℝ V] [FiniteDimensional ℝ M]
    (hs : Sym S) (hh : InverseOnRange S H) {G : V →ₗ[ℝ] V}
    (hg : InverseOnRange S G) (J : V →ₗ[ℝ] M) {b : V} (hb : b ∈ S.kerᗮ) :
    (S.ker.map J)ᗮ.starProjection (J (H b)) = (S.ker.map J)ᗮ.starProjection (J (G b)) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, starProjection_apply_eq_zero_iff,
    orthogonal_orthogonal]
  refine mem_map.mpr ⟨_, ?_, rfl⟩
  rw [LinearMap.mem_ker, map_sub, solve hs hh hb, solve hs hg hb, sub_self]

theorem unique_saddle [FiniteDimensional ℝ V] (hs : Sym S) (hp : PSD S)
    (ht : Transpose J L) (hfree : S.ker ⊓ J.ker = ⊥) (hr : Function.Injective L)
    (f : V) : ∃! p : V × M, S p.1 + L p.2 = f ∧ J p.1 = 0 := by
  have hf : f ∈ (S.ker ⊓ J.ker)ᗮ := by rw [hfree, bot_orthogonal_eq_top]; exact mem_top
  obtain ⟨μ, u, he, hj⟩ := (solvable hs hp ht f).mpr hf
  refine ⟨(u, μ), ⟨he, hj⟩, ?_⟩
  rintro ⟨v, ν⟩ ⟨he', hj'⟩
  obtain ⟨hu, hm⟩ := ambiguity hs hp ht v u ν μ (he'.trans he.symm) (hj'.trans hj.symm)
  rw [hfree, mem_bot, sub_eq_zero] at hu
  rw [LinearMap.ker_eq_bot.mpr hr, mem_bot, sub_eq_zero] at hm
  exact Prod.ext hu hm

end DDM.Floating

namespace DDM.Complement
open Matrix Polynomial
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ}
    {P : Matrix V I ℝ} {L : Matrix I V ℝ} {Q : Matrix V J ℝ} {B : Matrix J V ℝ}

def primal (A : Matrix V V ℝ) (P : Matrix V I ℝ) (L : Matrix I V ℝ) :=
  (L * A⁻¹ * Lᵀ) * (Pᵀ * A * P)

def dual (A : Matrix V V ℝ) (Q : Matrix V J ℝ) (B : Matrix J V ℝ) :=
  (Qᵀ * A * Q) * (B * A⁻¹ * Bᵀ)

variable [DecidableEq I] [DecidableEq J]

theorem shifted (ha : A.PosDef) (hl : L * P = 1) (hb : B * Q = 1)
    (h : P * L + Q * B = 1) :
    primal A P L = (- (L * A⁻¹ * Bᵀ)) * (Qᵀ * A * P) + 1 ∧
    dual A Q B = (Qᵀ * A * P) * (- (L * A⁻¹ * Bᵀ)) + 1 := by
  have hu := A.isUnit_iff_isUnit_det.mp ha.isUnit
  have ht : Lᵀ * Pᵀ = 1 - Bᵀ * Qᵀ := by
    rw [eq_sub_iff_add_eq, ← transpose_mul, ← transpose_mul, ← transpose_add, h, transpose_one]
  constructor
  · calc
      primal A P L = L * A⁻¹ * (Lᵀ * Pᵀ) * A * P := by simp only [primal, Matrix.mul_assoc]
      _ = _ := by
        rw [ht, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul,
          Matrix.mul_assoc L A⁻¹ A, A.nonsing_inv_mul hu, Matrix.mul_one, hl, Matrix.neg_mul,
          add_comm, ← sub_eq_add_neg]
        simp only [Matrix.mul_assoc]
  · calc
      dual A Q B = Qᵀ * A * (Q * B) * A⁻¹ * Bᵀ := by simp only [dual, Matrix.mul_assoc]
      _ = _ := by
        rw [eq_sub_of_add_eq' h, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul,
          Matrix.mul_assoc Qᵀ A A⁻¹, A.mul_nonsing_inv hu, Matrix.mul_one,
          ← transpose_mul, hb, transpose_one, Matrix.mul_neg, add_comm, ← sub_eq_add_neg]
        simp only [Matrix.mul_assoc]

theorem shift_char {N : Type*} [Fintype N] [DecidableEq N] (Z : Matrix N N ℝ) :
      (Z + 1).charpoly = Z.charpoly.comp (X - 1) := by
    simpa only [map_neg, map_one, sub_neg_eq_add, sub_eq_add_neg, neg_neg] using
      charpoly_sub_scalar Z (-1)

theorem polynomial_identity (ha : A.PosDef) (hl : L * P = 1) (hb : B * Q = 1)
    (h : P * L + Q * B = 1) :
    (X - 1) ^ Fintype.card J * (primal A P L).charpoly =
    (X - 1) ^ Fintype.card I * (dual A Q B).charpoly := by
  obtain ⟨e, f⟩ := shifted ha hl hb h
  rw [e, f, shift_char, shift_char]
  have g := congrArg (fun p : ℝ[X] => p.comp (X - 1))
    (charpoly_mul_comm' (-(L * A⁻¹ * Bᵀ)) (Qᵀ * A * P))
  simpa only [mul_comp, pow_comp, X_comp] using g

theorem balance (ha : A.PosDef) (hl : L * P = 1) (hb : B * Q = 1)
    (h : P * L + Q * B = 1) (z : ℝ) :
    (if z = 1 then Fintype.card J else 0) + rootMultiplicity z (primal A P L).charpoly =
    (if z = 1 then Fintype.card I else 0) + rootMultiplicity z (dual A Q B).charpoly := by
  have hn : (X - 1 : ℝ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℝ)
  have hm (m : ℕ) : rootMultiplicity z ((X - 1) ^ m) = if z = 1 then m else 0 := by
    by_cases hz : z = 1
    · subst z
      simpa using rootMultiplicity_X_sub_C_pow (1 : ℝ) m
    · rw [ite_eq_right hz]
      apply rootMultiplicity_eq_zero
      simp only [Polynomial.IsRoot, eval_pow, eval_sub, eval_X, eval_one]
      exact pow_ne_zero _ (sub_ne_zero.mpr hz)
  have e := congrArg (rootMultiplicity z) (polynomial_identity ha hl hb h)
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hn) (charpoly_monic _).ne_zero),
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hn) (charpoly_monic _).ne_zero),
    hm, hm] at e
  exact e

theorem away (ha : A.PosDef) (hl : L * P = 1) (hb : B * Q = 1)
    (h : P * L + Q * B = 1) {z : ℝ} (hz : z ≠ 1) :
    rootMultiplicity z (primal A P L).charpoly = rootMultiplicity z (dual A Q B).charpoly := by
  simpa only [ite_eq_right hz, zero_add] using balance ha hl hb h z

theorem unit_iff (ha : A.PosDef) (hl : L * P = 1) (hb : B * Q = 1)
    (h : P * L + Q * B = 1) :
    rootMultiplicity 1 (dual A Q B).charpoly ≤ rootMultiplicity 1 (primal A P L).charpoly ↔
      Fintype.card J ≤ Fintype.card I := by
  have e := balance ha hl hb h 1
  simp at e
  omega

theorem projection_data (hl : L * P = 1) (hb : B * Q = 1)
    (h : P * L + Q * B = 1) :
    (P * L) * (P * L) = P * L ∧ Function.Surjective B.mulVec ∧
    (∀ x : V → ℝ, B *ᵥ x = 0 ↔ ∃ y, P *ᵥ y = x) ∧
    (∀ x : V → ℝ, (∃ y, (P * L) *ᵥ y = x) ↔ ∃ y, P *ᵥ y = x) := by
  have hbp : B * P = 0 := by
    have e := congrArg (fun Z => B * Z * P) h
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, hb, Matrix.one_mul,
      Matrix.mul_one] at e
    rw [Matrix.mul_assoc _ L P, hl, Matrix.mul_one] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc P L P, hl, Matrix.mul_one]
  · intro y
    exact ⟨Q *ᵥ y, by rw [mulVec_mulVec, hb, one_mulVec]⟩
  · intro x
    constructor
    · intro hx
      have he := congrArg (fun Z => Z *ᵥ x) h
      simp only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, add_zero, one_mulVec] at he
      exact ⟨_, he⟩
    · rintro ⟨y, rfl⟩
      rw [mulVec_mulVec, hbp, zero_mulVec]
  · intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨L *ᵥ y, mulVec_mulVec _ _ _⟩
    · rintro ⟨y, rfl⟩
      exact ⟨P *ᵥ y, by rw [mulVec_mulVec, Matrix.mul_assoc, hl, Matrix.mul_one]⟩

theorem three_coordinates :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (P : Matrix (Fin 3) (Fin 1) ℝ)
      (L : Matrix (Fin 1) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin 2) ℝ)
      (B : Matrix (Fin 2) (Fin 3) ℝ),
      A.PosDef ∧ L * P = 1 ∧ B * Q = 1 ∧ P * L + Q * B = 1 ∧
      primal A P L = 1 ∧ dual A Q B = 1 ∧
      rootMultiplicity 1 (primal A P L).charpoly = 1 ∧
      rootMultiplicity 1 (dual A Q B).charpoly = 2 := by
  let P : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ => if i.val = 0 then 1 else 0
  let Q : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0
  have hl : Pᵀ * P = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [P, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have hb : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have h : P * Pᵀ + Q * Qᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have hp : primal 1 P Pᵀ = 1 := by simp [primal, hl]
  have hd : dual 1 Q Qᵀ = 1 := by simp [dual, hb]
  refine ⟨1, P, Pᵀ, Q, Qᵀ, Matrix.PosDef.one, hl, hb, h, hp, hd, ?_, ?_⟩
  · rw [hp, charpoly_one, Fintype.card_fin]
    simpa using rootMultiplicity_X_sub_C_pow (1 : ℝ) 1
  · rw [hd, charpoly_one, Fintype.card_fin]
    simpa using rootMultiplicity_X_sub_C_pow (1 : ℝ) 2

def Controls {V : Type*} [Fintype V] (A E : Matrix V V ℝ) (c : ℝ) : Prop :=
  ∀ y, MatrixEnergy.Q A (E *ᵥ y) ≤ c * MatrixEnergy.Q A y

theorem primal_interval (ha : A.PosDef) (hl : L * P = 1) {c r : ℝ}
    (hc : Controls A (P * L) c) {x : I → ℝ} (hx : x ≠ 0)
    (he : primal A P L *ᵥ x = r • x) : 1 ≤ r ∧ r ≤ c := by
  let u := P *ᵥ x
  let E := P * L
  let y := A⁻¹ *ᵥ (Eᵀ *ᵥ (A *ᵥ u))
  have hlx : L *ᵥ u = x := by unfold u; rw [mulVec_mulVec, hl, one_mulVec]
  have hu : u ≠ 0 := fun hz => hx (hlx.symm.trans (by rw [hz, mulVec_zero]))
  have hpos : 0 < MatrixEnergy.Q A u := by
    simpa only [MatrixEnergy.Q, star_trivial] using ha.dotProduct_mulVec_pos hu
  have heu : E *ᵥ u = u := by unfold E; rw [← mulVec_mulVec, hlx]
  have hey : E *ᵥ y = r • u := by
    have hx' : L *ᵥ y = r • x := by
      simpa only [primal, u, y, E, transpose_mul, ← mulVec_mulVec] using he
    unfold E
    rw [← mulVec_mulVec, hx', mulVec_smul]
  have hpair (v : V → ℝ) : v ⬝ᵥ (A *ᵥ y) = (E *ᵥ v) ⬝ᵥ (A *ᵥ u) := by
    have hy : A *ᵥ y = Eᵀ *ᵥ (A *ᵥ u) := by
      unfold y
      rw [mulVec_mulVec, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp ha.isUnit), one_mulVec]
    rw [hy, dotProduct_mulVec, vecMul_transpose]
  have hy : MatrixEnergy.Q A y = r * MatrixEnergy.Q A u := by
    rw [MatrixEnergy.Q, hpair, hey, smul_dotProduct, smul_eq_mul]
    rfl
  have hr : 1 ≤ r := by
    have hd := MatrixEnergy.nonneg ha.posSemidef (y - u)
    rw [MatrixEnergy.diff ha, hy, hpair, heu] at hd
    apply (mul_le_mul_iff_left₀ hpos).mp
    unfold MatrixEnergy.Q at *
    linarith only [hd]
  refine ⟨hr, ?_⟩
  have h := hc y
  change MatrixEnergy.Q A (E *ᵥ y) ≤ _ at h
  rw [hey, hy] at h
  apply (mul_le_mul_iff_left₀ (mul_pos (lt_of_lt_of_le zero_lt_one hr) hpos)).mp
  simpa only [MatrixEnergy.Q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    using h

theorem dual_interval (ha : A.PosDef) (hb : B * Q = 1) {c r : ℝ}
    (hc : Controls A (Q * B) c) {x : J → ℝ} (hx : x ≠ 0)
    (he : dual A Q B *ᵥ x = r • x) : 1 ≤ r ∧ r ≤ c := by
  let D := B * A⁻¹ * Bᵀ
  have ht : Bᵀ *ᵥ x ≠ 0 := by
    intro h
    apply hx
    have e := congrArg (fun v => Qᵀ *ᵥ v) h
    simpa only [mulVec_mulVec, ← transpose_mul, hb, transpose_one, one_mulVec, mulVec_zero] using e
  have hn : D *ᵥ x ≠ 0 := by
    intro h
    have hp := ha.inv.dotProduct_mulVec_pos ht
    rw [star_trivial, ← vecMul_transpose Bᵀ, transpose_transpose, ← dotProduct_mulVec] at hp
    unfold D at h
    simp only [← mulVec_mulVec] at h
    rw [mulVec_transpose] at h
    rw [h, dotProduct_zero] at hp
    exact (lt_irrefl _ hp)
  apply primal_interval ha hb hc hn
  change (D * (Qᵀ * A * Q)) *ᵥ (D *ᵥ x) = _
  change ((Qᵀ * A * Q) * D) *ᵥ x = _ at he
  rw [← mulVec_mulVec] at he
  rw [← mulVec_mulVec, he, mulVec_smul]

omit [DecidableEq V] in
theorem at_least_one [Nonempty I] (ha : A.PosDef) (hl : L * P = 1) {c : ℝ}
    (hc : Controls A (P * L) c) : 1 ≤ c := by
  let x := P *ᵥ (1 : I → ℝ)
  have e : L *ᵥ x = 1 := by unfold x; rw [mulVec_mulVec, hl, one_mulVec]
  have hn : x ≠ 0 := by
    intro h
    rw [h, mulVec_zero] at e
    exact zero_ne_one e
  have hp : 0 < MatrixEnergy.Q A x := by
    simpa only [MatrixEnergy.Q, star_trivial] using ha.dotProduct_mulVec_pos hn
  have h := hc x
  rw [← mulVec_mulVec, e] at h
  exact (mul_le_mul_iff_left₀ hp).mp ((one_mul _).le.trans h)

theorem transfer (ha : A.PosDef) {E F : Matrix V V ℝ} (h2 : E * E = E)
    (hs : E + F = 1) {c : ℝ} (h1 : 1 ≤ c) (hc : Controls A E c) : Controls A F c := by
  intro x
  let u := E *ᵥ x
  let v := F *ᵥ x
  have he : E *ᵥ u = u := by unfold u; rw [mulVec_mulVec, h2]
  have hsum : u + v = x := by unfold u v; rw [← add_mulVec, hs, one_mulVec]
  have hf : E *ᵥ v = 0 := by
    have e := congrArg E.mulVec hsum
    rw [mulVec_add, he] at e
    exact add_left_cancel (e.trans (add_zero u).symm)
  change MatrixEnergy.Q A v ≤ c * MatrixEnergy.Q A x
  have hc0 := zero_le_one.trans h1
  by_cases hv : v = 0
  · rw [hv]
    simpa only [MatrixEnergy.Q, zero_dotProduct] using
      mul_nonneg hc0 (MatrixEnergy.nonneg ha.posSemidef x)
  by_cases hu : u = 0
  · rw [hu, zero_add] at hsum
    rw [hsum]
    exact le_mul_of_one_le_left (MatrixEnergy.nonneg ha.posSemidef x) h1
  let a := MatrixEnergy.Q A u
  let b := MatrixEnergy.Q A v
  let t := v ⬝ᵥ (A *ᵥ u)
  have ha0 : 0 < a := by simpa only [a, MatrixEnergy.Q, star_trivial] using ha.dotProduct_mulVec_pos hu
  have hb0 : 0 < b := by simpa only [b, MatrixEnergy.Q, star_trivial] using ha.dotProduct_mulVec_pos hv
  have h := hc (u - (t / b) • v)
  rw [mulVec_sub, mulVec_smul, he, hf, smul_zero, sub_zero, MatrixEnergy.expand ha] at h
  change a ≤ c * (a - 2 * (t / b) * t + (t / b) ^ 2 * b) at h
  have hid : a - 2 * (t / b) * t + (t / b) ^ 2 * b = (a * b - t ^ 2) / b := by
    field_simp
    ring
  rw [hid, ← mul_div_assoc, le_div_iff₀ hb0] at h
  have hx : MatrixEnergy.Q A x = a - 2 * (-1) * t + (-1) ^ 2 * b := by
    simpa only [neg_one_smul, sub_neg_eq_add, hsum] using MatrixEnergy.expand ha u v (-1)
  rw [hx]
  change b ≤ _
  apply (mul_le_mul_iff_left₀ ha0).mp
  linarith only [h, mul_nonneg hc0 (sq_nonneg (a + t))]

theorem identical_bounds [Nonempty I] [Nonempty J] (ha : A.PosDef)
    (hl : L * P = 1) (hb : B * Q = 1) (h : P * L + Q * B = 1) (c : ℝ) :
    Controls A (P * L) c ↔ Controls A (Q * B) c := by
  have h' := (add_comm (Q * B) (P * L)).trans h
  exact ⟨fun hc => transfer ha (projection_data hl hb h).1 h (at_least_one ha hl hc) hc,
    fun hc => transfer ha (projection_data hb hl h').1 h' (at_least_one ha hb hc) hc⟩

end DDM.Complement

namespace DDM.FullGuard
open Matrix Filter Topology
variable {I : Type*} [Fintype I] {K T : Matrix I I ℝ} {w x z f : I → ℝ}
    {q a θ : ℝ}

def scale (w x : I → ℝ) := fun i => x i / w i

def Weighted (T : Matrix I I ℝ) (w : I → ℝ) (q : ℝ) : Prop :=
  ∀ i, ∑ j, |T i j| * w j ≤ q * w i

theorem component (hw : ∀ i, 0 < w i) (x : I → ℝ) (i : I) :
    |x i| ≤ ‖scale w x‖ * w i := by
  have h := norm_le_pi_norm (scale w x) i
  rw [Real.norm_eq_abs, scale, abs_div, abs_of_pos (hw i)] at h
  exact (div_le_iff₀ (hw i)).mp h

theorem contracts (hw : ∀ i, 0 < w i) (hq : 0 ≤ q)
    (ht : Weighted T w q) (x : I → ℝ) :
    ‖scale w (T *ᵥ x)‖ ≤ q * ‖scale w x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hq (norm_nonneg _))).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |(T *ᵥ x) i / w i| ≤ _
  rw [abs_div, abs_of_pos (hw i), div_le_iff₀ (hw i)]
  calc
    |∑ j, T i j * x j| ≤ ∑ j, |T i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ j, |T i j| * w j) * ‖scale w x‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, mul_assoc, mul_comm (w j)]
      exact mul_le_mul_of_nonneg_left (component hw x j) (abs_nonneg _)
    _ ≤ _ := by
      rw [mul_right_comm q]
      exact mul_le_mul_of_nonneg_right (ht i) (norm_nonneg _)

def residual (K : Matrix I I ℝ) (f x : I → ℝ) := K *ᵥ x - f

def pick (K : Matrix I I ℝ) (w f : I → ℝ) (a θ : ℝ) (x y : I → ℝ) :=
  if ‖scale w (residual K f y)‖ ≤ θ * ‖scale w (residual K f x)‖ then y
  else x - a • residual K f x

variable [DecidableEq I]

theorem barrier (ha : 0 < a) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hd : ∀ i, a * K i i ≤ 1) (hs : ∀ i, (1 - q) * w i ≤ a * (K *ᵥ w) i) :
    Weighted (1 - a • K) w q := by
  have hn (i j : I) : 0 ≤ (1 - a • K : Matrix I I ℝ) i j := by
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases he : i = j
    · subst j
      rw [Matrix.one_apply_eq]
      exact sub_nonneg.mpr (hd i)
    · rw [Matrix.one_apply_ne he]
      exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le (hoff i j he))
  intro i
  simp only [abs_of_nonneg (hn i _)]
  change ((1 - a • K) *ᵥ w) i ≤ _
  rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [hs i]

theorem step (hw : ∀ i, 0 < w i) (hq : 0 ≤ q)
    (ht : Weighted (1 - a • K) w q) (f x y : I → ℝ) (θ : ℝ) :
    ‖scale w (residual K f (pick K w f a θ x y))‖ ≤ max q θ * ‖scale w (residual K f x)‖ := by
  unfold pick
  split
  · next h => exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · have he : residual K f (x - a • residual K f x) =
        (1 - a • K) *ᵥ residual K f x := by
      rw [sub_mulVec, one_mulVec, smul_mulVec]
      simp only [residual, mulVec_sub, mulVec_smul]
      abel
    rw [he]
    exact (contracts hw hq ht _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

theorem posterior (hw : ∀ i, 0 < w i) (ha : 0 < a) (hq : 0 ≤ q) (h1 : q < 1)
    (ht : Weighted (1 - a • K) w q) (hz : K *ᵥ z = f) (x : I → ℝ) :
    ‖scale w (x - z)‖ ≤ a / (1 - q) * ‖scale w (residual K f x)‖ := by
  have he : scale w (x - z) =
      scale w ((1 - a • K) *ᵥ (x - z)) + a • scale w (residual K f x) := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub, hz]
    funext i
    simp only [scale, residual, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      sub_div, mul_div_assoc]
    ring
  have h := (congrArg norm he).le.trans (norm_add_le _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr h1)]
  linarith only [h, contracts hw hq ht (x - z)]

theorem stop (hw : ∀ i, 0 < w i) (ha : 0 < a) (hq : 0 ≤ q) (h1 : q < 1)
    (ht : Weighted (1 - a • K) w q) (hz : K *ᵥ z = f)
    {W tol : ℝ} (hW : ∀ i, w i ≤ W)
    (check : a / (1 - q) * ‖scale w (residual K f x)‖ * W ≤ tol) (i : I) :
    |x i - z i| ≤ tol := by
  apply (component hw (x - z) i).trans
  exact (mul_le_mul (posterior hw ha hq h1 ht hz x) (hW i) (hw i).le
    (mul_nonneg (div_nonneg ha.le (sub_pos.mpr h1).le) (norm_nonneg _))).trans check

theorem geometric (hw : ∀ i, 0 < w i) (hq : 0 ≤ q)
    (ht : Weighted (1 - a • K) w q) (f : I → ℝ) (X Y : ℕ → I → ℝ)
    (update : ∀ n, X (n + 1) = pick K w f a θ (X n) (Y n)) (n : ℕ) :
    ‖scale w (residual K f (X n))‖ ≤ (max q θ) ^ n * ‖scale w (residual K f (X 0))‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [update, pow_succ', mul_assoc]
    exact (step hw hq ht _ _ _ θ).trans
      (mul_le_mul_of_nonneg_left ih (hq.trans (le_max_left _ _)))

theorem convergence (hw : ∀ i, 0 < w i) (ha : 0 < a) (hq : 0 ≤ q)
    (h1 : q < 1) (hθ : θ < 1) (ht : Weighted (1 - a • K) w q)
    (hz : K *ᵥ z = f) (X Y : ℕ → I → ℝ)
    (update : ∀ n, X (n + 1) = pick K w f a θ (X n) (Y n)) :
    Tendsto X atTop (𝓝 z) := by
  have h : Tendsto (fun n => ‖scale w (residual K f (X n))‖) atTop (𝓝 0) := by
    apply DDM.Error.exact_limit (hq.trans (le_max_left q θ)) (max_lt h1 hθ)
      (fun n => norm_nonneg _)
    intro n
    rw [update]
    exact step hw hq ht _ _ _ θ
  apply tendsto_pi_nhds.mpr
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc := (h.const_mul (a / (1 - q))).mul_const (w i)
  rw [mul_zero, zero_mul] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun n => norm_nonneg _) ?_
  intro n
  change ‖X n i - z i‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (component hw (X n - z) i).trans
    (mul_le_mul_of_nonneg_right (posterior hw ha hq h1 ht hz _) (hw i).le)

omit [DecidableEq I] in
theorem upper (hk : K.PosDef) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    {b : ℝ} (hb : 0 ≤ b) (hw : ∀ i, 2 ≤ (K *ᵥ w) i)
    (hx : ∀ i, (K *ᵥ x) i ≤ b) (i : I) : x i ≤ b / 2 * w i := by
  have hp : ∀ j, 0 ≤ (K *ᵥ ((b / 2) • w - x)) j := by
    intro j
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [hx j, mul_le_mul_of_nonneg_left (hw j) hb]
  exact sub_nonneg.mp (DDM.Nodal.comparison hk hoff hp i)

omit [DecidableEq I] in
theorem uniform_stop (hk : K.PosDef) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hw : ∀ i, 2 ≤ (K *ᵥ w) i) (hW : ∀ i, w i ≤ 256) (hz : K *ᵥ z = f)
    {b : ℝ} (hb : 0 ≤ b) (hr : ∀ i, |residual K f x i| ≤ b) (i : I) :
    |x i - z i| ≤ 128 * b := by
  have he : K *ᵥ (x - z) = residual K f x := by rw [mulVec_sub, hz, residual]
  have h1 := upper hk hoff hb hw (x := x - z)
    (fun j => by rw [he]; exact (abs_le.mp (hr j)).2) i
  have h2 := upper hk hoff hb hw (x := -(x - z))
    (fun j => by rw [mulVec_neg, he, Pi.neg_apply]; exact neg_le.mp (abs_le.mp (hr j)).1) i
  have ht : b / 2 * w i ≤ 128 * b := by linarith only [mul_le_mul_of_nonneg_left (hW i) hb]
  exact abs_le.mpr ⟨neg_le.mp (h2.trans ht), h1.trans ht⟩

end DDM.FullGuard
```

</details>

<details>
<summary>Extract, compile, replay and audit the code above</summary>

After building the core from this checkout, save the Python block below as `replay_companion.py`. From the repository root run

```sh
lake build Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff Mathlib.Algebra.Polynomial.Roots Mathlib.Tactic.FinCases
lake env python replay_companion.py
```

The script writes to a fresh temporary directory and prints its path. It reads [the same auditor](Scripts/Audit.lean) as the core, changes the module filter and export path, and enumerates all named declarations for `#print axioms`. Compare the two SHA-256 values with the table above.

```python
from pathlib import Path
import hashlib, json, os, re, subprocess
import tempfile
root = Path.cwd()
md = (root / "README.md").read_text(encoding="utf-8")
parts = re.findall(r"^```lean\n(.*?)^```$", md, re.M | re.S)
assert len(parts) == 1, "Expected the companion source exactly once"
src = parts[0].encode()
assert not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b", src)
out = Path(tempfile.mkdtemp(prefix="ddm-check-"))
print("Artifacts", out)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)] + paths)
os.chdir(out)
Path("Companion.lean").write_bytes(src)
subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                "-o", "Companion.olean", "Companion.lean"], check=True)
subprocess.run(["leanchecker", "-v", "Companion"], check=True)
print("Lean source SHA-256", hashlib.sha256(src).hexdigest())
audit = (root / "Scripts/Audit.lean").read_text(encoding="utf-8").split("#print axioms")[0]
audit = audit.replace("import DDM\n", "import Companion\n")
audit = audit.replace("mod == `DDM || mod.getRoot == `DDM", "mod == `Companion")
audit = audit.replace("Verification/kernel.json", "companion.json")
audit = audit.replace("in DDM modules", "in the companion")
ns, names = "", []
for line in src.decode().splitlines():
    if line.startswith("namespace "):
        ns = line.split()[1]
    m = re.match(r"(theorem|def) ([\w.]+)", line)
    if m:
        names.append(ns + "." + m[2])
audit += "".join("#print axioms " + name + "\n" for name in names)
Path("InspectCompanion.lean").write_bytes(audit.encode())
subprocess.run(["lean", "InspectCompanion.lean"], check=True)
nodes = json.loads(Path("companion.json").read_bytes())
records = {n["id"]: n for n in nodes}
assert set(names) <= records.keys()
print(sum(records[n]["kind"] == "theorem" for n in names), "named theorems")
arcs = sorted((n["id"], ref) for n in nodes
              for ref in set(n["typeRefs"] + n["bodyRefs"])
              if ref in records or ref.startswith(("DDM.", "FEMNO.")))
Path("arcs.txt").write_bytes("".join(f"{s} -> {t}\n" for s, t in arcs).encode())
print(len(names), "named declarations,", len(nodes), "total,", len(arcs), "direct edges")
print("Edge SHA-256", hashlib.sha256(Path("arcs.txt").read_bytes()).hexdigest())
```

</details>

## Schwarz on a disk and a square

Can two local Dirichlet solvers **construct** a global solution if we have no reference field? For this geometry the answer is yes. One full sweep reduces the maximum difference between two square iterates by at least a factor of two. The same construction gives a stopping test when the local fields only approximately solve Laplace's equation.

[Schwarz's 1870 paper, pp. 277–280](https://doi.org/10.3931/e-rara-119443) illustrates the alternating procedure with a disk and a square. See the [searchable transcription](https://readthemasters.org/works/schwarz-1870-grenzuebergang-alternirendes-verfahren/) and [Gander (2008), §2](https://www.unige.ch/~gander/Preprints/SchwarzHistorical.pdf#page=2). We choose the following dimensions to make the transfer constant explicit. The historical sketch does not prescribe these dimensions.

$$
D=\{(x,y):(x-2)^2+y^2<1\},\qquad Q=(0,4)^2,\qquad \Omega=D\cup Q.
$$

For any real continuous datum on $\partial\Omega$ there exists a harmonic function on $\Omega$, continuous on its closure, with that trace. It is unique on the closure. The final Lean statement, `DDM.DiskSquare.classical`, uses Mathlib's `HarmonicContOnCl` on the complex plane, translated so the disk center is $0$. The intermediate theorem `build` gives the convergent iterates.

| Step | Construction and proof | Lean entry points in the [source](#replaying-the-transmission-proofs) |
|---|---|---|
| 1 | Extend the exterior data continuously. Choose any continuous initial square field agreeing with the two contact values at $(1,0)$ and $(3,0)$. | `DiskSquare.build`, `Valid` |
| 2 | Use the square trace on the upper arc and the exterior trace on the lower arc. The Poisson integral on the disk has the prescribed boundary limit. | `Disk.analytic`, `rim`, `regular`, `dirichlet` |
| 3 | Transfer the disk solution on the diameter to the square's lower edge, retain the remaining exterior data, and solve the square problem. | `DiskSquare.contact`, `possible`, [rectangle solver](DDM/Rectangle.lean) |
| 4 | Sum the geometric increments, pass to the limit, and show that the limit is a fixed point. | `contraction`, `trajectory`, `exists_fixed`, `uniform` |
| 5 | Compare the two fixed fields on the closed upper half-disk. They agree on the arc and diameter. A maximum principle gives agreement throughout. Glue and prove uniqueness. | `agreement`, `solve_union`, `solution_unique` |
| 6 | On each interior ball identify the glued field with a rescaled Poisson solution. The converse uses the local analytic representation of a harmonic function. | `representation`, `regularity`, `of_harmonic`, `classical` |

**Where the factor comes from.** Write $P$ for the unit-disk Poisson extension in centered coordinates and let $g$ be the difference of two inputs. For $|z|<1$,

$$
(Pg)(z)=\frac{1}{2\pi}\int_0^{2\pi}
 \frac{1-|z|^2}{|e^{i\theta}-z|^2}\,g(e^{i\theta})\,d\theta .
$$

The kernel is positive with mass one. For continuity at a rim point $b$, the harmonic function $2-2\operatorname{Re}(z\bar b)$ equals $|z-b|^2$ on the circle. It controls the part of the trace away from $b$ while continuity controls the near part. The [pinned Mathlib Poisson library](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Harmonic/Poisson.lean) supplies the integral identities.

Here $g$ vanishes on the entire lower arc. At every boundary point at most one of $g(z)$ and $g(\bar z)$ can be nonzero. For real $w$ the two extensions have equal value by reflection. Thus

$$
2|(Pg)(w)|=|P(g+g\circ\mathrm{conj})(w)|\le\|g\|_\infty,\qquad -1\le w\le1.
$$

The endpoints follow from the contact values. Square stability preserves that bound. With $U_n$ the square iterate, $D_n$ the disk field computed from $U_n$ and $M$ any initial square error bound, `DiskSquare.rate` gives

$$
\max\{\|U_n-U_*\|_{\infty,Q},\|D_n-D_*\|_{\infty,D}\}\le 2^{-n}M .
$$

This is a bound for a full serial sweep in this placement. No optimality claim is needed.

### A stopping test with imperfect local solves

Suppose $U$ is a valid square input, $T$ the approximate disk solve, and $W$ the new approximate square solve. All fields are continuous up to their subdomain boundaries. The local second partial derivatives exist in the interiors in the sense of [`Maximum.Curves`](DDM/Maximum.lean). The following numbers are **uniform upper bounds**.

| Quantity | Disk | Square |
|---|---|---|
| Boundary mismatch | $\alpha$ against the exterior and the upper trace of $U$ | $\beta$ against the exterior and the diameter of $T$ |
| Absolute Laplacian | $\mu$ | $\nu$ |
| Local contribution | $d_D=\alpha+\mu/4$ | $d_Q=\beta+2\nu$ |

To see the constants, enclose the domain in a disk of squared radius $R^2$ about $c$. For each sign of the local error, subtract the barrier $B+\eta(R^2-|p-c|^2)/4$. Its Laplacian is $-\eta$. The resulting function is subharmonic with nonpositive boundary data. `subcomparison` proves the maximum principle by a strict quadratic perturbation. Use $R^2=1$ for $D$ and $R^2=8$ for $Q$.

With $\delta=d_D+d_Q$, `inexact_step` and `inexact_stop` imply

$$
\begin{aligned}
\|W-U_*\|_\infty &\le \tfrac12\|U-U_*\|_\infty+\delta,\\
\|U-W\|_\infty\le\tau\quad &\Longrightarrow\quad
\begin{cases}
\|W-U_*\|_\infty\le \tau+2\delta,\\
\|T-D_*\|_\infty\le d_D+2(\tau+\delta).
\end{cases}
\end{aligned}
$$

The second line follows by applying the triangle inequality at a point attaining the old square error. For example, $\alpha=\beta=10^{-5}$, $\mu=4\cdot10^{-5}$, $\nu=5\cdot10^{-6}$ and $\tau=10^{-5}$ give square and disk bounds of $9\cdot10^{-5}$ and $1.2\cdot10^{-4}$. These are illustrative inputs.

Across sweeps use $R_{n+1}=R_n/2+\delta_n$. If $\delta_n\le b$ from iteration $N$ onward, then $R_{N+k}\le2^{-k}R_N+2b(1-2^{-k})$. For valid square iterates, vanishing budgets give uniform convergence of both approximate fields (`propagation`, `radius_tail`, `inexact_uniform`). [Li, Tang, Wu and Liao, D3M, §4, Proposition 2 and Theorem 1](https://arxiv.org/pdf/1909.12236v1#page=6) motivate the distinction between exact Schwarz convergence and local approximation. Our proof requires bounds on the fields actually returned. Training a network or observing a small sampled loss does not establish those bounds.

## Which interface losses detect a wrong field?

Start with scalar diffusion in nondimensional units. At a matched interface point let $u,v$ denote traces, $q,p$ the respective **outward** derivatives, $d=u-v$ and $j=q+p$. Perfect transmission requires $d=j=0$. [Mathew (2008), §1.3, (1.18)–(1.19), Remark 1.13 and Theorem 1.14](https://link.springer.com/book/10.1007/978-3-540-77209-5) place this condition in a broader elliptic setting. Our interval proofs use unit diffusion. A heterogeneous problem needs the physical conormal flux.

### A continuous value can hide a flux jump

Take $w''=0$ on $[-1,1]$ with zero endpoint data. The global solution is zero. Consider instead the two fields $u(x)=1+x$ on $[-1,0]$ and $v(x)=1-x$ on $[0,1]$.

| Check at the interface | Computed value |
|---|---:|
| Trace jump | 0 |
| PDE residual on each side | 0 |
| Difference of PDE residuals | 0 |
| Outward derivative sum | **2** |
| Absolute trace error | **1** |

`DDM.InterfaceCheck.tent` proves this example with actual derivatives and [local Poisson equations](DDM/Poisson.lean). The joined field has a corner. This tests the information available to a loss that matches values and local PDE residuals alone.

| Source | What crosses the interface | Relevance to this example |
|---|---|---|
| [Jagtap, Kharazmi and Karniadakis, cPINNs (2020), p. 4](https://doi.org/10.1016/j.cma.2020.113028) | Solution averages and fluxes for conservation laws | The analogous diffusion flux check detects the corner. |
| [Jagtap and Karniadakis, XPINNs, extended abstract, (4) and Remark 3](https://ceur-ws.org/Vol-2964/article_60.pdf#page=4) | Average value and residual continuity, with optional extra conditions | The two baseline checks miss the corner. The authors explicitly discuss adding a flux constraint. |
| [Shukla, Jagtap and Karniadakis (2021), Algorithm 1](https://doi.org/10.1016/j.jcp.2021.110683) | Parallel cPINN and XPINN exchanges | Which quantity gets communicated determines which test can run. |

These are model checks on an explicit field. We have made no empirical inference about those authors' trained networks.

### Two ways to square a Robin condition

[Basir and Senocak (2023), v1, pp. 5–6](https://arxiv.org/pdf/2307.12435v1#page=5) give lagged mixed conditions in (8)–(9), separate squared contributions in (12) and (15), and the training loop in Algorithm 2. [Hu, Basir and Senocak (2024), v2, (13) and conclusions](https://arxiv.org/html/2409.13644v2) explicitly describe omitting cross products in a richer objective that includes tangential derivatives. We isolate the two-term scalar case.

Write $m_a(d,j)=ad+(1-a)j$ and $L_a(d,j)=a^2d^2+(1-a)^2j^2$. For the **same simultaneous pair** of traces, normals and matched samples the residuals are $r_1=m_a(d,j)$ and $r_2=m_b(-d,j)$. Expanding gives

$$
r_1^2+r_2^2-L_a(d,j)-L_b(-d,j)=2(a-b)(1-a-b)dj.
$$

Thus equality for **every** $d,j$ holds exactly when $a=b$ or $a+b=1$ (`LearnedRobin.pair_iff`). A single side can cancel even when $L_a$ is positive. At $a=1/2,d=1,j=-1$, the mixed residual is zero and the split loss is $1/2$. The paired identity cannot be applied across two distinct lagged training pairs without checking the data.

### Invertibility, conditioning and loss minimization

Let $\Delta=a(1-b)+b(1-a)$. Direct elimination yields

$$
\Delta d=(1-b)r_1-(1-a)r_2,\qquad
\Delta j=br_1+ar_2.
$$

For $0<e\le1/2$ and both weights in $[e,1-e]$, $\Delta\ge 2e(1-e)$ and

$$
\max(|d|,|j|)\le \frac{\max(|r_1|,|r_2|)}{e}.
$$

For the first row use $\Delta\ge e(2-a-b)$, and for the second use $\Delta\ge e(a+b)$. The constant is attained at $a=b=e,j=0$. Mere positivity allows singular pairs outside the convex range, for example $(a,b)=(2,2/3)$ with $(d,j)=(1,2)$. See `det_margin`, `trace_bound`, `flux_bound`, `sharp_trace` and `positive_singular`.

For a fixed nonzero error pair,

$$
(d^2+j^2)L_a=d^2j^2+\big(a(d^2+j^2)-j^2\big)^2.
$$

The unique real minimizer is $a=j^2/(d^2+j^2)$. Taking $a_n=1/(n+2)$, $d=1,j=0$ gives $L_{a_n}\to0$ while the trace jump persists. With an interior margin, $L_a\ge e^2(d^2+j^2)$. This is a pointwise diagnostic. Shared parameters over a dataset couple several samples. See `minimizer`, `collapse` and `split_margin`.

### A field estimate from delayed messages

Let $u,v,q,p$ now denote **current** interface values and outward derivatives. For the first side the lagged residual uses old neighbor data $v^-,p^-$. The correction to the current pair is exactly

$$
r_1=m_a(u-v^-,q+p^-)+m_a(v^--v,p-p^-).
$$

Swap sides for the second residual. If both lagged residuals have magnitude at most $\rho$ and both corrections at most $\sigma$, then $\max(|d|,|j|)\le(\rho+\sigma)/e$ (`lagged_bound`). Each correction uses the same weight as the lagged condition it corrects.

With exact local solves of $w''=f$ on $[-L,0]$ and $[0,R]$, $L,R>0$, matching exterior data and a global classical reference $w$, `InterfaceCheck.recover` gives

$$
u(0)-w(0)=\frac{L(d+Rj)}{L+R},\qquad
v(0)-w(0)=\frac{R(Lj-d)}{L+R}.
$$

For **inexact** solves take $L=R=1$ and assume twice differentiable local extensions on each closed interval with $|u''-f|,|v''-f|\le\eta$ on their respective sides. At each $x$ use the field $z$ from that side, testing both traces at zero. Then

$$
\boxed{\displaystyle
 |z(x)-w(x)|\le \frac{|d|+|j|+\eta(1-x^2)}2
 \le \frac{\rho+\sigma}{e}+\frac{\eta}{2}(1-x^2).}
$$

**Proof.** For either sign $h=\pm1$, the fields $h(z-w)+\eta x^2/2$ have nonnegative second derivatives. Their supporting lines at zero, tested at the exterior endpoints, bound the sum of the two center values by $\eta+hj$. The center difference is $hd$. Hence each center value is at most $(\eta+|j|+|d|)/2$. The endpoint maximum property gives the same bound throughout. Subtract the quadratic and use both signs. The profile $\eta(1-x^2)/2$ with $f=0$ attains the residual contribution everywhere. See `PoissonCertificate.support`, `signed`, `pointwise`, `certificate` and `saturates`.

**What samples can certify.** On each side, suppose the residual is $K$-Lipschitz, every point lies within $\delta$ of a sample on that side, and the sum of squared sample residuals is at most $M^2$, with $M,K\ge0$. Then `from_samples` gives $\eta=M+K\delta$. For $N$ samples with mean squared residual $J$, use $M=\sqrt{NJ}$. The Lipschitz and coverage hypotheses need independent evidence. A learned FE reaction alone supplies neither the interior defect nor the current true flux.

## When stable Robin steps become unstable

Two distinct questions govern a learned exchange. Do zero interface residuals identify the right solution? Does repeating the update approach that solution? The first can hold while the second fails, even with **exact local solves**.

### The parallel update and its sharp switching test

Take unit diffusion on $[-1/s,0]$ and $[0,1/t]$, with $s,t>0$. Subtract the exact solution and prescribe zero exterior errors. The unique homogeneous local errors with traces $x_n,y_n$ are

$$
U_n(\xi)=x_n(1+s\xi),\qquad V_n(\xi)=y_n(1-t\xi).
$$

Their outward derivatives are $sx_n,ty_n$. Both sides use old neighbor data. For weights $a_n,b_n\in(0,1)$, the first equation is $a_n(x_{n+1}-y_n)+(1-a_n)(sx_{n+1}+ty_n)=0$. Solving both equations gives

$$
g(a;s,t)=\frac{a-(1-a)t}{a+(1-a)s},\qquad
x_{n+1}=g(a_n;s,t)y_n,\qquad y_{n+1}=g(b_n;t,s)x_n.
$$

`ParallelRobin.identify`, `update_iff` and `lift_orbit` connect the recurrence to the two boundary value problems. Fixed weights converge for every initial pair exactly when $|g(a;s,t)g(b;t,s)|<1$. A fixed common weight always works, since each factor after regrouping has the form $(a-(1-a)s)/(a+(1-a)s)$ or its analogue for $t$. The two choices $a=t/(1+t)$ and $b=s/(1+s)$ together cancel both reflections. See `criterion`, `frozen` and `transparent`.

**Sharp test for arbitrary schedules.** Fix $0<l\le r<1$. Define

$$
P=\max_{a\in\{l,r\}} |g(a;s,t)|,\qquad Q=\max_{b\in\{l,r\}} |g(b;t,s)|.
$$

The following three conditions are equivalent.

1. Every independent schedule $a_n,b_n\in[l,r]$ converges to zero for all initial traces.
2. Every shared schedule $a_n=b_n\in[l,r]$ converges to zero for all initial traces.
3. $PQ<1$.

**Proof.** The gain increases with the weight by cross multiplication. Its absolute maximum occurs at an endpoint. Two consecutive exchanges give $x_{n+2}=g(a_{n+1};s,t)g(b_n;t,s)x_n$, so the magnitude of each component after two steps is at most $PQ$ times its previous magnitude. When $PQ<1$ both subsequences converge to zero. Conversely, alternate a shared maximizer of $Q$ on even steps and a shared maximizer of $P$ on odd steps. From $(1,0)$, $|x_{2k}|=(PQ)^k$. Even equality at one prevents convergence to zero. See `ceiling`, `uniform_stride`, `necessary`, `shared_iff` and `independent_iff`.

This calculation is a scalar application of products of switching matrices. See [Gander on optimized Schwarz methods](https://doi.org/10.1137/S0036142903425409) and [the joint spectral radius literature](https://kozyakin.github.io/jsrbib/JSRbib.html) for background. We derive the interval test here without claiming mathematical priority. Coupled spatial modes and changes in the subdomain maps require separate analysis.

### Two stable choices that diverge in alternation

Let $s=1,t=10$, start at $(1,0)$, and exchange simultaneously. With the common weights $0.9,0.1,0.9,0.1,\ldots$, both lagged residuals vanish at every step. Nevertheless,

$$
x_{2k}=\left(-\frac{356}{95}\right)^k .
$$

`divergent_fields` proves divergence of the left trace for actual local Poisson solutions. Keeping the two weights fixed on different sides, $a=0.1,b=0.9$, also produces this growth (`unstable`). In the fixed two-sided case $a+b=1$ and $\Delta>0$. The summed loss identity and unique transmission equilibrium coexist with a divergent iteration.

For the symmetric interval $[e,1-e]$ with $0<e\le1/2$, we have $P=10-11e$ and $Q=(1-2e)/(1+9e)$. The exact test proved in `threshold` is

$$
22e^2-40e+9<0,
\qquad\text{equivalently}\qquad
e>\frac{20-\sqrt{202}}{22}\approx0.2630604 .
$$

| Shared schedule, starting at step zero | Signed $x_2$ | $x_4$ | $x_8$ | Outcome for this orbit |
|---|---:|---:|---:|---|
| Fixed 0.1 | 0.782418 | 0.612177 | 0.374761 | Decay |
| Fixed 0.9 | −0.0421053 | 0.00177285 | 0.00000314301 | Decay |
| Alternate 0.9, 0.1 | −3.74737 | 14.0428 | 197.199 | Growth |
| Alternate 0.75, 0.25 | −1.11538 | 1.24408 | 1.54774 | Growth |
| Alternate 0.7, 0.3 | −0.724324 | 0.524646 | 0.275253 | Decay |

The last three rows attain the respective worst two-step factors $356/95$, $29/26$ and $134/185$ in magnitude. A margin of $0.3$ also protects against arbitrary independent choices for these two impedances. This is a scalar benchmark for a coupling policy. The trained DeepONet experiment above uses a different update.

<details>
<summary>Reproduce the rational checks and the three-panel figure</summary>

With [the figure dependencies](Figures/requirements.txt) installed, save this block as `robin.py` and run `python robin.py` in an output directory. The first part uses exact fractions to check each Robin equation. Matplotlib writes a vector PDF, a 600 dpi PNG and a preview. Each panel starts with a lowercase label and a short title on one line, aligned with the left axis. Both use regular 9 pt Times New Roman on a 7.2-inch canvas, with STIXGeneral as a fallback. Panel (a) compares the left solutions after two parallel steps. The right solution is zero at even steps for this initial state. Panel (b) uses a logarithmic scale for the absolute trace errors. Panel (c) varies the margin, with shading for the stable region. The diamond and triangle match the two alternating schedules. Marker shape and line pattern supplement the common color legend.

```python
from fractions import Fraction as F
def g(a,s,t):
    return (a-(1-a)*t)/(a+(1-a)*s)
def endpoints(e):
    A = max(abs(g(a,1,10)) for a in (e,1-e))
    B = max(abs(g(a,10,1)) for a in (e,1-e))
    assert A*B == (10-11*e)*(1-2*e)/(1+9*e)
    return A*B
def history(first,second):
    x, y = F(1), F(0)
    xs = [x]
    for n in range(8):
        a = [first, second][n%2]
        u, v = g(a,1,10)*y, g(a,10,1)*x
        assert a*(u-y)+(1-a)*(u+10*y) == 0
        assert a*(v-x)+(1-a)*(10*v+x) == 0
        x, y = u, v
        if n%2:
            xs.append(x)
    return xs
for e in map(F, ["1/10","1/4","3/10","1/2"]):
    q = endpoints(e)
    z = history(1-e,e)
    assert all(abs(v) == q**i for i,v in enumerate(z))
    print(e, q, *[f"{float(a):.6g}" for a in z])
for a in map(F, ["1/10","9/10"]):
    z = history(a,a)
    print("frozen", a, *[f"{float(v):.6g}" for v in z])

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import FixedLocator, LogFormatterMathtext

font = ("Times New Roman" if "Times New Roman" in matplotlib.font_manager.get_font_names()
        else "STIXGeneral")
plt.rcParams.update({"font.family":font, "mathtext.fontset":"stix", "font.size":8,
    "axes.titlesize":9, "axes.titleweight":"normal", "axes.labelsize":8.5,
    "xtick.labelsize":7.5, "ytick.labelsize":7.5, "legend.fontsize":8,
    "pdf.fonttype":42, "axes.spines.right":False, "axes.spines.top":False,
    "axes.labelpad":3.5, "axes.linewidth":.65, "lines.solid_capstyle":"round",
    "xtick.major.pad":2.3, "ytick.major.pad":2.3, "legend.handlelength":2.3,
    "legend.handletextpad":.55, "legend.columnspacing":1.8})
fig, axes = plt.subplots(1, 3, figsize=(7.2,2.72),dpi=160)
fig.subplots_adjust(left=.079,right=.971,bottom=.319,top=.863,wspace=.57)
colors = ["#156399","#715390","#b64518","#007e6d"]
params = [("1/10","1/10"),("9/10","9/10"),("9/10","1/10"),("7/10","3/10")]
styles = [("-", "o"),("--", "s"),("-", "D"),("-.", "^")]
labels = ["Fixed 0.1", "Fixed 0.9", "Alternating 0.9, 0.1", "Alternating 0.7, 0.3"]
x = np.linspace(-1,0,9)
for i,((p,r),(ls,m),c) in enumerate(zip(params,styles,colors)):
    z = np.array([float(a) for a in history(F(p),F(r))])
    kw = dict(color=c, marker=m, ls=ls, lw=1.05, ms=3.1, mew=.76, mfc="white")
    axes[0].plot(x,z[1]*(x+1),markevery=2,**kw)
    axes[1].plot(range(0,9,2),abs(z),label=labels[i],**kw)
axes[0].set(xlim=(-1.03,.04),ylim=(-4.1,1.18),xticks=[-1,-.75,-.5,-.25,0],
            xlabel=r"Position $\xi$", ylabel=r"Solution $u_2(\xi)$")
axes[1].set(yscale="log",xticks=range(0,9,2),ylim=(6e-7,7e2),
            xlabel=r"Parallel step $n$",ylabel=r"Left trace error $|x_n|$")
axes[1].yaxis.set_major_locator(FixedLocator(10.**np.arange(-6,3,2)))
axes[1].yaxis.set_major_formatter(LogFormatterMathtext())
p = axes[2]
d = np.linspace(.05,.5,601)
q = (10-11*d)*(1-2*d)/(1+9*d)
cut = (20-np.sqrt(202))/22
p.axvspan(cut,.5,color="#e1f3ee",zorder=-2)
p.axhline(1,color="#485660",lw=.7,ls="--")
p.axvline(cut,color="#647787",lw=.7,ls=":")
p.plot(d,q,color="#263747",lw=1.1)
for i,e in enumerate([F(1,10),F(3,10)],2):
    p.plot(float(e),float(endpoints(e)),marker=styles[i][1],mfc="white",
           color=colors[i],markersize=4,mew=1.1)
p.plot(cut,1,"o",ms=2.8,color="#263747")
p.annotate(r"$e_* \approx 0.2631$",xy=(cut,1),xytext=(.278,2.16),fontsize=7.5,
           arrowprops=dict(arrowstyle="-",lw=.6,color="#485660"))
p.text(.379,4.56,"All schedules\nconverge",color="#006854",ha="center",va="center",fontsize=7.5)
p.set(xlim=(.05,.5),ylim=(-.08,6.17),xticks=[.1,.2,.3,.4,.5],
      xlabel=r"Margin $e$",ylabel=r"Two-step bound $P Q$")
titles = ["Field at step 2", "Trace error", "Stability threshold"]
headers = []
for tag, ax, title in zip("abc", axes, titles):
    ax.tick_params(length=2.6,width=.65)
    ax.tick_params(which="minor",length=1.4,width=.45)
    label = ax.set_title(f"({tag})  {title}", loc="left", pad=6, y=1)
    headers.append(label)
fig.legend(*axes[1].get_legend_handles_labels(), loc="lower center",
           ncol=4, frameon=False, bbox_to_anchor=(.5,.025), borderaxespad=0)
fig.canvas.draw()
for ax,label in zip(axes,headers):
    box = label.get_window_extent()
    assert abs(box.x0-ax.bbox.x0) < 1 and box.x1 < ax.bbox.x1
    assert label.get_size() == 9 and label.get_weight() == "normal"
fig.savefig("robin.pdf",metadata={"CreationDate":None,"ModDate":None})
fig.savefig("robin.png",dpi=600)
fig.savefig("robin-preview.png",dpi=190)
plt.close(fig)
```

</details>

### What if the Robin solves are imperfect?

For any proposed traces let both lagged equations evaluated with **true** impedances have absolute residual at most $\rho\ge0$. With weights in $[l,r]$, dividing by the two denominators bounds each additive trace error by $\rho/l$. Write $E_n=\max(|x_n|,|y_n|)$, $q=PQ$ and $C=(1+\max(P,Q))\rho/l$. Substitution and the triangle inequality give

$$
E_{n+2}\le qE_n+C,\qquad
E_{m+2k}\le q^k E_m+\frac{C}{1-q}(1-q^k)\quad(q<1).
$$

`physical_error`, `perturbed_stride` and `noisy_rate` prove the estimate for arbitrary trace sequences under the stated checks. The limiting upper bound is $C/(1-q)$. Replacing the true reaction by a prediction in the check requires a separate estimate on the prediction error.

## Replaying the transmission proofs

The disk, interface and switching proofs form a second README supplement, `Research.lean`. It imports the pinned project modules and Mathlib. It is independent of [`Companion.lean`](#replaying-the-additional-proofs). Both supplements have their own audits. The core inventory, website and CI cover the 51 core modules.

**Local verification, 2026-12-15.** Lean 4.36.0 and [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Compilation with implicit variables disabled and warnings as errors, `leanchecker -v Research`, a full axiom traversal and 277 individual `#print axioms` queries passed. The audit found only `propext`, `Classical.choice` and `Quot.sound`.

| Namespace under `DDM` | Named theorems | Definitions | Result to inspect |
|---|---:|---:|---|
| `Disk` | 29 | 6 | `diameter` |
| `DiskSquare` | 92 | 31 | `classical`, `inexact_stop`, `inexact_uniform` |
| `LearnedRobin` | 21 | 7 | `pair_iff`, `lagged_bound` |
| `InterfaceCheck` | 7 | 4 | `tent`, `recover` |
| `PoissonCertificate` | 11 | 9 | `certificate`, `saturates` |
| `ParallelRobin` | 43 | 17 | `threshold`, `divergent_fields`, `noisy_rate` |
| **Research module** | **203** | **74** | **366 declarations including generated helpers** |

**Reading the proof graph.** Each arrow below points from a theorem to a direct reference in its Lean proof term. The diagram shows selected paths. The complete project adjacency below also counts type references and generated declarations. Literature links and analogies between algorithms are separate.

```mermaid
flowchart LR
  subgraph Geo["Overlapping domains"]
    G1["classical"] --> G2["dirichlet"]
    G2 --> G3["build"]
    G3 --> G4["uniform"]
    G4 --> G5["rate"]
    G5 --> G6["contraction"]
    G6 --> G7["bottom_bound"]
    G7 --> G8["Disk.diameter"]
    G9["inexact_stop"] --> G10["inexact_step"]
    G10 --> G11["exchange_bound"]
    G11 --> G8
  end
  subgraph Check["Field error"]
    C1["certificate"] --> C2["pointwise"]
    C2 --> C3["signed"]
    C1 --> C4["lagged_bound"]
    C4 --> C5["trace_bound"]
    C4 --> C6["flux_bound"]
  end
  subgraph Time["Parallel Robin"]
    T1["threshold"] --> T2["shared_iff"]
    T2 --> T3["necessary"]
    T3 --> T4["law"]
    T2 --> T5["sufficient"]
    T5 --> T6["ceiling"]
    T7["divergent_fields"] --> T8["switching"]
    T8 --> T9["resonance"]
    T10["noisy_rate"] --> T11["perturbed_stride"]
    T11 --> T6
  end
```

<details>
<summary>All 1,419 direct project references, including 116 into the core</summary>

Each line groups the direct targets of one source. Of these edges, 1,075 connect two named declarations of `Research`. The remaining edges include generated helpers and references into existing modules. The JSON produced by the script retains the exact type and body references separately, including external library constants.

```text
DDM.Alternating.delta.eq_1 -> DDM.Alternating.delta
DDM.Disk.analytic -> DDM.Disk.hol, DDM.Disk.off, DDM.Disk.trace
DDM.Disk.avg.eq_1 -> DDM.Disk.avg
DDM.Disk.boundary -> DDM.Disk.avg, DDM.Disk.extend
DDM.Disk.bounded -> DDM.Disk.extend, DDM.Disk.sandwich, DDM.Disk.trace
DDM.Disk.compare -> DDM.Disk.extend, DDM.Disk.fixed, DDM.Disk.order, DDM.Disk.trace
DDM.Disk.diameter -> DDM.Disk.difference, DDM.Disk.extend, DDM.Disk.half, DDM.Disk.trace
DDM.Disk.difference -> DDM.Disk.boundary, DDM.Disk.extend, DDM.Disk.interior, DDM.Disk.regular, DDM.Disk.trace, DDM.Disk.unique
DDM.Disk.dirichlet -> DDM.Disk.boundary, DDM.Disk.extend, DDM.Disk.regular, DDM.Disk.trace, DDM.Disk.unique
DDM.Disk.extend -> DDM.Disk.avg
DDM.Disk.extend.eq_1 -> DDM.Disk.avg, DDM.Disk.extend
DDM.Disk.fixed -> DDM.Disk.avg, DDM.Disk.boundary, DDM.Disk.extend, DDM.Disk.inner_value, DDM.Disk.reproduce
DDM.Disk.half -> DDM.Disk.avg, DDM.Disk.avg.eq_1, DDM.Disk.boundary, DDM.Disk.bounded, DDM.Disk.extend, DDM.Disk.inner_value, DDM.Disk.integrable, DDM.Disk.mirror, DDM.Disk.reflect, DDM.Disk.reflected, DDM.Disk.symmetry, DDM.Disk.trace
DDM.Disk.inner_value -> DDM.Disk.avg, DDM.Disk.extend
DDM.Disk.integrable -> DDM.Disk.off, DDM.Disk.trace
DDM.Disk.interior -> DDM.Disk.analytic, DDM.Disk.extend, DDM.Disk.hol, DDM.Disk.real_part, DDM.Disk.trace
DDM.Disk.mass -> DDM.Disk.avg, DDM.Disk.avg.eq_1, DDM.Disk.reproduce
DDM.Disk.modulus -> DDM.Disk.extend, DDM.Disk.peak, DDM.Disk.peak_boundary, DDM.Disk.peak_harmonic, DDM.Disk.sandwich, DDM.Disk.trace
DDM.Disk.order -> DDM.Disk.avg, DDM.Disk.boundary, DDM.Disk.extend, DDM.Disk.inner_value, DDM.Disk.integrable, DDM.Disk.positive, DDM.Disk.trace
DDM.Disk.peak -> DDM.Disk.peak._proof_1
DDM.Disk.peak.eq_1 -> DDM.Disk.peak, DDM.Disk.peak._proof_1
DDM.Disk.peak_boundary -> DDM.Disk.peak, DDM.Disk.peak._proof_1, DDM.Disk.peak.eq_1
DDM.Disk.peak_harmonic -> DDM.Disk.peak, DDM.Disk.peak._proof_1
DDM.Disk.real_part -> DDM.Disk.avg, DDM.Disk.avg.eq_1, DDM.Disk.extend, DDM.Disk.hol, DDM.Disk.inner_value, DDM.Disk.off, DDM.Disk.trace
DDM.Disk.reflect.eq_1 -> DDM.Disk.reflect
DDM.Disk.reflected -> DDM.Disk.mirror, DDM.Disk.reflect, DDM.Disk.trace
DDM.Disk.regular -> DDM.Disk.extend, DDM.Disk.interior, DDM.Disk.rim, DDM.Disk.trace
DDM.Disk.reproduce -> DDM.Disk.avg
DDM.Disk.rim -> DDM.Disk.boundary, DDM.Disk.extend, DDM.Disk.modulus, DDM.Disk.peak, DDM.Disk.peak._proof_1, DDM.Disk.peak_boundary, DDM.Disk.trace
DDM.Disk.sandwich -> DDM.Disk.compare, DDM.Disk.extend, DDM.Disk.fixed, DDM.Disk.order, DDM.Disk.trace
DDM.Disk.stable -> DDM.Disk.bounded, DDM.Disk.difference, DDM.Disk.extend, DDM.Disk.trace
DDM.Disk.symmetry -> DDM.Disk.avg, DDM.Disk.reflect
DDM.Disk.unique -> DDM.Disk.avg, DDM.Disk.avg.eq_1, DDM.Disk.boundary, DDM.Disk.extend, DDM.Disk.inner_value
DDM.DiskSquare.Above -> DDM.Maximum.Curves
DDM.DiskSquare.ApproxDisk -> DDM.DiskSquare.LocalDefect, DDM.DiskSquare.arc, DDM.DiskSquare.closedDisk, DDM.DiskSquare.coord, DDM.DiskSquare.openDisk
DDM.DiskSquare.ApproxSquare -> DDM.DiskSquare.LocalDefect, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.exchange, DDM.DiskSquare.openSquare, DDM.Maximum.box
DDM.DiskSquare.Curved -> DDM.Maximum.Curves
DDM.DiskSquare.Inexact -> DDM.DiskSquare.ApproxDisk, DDM.DiskSquare.ApproxSquare, DDM.DiskSquare.Valid, DDM.DiskSquare.allowance
DDM.DiskSquare.LocalDefect -> DDM.Maximum.Curves
DDM.DiskSquare.Solution -> DDM.DiskSquare.Curved, DDM.DiskSquare.region, DDM.DiskSquare.room
DDM.DiskSquare.Update -> DDM.Dirichlet.Solves, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.bottom
DDM.DiskSquare.Valid -> DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.point, DDM.Maximum.box
DDM.DiskSquare.agreement -> DDM.Disk.boundary, DDM.Disk.extend, DDM.Disk.peak._proof_1, DDM.Disk.trace, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.arc, DDM.DiskSquare.arc_trace, DDM.DiskSquare.arc_upper, DDM.DiskSquare.bottom, DDM.DiskSquare.bottom.eq_1, DDM.DiskSquare.cap, DDM.DiskSquare.cap_compact, DDM.DiskSquare.closedDisk, DDM.DiskSquare.coord, DDM.DiskSquare.coord_floor, DDM.DiskSquare.coord_im, DDM.DiskSquare.diskField, DDM.DiskSquare.diskField.eq_1, DDM.DiskSquare.disk_cont, DDM.DiskSquare.disk_curved, DDM.DiskSquare.inside, DDM.DiskSquare.inside_box, DDM.DiskSquare.inside_cap, DDM.DiskSquare.inside_open, DDM.DiskSquare.next_valid, DDM.DiskSquare.point, DDM.DiskSquare.point_coord, DDM.DiskSquare.uniqueness, DDM.Maximum.Curves, DDM.Maximum.Harmonic, DDM.Maximum.box
DDM.DiskSquare.allowance -> DDM.Disk.peak._proof_1, DDM.DiskSquare.Valid._proof_1
DDM.DiskSquare.arc -> DDM.DiskSquare.point
DDM.DiskSquare.arc.eq_1 -> DDM.DiskSquare.arc, DDM.DiskSquare.point
DDM.DiskSquare.arc_bound -> DDM.DiskSquare.Valid, DDM.DiskSquare.arc, DDM.DiskSquare.arc_lower, DDM.DiskSquare.arc_upper, DDM.DiskSquare.in_square, DDM.DiskSquare.point, DDM.Maximum.box
DDM.DiskSquare.arc_lower -> DDM.DiskSquare.arc, DDM.DiskSquare.point
DDM.DiskSquare.arc_trace -> DDM.Disk.trace, DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.arc, DDM.DiskSquare.in_square, DDM.DiskSquare.point, DDM.DiskSquare.point_cont, DDM.Maximum.box
DDM.DiskSquare.arc_upper -> DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.arc, DDM.DiskSquare.point, DDM.Maximum.box
DDM.DiskSquare.attained -> DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.point, DDM.Maximum.box
DDM.DiskSquare.barrier -> DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.rad
DDM.DiskSquare.barrier_sub -> DDM.DiskSquare.Above, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.barrier, DDM.DiskSquare.rad, DDM.Maximum.Curves, DDM.Maximum.perturb
DDM.DiskSquare.bottom -> DDM.Disk.extend, DDM.Disk.peak._proof_1, DDM.DiskSquare.arc
DDM.DiskSquare.bottom.eq_1 -> DDM.Disk.extend, DDM.Disk.peak._proof_1, DDM.DiskSquare.arc, DDM.DiskSquare.bottom
DDM.DiskSquare.bottom_bound -> DDM.Disk.diameter, DDM.Disk.extend, DDM.Disk.peak._proof_1, DDM.Disk.trace, DDM.DiskSquare.Valid, DDM.DiskSquare.arc, DDM.DiskSquare.arc_bound, DDM.DiskSquare.arc_lower, DDM.DiskSquare.arc_trace, DDM.DiskSquare.bottom, DDM.DiskSquare.on_cut, DDM.Maximum.box
DDM.DiskSquare.bottom_cont -> DDM.Disk.extend, DDM.Disk.regular, DDM.Disk.trace, DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.arc, DDM.DiskSquare.arc_trace, DDM.DiskSquare.bottom, DDM.DiskSquare.contact, DDM.DiskSquare.on_cut, DDM.DiskSquare.point, DDM.Maximum.box
DDM.DiskSquare.box_closed -> DDM.Maximum.box
DDM.DiskSquare.build -> DDM.Disk.extend, DDM.Disk.trace, DDM.DiskSquare.Curved, DDM.DiskSquare.Solution, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.arc, DDM.DiskSquare.combine, DDM.DiskSquare.exists_fixed, DDM.DiskSquare.induced, DDM.DiskSquare.iterate, DDM.DiskSquare.point, DDM.DiskSquare.region, DDM.DiskSquare.room, DDM.DiskSquare.solve_union, DDM.DiskSquare.uniform, DDM.Maximum.box
DDM.DiskSquare.cap -> DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.closedDisk, DDM.Maximum.box
DDM.DiskSquare.cap_compact -> DDM.DiskSquare.cap, DDM.DiskSquare.closedDisk, DDM.DiskSquare.disk_closed, DDM.Maximum.box
DDM.DiskSquare.classical -> DDM.DiskSquare.Curved, DDM.DiskSquare.Solution, DDM.DiskSquare.coord, DDM.DiskSquare.coord_cont, DDM.DiskSquare.coord_frontier, DDM.DiskSquare.coord_point, DDM.DiskSquare.dirichlet, DDM.DiskSquare.domain, DDM.DiskSquare.domain_closure, DDM.DiskSquare.domain_frontier, DDM.DiskSquare.of_harmonic, DDM.DiskSquare.point, DDM.DiskSquare.region, DDM.DiskSquare.regularity, DDM.DiskSquare.room
DDM.DiskSquare.closedDisk -> DDM.DiskSquare.coord
DDM.DiskSquare.closedDisk.eq_1 -> DDM.DiskSquare.closedDisk, DDM.DiskSquare.coord
DDM.DiskSquare.combine -> DDM.DiskSquare.closedDisk, DDM.DiskSquare.diskField
DDM.DiskSquare.combine.eq_1 -> DDM.DiskSquare.closedDisk, DDM.DiskSquare.combine, DDM.DiskSquare.diskField
DDM.DiskSquare.combine_cont -> DDM.Disk.trace, DDM.DiskSquare.Update, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.bottom, DDM.DiskSquare.box_closed, DDM.DiskSquare.closedDisk, DDM.DiskSquare.combine, DDM.DiskSquare.diskField, DDM.DiskSquare.disk_closed, DDM.DiskSquare.disk_cont, DDM.DiskSquare.next_valid, DDM.DiskSquare.on_disk, DDM.DiskSquare.on_square, DDM.DiskSquare.region, DDM.Maximum.Curves, DDM.Maximum.Harmonic, DDM.Maximum.box
DDM.DiskSquare.combine_curved -> DDM.Disk.extend, DDM.Disk.trace, DDM.DiskSquare.Curved, DDM.DiskSquare.Update, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.arc, DDM.DiskSquare.arc_trace, DDM.DiskSquare.bottom, DDM.DiskSquare.closedDisk, DDM.DiskSquare.combine, DDM.DiskSquare.coord, DDM.DiskSquare.coord_cont, DDM.DiskSquare.curved_congr, DDM.DiskSquare.disk_curved, DDM.DiskSquare.next_valid, DDM.DiskSquare.on_disk, DDM.DiskSquare.on_square, DDM.DiskSquare.room, DDM.Maximum.Curves, DDM.Maximum.Harmonic, DDM.Maximum.box
DDM.DiskSquare.comparison -> DDM.DiskSquare.Above, DDM.DiskSquare.Curved, DDM.DiskSquare.subcomparison, DDM.Maximum.Curves
DDM.DiskSquare.contact -> DDM.Disk.boundary, DDM.Disk.extend, DDM.Disk.peak._proof_1, DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.arc, DDM.DiskSquare.arc_lower, DDM.DiskSquare.on_rim, DDM.DiskSquare.point, DDM.Maximum.box
DDM.DiskSquare.contraction -> DDM.Dirichlet.stability, DDM.Disk.trace, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.bottom, DDM.DiskSquare.bottom_bound, DDM.Maximum.Harmonic, DDM.Maximum.box
DDM.DiskSquare.coord -> DDM.Disk.peak._proof_1, DDM.Interior.pt
DDM.DiskSquare.coord.eq_1 -> DDM.Disk.peak._proof_1, DDM.DiskSquare.coord, DDM.Interior.pt
DDM.DiskSquare.coord_cont -> DDM.Disk.peak._proof_1, DDM.DiskSquare.coord, DDM.Interior.pt, DDM.Interior.pt_continuous
DDM.DiskSquare.coord_floor -> DDM.Disk.peak._proof_1, DDM.DiskSquare.coord, DDM.Interior.pt
DDM.DiskSquare.coord_frontier -> DDM.DiskSquare.coord, DDM.DiskSquare.domain, DDM.DiskSquare.domain_frontier, DDM.DiskSquare.point, DDM.DiskSquare.point_coord, DDM.DiskSquare.room
DDM.DiskSquare.coord_im -> DDM.DiskSquare.coord
DDM.DiskSquare.coord_point -> DDM.Disk.peak._proof_1, DDM.DiskSquare.coord, DDM.DiskSquare.point, DDM.Interior.pt
DDM.DiskSquare.coord_re -> DDM.Disk.peak._proof_1, DDM.DiskSquare.coord
DDM.DiskSquare.curved_congr -> DDM.DiskSquare.Curved, DDM.DiskSquare.curves_congr, DDM.Maximum.Curves
DDM.DiskSquare.curved_sub -> DDM.Alternating.curvature_sub, DDM.DiskSquare.Curved, DDM.Maximum.Curves
DDM.DiskSquare.curves_congr -> DDM.Maximum.Curves, DDM.Maximum.Curves._proof_1
DDM.DiskSquare.dirichlet -> DDM.Disk.extend, DDM.DiskSquare.Solution, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.arc, DDM.DiskSquare.build, DDM.DiskSquare.combine, DDM.DiskSquare.iterate, DDM.DiskSquare.point, DDM.DiskSquare.region, DDM.DiskSquare.room, DDM.DiskSquare.solution_unique, DDM.Maximum.box
DDM.DiskSquare.diskField -> DDM.Disk.extend, DDM.DiskSquare.arc, DDM.DiskSquare.coord
DDM.DiskSquare.diskField.eq_1 -> DDM.Disk.extend, DDM.DiskSquare.arc, DDM.DiskSquare.coord, DDM.DiskSquare.diskField
DDM.DiskSquare.disk_closed -> DDM.DiskSquare.closedDisk, DDM.DiskSquare.coord, DDM.DiskSquare.coord_cont
DDM.DiskSquare.disk_cont -> DDM.Disk.extend, DDM.Disk.regular, DDM.Disk.trace, DDM.DiskSquare.Valid, DDM.DiskSquare.arc, DDM.DiskSquare.arc_trace, DDM.DiskSquare.closedDisk, DDM.DiskSquare.coord, DDM.DiskSquare.coord_cont, DDM.DiskSquare.diskField
DDM.DiskSquare.disk_curved -> DDM.Disk.analytic, DDM.Disk.extend, DDM.Disk.hol, DDM.Disk.real_part, DDM.Disk.trace, DDM.DiskSquare.Curved, DDM.DiskSquare.coord, DDM.DiskSquare.coord_cont, DDM.Interior.chart, DDM.Interior.val
DDM.DiskSquare.disk_defect -> DDM.Disk.boundary, DDM.Disk.extend, DDM.Disk.trace, DDM.DiskSquare.ApproxDisk, DDM.DiskSquare.LocalDefect, DDM.DiskSquare.Valid, DDM.DiskSquare.arc, DDM.DiskSquare.arc_trace, DDM.DiskSquare.closedDisk, DDM.DiskSquare.closedDisk.eq_1, DDM.DiskSquare.coord, DDM.DiskSquare.coord_cont, DDM.DiskSquare.diskField, DDM.DiskSquare.diskField.eq_1, DDM.DiskSquare.disk_cont, DDM.DiskSquare.disk_curved, DDM.DiskSquare.disk_radius, DDM.DiskSquare.image_disk, DDM.DiskSquare.local_error, DDM.DiskSquare.openDisk, DDM.DiskSquare.point, DDM.DiskSquare.point_cont
DDM.DiskSquare.disk_global -> DDM.Disk.stable, DDM.Disk.trace, DDM.DiskSquare.ApproxDisk, DDM.DiskSquare.Valid, DDM.DiskSquare.arc, DDM.DiskSquare.arc_bound, DDM.DiskSquare.arc_trace, DDM.DiskSquare.closedDisk, DDM.DiskSquare.coord, DDM.DiskSquare.diskField, DDM.DiskSquare.disk_defect, DDM.Maximum.box
DDM.DiskSquare.disk_radius -> DDM.DiskSquare.closedDisk, DDM.DiskSquare.coord, DDM.DiskSquare.coord_im, DDM.DiskSquare.coord_re, DDM.DiskSquare.rad
DDM.DiskSquare.distance_bound -> DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.point, DDM.Maximum.box
DDM.DiskSquare.domain -> DDM.DiskSquare.point, DDM.DiskSquare.room
DDM.DiskSquare.domain.eq_1 -> DDM.DiskSquare.domain, DDM.DiskSquare.point, DDM.DiskSquare.room
DDM.DiskSquare.domain_closure -> DDM.DiskSquare.coord, DDM.DiskSquare.coord_cont, DDM.DiskSquare.coord_point, DDM.DiskSquare.domain, DDM.DiskSquare.point, DDM.DiskSquare.point_cont, DDM.DiskSquare.point_coord, DDM.DiskSquare.region, DDM.DiskSquare.region_compact, DDM.DiskSquare.room, DDM.DiskSquare.room_closure
DDM.DiskSquare.domain_frontier -> DDM.DiskSquare.domain, DDM.DiskSquare.domain_closure, DDM.DiskSquare.domain_open, DDM.DiskSquare.point, DDM.DiskSquare.region, DDM.DiskSquare.room, DDM.DiskSquare.room_skin
DDM.DiskSquare.domain_open -> DDM.DiskSquare.domain, DDM.DiskSquare.point, DDM.DiskSquare.point_cont, DDM.DiskSquare.room, DDM.DiskSquare.room_open
DDM.DiskSquare.exchange -> DDM.Disk.peak._proof_1
DDM.DiskSquare.exchange.eq_1 -> DDM.Disk.peak._proof_1, DDM.DiskSquare.exchange
DDM.DiskSquare.exchange_bound -> DDM.Disk.diameter, DDM.Disk.peak._proof_1, DDM.Disk.trace, DDM.DiskSquare.ApproxDisk, DDM.DiskSquare.Valid, DDM.DiskSquare.arc, DDM.DiskSquare.arc_bound, DDM.DiskSquare.arc_lower, DDM.DiskSquare.arc_trace, DDM.DiskSquare.coord, DDM.DiskSquare.coord_floor, DDM.DiskSquare.coord_im, DDM.DiskSquare.diskField, DDM.DiskSquare.disk_defect, DDM.DiskSquare.exchange, DDM.DiskSquare.on_cut, DDM.Maximum.box
DDM.DiskSquare.exchange_exact -> DDM.Disk.extend, DDM.Disk.peak._proof_1, DDM.DiskSquare.Update, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.arc, DDM.DiskSquare.bottom, DDM.DiskSquare.coord, DDM.DiskSquare.coord_floor, DDM.DiskSquare.diskField, DDM.DiskSquare.exchange, DDM.DiskSquare.openSquare, DDM.Maximum.Harmonic, DDM.Maximum.box
DDM.DiskSquare.exists_fixed -> DDM.Dirichlet.Solves, DDM.Disk.trace, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.bottom, DDM.DiskSquare.bottom_bound, DDM.DiskSquare.contraction, DDM.DiskSquare.in_square, DDM.DiskSquare.iterate, DDM.DiskSquare.next_valid, DDM.DiskSquare.point, DDM.DiskSquare.possible, DDM.DiskSquare.run, DDM.DiskSquare.trajectory, DDM.Maximum.box
DDM.DiskSquare.expand.eq_1 -> DDM.DiskSquare.expand
DDM.DiskSquare.expand_sphere -> DDM.DiskSquare.expand, DDM.DiskSquare.expand.eq_1
DDM.DiskSquare.fixed_unique -> DDM.Disk.trace, DDM.DiskSquare.Update, DDM.DiskSquare.contraction, DDM.DiskSquare.distance_bound, DDM.DiskSquare.next_valid, DDM.Maximum.box
DDM.DiskSquare.image_disk -> DDM.DiskSquare.coord, DDM.DiskSquare.coord_point, DDM.DiskSquare.point, DDM.DiskSquare.point_coord
DDM.DiskSquare.in_square -> DDM.DiskSquare.point, DDM.Maximum.box
DDM.DiskSquare.increments -> DDM.Alternating.delta, DDM.Disk.trace, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.contraction, DDM.DiskSquare.iterate, DDM.DiskSquare.iterate._proof_1, DDM.DiskSquare.run, DDM.Maximum.box
DDM.DiskSquare.induced -> DDM.Disk.trace, DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.point, DDM.DiskSquare.point_cont, DDM.Maximum.box
DDM.DiskSquare.inexact_step -> DDM.Disk.peak._proof_1, DDM.Disk.trace, DDM.DiskSquare.ApproxDisk, DDM.DiskSquare.ApproxSquare, DDM.DiskSquare.LocalDefect, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.allowance, DDM.DiskSquare.bottom, DDM.DiskSquare.diskField, DDM.DiskSquare.exchange, DDM.DiskSquare.exchange_bound, DDM.DiskSquare.exchange_exact, DDM.DiskSquare.local_error, DDM.DiskSquare.next_valid, DDM.DiskSquare.openSquare, DDM.DiskSquare.square_radius, DDM.Maximum.Curves, DDM.Maximum.Harmonic, DDM.Maximum.box
DDM.DiskSquare.inexact_stop -> DDM.Disk.trace, DDM.DiskSquare.ApproxDisk, DDM.DiskSquare.ApproxSquare, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.allowance, DDM.DiskSquare.attained, DDM.DiskSquare.closedDisk, DDM.DiskSquare.diskField, DDM.DiskSquare.disk_global, DDM.DiskSquare.inexact_step, DDM.DiskSquare.next_valid, DDM.Maximum.box
DDM.DiskSquare.inexact_uniform -> DDM.Disk.trace, DDM.DiskSquare.ApproxDisk, DDM.DiskSquare.ApproxSquare, DDM.DiskSquare.Inexact, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.allowance, DDM.DiskSquare.closedDisk, DDM.DiskSquare.diskField, DDM.DiskSquare.distance_bound, DDM.DiskSquare.next_valid, DDM.DiskSquare.propagation, DDM.DiskSquare.radius, DDM.DiskSquare.radius_limit, DDM.Maximum.box
DDM.DiskSquare.inside -> DDM.DiskSquare.coord
DDM.DiskSquare.inside_box -> DDM.DiskSquare.coord, DDM.DiskSquare.coord_im, DDM.DiskSquare.coord_re, DDM.DiskSquare.inside
DDM.DiskSquare.inside_cap -> DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.cap, DDM.DiskSquare.closedDisk, DDM.DiskSquare.coord, DDM.DiskSquare.coord_im, DDM.DiskSquare.in_square, DDM.DiskSquare.inside, DDM.DiskSquare.point, DDM.DiskSquare.point_coord, DDM.Maximum.box
DDM.DiskSquare.inside_open -> DDM.DiskSquare.coord, DDM.DiskSquare.coord_cont, DDM.DiskSquare.inside
DDM.DiskSquare.inverse_scale -> DDM.DiskSquare.expand, DDM.DiskSquare.expand.eq_1, DDM.DiskSquare.shrink, DDM.DiskSquare.shrink.eq_1
DDM.DiskSquare.iterate -> DDM.DiskSquare.iterate._f
DDM.DiskSquare.iterate._f -> DDM.DiskSquare.Update, DDM.DiskSquare.iterate.match_1
DDM.DiskSquare.iterate._sunfold -> DDM.DiskSquare.Update, DDM.DiskSquare.iterate, DDM.DiskSquare.iterate._proof_1, DDM.DiskSquare.iterate.match_1
DDM.DiskSquare.iterate._unsafe_rec -> DDM.DiskSquare.Update, DDM.DiskSquare.iterate._unsafe_rec, DDM.DiskSquare.iterate.match_1
DDM.DiskSquare.iterate.eq_1 -> DDM.DiskSquare.iterate
DDM.DiskSquare.iterate.eq_2 -> DDM.DiskSquare.Update, DDM.DiskSquare.iterate, DDM.DiskSquare.iterate._proof_1
DDM.DiskSquare.lift_chart -> DDM.DiskSquare.Curved, DDM.DiskSquare.coord, DDM.Interior.chart
DDM.DiskSquare.local_error -> DDM.Alternating.curvature_sub, DDM.DiskSquare.Above, DDM.DiskSquare.Curved, DDM.DiskSquare.LocalDefect, DDM.DiskSquare.one_sided, DDM.DiskSquare.rad, DDM.Maximum.Curves
DDM.DiskSquare.next_valid -> DDM.Disk.boundary, DDM.Disk.extend, DDM.Disk.peak._proof_1, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.arc, DDM.DiskSquare.arc_lower, DDM.DiskSquare.bottom, DDM.DiskSquare.bottom.eq_1, DDM.DiskSquare.in_square, DDM.DiskSquare.point, DDM.Maximum.Curves, DDM.Maximum.Harmonic, DDM.Maximum.box
DDM.DiskSquare.of_harmonic -> DDM.DiskSquare.Curved, DDM.DiskSquare.Solution, DDM.DiskSquare.coord, DDM.DiskSquare.coord_cont, DDM.DiskSquare.coord_frontier, DDM.DiskSquare.domain, DDM.DiskSquare.domain.eq_1, DDM.DiskSquare.domain_closure, DDM.DiskSquare.lift_chart, DDM.DiskSquare.point, DDM.DiskSquare.point_coord, DDM.DiskSquare.region, DDM.DiskSquare.room, DDM.DiskSquare.small_ball
DDM.DiskSquare.on_disk -> DDM.DiskSquare.closedDisk, DDM.DiskSquare.combine, DDM.DiskSquare.diskField
DDM.DiskSquare.on_square -> DDM.Disk.trace, DDM.DiskSquare.Update, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.agreement, DDM.DiskSquare.closedDisk, DDM.DiskSquare.combine, DDM.DiskSquare.diskField, DDM.Maximum.box
DDM.DiskSquare.one_sided -> DDM.DiskSquare.Above, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.barrier, DDM.DiskSquare.barrier_sub, DDM.DiskSquare.rad, DDM.DiskSquare.subcomparison
DDM.DiskSquare.openDisk -> DDM.DiskSquare.coord
DDM.DiskSquare.openSquare -> DDM.DiskSquare.Valid._proof_1
DDM.DiskSquare.point -> DDM.Disk.peak._proof_1
DDM.DiskSquare.point.eq_1 -> DDM.Disk.peak._proof_1, DDM.DiskSquare.point
DDM.DiskSquare.point_cont -> DDM.Disk.peak._proof_1, DDM.DiskSquare.point
DDM.DiskSquare.point_coord -> DDM.Disk.peak._proof_1, DDM.DiskSquare.coord, DDM.DiskSquare.point
DDM.DiskSquare.possible -> DDM.Boundary.Data, DDM.Dirichlet.data_of_continuous, DDM.Dirichlet.exists_solution, DDM.Disk.extend, DDM.Disk.peak._proof_1, DDM.Disk.trace, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.arc, DDM.DiskSquare.bottom, DDM.DiskSquare.bottom_cont, DDM.DiskSquare.point, DDM.Maximum.box
DDM.DiskSquare.propagation -> DDM.Disk.peak._proof_1, DDM.Disk.trace, DDM.DiskSquare.ApproxDisk, DDM.DiskSquare.ApproxSquare, DDM.DiskSquare.Inexact, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.allowance, DDM.DiskSquare.closedDisk, DDM.DiskSquare.diskField, DDM.DiskSquare.disk_global, DDM.DiskSquare.inexact_step, DDM.DiskSquare.next_valid, DDM.DiskSquare.radius, DDM.DiskSquare.radius_nonneg, DDM.Maximum.box
DDM.DiskSquare.rad.eq_1 -> DDM.DiskSquare.rad
DDM.DiskSquare.radius -> DDM.DiskSquare.radius._f
DDM.DiskSquare.radius._f -> DDM.DiskSquare.iterate.match_1
DDM.DiskSquare.radius._sunfold -> DDM.Disk.peak._proof_1, DDM.DiskSquare.iterate.match_1, DDM.DiskSquare.radius
DDM.DiskSquare.radius._unsafe_rec -> DDM.DiskSquare.iterate.match_1, DDM.DiskSquare.radius._unsafe_rec
DDM.DiskSquare.radius.eq_1 -> DDM.DiskSquare.radius
DDM.DiskSquare.radius.eq_2 -> DDM.Disk.peak._proof_1, DDM.DiskSquare.radius
DDM.DiskSquare.radius_limit -> DDM.DiskSquare.radius, DDM.DiskSquare.radius_nonneg, DDM.DiskSquare.radius_tail, _private.Research.0.DDM.DiskSquare.radius_limit._proof_1_1, _private.Research.0.DDM.DiskSquare.radius_limit._proof_1_2
DDM.DiskSquare.radius_nonneg -> DDM.Disk.peak._proof_1, DDM.DiskSquare.radius
DDM.DiskSquare.radius_tail -> DDM.Disk.peak._proof_1, DDM.DiskSquare.radius, DDM.DiskSquare.radius.eq_2, DDM.Error.tube
DDM.DiskSquare.rate -> DDM.Disk.extend, DDM.Disk.stable, DDM.Disk.trace, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.arc, DDM.DiskSquare.arc_bound, DDM.DiskSquare.arc_trace, DDM.DiskSquare.contraction, DDM.DiskSquare.iterate, DDM.DiskSquare.next_valid, DDM.DiskSquare.run, DDM.Maximum.box
DDM.DiskSquare.region -> DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.closedDisk, DDM.Maximum.box
DDM.DiskSquare.region_compact -> DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.closedDisk, DDM.DiskSquare.closedDisk.eq_1, DDM.DiskSquare.coord, DDM.DiskSquare.image_disk, DDM.DiskSquare.point, DDM.DiskSquare.point_cont, DDM.DiskSquare.region, DDM.Maximum.box
DDM.DiskSquare.regularity -> DDM.DiskSquare.Curved, DDM.DiskSquare.Solution, DDM.DiskSquare.domain, DDM.DiskSquare.domain_closure, DDM.DiskSquare.point, DDM.DiskSquare.point_cont, DDM.DiskSquare.region, DDM.DiskSquare.representation, DDM.DiskSquare.room, DDM.DiskSquare.small_ball
DDM.DiskSquare.representation -> DDM.Disk.analytic, DDM.Disk.boundary, DDM.Disk.extend, DDM.Disk.hol, DDM.Disk.real_part, DDM.Disk.regular, DDM.Disk.trace, DDM.DiskSquare.Curved, DDM.DiskSquare.Solution, DDM.DiskSquare.coord, DDM.DiskSquare.coord_cont, DDM.DiskSquare.coord_point, DDM.DiskSquare.domain, DDM.DiskSquare.expand, DDM.DiskSquare.expand_sphere, DDM.DiskSquare.image_disk, DDM.DiskSquare.inverse_scale, DDM.DiskSquare.lift_chart, DDM.DiskSquare.point, DDM.DiskSquare.point_cont, DDM.DiskSquare.point_coord, DDM.DiskSquare.region, DDM.DiskSquare.room, DDM.DiskSquare.room_closure, DDM.DiskSquare.shrink, DDM.DiskSquare.shrink_analytic, DDM.DiskSquare.shrink_closed, DDM.DiskSquare.shrink_inside, DDM.DiskSquare.shrink_sphere, DDM.DiskSquare.uniqueness
DDM.DiskSquare.room -> DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.coord
DDM.DiskSquare.room.eq_1 -> DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.coord, DDM.DiskSquare.room
DDM.DiskSquare.room_closure -> DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.closedDisk, DDM.DiskSquare.coord, DDM.DiskSquare.disk_closed, DDM.DiskSquare.image_disk, DDM.DiskSquare.point, DDM.DiskSquare.point_cont, DDM.DiskSquare.region, DDM.DiskSquare.room, DDM.DiskSquare.room.eq_1
DDM.DiskSquare.room_open -> DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.coord, DDM.DiskSquare.coord_cont, DDM.DiskSquare.room
DDM.DiskSquare.room_skin -> DDM.DiskSquare.region, DDM.DiskSquare.room, DDM.DiskSquare.room_closure, DDM.DiskSquare.room_open
DDM.DiskSquare.run -> DDM.Disk.trace, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.iterate, DDM.DiskSquare.iterate._proof_1, DDM.DiskSquare.iterate.eq_2, DDM.DiskSquare.next_valid, DDM.DiskSquare.possible
DDM.DiskSquare.shrink.eq_1 -> DDM.DiskSquare.shrink
DDM.DiskSquare.shrink_analytic -> DDM.DiskSquare.shrink
DDM.DiskSquare.shrink_closed -> DDM.DiskSquare.shrink, DDM.DiskSquare.shrink_norm
DDM.DiskSquare.shrink_inside -> DDM.DiskSquare.shrink, DDM.DiskSquare.shrink_norm
DDM.DiskSquare.shrink_norm -> DDM.DiskSquare.shrink, DDM.DiskSquare.shrink.eq_1
DDM.DiskSquare.shrink_sphere -> DDM.DiskSquare.shrink, DDM.DiskSquare.shrink_norm
DDM.DiskSquare.skin_values -> DDM.Disk.boundary, DDM.Disk.extend, DDM.Disk.peak._proof_1, DDM.Disk.trace, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.Valid._proof_1, DDM.DiskSquare.arc, DDM.DiskSquare.arc_lower, DDM.DiskSquare.bottom, DDM.DiskSquare.bottom.eq_1, DDM.DiskSquare.closedDisk, DDM.DiskSquare.combine, DDM.DiskSquare.coord, DDM.DiskSquare.coord_floor, DDM.DiskSquare.coord_im, DDM.DiskSquare.coord_re, DDM.DiskSquare.diskField, DDM.DiskSquare.diskField.eq_1, DDM.DiskSquare.induced, DDM.DiskSquare.on_cut, DDM.DiskSquare.on_disk, DDM.DiskSquare.on_square, DDM.DiskSquare.point, DDM.DiskSquare.point_coord, DDM.DiskSquare.region, DDM.DiskSquare.room, DDM.DiskSquare.room_skin, DDM.Maximum.Harmonic, DDM.Maximum.box
DDM.DiskSquare.small_ball -> DDM.DiskSquare.domain, DDM.DiskSquare.domain_open
DDM.DiskSquare.solution_unique -> DDM.DiskSquare.Curved, DDM.DiskSquare.Solution, DDM.DiskSquare.region, DDM.DiskSquare.region_compact, DDM.DiskSquare.room, DDM.DiskSquare.room_closure, DDM.DiskSquare.room_open, DDM.DiskSquare.room_skin, DDM.DiskSquare.uniqueness
DDM.DiskSquare.solve_union -> DDM.Disk.trace, DDM.DiskSquare.Curved, DDM.DiskSquare.Solution, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.combine, DDM.DiskSquare.combine_cont, DDM.DiskSquare.combine_curved, DDM.DiskSquare.induced, DDM.DiskSquare.point, DDM.DiskSquare.region, DDM.DiskSquare.room, DDM.DiskSquare.skin_values
DDM.DiskSquare.square_radius -> DDM.DiskSquare.rad, DDM.Maximum.box
DDM.DiskSquare.subcomparison -> DDM.DiskSquare.Above, DDM.Maximum.Curves, DDM.Maximum.at_peak, DDM.Maximum.perturb
DDM.DiskSquare.trajectory -> DDM.Alternating.series, DDM.Disk.trace, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.distance_bound, DDM.DiskSquare.increments, DDM.DiskSquare.iterate, DDM.DiskSquare.run, DDM.Maximum.box
DDM.DiskSquare.uniform -> DDM.Disk.extend, DDM.Disk.trace, DDM.DiskSquare.Update, DDM.DiskSquare.Valid, DDM.DiskSquare.arc, DDM.DiskSquare.distance_bound, DDM.DiskSquare.iterate, DDM.DiskSquare.next_valid, DDM.DiskSquare.rate, DDM.Maximum.box
DDM.DiskSquare.uniqueness -> DDM.DiskSquare.Curved, DDM.DiskSquare.comparison, DDM.DiskSquare.curved_sub
DDM.InterfaceCheck.Pair -> DDM.Poisson.Solves
DDM.InterfaceCheck.flux.eq_1 -> DDM.InterfaceCheck.flux
DDM.InterfaceCheck.full_field -> DDM.InterfaceCheck.Pair, DDM.InterfaceCheck.flux, DDM.InterfaceCheck.jump, DDM.InterfaceCheck.recover, DDM.Poisson.Solves, DDM.Poisson.interpolation, DDM.Poisson.restrict
DDM.InterfaceCheck.jump.eq_1 -> DDM.InterfaceCheck.jump
DDM.InterfaceCheck.line.eq_1 -> DDM.InterfaceCheck.line
DDM.InterfaceCheck.linear_deriv -> DDM.InterfaceCheck.line
DDM.InterfaceCheck.linear_solve -> DDM.InterfaceCheck.line, DDM.InterfaceCheck.linear_deriv, DDM.Poisson.Solves, DDM.Poisson.Solves._proof_1
DDM.InterfaceCheck.recover -> DDM.InterfaceCheck.Pair, DDM.InterfaceCheck.flux, DDM.InterfaceCheck.jump, DDM.InterfaceCheck.jump.eq_1, DDM.InterfaceCheck.slopes
DDM.InterfaceCheck.slopes -> DDM.InterfaceCheck.Pair, DDM.InterfaceCheck.flux, DDM.Poisson.Solves, DDM.Poisson.restrict, DDM.Poisson.slope_gap
DDM.InterfaceCheck.stop -> DDM.InterfaceCheck.Pair, DDM.InterfaceCheck.flux, DDM.InterfaceCheck.full_field, DDM.InterfaceCheck.jump, DDM.LearnedRobin.Margin, DDM.LearnedRobin.drift, DDM.LearnedRobin.lag, DDM.LearnedRobin.lagged_bound
DDM.InterfaceCheck.tent -> DDM.InterfaceCheck.flux, DDM.InterfaceCheck.jump, DDM.InterfaceCheck.line, DDM.InterfaceCheck.linear_deriv, DDM.InterfaceCheck.linear_solve, DDM.Poisson.Solves
DDM.LearnedRobin.cancellation -> DDM.LearnedRobin.mix, DDM.LearnedRobin.split
DDM.LearnedRobin.collapse -> DDM.LearnedRobin.split
DDM.LearnedRobin.completion -> DDM.LearnedRobin.split
DDM.LearnedRobin.correct -> DDM.LearnedRobin.drift, DDM.LearnedRobin.lag, DDM.LearnedRobin.mix
DDM.LearnedRobin.correct_bound -> DDM.LearnedRobin.correct, DDM.LearnedRobin.drift, DDM.LearnedRobin.lag
DDM.LearnedRobin.cross -> DDM.LearnedRobin.mix, DDM.LearnedRobin.split
DDM.LearnedRobin.det.eq_1 -> DDM.LearnedRobin.det
DDM.LearnedRobin.det_margin -> DDM.LearnedRobin.Margin, DDM.LearnedRobin.det
DDM.LearnedRobin.drift -> DDM.LearnedRobin.mix
DDM.LearnedRobin.flux_bound -> DDM.LearnedRobin.Margin, DDM.LearnedRobin.det, DDM.LearnedRobin.invertible, DDM.LearnedRobin.mix, DDM.LearnedRobin.recover_flux
DDM.LearnedRobin.invertible -> DDM.LearnedRobin.Margin, DDM.LearnedRobin.det, DDM.LearnedRobin.det_margin
DDM.LearnedRobin.lag -> DDM.LearnedRobin.mix
DDM.LearnedRobin.lag.eq_1 -> DDM.LearnedRobin.lag, DDM.LearnedRobin.mix
DDM.LearnedRobin.lagged_bound -> DDM.LearnedRobin.Margin, DDM.LearnedRobin.correct_bound, DDM.LearnedRobin.drift, DDM.LearnedRobin.flux_bound, DDM.LearnedRobin.lag, DDM.LearnedRobin.mix, DDM.LearnedRobin.trace_bound
DDM.LearnedRobin.minimizer -> DDM.LearnedRobin.completion, DDM.LearnedRobin.optimum, DDM.LearnedRobin.optimum.eq_1, DDM.LearnedRobin.split
DDM.LearnedRobin.mix.eq_1 -> DDM.LearnedRobin.mix
DDM.LearnedRobin.optimum.eq_1 -> DDM.LearnedRobin.optimum
DDM.LearnedRobin.pair_gap -> DDM.LearnedRobin.cross, DDM.LearnedRobin.mix, DDM.LearnedRobin.split
DDM.LearnedRobin.pair_iff -> DDM.LearnedRobin.mix, DDM.LearnedRobin.pair_gap, DDM.LearnedRobin.split
DDM.LearnedRobin.positive_singular -> DDM.LearnedRobin.det, DDM.LearnedRobin.mix
DDM.LearnedRobin.recover_flux -> DDM.LearnedRobin.det, DDM.LearnedRobin.mix
DDM.LearnedRobin.recover_trace -> DDM.LearnedRobin.det, DDM.LearnedRobin.mix
DDM.LearnedRobin.sharp_trace -> DDM.LearnedRobin.mix
DDM.LearnedRobin.split.eq_1 -> DDM.LearnedRobin.split
DDM.LearnedRobin.split_margin -> DDM.LearnedRobin.Margin, DDM.LearnedRobin.split, DDM.LearnedRobin.split.eq_1
DDM.LearnedRobin.stale_zero -> DDM.LearnedRobin.lag
DDM.LearnedRobin.trace_bound -> DDM.LearnedRobin.Margin, DDM.LearnedRobin.det, DDM.LearnedRobin.invertible, DDM.LearnedRobin.mix, DDM.LearnedRobin.recover_trace
DDM.LearnedRobin.zero_iff -> DDM.LearnedRobin.det, DDM.LearnedRobin.mix, DDM.LearnedRobin.recover_flux, DDM.LearnedRobin.recover_trace
DDM.Maximum.box.eq_1 -> DDM.Maximum.box
DDM.ParallelRobin.Implements -> DDM.LearnedRobin.lag, DDM.Poisson.Solves
DDM.ParallelRobin.Independent -> DDM.ParallelRobin.orbit, DDM.ParallelRobin.size
DDM.ParallelRobin.Physical -> DDM.LearnedRobin.lag
DDM.ParallelRobin.Shared -> DDM.ParallelRobin.orbit, DDM.ParallelRobin.size
DDM.ParallelRobin.admissible -> DDM.ParallelRobin.tuned
DDM.ParallelRobin.ceiling -> DDM.ParallelRobin.Band, DDM.ParallelRobin.contained, DDM.ParallelRobin.gain, DDM.ParallelRobin.ordered, DDM.ParallelRobin.peak
DDM.ParallelRobin.change -> DDM.ParallelRobin.change._proof_1, DDM.ParallelRobin.change._proof_2
DDM.ParallelRobin.change.eq_1 -> DDM.ParallelRobin.change, DDM.ParallelRobin.change._proof_1, DDM.ParallelRobin.change._proof_2
DDM.ParallelRobin.common -> DDM.ParallelRobin.den, DDM.ParallelRobin.gain, DDM.ParallelRobin.num, DDM.ParallelRobin.own_ratio
DDM.ParallelRobin.contained -> DDM.ParallelRobin.Band
DDM.ParallelRobin.convergence -> DDM.ParallelRobin.cross, DDM.ParallelRobin.orbit, DDM.ParallelRobin.size, DDM.ParallelRobin.size_nonneg, DDM.ParallelRobin.uniform_stride, _private.Research.0.DDM.ParallelRobin.convergence._proof_1_1, _private.Research.0.DDM.ParallelRobin.convergence._proof_1_2
DDM.ParallelRobin.criterion -> DDM.ParallelRobin.convergence, DDM.ParallelRobin.cross, DDM.ParallelRobin.gain, DDM.ParallelRobin.law, DDM.ParallelRobin.orbit, DDM.ParallelRobin.size, _private.Research.0.DDM.ParallelRobin.criterion._proof_1_1, _private.Research.0.DDM.ParallelRobin.criterion._simp_1_3
DDM.ParallelRobin.cross -> DDM.ParallelRobin.gain
DDM.ParallelRobin.cross.eq_1 -> DDM.ParallelRobin.cross, DDM.ParallelRobin.gain
DDM.ParallelRobin.den.eq_1 -> DDM.ParallelRobin.den
DDM.ParallelRobin.den_pos -> DDM.ParallelRobin.den
DDM.ParallelRobin.divergent_fields -> DDM.ParallelRobin.Implements, DDM.ParallelRobin.change, DDM.ParallelRobin.healthy, DDM.ParallelRobin.leftField, DDM.ParallelRobin.lift_orbit, DDM.ParallelRobin.orbit, DDM.ParallelRobin.rightField, DDM.ParallelRobin.switching
DDM.ParallelRobin.exact_exchange -> DDM.LearnedRobin.lag, DDM.ParallelRobin.gain, DDM.ParallelRobin.orbit, DDM.ParallelRobin.update_iff
DDM.ParallelRobin.first_peak -> DDM.ParallelRobin.den, DDM.ParallelRobin.gain, DDM.ParallelRobin.num, DDM.ParallelRobin.peak, DDM.ParallelRobin.peak.eq_1
DDM.ParallelRobin.frozen -> DDM.ParallelRobin.common, DDM.ParallelRobin.convergence, DDM.ParallelRobin.cross, DDM.ParallelRobin.gain, DDM.ParallelRobin.orbit, DDM.ParallelRobin.size, _private.Research.0.DDM.ParallelRobin.frozen._simp_1_2
DDM.ParallelRobin.gain -> DDM.ParallelRobin.den, DDM.ParallelRobin.num
DDM.ParallelRobin.gain.eq_1 -> DDM.ParallelRobin.den, DDM.ParallelRobin.gain, DDM.ParallelRobin.num
DDM.ParallelRobin.grows -> DDM.ParallelRobin.cross, DDM.ParallelRobin.law, DDM.ParallelRobin.orbit
DDM.ParallelRobin.healthy -> DDM.ParallelRobin.change, DDM.ParallelRobin.change._proof_1, DDM.ParallelRobin.change._proof_2
DDM.ParallelRobin.identify -> DDM.ParallelRobin.leftField, DDM.ParallelRobin.left_data, DDM.ParallelRobin.rightField, DDM.ParallelRobin.right_data, DDM.Poisson.Solves, DDM.Poisson.slope_gap, DDM.Poisson.unique
DDM.ParallelRobin.independent_iff -> DDM.ParallelRobin.Band, DDM.ParallelRobin.Independent, DDM.ParallelRobin.necessary, DDM.ParallelRobin.peak, DDM.ParallelRobin.sufficient
DDM.ParallelRobin.law -> DDM.ParallelRobin.cross, DDM.ParallelRobin.orbit, DDM.ParallelRobin.stride, _private.Research.0.DDM.ParallelRobin.law._proof_1_3
DDM.ParallelRobin.leftField -> DDM.InterfaceCheck.line
DDM.ParallelRobin.leftField.eq_1 -> DDM.InterfaceCheck.line, DDM.ParallelRobin.leftField
DDM.ParallelRobin.left_data -> DDM.InterfaceCheck.line, DDM.InterfaceCheck.linear_deriv, DDM.InterfaceCheck.linear_solve, DDM.ParallelRobin.leftField, DDM.ParallelRobin.leftField.eq_1, DDM.Poisson.Solves
DDM.ParallelRobin.lift_orbit -> DDM.LearnedRobin.lag, DDM.ParallelRobin.Implements, DDM.ParallelRobin.exact_exchange, DDM.ParallelRobin.leftField, DDM.ParallelRobin.left_data, DDM.ParallelRobin.orbit, DDM.ParallelRobin.rightField, DDM.ParallelRobin.right_data, DDM.Poisson.Solves
DDM.ParallelRobin.maximizer -> DDM.ParallelRobin.Band, DDM.ParallelRobin.gain, DDM.ParallelRobin.peak
DDM.ParallelRobin.necessary -> DDM.ParallelRobin.Band, DDM.ParallelRobin.Shared, DDM.ParallelRobin.cross, DDM.ParallelRobin.gain, DDM.ParallelRobin.law, DDM.ParallelRobin.maximizer, DDM.ParallelRobin.orbit, DDM.ParallelRobin.peak, DDM.ParallelRobin.size, _private.Research.0.DDM.ParallelRobin.necessary._proof_1_2, _private.Research.0.DDM.ParallelRobin.necessary._proof_1_3
DDM.ParallelRobin.noise -> DDM.ParallelRobin.peak
DDM.ParallelRobin.noisy_rate -> DDM.Error.tube, DDM.ParallelRobin.Band, DDM.ParallelRobin.Physical, DDM.ParallelRobin.gain, DDM.ParallelRobin.noise, DDM.ParallelRobin.peak, DDM.ParallelRobin.perturbed_stride, _private.Research.0.DDM.ParallelRobin.noisy_rate._proof_1_1
DDM.ParallelRobin.num.eq_1 -> DDM.ParallelRobin.num
DDM.ParallelRobin.orbit -> DDM.ParallelRobin.orbit._f
DDM.ParallelRobin.orbit._f -> DDM.DiskSquare.iterate.match_1, DDM.ParallelRobin.gain
DDM.ParallelRobin.orbit._sunfold -> DDM.DiskSquare.iterate.match_1, DDM.ParallelRobin.gain, DDM.ParallelRobin.orbit
DDM.ParallelRobin.orbit._unsafe_rec -> DDM.DiskSquare.iterate.match_1, DDM.ParallelRobin.gain, DDM.ParallelRobin.orbit._unsafe_rec
DDM.ParallelRobin.orbit.eq_1 -> DDM.ParallelRobin.orbit
DDM.ParallelRobin.orbit.eq_2 -> DDM.ParallelRobin.gain, DDM.ParallelRobin.orbit
DDM.ParallelRobin.ordered -> DDM.ParallelRobin.den, DDM.ParallelRobin.den_pos, DDM.ParallelRobin.gain, DDM.ParallelRobin.gain.eq_1, DDM.ParallelRobin.num
DDM.ParallelRobin.own_ratio -> DDM.ParallelRobin.den, DDM.ParallelRobin.den_pos, DDM.ParallelRobin.num
DDM.ParallelRobin.peak -> DDM.ParallelRobin.gain
DDM.ParallelRobin.peak.eq_1 -> DDM.ParallelRobin.gain, DDM.ParallelRobin.peak
DDM.ParallelRobin.perturbed_stride -> DDM.LearnedRobin.lag, DDM.ParallelRobin.Band, DDM.ParallelRobin.Physical, DDM.ParallelRobin.ceiling, DDM.ParallelRobin.gain, DDM.ParallelRobin.noise, DDM.ParallelRobin.peak, DDM.ParallelRobin.perturbed_leg, DDM.ParallelRobin.physical_error
DDM.ParallelRobin.physical_error -> DDM.LearnedRobin.lag, DDM.LearnedRobin.mix, DDM.ParallelRobin.Band, DDM.ParallelRobin.contained, DDM.ParallelRobin.den, DDM.ParallelRobin.den_pos, DDM.ParallelRobin.gain, DDM.ParallelRobin.gain.eq_1, DDM.ParallelRobin.num
DDM.ParallelRobin.resonance -> DDM.ParallelRobin.change, DDM.ParallelRobin.change._proof_1, DDM.ParallelRobin.change._proof_2, DDM.ParallelRobin.cross, DDM.ParallelRobin.den, DDM.ParallelRobin.gain, DDM.ParallelRobin.num, _private.Research.0.DDM.ParallelRobin.resonance._proof_1_1, _private.Research.0.DDM.ParallelRobin.resonance._proof_1_7
DDM.ParallelRobin.rightField -> DDM.InterfaceCheck.line
DDM.ParallelRobin.rightField.eq_1 -> DDM.InterfaceCheck.line, DDM.ParallelRobin.rightField
DDM.ParallelRobin.right_data -> DDM.InterfaceCheck.line, DDM.InterfaceCheck.linear_deriv, DDM.InterfaceCheck.linear_solve, DDM.ParallelRobin.rightField, DDM.ParallelRobin.rightField.eq_1, DDM.Poisson.Solves
DDM.ParallelRobin.safe_cap -> DDM.ParallelRobin.Independent, DDM.ParallelRobin.Shared, DDM.ParallelRobin.threshold
DDM.ParallelRobin.scale -> DDM.ParallelRobin.size
DDM.ParallelRobin.second_peak -> DDM.ParallelRobin.den, DDM.ParallelRobin.gain, DDM.ParallelRobin.num, DDM.ParallelRobin.peak, DDM.ParallelRobin.peak.eq_1
DDM.ParallelRobin.shared_iff -> DDM.ParallelRobin.Band, DDM.ParallelRobin.Shared, DDM.ParallelRobin.necessary, DDM.ParallelRobin.peak, DDM.ParallelRobin.sufficient
DDM.ParallelRobin.size.eq_1 -> DDM.ParallelRobin.size
DDM.ParallelRobin.size_nonneg -> DDM.ParallelRobin.size
DDM.ParallelRobin.stable_when_frozen -> DDM.ParallelRobin.change, DDM.ParallelRobin.frozen, DDM.ParallelRobin.healthy, DDM.ParallelRobin.orbit, DDM.ParallelRobin.size
DDM.ParallelRobin.stride -> DDM.ParallelRobin.cross, DDM.ParallelRobin.gain, DDM.ParallelRobin.orbit
DDM.ParallelRobin.sufficient -> DDM.ParallelRobin.Band, DDM.ParallelRobin.Independent, DDM.ParallelRobin.ceiling, DDM.ParallelRobin.convergence, DDM.ParallelRobin.cross, DDM.ParallelRobin.cross.eq_1, DDM.ParallelRobin.gain, DDM.ParallelRobin.peak
DDM.ParallelRobin.switching -> DDM.ParallelRobin.change, DDM.ParallelRobin.grows, DDM.ParallelRobin.orbit, DDM.ParallelRobin.resonance
DDM.ParallelRobin.threshold -> DDM.ParallelRobin.Band, DDM.ParallelRobin.Independent, DDM.ParallelRobin.Shared, DDM.ParallelRobin.first_peak, DDM.ParallelRobin.independent_iff, DDM.ParallelRobin.peak, DDM.ParallelRobin.second_peak, DDM.ParallelRobin.shared_iff
DDM.ParallelRobin.transparent -> DDM.ParallelRobin.den, DDM.ParallelRobin.gain, DDM.ParallelRobin.gain.eq_1, DDM.ParallelRobin.num, DDM.ParallelRobin.tuned
DDM.ParallelRobin.uniform_stride -> DDM.ParallelRobin.cross, DDM.ParallelRobin.orbit, DDM.ParallelRobin.scale, DDM.ParallelRobin.size, DDM.ParallelRobin.stride, _private.Research.0.DDM.ParallelRobin.uniform_stride._proof_1_1
DDM.ParallelRobin.unsafe_cap -> DDM.ParallelRobin.Independent, DDM.ParallelRobin.Shared, DDM.ParallelRobin.threshold
DDM.ParallelRobin.unstable -> DDM.ParallelRobin.cross, DDM.ParallelRobin.den, DDM.ParallelRobin.gain, DDM.ParallelRobin.grows, DDM.ParallelRobin.num, DDM.ParallelRobin.orbit
DDM.ParallelRobin.update_iff -> DDM.LearnedRobin.lag, DDM.LearnedRobin.mix, DDM.ParallelRobin.den, DDM.ParallelRobin.den_pos, DDM.ParallelRobin.gain, DDM.ParallelRobin.gain.eq_1, DDM.ParallelRobin.num
DDM.PoissonCertificate.Candidate -> DDM.Poisson.Solves, DDM.PoissonCertificate.Defect
DDM.PoissonCertificate.Sampled -> DDM.PoissonCertificate.residual
DDM.PoissonCertificate.budget -> DDM.Disk.peak._proof_1, DDM.InterfaceCheck.flux, DDM.InterfaceCheck.jump
DDM.PoissonCertificate.budget.eq_1 -> DDM.Disk.peak._proof_1, DDM.InterfaceCheck.flux, DDM.InterfaceCheck.jump, DDM.PoissonCertificate.budget
DDM.PoissonCertificate.cap -> DDM.Disk.peak._proof_1
DDM.PoissonCertificate.cap.eq_1 -> DDM.Disk.peak._proof_1, DDM.PoissonCertificate.cap
DDM.PoissonCertificate.cap_support -> DDM.Poisson.Solves, DDM.Poisson.Solves._proof_1, DDM.PoissonCertificate.Defect, DDM.PoissonCertificate.Supports, DDM.PoissonCertificate.cap, DDM.PoissonCertificate.slope, DDM.PoissonCertificate.support
DDM.PoissonCertificate.certificate -> DDM.Disk.peak._proof_1, DDM.InterfaceCheck.flux, DDM.InterfaceCheck.jump, DDM.LearnedRobin.Margin, DDM.LearnedRobin.drift, DDM.LearnedRobin.lag, DDM.LearnedRobin.lagged_bound, DDM.PoissonCertificate.Candidate, DDM.PoissonCertificate.budget, DDM.PoissonCertificate.pointwise
DDM.PoissonCertificate.endpoints -> DDM.PoissonCertificate.Supports
DDM.PoissonCertificate.from_samples -> DDM.PoissonCertificate.Defect, DDM.PoissonCertificate.Sampled, DDM.PoissonCertificate.residual
DDM.PoissonCertificate.increasing -> DDM.PoissonCertificate.secant
DDM.PoissonCertificate.parabola -> DDM.Disk.peak._proof_1
DDM.PoissonCertificate.parabola.eq_1 -> DDM.Disk.peak._proof_1, DDM.PoissonCertificate.parabola
DDM.PoissonCertificate.parabola_deriv -> DDM.PoissonCertificate.parabola
DDM.PoissonCertificate.pointwise -> DDM.PoissonCertificate.Candidate, DDM.PoissonCertificate.budget, DDM.PoissonCertificate.signed
DDM.PoissonCertificate.saturates -> DDM.Disk.peak._proof_1, DDM.InterfaceCheck.flux, DDM.InterfaceCheck.jump, DDM.Poisson.Solves, DDM.Poisson.Solves._proof_1, DDM.PoissonCertificate.Candidate, DDM.PoissonCertificate.Defect, DDM.PoissonCertificate.budget, DDM.PoissonCertificate.parabola, DDM.PoissonCertificate.parabola_deriv
DDM.PoissonCertificate.signed -> DDM.Disk.peak._proof_1, DDM.InterfaceCheck.flux, DDM.InterfaceCheck.jump, DDM.Poisson.Solves, DDM.Poisson.restrict, DDM.PoissonCertificate.Candidate, DDM.PoissonCertificate.Defect, DDM.PoissonCertificate.Supports, DDM.PoissonCertificate.budget, DDM.PoissonCertificate.cap, DDM.PoissonCertificate.cap_support, DDM.PoissonCertificate.endpoints, DDM.PoissonCertificate.slope
DDM.PoissonCertificate.support -> DDM.PoissonCertificate.Supports, DDM.PoissonCertificate.increasing, DDM.PoissonCertificate.secant
```

</details>

<details>
<summary>Complete Lean source · Research.lean</summary>

```lean4
module
public import Mathlib.Topology.TietzeExtension
public import DDM.Robin
public import DDM.Error
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import DDM.Rectangle
public import DDM.XZ

@[expose] public section
noncomputable section
open Metric Set Filter Topology InnerProductSpace Real
open scoped ComplexConjugate

namespace DDM.Disk
variable {g h : ℂ → ℝ} {w z b : ℂ}

def trace (g : ℂ → ℝ) : Prop := ContinuousOn g (sphere 0 1)

def avg (g : ℂ → ℝ) (w : ℂ) : ℝ := circleAverage (poissonKernel 0 w • g) 0 1

def extend (g : ℂ → ℝ) (w : ℂ) : ℝ := if ‖w‖ < 1 then avg g w else g w

theorem inner_value (hw : w ∈ ball (0 : ℂ) 1) (g : ℂ → ℝ) :
    extend g w = avg g w := by
  have e : ‖w‖ < 1 := by simpa [mem_ball] using hw
  simp only [extend, e, ite_true]

theorem boundary (hz : z ∈ sphere (0 : ℂ) 1) (g : ℂ → ℝ) : extend g z = g z := by
  have e : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  simp [extend, e]

theorem off (hw : w ∈ ball (0 : ℂ) 1) : w ∉ sphere (0 : ℂ) |(1 : ℝ)| := by
  simpa [mem_sphere] using (show ‖w‖ ≠ 1 from (show ‖w‖ < 1 by simpa [mem_ball] using hw).ne)

theorem positive (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ sphere (0 : ℂ) 1) :
    0 < poissonKernel 0 w z := by
  have hn : ‖w‖ < 1 := by simpa [mem_ball] using hw
  have he : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have hne : z ≠ w := fun h => hn.ne (h ▸ he)
  simp only [poissonKernel_def, sub_zero, he]
  exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ hn (norm_nonneg _) (by decide)))
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _)

theorem reproduce (hh : HarmonicOnNhd h (closedBall 0 1)) (hw : w ∈ ball (0 : ℂ) 1) :
    avg h w = h w := hh.circleAverage_poissonKernel_smul hw

theorem mass (hw : w ∈ ball (0 : ℂ) 1) : circleAverage (poissonKernel 0 w) 0 1 = 1 := by
  have he : poissonKernel 0 w • (fun _ : ℂ => (1 : ℝ)) = poissonKernel 0 w := by
    ext u
    simp
  have hi := reproduce (harmonicOnNhd_const (1 : ℝ)) hw
  rw [avg, he] at hi
  exact hi

theorem integrable (hg : trace g) (hw : w ∈ ball (0 : ℂ) 1) :
    CircleIntegrable (poissonKernel 0 w • g) 0 1 := by
  apply (ContinuousOn.circleIntegrable zero_le_one hg).continuousOn_smul
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere (off hw))

theorem order (hg : trace g) (hh : trace h) (hle : ∀ z ∈ sphere (0 : ℂ) 1, g z ≤ h z)
    (hw : w ∈ closedBall (0 : ℂ) 1) : extend g w ≤ extend h w := by
  rcases (mem_closedBall.mp hw).lt_or_eq with hwi | hwb
  · have he : w ∈ ball (0 : ℂ) 1 := hwi
    rw [inner_value he, inner_value he]
    apply circleAverage_mono (integrable hg he) (integrable hh he)
    intro z hz
    rw [abs_one] at hz
    exact mul_le_mul_of_nonneg_left (hle z hz) (positive he hz).le
  · have he : w ∈ sphere (0 : ℂ) 1 := hwb
    rw [boundary he, boundary he]
    exact hle _ he

def hol (g : ℂ → ℝ) (w : ℂ) : ℂ :=
  circleAverage (fun z => herglotzRieszKernel 0 w z • (g z : ℂ)) 0 1

theorem analytic (hg : trace g) : AnalyticOnNhd ℂ (hol g) (ball 0 1) := by
  have hi : CircleIntegrable (fun z => (g z : ℂ)) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one (Complex.continuous_ofReal.comp_continuousOn hg)
  exact fun _ hw => analyticOnNhd_circleAverage_herglotzRieszKernel_smul hi _ (off hw)

theorem real_part (hg : trace g) (hw : w ∈ ball (0 : ℂ) 1) :
    extend g w = (hol g w).re := by
  rw [inner_value hw, avg, poissonKernel_eq_re_herglotzRieszKernel]
  exact (re_circleAverage_herglotzRieszKernel_smul
    (ContinuousOn.circleIntegrable zero_le_one hg) (off hw)).symm

theorem interior (hg : trace g) : HarmonicOnNhd (extend g) (ball 0 1) := by
  intro w hw
  have e : extend g =ᶠ[𝓝 w] (fun z => (hol g z).re) :=
    (isOpen_ball.eventually_mem hw).mono fun _ hz => real_part hg hz
  exact (harmonicAt_congr_nhds e).mpr ((analytic hg w hw).harmonicAt_re)

theorem fixed (hh : HarmonicOnNhd h (closedBall 0 1)) (hw : w ∈ closedBall (0 : ℂ) 1) :
    extend h w = h w := by
  rcases (mem_closedBall.mp hw).lt_or_eq with he | he
  · exact (inner_value (show w ∈ ball (0 : ℂ) 1 from he) h).trans (reproduce hh he)
  · exact boundary he _

theorem compare (hg : trace g) (hh : HarmonicOnNhd h (closedBall 0 1))
    (hle : ∀ z ∈ sphere (0 : ℂ) 1, g z ≤ h z) (hw : w ∈ closedBall (0 : ℂ) 1) :
    extend g w ≤ h w := by
  have hc : trace h := hh.continuousOn.mono sphere_subset_closedBall
  exact (order hg hc hle hw).trans_eq (fixed hh hw)

theorem sandwich (hg : trace g) (hh : HarmonicOnNhd h (closedBall 0 1)) (c : ℝ)
    (hle : ∀ z ∈ sphere (0 : ℂ) 1, |g z - c| ≤ h z) (hw : w ∈ closedBall (0 : ℂ) 1) :
    |extend g w - c| ≤ h w := by
  have hu := compare hg ((harmonicOnNhd_const c).add hh)
    (fun z hz => by change g z ≤ c + h z; linarith only [(abs_le.mp (hle z hz)).2]) hw
  have hl := (harmonicOnNhd_const c).sub hh
  have hd : trace ((fun _ : ℂ => c) - h) := hl.continuousOn.mono sphere_subset_closedBall
  have hb := order hd hg (fun z hz => by
    change c - h z ≤ g z
    linarith only [(abs_le.mp (hle z hz)).1]) hw
  rw [fixed hl hw] at hb
  change extend g w ≤ c + h w at hu
  change c - h w ≤ extend g w at hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def peak (b z : ℂ) : ℝ := 2 - 2 * (z * conj b).re

theorem peak_boundary (hb : b ∈ sphere (0 : ℂ) 1) (hz : z ∈ sphere (0 : ℂ) 1) :
    peak b z = dist z b ^ 2 := by
  have h1 : ‖b‖ = 1 := by simpa [mem_sphere] using hb
  have h2 : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h1, h2, peak]
  ring

theorem peak_harmonic (b : ℂ) : HarmonicOnNhd (peak b) (closedBall 0 1) := by
  have hp : HarmonicOnNhd (fun z : ℂ => (z * conj b).re) (closedBall 0 1) := by
    intro z _
    exact (show AnalyticAt ℂ (fun t : ℂ => t * conj b) z from
      analyticAt_id.mul analyticAt_const).harmonicAt_re
  exact (harmonicOnNhd_const (2 : ℝ)).sub (hp.const_smul (c := (2 : ℝ)))

theorem modulus (hg : trace g) (hb : b ∈ sphere (0 : ℂ) 1) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ closedBall (0 : ℂ) 1, |extend g w - g b| ≤ ε + C * peak b w := by
  obtain ⟨δ, hd, near⟩ := Metric.continuousWithinAt_iff.mp (hg b hb) ε he
  obtain ⟨M, hm⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    (show ContinuousOn (fun z => g z - g b) (sphere 0 1) from ContinuousOn.sub hg continuousOn_const)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm b hb)
  let C := M / δ ^ 2
  have hc : 0 ≤ C := div_nonneg hM (sq_nonneg _)
  refine ⟨C, hc, fun w hw => ?_⟩
  have hh : HarmonicOnNhd (fun z => ε + C * peak b z) (closedBall 0 1) :=
    (harmonicOnNhd_const ε).add ((peak_harmonic b).const_smul (c := C))
  apply sandwich hg hh (g b) _ hw
  intro z hz
  rw [peak_boundary hb hz]
  rcases lt_or_ge (dist z b) δ with hn | hf
  · have hl := near hz hn
    rw [Real.dist_eq] at hl
    exact hl.le.trans (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _)))
  · have h1 := hm z hz
    rw [Real.norm_eq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hf 2) hc
    have h3 : C * δ ^ 2 = M := div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')
    exact h1.trans ((h3.symm.le.trans h2).trans (le_add_of_nonneg_left he.le))

theorem rim (hg : trace g) (hb : b ∈ sphere (0 : ℂ) 1) :
    ContinuousWithinAt (extend g) (closedBall 0 1) b := by
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  obtain ⟨C, _, hm⟩ := modulus hg hb (half_pos he)
  have hc : ContinuousAt (fun z => C * peak b z) b := by unfold peak; fun_prop
  obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos he)
  refine ⟨δ, hd, ?_⟩
  intro w hw hdw
  have he' := h hdw
  rw [peak_boundary hb hb, dist_self, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.dist_eq,
    sub_zero] at he'
  rw [boundary hb, Real.dist_eq]
  exact (hm w hw).trans_lt (by linarith only [(le_abs_self _).trans_lt he'])

theorem regular (hg : trace g) : HarmonicContOnCl (extend g) (ball 0 1) := by
  refine ⟨interior hg, ?_⟩
  rw [closure_ball _ one_ne_zero]
  intro w hw
  rcases (mem_closedBall.mp hw).lt_or_eq with hi | hb
  · exact ((interior hg w hi).1.continuousAt).continuousWithinAt
  · exact rim hg hb

theorem unique (hh : HarmonicContOnCl h (ball 0 1)) (he : EqOn h g (sphere 0 1)) :
    EqOn h (extend g) (closedBall 0 1) := by
  intro w hw
  rcases (mem_closedBall.mp hw).lt_or_eq with hi | hb
  · have hi' : w ∈ ball (0 : ℂ) 1 := hi
    rw [inner_value hi', avg, ← hh.circleAverage_poissonKernel_smul hi']
    apply circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [Pi.smul_apply', he hz]
  · rw [boundary hb]
    exact he hb

theorem dirichlet (hg : trace g) :
    HarmonicContOnCl (extend g) (ball 0 1) ∧ EqOn (extend g) g (sphere 0 1) ∧
    ∀ h, HarmonicContOnCl h (ball 0 1) → EqOn h g (sphere 0 1) →
      EqOn h (extend g) (closedBall 0 1) :=
  ⟨regular hg, fun _ hz => boundary hz _, fun _ hh he => unique hh he⟩

theorem difference (hg : trace g) (hh : trace h) (hw : w ∈ closedBall (0 : ℂ) 1) :
    extend (g - h) w = extend g w - extend h w := by
  have hd : HarmonicContOnCl (extend g - extend h) (ball 0 1) :=
    ⟨(interior hg).sub (interior hh), (regular hg).2.sub (regular hh).2⟩
  exact (unique hd (g := g - h) (fun _ hz => by
    simp only [Pi.sub_apply, boundary hz]) hw).symm

theorem bounded (hg : trace g) {M : ℝ} (hm : ∀ z ∈ sphere (0 : ℂ) 1, |g z| ≤ M)
    (hw : w ∈ closedBall (0 : ℂ) 1) : |extend g w| ≤ M := by
  simpa only [sub_zero] using sandwich hg (harmonicOnNhd_const M) 0
    (fun z hz => by simpa using hm z hz) hw

theorem stable (hg : trace g) (hh : trace h) {M : ℝ}
    (hm : ∀ z ∈ sphere (0 : ℂ) 1, |g z - h z| ≤ M)
    (hw : w ∈ closedBall (0 : ℂ) 1) : |extend g w - extend h w| ≤ M := by
  rw [← difference hg hh hw]
  exact bounded (ContinuousOn.sub hg hh) hm hw

def reflect (g : ℂ → ℝ) (z : ℂ) : ℝ := g (conj z)

theorem mirror (hz : z ∈ sphere (0 : ℂ) 1) : conj z ∈ sphere (0 : ℂ) 1 := by
  simpa [mem_sphere, Complex.norm_conj] using hz

theorem reflected (hg : trace g) : trace (reflect g) :=
  ContinuousOn.comp hg (show ContinuousOn (fun z : ℂ => conj z) (sphere 0 1) by fun_prop)
    (fun _ hz => mirror hz)

theorem symmetry (hw : w.im = 0) (g : ℂ → ℝ) : avg (reflect g) w = avg g w := by
  have hcw : conj w = w := by apply Complex.ext <;> simp [hw]
  unfold avg
  rw [← circleAverage_zero_one_congr_inv (f := poissonKernel 0 w • g)]
  apply circleAverage_congr_sphere
  intro z hz
  have hnorm : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have he : ‖conj z - w‖ = ‖z - w‖ := by
    calc
      _ = ‖conj (z - w)‖ := by rw [map_sub, hcw]
      _ = _ := Complex.norm_conj _
  simp only [Pi.smul_apply', Complex.inv_eq_conj hnorm, reflect, poissonKernel_def,
    sub_zero, Complex.norm_conj, he]

theorem half (hg : trace g) {M : ℝ} (hm : ∀ z ∈ sphere (0 : ℂ) 1, |g z| ≤ M)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, z.im ≤ 0 → g z = 0)
    (hw : w ∈ closedBall (0 : ℂ) 1) (hi : w.im = 0) : |extend g w| ≤ M / 2 := by
  have hu : ∀ z ∈ sphere (0 : ℂ) 1, |(g + reflect g) z| ≤ M := by
    intro z hz
    change |g z + g (conj z)| ≤ _
    rcases le_total z.im 0 with h | h
    · rw [hb z hz h, zero_add]
      exact hm _ (mirror hz)
    · rw [hb _ (mirror hz) (by simpa using h), add_zero]
      exact hm _ hz
  rcases (mem_closedBall.mp hw).lt_or_eq with hwi | hwb
  · have he : w ∈ ball (0 : ℂ) 1 := hwi
    have ht := bounded (ContinuousOn.add hg (reflected hg)) hu hw
    rw [inner_value he, avg, smul_add, circleAverage_add (integrable hg he)
      (integrable (reflected hg) he)] at ht
    change |avg g w + avg (reflect g) w| ≤ M at ht
    rw [symmetry hi, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
    rw [inner_value he]
    linarith only [ht]
  · rw [boundary hwb, hb _ hwb hi.le, abs_zero]
    exact div_nonneg ((abs_nonneg _).trans (hm _ hwb)) (by norm_num)

theorem diameter (hg : trace g) (hh : trace h) {M : ℝ}
    (hm : ∀ z ∈ sphere (0 : ℂ) 1, |g z - h z| ≤ M)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, z.im ≤ 0 → g z = h z)
    (hw : w ∈ closedBall (0 : ℂ) 1) (hi : w.im = 0) :
    |extend g w - extend h w| ≤ M / 2 := by
  rw [← difference hg hh hw]
  exact half (ContinuousOn.sub hg hh) hm (fun z hz hi => sub_eq_zero.mpr (hb z hz hi)) hw hi

end DDM.Disk

namespace DDM.DiskSquare
open DDM.Maximum DDM.Dirichlet
variable {f : ℂ → ℝ} {F U V : ℝ × ℝ → ℝ} {M x : ℝ} {z : ℂ}

def point (z : ℂ) : ℝ × ℝ := (z.re + 2, z.im)

def coord (p : ℝ × ℝ) : ℂ := Interior.pt p - 2

theorem point_cont : Continuous point := by unfold point; fun_prop
theorem coord_cont : Continuous coord := Interior.pt_continuous.sub continuous_const

theorem point_coord (p : ℝ × ℝ) : point (coord p) = p := by
  simp [point, coord, Interior.pt]

theorem coord_point (z : ℂ) : coord (point z) = z := by
  apply Complex.ext <;> simp [point, coord, Interior.pt]

theorem coord_floor (x : ℝ) : coord (x,0) = ((x - 2 : ℝ) : ℂ) := by
  simp [coord, Interior.pt]

theorem in_square (hz : z ∈ closedBall (0 : ℂ) 1) (hi : 0 ≤ z.im) :
    point z ∈ box 0 4 4 := by
  have e : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
  have ha := abs_le.mp (Complex.abs_re_le_norm z |>.trans e)
  have hb := abs_le.mp (Complex.abs_im_le_norm z |>.trans e)
  exact ⟨⟨by change 0 ≤ z.re + 2; linarith, by change z.re + 2 ≤ 4; linarith⟩,
    hi, by change z.im ≤ 4; linarith⟩

def Valid (f : ℂ → ℝ) (U : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn U (box 0 4 4) ∧
    ∀ z ∈ sphere (0 : ℂ) 1, z.im = 0 → U (point z) = f z

def arc (f : ℂ → ℝ) (U : ℝ × ℝ → ℝ) (z : ℂ) : ℝ :=
  if z.im ≤ 0 then f z else U (point z)

theorem arc_lower (f : ℂ → ℝ) (U : ℝ × ℝ → ℝ) (hi : z.im ≤ 0) :
    arc f U z = f z := by simp [arc, hi]

theorem arc_upper (hu : Valid f U) (hz : z ∈ sphere (0 : ℂ) 1) (hi : 0 ≤ z.im) :
    arc f U z = U (point z) := by
  unfold arc
  split
  · next h => exact (hu.2 z hz (le_antisymm h hi)).symm
  · rfl

theorem arc_trace (hf : Disk.trace f) (hu : Valid f U) : Disk.trace (arc f U) := by
  have hm : closure {z : ℂ | ¬ z.im ≤ 0} ⊆ {z : ℂ | 0 ≤ z.im} :=
    closure_minimal (fun _ h => (lt_of_not_ge h).le)
      (isClosed_le continuous_const Complex.continuous_im)
  refine ContinuousOn.if (p := fun z : ℂ => z.im ≤ 0) (f := f)
    (g := fun z => U (point z)) ?_ (ContinuousOn.mono hf inter_subset_left) ?_
  · intro z hz
    have hi : z.im = 0 := frontier_le_subset_eq Complex.continuous_im continuous_const hz.2
    exact (hu.2 z hz.1 hi).symm
  · exact hu.1.comp point_cont.continuousOn (fun _ hz =>
      in_square (sphere_subset_closedBall hz.1) (hm hz.2))

theorem arc_bound (hu : Valid f U) (hv : Valid f V) (hm : 0 ≤ M)
    (h : ∀ p ∈ box 0 4 4, |U p - V p| ≤ M) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) :
    |arc f U z - arc f V z| ≤ M := by
  rcases le_total z.im 0 with hi | hi
  · rw [arc_lower _ _ hi, arc_lower _ _ hi, sub_self, abs_zero]
    exact hm
  · rw [arc_upper hu hz hi, arc_upper hv hz hi]
    exact h _ (in_square (sphere_subset_closedBall hz) hi)

def bottom (f : ℂ → ℝ) (F U : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  if |x - 2| ≤ 1 then Disk.extend (arc f U) ((x - 2 : ℝ) : ℂ) else F (x, 0)

theorem on_rim (hx : |x - 2| = 1) : ((x - 2 : ℝ) : ℂ) ∈ sphere (0 : ℂ) 1 := by
  rwa [mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]

theorem on_cut (hx : |x - 2| ≤ 1) : ((x - 2 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  rwa [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]

theorem contact (hf : Valid f F) (U : ℝ × ℝ → ℝ) (hx : |x - 2| = 1) :
    Disk.extend (arc f U) ((x - 2 : ℝ) : ℂ) = F (x,0) := by
  rw [Disk.boundary (on_rim hx), arc_lower _ _ (by simp), ← hf.2 _ (on_rim hx) (by simp)]
  simp [point]

theorem bottom_cont (hg : Disk.trace f) (hf : Valid f F) (hu : Valid f U) :
    ContinuousOn (bottom f F U) (Icc 0 4) := by
  have hc : Continuous (fun x : ℝ => |x - 2|) := by fun_prop
  have hr : IsClosed {x : ℝ | |x - 2| ≤ 1} := isClosed_le hc continuous_const
  refine ContinuousOn.if (p := fun x : ℝ => |x - 2| ≤ 1)
    (f := fun x => Disk.extend (arc f U) ((x - 2 : ℝ) : ℂ))
    (g := fun x => F (x,0)) ?_ ?_ ?_
  · intro x hx
    exact contact hf U (frontier_le_subset_eq hc continuous_const hx.2)
  · rw [hr.closure_eq]
    exact (Disk.regular (arc_trace hg hu)).continuousOn_ball.comp
      (show ContinuousOn (fun x : ℝ => ((x - 2 : ℝ) : ℂ)) _ by fun_prop)
      (fun _ hx => on_cut hx.2)
  · exact hf.1.comp (show ContinuousOn (fun x : ℝ => (x,0)) _ by fun_prop)
      (fun _ hx => ⟨hx.1, by constructor <;> norm_num⟩)

theorem bottom_bound (hg : Disk.trace f) (hu : Valid f U) (hv : Valid f V) (hm : 0 ≤ M)
    (h : ∀ p ∈ box 0 4 4, |U p - V p| ≤ M) (F : ℝ × ℝ → ℝ) (x : ℝ) :
    |bottom f F U x - bottom f F V x| ≤ M / 2 := by
  unfold bottom
  split
  · next hx =>
    exact Disk.diameter (arc_trace hg hu) (arc_trace hg hv) (arc_bound hu hv hm h)
      (fun z _ hi => (arc_lower _ _ hi).trans (arc_lower _ _ hi).symm) (on_cut hx) (by simp)
  · rw [sub_self, abs_zero]
    exact div_nonneg hm (by norm_num)

def Update (f : ℂ → ℝ) (F U V : ℝ × ℝ → ℝ) : Prop :=
  Solves 0 4 4 (fun y => F (0,y)) (fun y => F (4,y)) (bottom f F U) (fun x => F (x,4)) V

theorem possible (hg : Disk.trace f) (hf : Valid f F) (hu : Valid f U) :
    ∃ V, Update f F U V := by
  obtain ⟨hl, hr, _, ht, _, _, _, _⟩ := data_of_continuous (by norm_num) (by norm_num) hf.1
  apply exists_solution (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hl, hr, bottom_cont hg hf hu, ht, by norm_num [bottom], rfl, by norm_num [bottom], rfl⟩

theorem next_valid (hv : Update f F U V) : Valid f V := by
  refine ⟨hv.1.1, ?_⟩
  intro z hz hi
  have hx : z.re + 2 ∈ Icc 0 4 := (in_square (sphere_subset_closedBall hz) hi.ge).1
  have e : ((z.re + 2 - 2 : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [hi]
  have he : |z.re + 2 - 2| ≤ 1 := by
    rw [add_sub_cancel_right]
    exact (Complex.abs_re_le_norm z).trans (by simpa [mem_sphere] using (mem_sphere.mp hz).le)
  change V (z.re + 2, z.im) = _
  rw [hi, (hv.2.2 _ hx).1, bottom, ite_eq_left he, e, Disk.boundary hz, arc_lower _ _ hi.le]

theorem contraction (hg : Disk.trace f) (hu : Valid f U) (hv : Valid f V)
    {U' V' : ℝ × ℝ → ℝ} (hU : Update f F U U') (hV : Update f F V V')
    (hm : 0 ≤ M) (h : ∀ p ∈ box 0 4 4, |U p - V p| ≤ M) :
    ∀ p ∈ box 0 4 4, |U' p - V' p| ≤ M / 2 := by
  have h2 := div_nonneg hm (show (0:ℝ) ≤ 2 by norm_num)
  apply stability (by norm_num) hU.1 hV.1
  · intro y hy
    rw [(hU.2.1 y hy).1, (hV.2.1 y hy).1, (hU.2.1 y hy).2, (hV.2.1 y hy).2,
      sub_self, sub_self, abs_zero]
    exact ⟨h2,h2⟩
  · intro x hx
    rw [(hU.2.2 x hx).1, (hV.2.2 x hx).1, (hU.2.2 x hx).2, (hV.2.2 x hx).2, sub_self, abs_zero]
    exact ⟨bottom_bound hg hu hv hm h F x,h2⟩

def iterate (f : ℂ → ℝ) (F U : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => U
  | n+1 => Classical.epsilon (Update f F (iterate f F U n))

theorem run (hg : Disk.trace f) (hf : Valid f F) (hu : Valid f U) (n : ℕ) :
    Valid f (iterate f F U n) ∧ Update f F (iterate f F U n) (iterate f F U (n+1)) := by
  have h : ∀ n : ℕ, Valid f (iterate f F U n) := by
    intro k
    induction k with
    | zero => exact hu
    | succ k ih =>
      rw [iterate]
      exact next_valid (Classical.epsilon_spec (possible hg hf ih))
  exact ⟨h _, Classical.epsilon_spec (possible hg hf (h n))⟩

theorem distance_bound (hu : Valid f U) (hv : Valid f V) :
    ∃ M ≥ (0 : ℝ), ∀ p ∈ box 0 4 4, |U p - V p| ≤ M := by
  have hs : IsCompact (box 0 4 4) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hk⟩ := hs.exists_bound_of_continuousOn (hu.1.sub hv.1)
  refine ⟨max 0 K, le_max_left _ _, fun p hp => ?_⟩
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hk p hp).trans (le_max_right 0 K)

theorem increments (hg : Disk.trace f) (hf : Valid f F) (hu : Valid f U) (hm : 0 ≤ M)
    (h : ∀ p ∈ box 0 4 4, |U p - iterate f F U 1 p| ≤ M) (n : ℕ) :
    ∀ p ∈ box 0 4 4, |Alternating.delta (iterate f F U) n p| ≤ M * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simpa [Alternating.delta, iterate] using h
  | succ n ih =>
    obtain ⟨a, b⟩ := run hg hf hu n
    obtain ⟨c, d⟩ := run hg hf hu (n + 1)
    have hs := contraction hg a c b d (show 0 ≤ M * (1 / 2 : ℝ) ^ n by positivity) ih
    rw [pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
    exact hs

theorem trajectory (hg : Disk.trace f) (hf : Valid f F) (hu : Valid f U) :
    ∃ W, TendstoUniformlyOn (iterate f F U) W atTop (box 0 4 4) := by
  obtain ⟨M, hm, h⟩ := distance_bound hu (run hg hf hu 1).1
  obtain ⟨W, hw, _⟩ := Alternating.series (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num) (increments hg hf hu hm h)
  exact ⟨W, hw⟩

theorem exists_fixed (hg : Disk.trace f) (hf : Valid f F) :
    ∃ V, Update f F V V := by
  obtain ⟨W, hw⟩ := trajectory hg hf hf
  have hW : Valid f W := by
    refine ⟨hw.continuousOn (Eventually.frequently (Eventually.of_forall
      fun n => (run hg hf hf n).1.1)), ?_⟩
    intro z hz hi
    apply tendsto_nhds_unique (hw.tendsto_at (in_square (sphere_subset_closedBall hz) hi.ge))
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      ((run hg hf hf n).1.2 z hz hi).symm)
  obtain ⟨V, hv⟩ := possible hg hf hW
  have eq : EqOn W V (box 0 4 4) := by
    intro p hp
    apply tendsto_nhds_unique ((hw.tendsto_at hp).comp (tendsto_add_atTop_nat 1))
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hw ε he] with n hn
    have hb (x) (hx : x ∈ box 0 4 4) : |iterate f F F n x - W x| ≤ ε := by
      rw [← Real.dist_eq, dist_comm]
      exact (hn x hx).le
    have hu := run hg hf hf n
    rw [Real.dist_eq]
    exact (contraction hg hu.1 hW hu.2 hv he.le hb p hp).trans_lt (half_lt_self he)
  have hb : bottom f F W = bottom f F V := by
    funext x
    have bh := bottom_bound hg hW (next_valid hv) le_rfl
      (fun p hp => by rw [eq hp, sub_self, abs_zero]) F x
    rw [zero_div, abs_nonpos_iff, sub_eq_zero] at bh
    exact bh
  refine ⟨V, ?_⟩
  unfold Update at hv ⊢
  rwa [← hb]

theorem rate (hg : Disk.trace f) (hf : Valid f F) (hu : Valid f U) (hv : Update f F V V)
    (hm : 0 ≤ M) (h : ∀ p ∈ box 0 4 4, |U p - V p| ≤ M) (n : ℕ) :
    (∀ p ∈ box 0 4 4, |iterate f F U n p - V p| ≤ M * (1 / 2 : ℝ) ^ n) ∧
    (∀ w ∈ closedBall (0 : ℂ) 1,
      |Disk.extend (arc f (iterate f F U n)) w - Disk.extend (arc f V) w| ≤
        M * (1 / 2 : ℝ) ^ n) := by
  have hs (k : ℕ) : ∀ p ∈ box 0 4 4, |iterate f F U k p - V p| ≤ M * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simpa [iterate] using h
    | succ k ih =>
      obtain ⟨a, b⟩ := run hg hf hu k
      rw [pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
      exact contraction hg a (next_valid hv) b hv (by positivity) ih
  refine ⟨hs n, ?_⟩
  have ha := (run hg hf hu n).1
  intro w hw
  exact Disk.stable (arc_trace hg ha) (arc_trace hg (next_valid hv))
    (arc_bound ha (next_valid hv) (by positivity) (hs n)) hw

theorem fixed_unique (hg : Disk.trace f) (hu : Update f F U U) (hv : Update f F V V) :
    EqOn U V (box 0 4 4) := by
  obtain ⟨M, hm, h⟩ := distance_bound (next_valid hu) (next_valid hv)
  have hs (k : ℕ) : ∀ p ∈ box 0 4 4, |U p - V p| ≤ M * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
      exact contraction hg (next_valid hu) (next_valid hv) hu hv (by positivity) ih
  intro p hp
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul M
  rw [mul_zero] at hl
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hl (Eventually.of_forall fun k => hs k p hp)))

theorem uniform (hg : Disk.trace f) (hf : Valid f F) (hu : Valid f U) (hv : Update f F V V) :
    TendstoUniformlyOn (iterate f F U) V atTop (box 0 4 4) ∧
    TendstoUniformlyOn (fun n => Disk.extend (arc f (iterate f F U n)))
      (Disk.extend (arc f V)) atTop (closedBall 0 1) := by
  obtain ⟨M, hm, h⟩ := distance_bound hu (next_valid hv)
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul M
  rw [mul_zero] at hl
  constructor
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    filter_upwards [hl.eventually (gt_mem_nhds he)] with n hn p hp
    rw [dist_comm, Real.dist_eq]
    exact ((rate hg hf hu hv hm h n).1 p hp).trans_lt hn
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    filter_upwards [hl.eventually (gt_mem_nhds he)] with n hn w hw
    rw [dist_comm, Real.dist_eq]
    exact ((rate hg hf hu hv hm h n).2 w hw).trans_lt hn

end DDM.DiskSquare

namespace DDM.DiskSquare
open DDM.Maximum DDM.Dirichlet
variable {f : ℂ → ℝ} {F U V : ℝ × ℝ → ℝ}

def closedDisk : Set (ℝ × ℝ) := coord ⁻¹' closedBall (0 : ℂ) 1
def region : Set (ℝ × ℝ) := closedDisk ∪ box 0 4 4
def cap : Set (ℝ × ℝ) := closedDisk ∩ box 0 4 4
def inside : Set (ℝ × ℝ) := {p | coord p ∈ ball (0 : ℂ) 1 ∧ 0 < p.2}
def Curved (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ a : ℝ, Curves (fun t => U (t,p.2)) p.1 a ∧ Curves (fun t => U (p.1,t)) p.2 (-a)

theorem coord_im (p : ℝ × ℝ) : (coord p).im = p.2 := by simp [coord, Interior.pt]
theorem coord_re (p : ℝ × ℝ) : (coord p).re = p.1 - 2 := by simp [coord, Interior.pt]

theorem box_closed : IsClosed (box 0 4 4) := isClosed_Icc.prod isClosed_Icc
theorem disk_closed : IsClosed closedDisk := isClosed_closedBall.preimage coord_cont
theorem cap_compact : IsCompact cap :=
  (show IsCompact (box 0 4 4) from isCompact_Icc.prod isCompact_Icc).inter_left disk_closed

theorem inside_open : IsOpen inside :=
  (isOpen_ball.preimage coord_cont).inter (isOpen_lt continuous_const continuous_snd)

theorem inside_cap : inside ⊆ cap := by
  intro p hp
  have hd := ball_subset_closedBall (hp.1)
  have hs := in_square hd (by rw [coord_im]; exact hp.2.le)
  rw [point_coord] at hs
  exact ⟨hd,hs⟩

theorem inside_box {p : ℝ × ℝ} (hp : p ∈ inside) :
    p ∈ Ioo (0:ℝ) 4 ×ˢ Ioo (0:ℝ) 4 := by
  have hn : ‖coord p‖ < 1 := by simpa [mem_ball] using hp.1
  have h1 := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hn)
  have h2 := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hn)
  rw [coord_re] at h1
  rw [coord_im] at h2
  exact ⟨⟨by linarith, by linarith⟩, hp.2, by linarith⟩

theorem disk_curved {g : ℂ → ℝ} (ht : Disk.trace g) {p : ℝ × ℝ}
    (hp : coord p ∈ ball (0 : ℂ) 1) : Curved (Disk.extend g ∘ coord) p := by
  let s := {z : ℂ | z - 2 ∈ ball (0 : ℂ) 1}
  have hs : IsOpen s := isOpen_ball.preimage (continuous_id.sub continuous_const)
  have hf : DifferentiableOn ℂ (fun z => Disk.hol g (z - 2)) s := by
    intro z hz
    have hd : DifferentiableAt ℂ (fun t : ℂ => t - 2) z := by fun_prop
    exact (DifferentiableAt.comp z ((Disk.analytic ht) (z - 2) hz).differentiableAt
      hd).differentiableWithinAt
  apply Interior.chart (x := p.1) (y := p.2) (u := Disk.extend g ∘ coord) hs hf hp
  have hmem : ∀ᶠ q in 𝓝 p, coord q ∈ ball (0 : ℂ) 1 :=
    coord_cont.continuousAt.eventually (isOpen_ball.eventually_mem hp)
  filter_upwards [hmem] with q hq
  exact Disk.real_part ht hq

theorem curved_sub {p : ℝ × ℝ} (hu : Curved U p) (hv : Curved V p) :
    Curved (U - V) p := by
  obtain ⟨a,hx,hy⟩ := hu
  obtain ⟨b,kx,ky⟩ := hv
  refine ⟨a - b, Alternating.curvature_sub hx kx, ?_⟩
  rw [show -(a-b) = -a - -b by ring]
  exact Alternating.curvature_sub hy ky

def Above (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (η : ℝ) : Prop :=
  ∃ a b : ℝ, Curves (fun t => U (t,p.2)) p.1 a ∧ Curves (fun t => U (p.1,t)) p.2 b ∧
    -η ≤ a+b

theorem subcomparison {K O : Set (ℝ × ℝ)} (hk : IsCompact K) (ho : IsOpen O) (hsub : O ⊆ K)
    (hc : ContinuousOn U K) (hi : ∀ p ∈ O, Above U p 0)
    (hb : ∀ p ∈ K, p ∉ O → U p ≤ 0) : ∀ p ∈ K, U p ≤ 0 := by
  intro p hp
  by_contra! hpos
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn
    (show ContinuousOn (fun q : ℝ × ℝ => q.1) K from continuous_fst.continuousOn)
  have hd : 0 < C ^ 2 + 1 := by positivity
  let ε := U p / (C ^ 2 + 1)
  have he : 0 < ε := div_pos hpos hd
  let G (q : ℝ × ℝ) := U q + ε * (q.1 * q.1)
  have hg : ContinuousOn G K :=
    hc.add (continuous_const.mul (continuous_fst.mul continuous_fst)).continuousOn
  have hl : ε * C ^ 2 < G p := by
    have hz : ε * (C ^ 2 + 1) = U p := div_mul_cancel₀ _ hd.ne'
    unfold G
    linarith only [hz, he, mul_nonneg he.le (mul_self_nonneg p.1)]
  obtain ⟨⟨x,y⟩, hm, htop⟩ := hk.exists_isMaxOn ⟨_, hp⟩ hg
  have hxy : (x,y) ∈ O := by
    by_contra h
    have hx : |x| ≤ C := by simpa using hC (x,y) hm
    have hsq : x*x ≤ C ^ 2 := by
      rw [← sq]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
    have ht : G (x,y) ≤ ε * C ^ 2 :=
      (add_le_of_nonpos_left (hb _ hm h)).trans (mul_le_mul_of_nonneg_left hsq he.le)
    exact hl.not_ge ((htop hp).trans ht)
  have hy : IsLocalMax (fun s => U (x,s)) y := by
    have h : ∀ᶠ s in 𝓝 y, (x,s) ∈ O :=
      (show ContinuousAt (fun s : ℝ => (x,s)) y by fun_prop).eventually
        (ho.eventually_mem hxy)
    filter_upwards [h] with s hs
    exact (add_le_add_iff_right (ε * (x*x))).mp (htop (hsub hs))
  have hx : IsLocalMax (fun s => G (s,y)) x := by
    have h : ∀ᶠ s in 𝓝 x, (s,y) ∈ O :=
      (show ContinuousAt (fun s : ℝ => (s,y)) x by fun_prop).eventually
        (ho.eventually_mem hxy)
    filter_upwards [h] with s hs
    exact htop (hsub hs)
  obtain ⟨a, b, h1, h2, h0⟩ := hi _ hxy
  have h3 : Curves (fun s => G (s,y)) x (a + 2 * ε) := by
    simpa only [G, zero_mul, zero_add, sub_zero] using perturb h1 0 0 ε
  linarith only [at_peak h3 hx, at_peak h2 hy, he, h0]

theorem comparison {K O : Set (ℝ × ℝ)} (hk : IsCompact K) (ho : IsOpen O) (hsub : O ⊆ K)
    (hc : ContinuousOn U K) (hi : ∀ p ∈ O, Curved U p)
    (hb : ∀ p ∈ K, p ∉ O → U p ≤ 0) : ∀ p ∈ K, U p ≤ 0 := by
  refine subcomparison hk ho hsub hc ?_ hb
  intro p hp
  obtain ⟨a,hx,hy⟩ := hi p hp
  exact ⟨a,-a,hx,hy,by linarith⟩

theorem uniqueness {K O : Set (ℝ × ℝ)} (hk : IsCompact K) (ho : IsOpen O) (hsub : O ⊆ K)
    (hu : ContinuousOn U K) (hv : ContinuousOn V K)
    (hx : ∀ p ∈ O, Curved U p) (hy : ∀ p ∈ O, Curved V p)
    (hb : ∀ p ∈ K, p ∉ O → U p = V p) : EqOn U V K := by
  have h1 := comparison hk ho hsub (hu.sub hv) (fun p hp => curved_sub (hx _ hp) (hy _ hp))
    (fun p hp hn => sub_nonpos.mpr (hb p hp hn).le)
  have h2 := comparison hk ho hsub (hv.sub hu) (fun p hp => curved_sub (hy _ hp) (hx _ hp))
    (fun p hp hn => sub_nonpos.mpr (hb p hp hn).ge)
  exact fun p hp => le_antisymm (sub_nonpos.mp (h1 p hp)) (sub_nonpos.mp (h2 p hp))

def diskField (f : ℂ → ℝ) (U : ℝ × ℝ → ℝ) := Disk.extend (arc f U) ∘ coord

theorem disk_cont (hg : Disk.trace f) (hu : Valid f U) :
    ContinuousOn (diskField f U) closedDisk :=
  (Disk.regular (arc_trace hg hu)).continuousOn_ball.comp coord_cont.continuousOn
    (fun _ h => h)

theorem agreement (hg : Disk.trace f) (hu : Update f F U U) :
    EqOn (diskField f U) U cap := by
  have hv := next_valid hu
  apply uniqueness cap_compact inside_open inside_cap
    ((disk_cont hg hv).mono inter_subset_left) (hu.1.1.mono inter_subset_right)
    (fun _ hp => disk_curved (arc_trace hg hv) hp.1)
  · intro p hp
    exact hu.1.2 _ (inside_box hp).1 _ (inside_box hp).2
  · intro p hp hout
    have hd : coord p ∈ closedBall (0 : ℂ) 1 := hp.1
    rcases (mem_closedBall.mp hd).lt_or_eq with hi | he
    · have h0 : p.2 = 0 :=
        le_antisymm (le_of_not_gt fun h => hout ⟨hi,h⟩) hp.2.2.1
      rcases p with ⟨x,y⟩
      change y = 0 at h0
      subst y
      rw [coord_floor] at hd
      have hx : |x - 2| ≤ 1 := by
        rwa [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hd
      change Disk.extend (arc f U) (coord (x,0)) = U (x,0)
      rw [coord_floor, (hu.2.2 x hp.2.1).1, bottom, ite_eq_left hx]
    · have hs : coord p ∈ sphere (0 : ℂ) 1 := he
      have hi : 0 ≤ (coord p).im := by rw [coord_im]; exact hp.2.2.1
      rw [diskField, Function.comp_apply, Disk.boundary hs, arc_upper hv hs hi, point_coord]

end DDM.DiskSquare

namespace DDM.DiskSquare
open DDM.Maximum DDM.Dirichlet
variable {f : ℂ → ℝ} {F U V : ℝ × ℝ → ℝ}

def room := (coord ⁻¹' ball (0 : ℂ) 1) ∪ (Ioo (0:ℝ) 4 ×ˢ Ioo (0:ℝ) 4)

theorem room_open : IsOpen room :=
  (isOpen_ball.preimage coord_cont).union (isOpen_Ioo.prod isOpen_Ioo)

theorem image_disk (s : Set ℂ) : point '' s = coord ⁻¹' s := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (show coord (point z) ∈ s by rw [coord_point]; exact hz)
  · intro h
    exact ⟨_,h,point_coord p⟩

theorem region_compact : IsCompact region := by
  have hd : IsCompact closedDisk := by
    rw [closedDisk, ← image_disk]
    exact (isCompact_closedBall _ _).image point_cont
  exact hd.union (isCompact_Icc.prod isCompact_Icc)

theorem room_closure : closure room = region := by
  have hd : closure (coord ⁻¹' ball (0 : ℂ) 1) = closedDisk := by
    apply le_antisymm
    · exact closure_minimal (preimage_mono ball_subset_closedBall) disk_closed
    · have hh := image_closure_subset_closure_image (s := ball (0 : ℂ) 1) point_cont
      rw [closure_ball _ one_ne_zero, image_disk, image_disk] at hh
      exact hh
  rw [room, closure_union, hd, closure_prod_eq, closure_Ioo (by norm_num : (0:ℝ) ≠ 4)]
  rfl

theorem room_skin : frontier room = region \ room := by
  rw [frontier, room_closure, room_open.interior_eq]

theorem curves_congr {u v : ℝ → ℝ} {x a : ℝ} (h : Curves u x a) (he : v =ᶠ[𝓝 x] u) :
    Curves v x a := by
  obtain ⟨g,hg,hd⟩ := h
  refine ⟨g, ?_, hd⟩
  filter_upwards [hg, he.eventuallyEq_nhds] with t ht he'
  exact ht.congr_of_eventuallyEq he'

theorem curved_congr {p : ℝ × ℝ} (h : Curved U p) (he : V =ᶠ[𝓝 p] U) :
    Curved V p := by
  obtain ⟨a, hx, hy⟩ := h
  have h1 : Tendsto (fun x => (x,p.2)) (𝓝 p.1) (𝓝 p) :=
    (show ContinuousAt (fun x : ℝ => (x,p.2)) p.1 by fun_prop)
  have h2 : Tendsto (fun y => (p.1,y)) (𝓝 p.2) (𝓝 p) :=
    (show ContinuousAt (fun y : ℝ => (p.1,y)) p.2 by fun_prop)
  exact ⟨a, curves_congr hx (he.comp_tendsto h1), curves_congr hy (he.comp_tendsto h2)⟩

open scoped Classical in
def combine (f : ℂ → ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p ∈ closedDisk then diskField f U p else U p

theorem on_disk (f : ℂ → ℝ) (U : ℝ × ℝ → ℝ) :
    EqOn (combine f U) (diskField f U) closedDisk := by
  intro p hp
  simp [combine, hp]

theorem on_square (hg : Disk.trace f) (hu : Update f F U U) :
    EqOn (combine f U) U (box 0 4 4) := by
  intro p hp
  unfold combine
  split
  · next hd => exact agreement hg hu ⟨hd, hp⟩
  · rfl

theorem combine_cont (hg : Disk.trace f) (hu : Update f F U U) :
    ContinuousOn (combine f U) region :=
  ((disk_cont hg (next_valid hu)).congr (on_disk f U)).union_of_isClosed
    (hu.1.1.congr (on_square hg hu)) disk_closed box_closed

theorem combine_curved (hg : Disk.trace f) (hu : Update f F U U) :
    ∀ p ∈ room, Curved (combine f U) p := by
  rintro p (hp | hp)
  · apply curved_congr (disk_curved (arc_trace hg (next_valid hu)) hp)
    filter_upwards [(isOpen_ball.preimage coord_cont).eventually_mem hp] with t ht
    exact on_disk f U (show t ∈ closedDisk from ball_subset_closedBall ht)
  · apply curved_congr (hu.1.2 p.1 hp.1 p.2 hp.2)
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).eventually_mem hp] with t ht
    exact on_square hg hu (show t ∈ box 0 4 4 from ⟨Ioo_subset_Icc_self ht.1,Ioo_subset_Icc_self ht.2⟩)

theorem induced (hF : Continuous F) : Disk.trace (F ∘ point) ∧ Valid (F ∘ point) F :=
  ⟨(hF.comp point_cont).continuousOn, hF.continuousOn, fun _ _ _ => rfl⟩

theorem skin_values (hF : Continuous F) (hu : Update (F ∘ point) F U U) :
    EqOn (combine (F ∘ point) U) F (frontier room) := by
  rw [room_skin]
  rintro ⟨x,y⟩ ⟨hreg, hout⟩
  by_cases hd : (x,y) ∈ closedDisk
  · have hc : coord (x,y) ∈ closedBall (0 : ℂ) 1 := hd
    have hz : coord (x,y) ∈ sphere (0 : ℂ) 1 :=
      (mem_closedBall.mp hc).eq_of_not_lt (fun h => hout (.inl h))
    have hi : (coord (x,y)).im ≤ 0 := by
      have h1 := abs_le.mp ((Complex.abs_re_le_norm (coord (x,y))).trans
        (show ‖coord (x,y)‖ ≤ 1 by simpa [mem_closedBall] using hc))
      have h2 := abs_le.mp ((Complex.abs_im_le_norm (coord (x,y))).trans
        (show ‖coord (x,y)‖ ≤ 1 by simpa [mem_closedBall] using hc))
      rw [coord_re] at h1
      rw [coord_im] at h2 ⊢
      by_contra! hy
      exact hout (.inr ⟨⟨by linarith, by linarith⟩, hy, by linarith⟩)
    rw [on_disk _ _ hd, diskField, Function.comp_apply, Disk.boundary hz,
      arc_lower _ _ hi, Function.comp_apply, point_coord]
  · have hb : (x,y) ∈ box 0 4 4 := hreg.resolve_left hd
    have hx : x ∈ Icc (0:ℝ) 4 := hb.1
    have hy : y ∈ Icc (0:ℝ) 4 := hb.2
    rw [on_square (induced hF).1 hu hb]
    rcases hx.1.eq_or_lt with ex | lx
    · subst x
      exact (hu.2.1 y hy).1
    rcases hx.2.eq_or_lt with ex | rx
    · subst x
      exact (hu.2.1 y hy).2
    rcases hy.2.eq_or_lt with ey | ry
    · subst y
      exact (hu.2.2 x hx).2
    have ey : 0 = y := hy.1.eq_of_not_lt fun ly => hout (.inr ⟨⟨lx,rx⟩,ly,ry⟩)
    subst y
    have hn : ¬ |x - 2| ≤ 1 := by
      intro hs
      apply hd
      change coord (x,0) ∈ closedBall (0 : ℂ) 1
      rw [coord_floor]
      exact on_cut hs
    rw [(hu.2.2 x hx).1, bottom, ite_eq_right hn]

def Solution (d U : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn U region ∧ (∀ p ∈ room, Curved U p) ∧ EqOn U d (frontier room)

theorem solution_unique {d : ℝ × ℝ → ℝ} (hu : Solution d U) (hv : Solution d V) :
    EqOn U V region := by
  have hs : room ⊆ region := room_closure ▸ (show room ⊆ closure room from subset_closure)
  apply uniqueness region_compact room_open hs hu.1 hv.1 hu.2.1 hv.2.1
  intro p hp hn
  have h : p ∈ frontier room := by rw [room_skin]; exact ⟨hp, hn⟩
  exact (hu.2.2 h).trans (hv.2.2 h).symm

theorem solve_union (hF : Continuous F) (hu : Update (F ∘ point) F U U) :
    Solution F (combine (F ∘ point) U) :=
  ⟨combine_cont (induced hF).1 hu, combine_curved (induced hF).1 hu, skin_values hF hu⟩

theorem build {d : ℝ × ℝ → ℝ} (hd : ContinuousOn d (frontier room)) :
    ∃ F U, Continuous F ∧ EqOn F d (frontier room) ∧ Update (F ∘ point) F U U ∧
    Solution d (combine (F ∘ point) U) ∧
    ∀ V, Valid (F ∘ point) V →
      TendstoUniformlyOn (iterate (F ∘ point) F V) U atTop (box 0 4 4) ∧
      TendstoUniformlyOn (fun n => Disk.extend (arc (F ∘ point) (iterate (F ∘ point) F V n)))
        (Disk.extend (arc (F ∘ point) U)) atTop (closedBall 0 1) := by
  let g : C(↥(frontier room), ℝ) :=
    ⟨(frontier room).domRestrict d, continuousOn_iff_continuous_domRestrict.mp hd⟩
  obtain ⟨G,he⟩ := ContinuousMap.exists_restrict_eq isClosed_frontier g
  have hG : EqOn G d (frontier room) :=
    fun p hp => DFunLike.congr_fun he (⟨p,hp⟩ : ↥(frontier room))
  obtain ⟨ht, hv⟩ := induced G.continuous
  obtain ⟨U, hu⟩ := exists_fixed ht hv
  obtain ⟨hc, hi, hb⟩ := solve_union G.continuous hu
  exact ⟨G,U,G.continuous,hG,hu,⟨hc, hi, hb.trans hG⟩, fun _ hw => uniform ht hv hw hu⟩

theorem dirichlet {d : ℝ × ℝ → ℝ} (hd : ContinuousOn d (frontier room)) :
    ∃ U, Solution d U ∧ ∀ V, Solution d V → EqOn V U region := by
  obtain ⟨_, _, _, _, _, hs, _⟩ := build hd
  exact ⟨_, hs, fun _ hv => solution_unique hv hs⟩

end DDM.DiskSquare

namespace DDM.DiskSquare
open DDM.Maximum DDM.Dirichlet
variable {f : ℂ → ℝ} {F U V : ℝ × ℝ → ℝ}

def domain : Set ℂ := point ⁻¹' room

theorem domain_open : IsOpen domain := room_open.preimage point_cont

theorem domain_closure : closure domain = point ⁻¹' region := by
  have hd : domain = coord '' room := by
    ext z
    constructor
    · intro hz
      exact ⟨point z, hz, coord_point _⟩
    · rintro ⟨p,hp,rfl⟩
      change point (coord p) ∈ room
      rwa [point_coord]
  refine le_antisymm (closure_minimal (fun z hz => ?_)
    (region_compact.isClosed.preimage point_cont)) ?_
  · change point z ∈ region
    rw [← room_closure]
    exact subset_closure hz
  · intro z hz
    rw [hd]
    apply image_closure_subset_closure_image coord_cont
    rw [room_closure]
    exact ⟨point z, hz, coord_point _⟩

theorem domain_frontier : frontier domain = point ⁻¹' frontier room := by
  rw [frontier, domain_closure, domain_open.interior_eq, room_skin]
  rfl

theorem coord_frontier {p : ℝ × ℝ} (hp : p ∈ frontier room) : coord p ∈ frontier domain := by
  rw [domain_frontier, mem_preimage, point_coord]
  exact hp

def shrink (z : ℂ) (r : ℝ) (w : ℂ) : ℂ := (w - z) / (r : ℂ)
def expand (z : ℂ) (r : ℝ) (w : ℂ) : ℂ := z + (r : ℂ) * w

variable {z w : ℂ} {r : ℝ}

theorem shrink_norm (hr : 0 < r) (z w : ℂ) : ‖shrink z r w‖ = dist w z / r := by
  rw [shrink, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, dist_eq_norm]

theorem shrink_inside (hr : 0 < r) (hw : w ∈ ball z r) : shrink z r w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right, shrink_norm hr, div_lt_one hr]
  exact hw

theorem shrink_closed (hr : 0 < r) (hw : w ∈ closedBall z r) :
    shrink z r w ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, shrink_norm hr, div_le_one hr]
  exact hw

theorem shrink_sphere (hr : 0 < r) (hw : w ∈ sphere z r) :
    shrink z r w ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere, dist_zero_right, shrink_norm hr, mem_sphere.mp hw, div_self hr.ne']

theorem expand_sphere (hr : 0 < r) (z : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) :
    expand z r w ∈ sphere z r := by
  have h : ‖w‖ = 1 := by simpa [mem_sphere] using hw
  rw [mem_sphere, dist_eq_norm, expand, add_sub_cancel_left, norm_mul, h, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

theorem inverse_scale (hr : 0 < r) (z w : ℂ) : expand z r (shrink z r w) = w := by
  have he : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [expand, shrink, mul_div_cancel₀ _ he, add_sub_cancel]

theorem shrink_analytic (hr : 0 < r) (z w : ℂ) : AnalyticAt ℂ (shrink z r) w := by
  have he : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  exact (analyticAt_id.sub analyticAt_const).div analyticAt_const he

theorem lift_chart {g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hg : AnalyticOnNhd ℂ g s)
    {p : ℝ × ℝ} (hp : coord p ∈ s) (he : ∀ᶠ q in 𝓝 p, U q = (g (coord q)).re) :
    Curved U p := by
  have hO : IsOpen {z : ℂ | z - 2 ∈ s} := hs.preimage (continuous_id.sub continuous_const)
  have hf : DifferentiableOn ℂ (fun z => g (z - 2)) {z : ℂ | z - 2 ∈ s} := by
    intro z hz
    have hd : DifferentiableAt ℂ (fun t : ℂ => t - 2) z := by fun_prop
    exact (DifferentiableAt.comp z (hg _ hz).differentiableAt hd).differentiableWithinAt
  exact Interior.chart (x := p.1) (y := p.2) (u := U) hO hf hp he

theorem small_ball (hz : z ∈ domain) :
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ domain := by
  obtain ⟨R, hR, hi⟩ := Metric.isOpen_iff.mp domain_open z hz
  exact ⟨R / 2,half_pos hR, (Metric.closedBall_subset_ball (half_lt_self hR)).trans hi⟩

theorem representation {d : ℝ × ℝ → ℝ} (hu : Solution d U) (hr : 0 < r)
    (hi : closedBall z r ⊆ domain) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (ball z r) ∧
      ∀ w ∈ ball z r, U (point w) = (H w).re := by
  let K := coord ⁻¹' closedBall z r
  let O := coord ⁻¹' ball z r
  have hk : IsCompact K := by
    rw [show K = _ from (image_disk (closedBall z r)).symm]
    exact (isCompact_closedBall z r).image point_cont
  have ho : IsOpen O := isOpen_ball.preimage coord_cont
  have hs : O ⊆ K := preimage_mono ball_subset_closedBall
  have hrm : K ⊆ room := by
    intro p hp
    have he : point (coord p) ∈ room := hi hp
    rwa [point_coord] at he
  have huK : ContinuousOn U K :=
    hu.1.mono (hrm.trans (room_closure ▸ (show room ⊆ closure room from subset_closure)))
  let g := fun v => U (point (expand z r v))
  have ht : Disk.trace g := by
    have hc : Continuous (expand z r) := by unfold expand; fun_prop
    refine huK.comp (point_cont.comp hc).continuousOn ?_
    intro v hv
    change coord (point (expand z r v)) ∈ closedBall z r
    rw [coord_point]
    exact sphere_subset_closedBall (expand_sphere hr z hv)
  let H := fun w => Disk.hol g (shrink z r w)
  have ha : AnalyticOnNhd ℂ H (ball z r) := by
    intro w hw
    exact (Disk.analytic ht _ (shrink_inside hr hw)).comp (shrink_analytic hr z w)
  let V := fun p => Disk.extend g (shrink z r (coord p))
  have hc : Continuous (shrink z r) := by unfold shrink; fun_prop
  have hv : ContinuousOn V K :=
    (Disk.regular ht).continuousOn_ball.comp (hc.comp coord_cont).continuousOn
      fun _ hp => shrink_closed hr hp
  have cv : ∀ p ∈ O, Curved V p := by
    intro p hp
    exact lift_chart isOpen_ball ha hp ((ho.eventually_mem hp).mono
      fun q hq => Disk.real_part ht (shrink_inside hr hq))
  have he : EqOn U V K := by
    apply uniqueness hk ho hs huK hv (fun p hp => hu.2.1 p (hrm (hs hp))) cv
    intro p hp hn
    have hb : coord p ∈ sphere z r :=
      mem_sphere.mpr ((mem_closedBall.mp hp).eq_of_not_lt (fun h => hn (mem_ball.mpr h)))
    dsimp [V]
    rw [Disk.boundary (shrink_sphere hr hb)]
    simp only [g, inverse_scale hr, point_coord]
  refine ⟨H, ha, fun w hw => ?_⟩
  have hp : point w ∈ K := by
    change coord (point w) ∈ closedBall z r
    rw [coord_point]
    exact ball_subset_closedBall hw
  rw [he hp]
  simp only [V, coord_point]
  exact Disk.real_part ht (shrink_inside hr hw)

theorem regularity {d : ℝ × ℝ → ℝ} (hu : Solution d U) :
    HarmonicContOnCl (U ∘ point) domain := by
  constructor
  · intro z hz
    obtain ⟨r, hr, hi⟩ := small_ball hz
    obtain ⟨H, ha, he⟩ := representation hu hr hi
    have hz' := mem_ball_self (x := z) hr
    have e : U ∘ point =ᶠ[𝓝 z] (fun w => (H w).re) :=
      (isOpen_ball.eventually_mem hz').mono he
    exact (harmonicAt_congr_nhds e).mpr ((ha z hz').harmonicAt_re)
  · rw [domain_closure]
    exact hu.1.comp point_cont.continuousOn (fun _ hp => hp)

theorem of_harmonic {h d : ℂ → ℝ} (hh : HarmonicContOnCl h domain)
    (he : EqOn h d (frontier domain)) : Solution (d ∘ coord) (h ∘ coord) := by
  refine ⟨hh.2.comp coord_cont.continuousOn ?_, ?_, fun _ hp => he (coord_frontier hp)⟩
  · intro p hp
    rw [domain_closure, mem_preimage, point_coord]
    exact hp
  · intro p hp
    have hz : coord p ∈ domain := by rw [domain, mem_preimage, point_coord]; exact hp
    obtain ⟨r, hr, hi⟩ := small_ball hz
    have ha : HarmonicOnNhd h (ball (coord p) r) := hh.1.mono (ball_subset_closedBall.trans hi)
    obtain ⟨G, hg, hm⟩ := ha.exists_analyticOnNhd_ball_re_eq
    have hO : IsOpen (coord ⁻¹' ball (coord p) r) := isOpen_ball.preimage coord_cont
    apply lift_chart isOpen_ball hg (mem_ball_self hr)
    exact (hO.eventually_mem (show p ∈ coord ⁻¹' ball (coord p) r from
      mem_ball_self hr)).mono fun _ hq => (hm hq).symm

theorem classical {d : ℂ → ℝ} (hd : ContinuousOn d (frontier domain)) :
    ∃ u, HarmonicContOnCl u domain ∧ EqOn u d (frontier domain) ∧
      ∀ v, HarmonicContOnCl v domain → EqOn v d (frontier domain) →
        EqOn v u (closure domain) := by
  obtain ⟨U, hu, uniq⟩ := dirichlet
    (hd.comp coord_cont.continuousOn (fun _ hp => coord_frontier hp))
  refine ⟨U ∘ point, regularity hu, ?_, ?_⟩
  · intro z hz
    rw [domain_frontier] at hz
    have h : U (point z) = d (coord (point z)) := hu.2.2 hz
    rwa [coord_point] at h
  · intro v hv he z hz
    rw [domain_closure] at hz
    have h : v (coord (point z)) = U (point z) := uniq _ (of_harmonic hv he) hz
    rwa [coord_point] at h

end DDM.DiskSquare

namespace DDM.DiskSquare
open DDM.Maximum DDM.Dirichlet
variable {f : ℂ → ℝ} {F U V : ℝ × ℝ → ℝ}

variable {η B x y R : ℝ} {K O : Set (ℝ × ℝ)}

def LocalDefect (U : ℝ × ℝ → ℝ) (K O : Set (ℝ × ℝ)) (η : ℝ) : Prop :=
  ContinuousOn U K ∧ ∀ p ∈ O, ∃ a b : ℝ, Curves (fun t => U (t,p.2)) p.1 a ∧
    Curves (fun t => U (p.1,t)) p.2 b ∧ |a+b| ≤ η

def rad (x y : ℝ) (p : ℝ × ℝ) := (p.1-x)^2+(p.2-y)^2

def barrier (U : ℝ × ℝ → ℝ) (B η x y R : ℝ) (p : ℝ × ℝ) :=
  U p - B + η/4 * (rad x y p-R)

theorem barrier_sub {p : ℝ × ℝ} (h : Above U p η) (B x y R : ℝ) :
    Above (barrier U B η x y R) p 0 := by
  obtain ⟨a,b,hx,hy,he⟩ := h
  refine ⟨a+2*(η/4),b+2*(η/4),?_,?_,by linarith⟩
  · have hu := perturb hx (η*x/2) (B-η/4*(x^2+(p.2-y)^2-R)) (η/4)
    convert hu using 1
    funext t
    unfold barrier rad
    ring
  · have hu := perturb hy (η*y/2) (B-η/4*((p.1-x)^2+y^2-R)) (η/4)
    convert hu using 1
    funext t
    unfold barrier rad
    ring

theorem one_sided (hk : IsCompact K) (ho : IsOpen O) (hsub : O ⊆ K)
    (hr : ∀ p ∈ K, rad x y p ≤ R) (he : 0 ≤ η)
    (hc : ContinuousOn U K) (hi : ∀ p ∈ O, Above U p η)
    (hb : ∀ p ∈ K, p ∉ O → U p ≤ B) :
    ∀ p ∈ K, U p ≤ B+η/4*R := by
  have hc' : ContinuousOn (barrier U B η x y R) K := by
    unfold barrier rad
    fun_prop
  have hm : ∀ p ∈ K, p ∉ O → barrier U B η x y R p ≤ 0 := by
    intro p hp hn
    exact add_nonpos (sub_nonpos.mpr (hb p hp hn))
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hr p hp)))
  intro p hp
  have h := subcomparison hk ho hsub hc' (fun q hq => barrier_sub (hi q hq) B x y R) hm p hp
  have h0 : 0 ≤ rad x y p := by unfold rad; positivity
  unfold barrier at h
  linarith only [h,mul_nonneg he h0]

theorem local_error (hk : IsCompact K) (ho : IsOpen O) (hsub : O ⊆ K)
    (hr : ∀ p ∈ K, rad x y p ≤ R) (he : 0 ≤ η) (hd : LocalDefect U K O η)
    (hc : ContinuousOn V K) (hi : ∀ p ∈ O, Curved V p)
    (hb : ∀ p ∈ K, p ∉ O → |U p-V p| ≤ B) :
    ∀ p ∈ K, |U p-V p| ≤ B+η/4*R := by
  have hup : ∀ p ∈ O, Above (U-V) p η ∧ Above (V-U) p η := by
    intro p hp
    obtain ⟨a,b,hx,hy,ht⟩ := hd.2 p hp
    obtain ⟨c,kx,ky⟩ := hi p hp
    exact ⟨⟨a-c,b- -c,Alternating.curvature_sub hx kx,Alternating.curvature_sub hy ky,
      by linarith [(abs_le.mp ht).1]⟩,
      ⟨c-a,-c-b,Alternating.curvature_sub kx hx,Alternating.curvature_sub ky hy,
      by linarith [(abs_le.mp ht).2]⟩⟩
  intro p hp
  have h1 := one_sided hk ho hsub hr he (hd.1.sub hc) (fun q hq => (hup q hq).1)
    (fun q hq hn => (abs_le.mp (hb q hq hn)).2) p hp
  have h2 := one_sided hk ho hsub hr he (hc.sub hd.1) (fun q hq => (hup q hq).2)
    (B := B) (fun q hq hn => by
      rw [Pi.sub_apply]; linarith [(abs_le.mp (hb q hq hn)).1]) p hp
  rw [Pi.sub_apply] at h1 h2
  exact abs_le.mpr ⟨by linarith,h1⟩

def openDisk := coord ⁻¹' ball (0 : ℂ) 1
def openSquare := Ioo (0:ℝ) 4 ×ˢ Ioo (0:ℝ) 4

theorem disk_radius (p : ℝ × ℝ) (hp : p ∈ closedDisk) : rad 2 0 p ≤ 1 := by
  have hn : ‖coord p‖ ≤ 1 := by simpa [mem_closedBall] using
    (show coord p ∈ closedBall (0 : ℂ) 1 from hp)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, coord_re, coord_im] at hs
  simpa only [rad, sub_zero, sq, one_mul] using hs

theorem square_radius (p : ℝ × ℝ) (hp : p ∈ box 0 4 4) : rad 2 2 p ≤ 8 := by
  have h : ∀ t ∈ Icc (0:ℝ) 4, (t-2)^2 ≤ 4 := by
    intro t ht
    nlinarith [ht.1,ht.2]
  unfold rad
  linarith only [h p.1 hp.1,h p.2 hp.2]

variable {D W : ℝ × ℝ → ℝ} {α β μ ν M τ : ℝ}

def exchange (F D : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  if p.2 = 0 ∧ |p.1-2| ≤ 1 then D p else F p

def ApproxDisk (f : ℂ → ℝ) (U D : ℝ × ℝ → ℝ) (α μ : ℝ) :=
  LocalDefect D closedDisk openDisk μ ∧
    ∀ p ∈ closedDisk, p ∉ openDisk → |D p-arc f U (coord p)| ≤ α

def ApproxSquare (F D W : ℝ × ℝ → ℝ) (β ν : ℝ) :=
  LocalDefect W (box 0 4 4) openSquare ν ∧
    ∀ p ∈ box 0 4 4, p ∉ openSquare → |W p-exchange F D p| ≤ β

theorem disk_defect (hg : Disk.trace f) (hu : Valid f U) (hm : 0 ≤ μ)
    (hd : ApproxDisk f U D α μ) :
    ∀ p ∈ closedDisk, |D p-diskField f U p| ≤ α+μ/4 := by
  have hk : IsCompact closedDisk := by
    rw [closedDisk, ← image_disk]
    exact (isCompact_closedBall _ _).image point_cont
  rw [← mul_one (μ/4)]
  apply local_error hk (isOpen_ball.preimage coord_cont) (preimage_mono ball_subset_closedBall)
    disk_radius hm hd.1 (disk_cont hg hu) (fun _ hp => disk_curved (arc_trace hg hu) hp)
  intro p hp hn
  have he : coord p ∈ sphere (0 : ℂ) 1 :=
    mem_sphere.mpr ((mem_closedBall.mp hp).eq_of_not_lt (fun h => hn (mem_ball.mpr h)))
  rw [diskField, Function.comp_apply, Disk.boundary he]
  exact hd.2 p hp hn

theorem exchange_exact (hv : Update f F V V) (p : ℝ × ℝ)
    (hp : p ∈ box 0 4 4) (hn : p ∉ openSquare) : V p = exchange F (diskField f V) p := by
  rcases p with ⟨x,y⟩
  obtain ⟨hx,hy⟩ := hp
  rcases hy.1.eq_or_lt with rfl|hl
  · rw [(hv.2.2 x hx).1]
    simp [bottom, exchange, diskField,coord_floor]
  have hy0 : y ≠ 0 := hl.ne'
  simp only [exchange,hy0,false_and,ite_false]
  rcases hx.1.eq_or_lt with rfl | h1
  · exact (hv.2.1 y hy).1
  rcases hx.2.eq_or_lt with rfl | h2
  · exact (hv.2.1 y hy).2
  rcases hy.2.eq_or_lt with rfl | h3
  · exact (hv.2.2 x hx).2
  exact (hn ⟨⟨h1,h2⟩,hl,h3⟩).elim

theorem exchange_bound (hg : Disk.trace f) (hu : Valid f U) (hv : Valid f V)
    (hm : 0 ≤ M) (h : ∀ p ∈ box 0 4 4, |U p-V p| ≤ M)
    (ha : 0 ≤ α) (hμ : 0 ≤ μ) (hd : ApproxDisk f U D α μ)
    (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    |exchange F D p-exchange F (diskField f V) p| ≤ M/2+(α+μ/4) := by
  unfold exchange
  split
  · next hp =>
    have hx : coord p ∈ closedBall (0 : ℂ) 1 := by
      have he : p = (p.1,0) := by rw [← hp.1]
      rw [he, coord_floor]
      exact on_cut hp.2
    have hy : (coord p).im = 0 := (coord_im p).trans hp.1
    have he : |diskField f U p-diskField f V p| ≤ M/2 :=
      Disk.diameter (arc_trace hg hu) (arc_trace hg hv) (arc_bound hu hv hm h)
        (fun z _ hi => (arc_lower _ _ hi).trans (arc_lower _ _ hi).symm) hx hy
    rw [add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add (disk_defect hg hu hμ hd p hx) he)
  · rw [sub_self, abs_zero]; positivity

def allowance (α μ β ν : ℝ) := (α+μ/4)+(β+2*ν)

theorem inexact_step (hg : Disk.trace f) (hu : Valid f U) (hv : Update f F V V)
    (hm : 0 ≤ M) (h : ∀ p ∈ box 0 4 4, |U p-V p| ≤ M)
    (ha : 0 ≤ α) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hd : ApproxDisk f U D α μ)
    (hw : ApproxSquare F D W β ν) :
    ∀ p ∈ box 0 4 4, |W p-V p| ≤ M/2+allowance α μ β ν := by
  rw [show M/2+allowance α μ β ν = β+(M/2+(α+μ/4))+ν/4*8 by unfold allowance; ring]
  apply local_error (isCompact_Icc.prod isCompact_Icc) (isOpen_Ioo.prod isOpen_Ioo)
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) square_radius hν hw.1 hv.1.1
    (fun p hp => hv.1.2 _ hp.1 _ hp.2)
  intro p hp hn
  rw [exchange_exact hv p hp hn]
  exact (abs_sub_le _ _ _).trans (add_le_add (hw.2 p hp hn)
    (exchange_bound hg hu (next_valid hv) hm h ha hμ hd F p))

theorem disk_global (hg : Disk.trace f) (hu : Valid f U) (hv : Valid f V)
    (hm : 0 ≤ M) (h : ∀ p ∈ box 0 4 4, |U p-V p| ≤ M)
    (hμ : 0 ≤ μ) (hd : ApproxDisk f U D α μ) :
    ∀ p ∈ closedDisk, |D p-diskField f V p| ≤ α+μ/4+M := by
  intro p hp
  exact (abs_sub_le _ (diskField f U p) _).trans (add_le_add
    (disk_defect hg hu hμ hd p hp) (Disk.stable (arc_trace hg hu)
      (arc_trace hg hv) (arc_bound hu hv hm h) hp))

theorem attained (hu : Valid f U) (hv : Valid f V) :
    ∃ p ∈ box 0 4 4, ∀ q ∈ box 0 4 4, |U q-V q| ≤ |U p-V p| := by
  have hk : IsCompact (box 0 4 4) := isCompact_Icc.prod isCompact_Icc
  exact hk.exists_isMaxOn (show (box 0 4 4).Nonempty from ⟨(0,0),by norm_num [box]⟩)
    (hu.1.sub hv.1).abs

theorem inexact_stop (hg : Disk.trace f) (hu : Valid f U) (hv : Update f F V V)
    (ha : 0 ≤ α) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hd : ApproxDisk f U D α μ) (hw : ApproxSquare F D W β ν)
    (ht : ∀ p ∈ box 0 4 4, |U p-W p| ≤ τ) :
    (∀ p ∈ box 0 4 4, |W p-V p| ≤ τ+2*allowance α μ β ν) ∧
    (∀ p ∈ closedDisk, |D p-diskField f V p| ≤ α+μ/4+2*(τ+allowance α μ β ν)) := by
  obtain ⟨q,hq,hmax⟩ := attained hu (next_valid hv)
  have hs := inexact_step hg hu hv (abs_nonneg _) hmax ha hμ hν hd hw
  have hi := disk_global hg hu (next_valid hv) (abs_nonneg _) hmax hμ hd
  have he : |U q-V q| ≤ 2*(τ+allowance α μ β ν) := by
    linarith only [abs_sub_le (U q) (W q) (V q), ht q hq,hs q hq]
  constructor
  · intro p hp
    linarith only [hs p hp,he]
  · intro p hp
    linarith only [hi p hp,he]

def radius (M : ℝ) (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => M
  | n+1 => radius M δ n / 2 + δ n

variable {δ : ℕ → ℝ} {A T : ℕ → ℝ × ℝ → ℝ}

theorem radius_nonneg (hm : 0 ≤ M) (hd : ∀ n, 0 ≤ δ n) (k : ℕ) : 0 ≤ radius M δ k := by
  induction k with
  | zero => exact hm
  | succ n ih => exact add_nonneg (div_nonneg ih (by norm_num)) (hd n)

theorem radius_tail (M : ℝ) (n : ℕ) {b : ℝ} (h : ∀ j ≥ n, δ j ≤ b) (k : ℕ) :
    radius M δ (n+k) ≤ (1/2:ℝ)^k * radius M δ n + 2*b*(1-(1/2:ℝ)^k) := by
  have he : ∀ i, radius M δ (n+(i+1)) ≤ 1/2*radius M δ (n+i)+b := by
    intro i
    rw [← Nat.add_assoc, radius]
    linarith only [h (n+i) (Nat.le_add_right ..)]
  have ht := DDM.Error.tube (q := 1/2) (ε := b) (e := fun i => radius M δ (n+i))
    (by norm_num) (by norm_num) he k
  rwa [Nat.add_zero, show b/(1-1/2) = 2*b by ring] at ht

theorem radius_limit (hm : 0 ≤ M) (hd : ∀ n, 0 ≤ δ n) (hl : Tendsto δ atTop (𝓝 0)) :
    Tendsto (radius M δ) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))
  have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (radius M δ n)
  rw [zero_mul] at h0
  obtain ⟨k,hk⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨n+k, fun m hm' => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ m by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (radius_nonneg hm hd _)]
  have ht := radius_tail (δ := δ) M n (b := ε/4) (fun j hj => (hn j hj).le) i
  have hp : 0 ≤ ε*(1/2:ℝ)^i := by positivity
  linarith only [ht,hp,hk i (by omega)]

def Inexact (f : ℂ → ℝ) (F : ℝ × ℝ → ℝ) (A T : ℕ → ℝ × ℝ → ℝ) (δ : ℕ → ℝ) :=
  (∀ n, Valid f (A n)) ∧ (∀ n, 0 ≤ δ n) ∧
  ∀ n, ∃ α μ β ν, 0 ≤ α ∧ 0 ≤ μ ∧ 0 ≤ β ∧ 0 ≤ ν ∧ allowance α μ β ν ≤ δ n ∧
    ApproxDisk f (A n) (T n) α μ ∧ ApproxSquare F (T n) (A (n+1)) β ν

theorem propagation (hg : Disk.trace f) (hv : Update f F V V) (ha : Inexact f F A T δ)
    (hm : 0 ≤ M) (h : ∀ p ∈ box 0 4 4, |A 0 p-V p| ≤ M) (n : ℕ) :
    (∀ p ∈ box 0 4 4, |A n p-V p| ≤ radius M δ n) ∧
    (∀ p ∈ closedDisk, |T n p-diskField f V p| ≤ radius M δ n+δ n) := by
  have hs : ∀ k, ∀ p ∈ box 0 4 4, |A k p-V p| ≤ radius M δ k := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      obtain ⟨_,_,_,_,hα,hμ,_,hν,hb,hd,hw⟩ := ha.2.2 k
      intro p hp
      exact (inexact_step hg (ha.1 k) hv (radius_nonneg hm ha.2.1 k) ih hα hμ hν hd hw p hp).trans
        (add_le_add le_rfl hb)
  refine ⟨hs n,?_⟩
  obtain ⟨α,μ,β,ν,_,hμ,hβ,hν,hb,hd,_⟩ := ha.2.2 n
  intro p hp
  have h1 := disk_global hg (ha.1 n) (next_valid hv) (radius_nonneg hm ha.2.1 n) (hs n) hμ hd p hp
  unfold allowance at hb
  linarith only [h1,hb,hβ,hν]

theorem inexact_uniform (hg : Disk.trace f) (hv : Update f F V V)
    (ha : Inexact f F A T δ) (hl : Tendsto δ atTop (𝓝 0)) :
    TendstoUniformlyOn A V atTop (box 0 4 4) ∧
    TendstoUniformlyOn T (diskField f V) atTop closedDisk := by
  obtain ⟨M,hm,h⟩ := distance_bound (ha.1 0) (next_valid hv)
  have hr := radius_limit hm ha.2.1 hl
  have hs := hr.add hl
  rw [zero_add] at hs
  constructor
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    filter_upwards [hr.eventually (gt_mem_nhds he)] with n hn p hp
    rw [dist_comm,Real.dist_eq]
    exact ((propagation hg hv ha hm h n).1 p hp).trans_lt hn
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    filter_upwards [hs.eventually (gt_mem_nhds he)] with n hn p hp
    rw [dist_comm,Real.dist_eq]
    exact ((propagation hg hv ha hm h n).2 p hp).trans_lt hn

end DDM.DiskSquare

namespace DDM.LearnedRobin
variable {a b d j e ρ σ s t : ℝ}

def mix (a d j : ℝ) := a*d + (1-a)*j
def split (a d j : ℝ) := (a*d)^2 + ((1-a)*j)^2
def det (a b : ℝ) := a*(1-b) + b*(1-a)
def Margin (e a : ℝ) := e ≤ a ∧ a ≤ 1-e

theorem cross (a d j : ℝ) :
    mix a d j ^ 2 - split a d j = 2*a*(1-a)*d*j := by
  unfold mix split
  ring

theorem cancellation :
    mix (1/2) 1 (-1) = 0 ∧ split (1/2) 1 (-1) = 1/2 := by
  norm_num [mix, split]

theorem pair_gap (a b d j : ℝ) :
    mix a d j ^ 2 + mix b (-d) j ^ 2 - (split a d j + split b (-d) j) =
      2*(a-b)*(1-a-b)*d*j := by
  linear_combination cross a d j + cross b (-d) j

theorem pair_iff (a b : ℝ) :
    (∀ d j, mix a d j ^ 2 + mix b (-d) j ^ 2 = split a d j + split b (-d) j) ↔
      a = b ∨ a + b = 1 := by
  constructor
  · intro h
    have hz := (pair_gap a b 1 1).symm.trans (sub_eq_zero.mpr (h 1 1))
    rw [mul_one, mul_one, mul_eq_zero] at hz
    rcases hz with h1 | h2
    · exact .inl (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num)))
    · exact .inr (by linarith)
  · intro h d j
    apply sub_eq_zero.mp
    rw [pair_gap]
    rcases h with he | he
    · simp [he]
    · simp [show 1-a-b = 0 by linarith]

theorem det_margin (ha : Margin e a) (hb : Margin e b) :
    2*e*(1-e) ≤ det a b := by
  unfold det
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.2),
    mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr ha.2)]

theorem invertible (he : 0 < e) (ha : Margin e a) (hb : Margin e b) : 0 < det a b :=
  lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) he)
    (he.trans_le (ha.1.trans ha.2))) (det_margin ha hb)

theorem recover_trace (a b d j : ℝ) :
    (1-b)*mix a d j - (1-a)*mix b (-d) j = det a b*d := by
  unfold mix det
  ring

theorem recover_flux (a b d j : ℝ) :
    b*mix a d j + a*mix b (-d) j = det a b*j := by
  unfold mix det
  ring

theorem zero_iff (h : det a b ≠ 0) :
    mix a d j = 0 ∧ mix b (-d) j = 0 ↔ d = 0 ∧ j = 0 := by
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · apply (mul_eq_zero.mp (show det a b*d = 0 by
        rw [← recover_trace, h1, h2]; ring)).resolve_left h
    · apply (mul_eq_zero.mp (show det a b*j = 0 by
        rw [← recover_flux, h1, h2]; ring)).resolve_left h
  · rintro ⟨rfl,rfl⟩
    simp [mix]

theorem positive_singular :
    det 2 (2/3) = 0 ∧ mix 2 1 2 = 0 ∧ mix (2/3) (-1) 2 = 0 := by
  norm_num [mix,det]

theorem trace_bound (he : 0 < e) (ha : Margin e a) (hb : Margin e b)
    (h₁ : |mix a d j| ≤ ρ) (h₂ : |mix b (-d) j| ≤ ρ) : |d| ≤ ρ/e := by
  have hA : 0 < 1-a := by linarith [ha.2]
  have hB : 0 < 1-b := by linarith [hb.2]
  have hE : e*((1-b)+(1-a)) ≤ det a b := by
    unfold det
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ha.1 hB.le)
      (mul_le_mul_of_nonneg_right hb.1 hA.le)
  apply (le_div_iff₀ he).mpr
  apply le_of_mul_le_mul_left _ (add_pos hB hA)
  calc
    _ = e*((1-b)+(1-a))*|d| := by ring
    _ ≤ det a b*|d| := mul_le_mul_of_nonneg_right hE (abs_nonneg _)
    _ = |(1-b)*mix a d j - (1-a)*mix b (-d) j| := by
      rw [recover_trace, abs_mul, abs_of_pos (invertible he ha hb)]
    _ ≤ _ := by
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, abs_of_pos hB, abs_of_pos hA, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ hB.le) (mul_le_mul_of_nonneg_left h₂ hA.le)

theorem flux_bound (he : 0 < e) (ha : Margin e a) (hb : Margin e b)
    (h₁ : |mix a d j| ≤ ρ) (h₂ : |mix b (-d) j| ≤ ρ) : |j| ≤ ρ/e := by
  have hA := he.trans_le ha.1
  have hB := he.trans_le hb.1
  have hE : e*(b+a) ≤ det a b := by
    unfold det
    nlinarith only [mul_le_mul_of_nonneg_left ha.2 hB.le,
      mul_le_mul_of_nonneg_left hb.2 hA.le]
  apply (le_div_iff₀ he).mpr
  apply le_of_mul_le_mul_left _ (add_pos hB hA)
  calc
    _ = e*(b+a)*|j| := by ring
    _ ≤ det a b*|j| := mul_le_mul_of_nonneg_right hE (abs_nonneg _)
    _ = |b*mix a d j + a*mix b (-d) j| := by
      rw [recover_flux, abs_mul, abs_of_pos (invertible he ha hb)]
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_pos hB, abs_of_pos hA, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ hB.le) (mul_le_mul_of_nonneg_left h₂ hA.le)

theorem sharp_trace (he : 0 < e) (d : ℝ) :
    |mix e d 0|/e = |d| ∧ |mix e (-d) 0|/e = |d| := by
  simp [mix, abs_mul, abs_of_pos he, mul_div_cancel_left₀ _ he.ne']

def lag (a u q v p : ℝ) := mix a (u-v) (q+p)
def drift (a v p oldV oldP : ℝ) := mix a (oldV-v) (p-oldP)

theorem correct (a u q v p oldV oldP : ℝ) :
    lag a u q v p = lag a u q oldV oldP + drift a v p oldV oldP := by
  unfold lag drift mix
  ring

theorem correct_bound {u q v p oldV oldP : ℝ}
    (hl : |lag a u q oldV oldP| ≤ ρ) (hc : |drift a v p oldV oldP| ≤ σ) :
    |lag a u q v p| ≤ ρ + σ := by
  rw [correct a u q v p oldV oldP]
  exact (abs_add_le _ _).trans (add_le_add hl hc)

theorem lagged_bound {u q v p oldU oldQ oldV oldP : ℝ} (he : 0 < e)
    (ha : Margin e a) (hb : Margin e b)
    (l₁ : |lag a u q oldV oldP| ≤ ρ) (l₂ : |lag b v p oldU oldQ| ≤ ρ)
    (c₁ : |drift a v p oldV oldP| ≤ σ) (c₂ : |drift b u q oldU oldQ| ≤ σ) :
    max |u-v| |q+p| ≤ (ρ+σ)/e := by
  have h₁ := correct_bound l₁ c₁
  have h₂ : |mix b (-(u-v)) (q+p)| ≤ ρ+σ := by
    rw [neg_sub, add_comm q p]
    exact correct_bound l₂ c₂
  exact max_le (trace_bound he ha hb h₁ h₂) (flux_bound he ha hb h₁ h₂)

theorem stale_zero :
    lag (1/2) 1 1 2 0 = 0 ∧ lag (1/2) 0 0 1 1 = 0 ∧
      lag (1/2) 1 1 0 0 = 1 := by
  norm_num [lag,mix]

def optimum (d j : ℝ) := j^2/(d^2+j^2)

theorem completion (a d j : ℝ) :
    (d^2+j^2)*split a d j = d^2*j^2 + (a*(d^2+j^2)-j^2)^2 := by
  unfold split
  ring

theorem minimizer (h : 0 < d^2+j^2) (a : ℝ) :
    split (optimum d j) d j ≤ split a d j ∧
    (split (optimum d j) d j = split a d j ↔ a = optimum d j) := by
  have hd : (d^2+j^2)*split (optimum d j) d j = d^2*j^2 := by
    rw [completion, optimum, div_mul_cancel₀ _ h.ne', sub_self, zero_pow (by decide : 2 ≠ 0),
      add_zero]
  constructor
  · apply le_of_mul_le_mul_left _ h
    rw [hd, completion]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · constructor
    · intro he
      rw [he, completion] at hd
      apply (eq_div_iff h.ne').mpr
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hd] :
        (a*(d^2+j^2)-j^2)^2 = 0))
    · rintro rfl
      rfl

theorem collapse :
    Tendsto (fun n : ℕ => split (1/((n:ℝ)+2)) 1 0) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  simpa [split] using h.pow 2

theorem split_margin (he : 0 < e) (ha : Margin e a) (d j : ℝ) :
    e^2*(d^2+j^2) ≤ split a d j := by
  rw [split, mul_pow, mul_pow, mul_add]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le ha.1 2) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le (by linarith [ha.2]) 2)
      (sq_nonneg _)

end DDM.LearnedRobin

namespace DDM.InterfaceCheck
open DDM.Poisson DDM.LearnedRobin
variable {f u v w : ℝ → ℝ} {L R a b e ρ σ : ℝ}

def line (c m x : ℝ) := c + x*m

theorem linear_deriv (c m : ℝ) : deriv (line c m) = fun _ => m := by
  funext x
  have h := ((hasDerivAt_id' x).mul_const m).const_add c
  rw [one_mul] at h
  exact h.deriv

theorem linear_solve (c m l r : ℝ) : Solves (fun _ => 0) l r (line c m) := by
  intro x _
  constructor
  · unfold line
    fun_prop
  · rw [linear_deriv]
    exact hasDerivAt_const _ _

def jump (u v : ℝ → ℝ) := u 0 - v 0
def flux (u v : ℝ → ℝ) := deriv u 0 - deriv v 0

theorem tent :
    ∃ u v w, Solves (fun _ => 0) (-1) 0 u ∧ Solves (fun _ => 0) 0 1 v ∧
      Solves (fun _ => 0) (-1) 1 w ∧ u (-1) = w (-1) ∧ v 1 = w 1 ∧
      w (-1) = 0 ∧ w 1 = 0 ∧ jump u v = 0 ∧
      deriv (deriv u) 0 = deriv (deriv v) 0 ∧ flux u v = 2 ∧ |u 0 - w 0| = 1 := by
  refine ⟨line 1 1, line 1 (-1), line 0 0, linear_solve _ _ _ _, linear_solve _ _ _ _,
    linear_solve _ _ _ _, ?_⟩
  unfold jump flux
  rw [linear_deriv, linear_deriv]
  norm_num [line]

def Pair (f u v w : ℝ → ℝ) (L R : ℝ) :=
  Solves f (-L) 0 u ∧ Solves f 0 R v ∧ Solves f (-L) R w ∧
  u (-L) = w (-L) ∧ v R = w R

theorem slopes (hl : 0 < L) (hr : 0 < R) (hp : Pair f u v w L R) :
    flux u v = (u 0-w 0)/L + (v 0-w 0)/R := by
  have hi := neg_neg_of_pos hl
  obtain ⟨hu,hv,hw,h1,h2⟩ := hp
  have hx := slope_gap hi hu (restrict hw le_rfl hr.le) (right_mem_Icc.mpr hi.le)
  have hy := slope_gap hr hv (restrict hw hi.le le_rfl) (left_mem_Icc.mpr hr.le)
  rw [h1, sub_self, sub_zero, zero_sub, neg_neg] at hx
  rw [h2, sub_self, zero_sub, sub_zero, neg_div] at hy
  unfold flux
  linarith only [hx,hy]

theorem recover (hl : 0 < L) (hr : 0 < R) (hp : Pair f u v w L R) :
    u 0-w 0 = L*(jump u v + R*flux u v)/(L+R) ∧
    v 0-w 0 = R*(L*flux u v - jump u v)/(L+R) := by
  rw [slopes hl hr hp, jump]
  have h := add_pos hl hr
  constructor <;> field_simp <;> ring

theorem full_field (hp : Pair f u v w 1 1)
    (hj : max |jump u v| |flux u v| ≤ ρ) :
    (∀ x ∈ Icc (-1:ℝ) 0, |u x-w x| ≤ ρ) ∧
    (∀ x ∈ Icc (0:ℝ) 1, |v x-w x| ≤ ρ) := by
  have h := recover zero_lt_one zero_lt_one hp
  have h0 := abs_le.mp ((max_le_iff.mp hj).1)
  have h1 := abs_le.mp ((max_le_iff.mp hj).2)
  have h2 : |u 0-w 0| ≤ ρ := abs_le.mpr (by constructor <;> linarith)
  have h3 : |v 0-w 0| ≤ ρ := abs_le.mpr (by constructor <;> linarith)
  obtain ⟨hu,hv,hw,ha,hb⟩ := hp
  constructor
  · intro x hx
    have hi : |x+1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])
    rw [interpolation (by norm_num : (-1:ℝ) < 0) hu (restrict hw le_rfl zero_le_one) hx, ha]
    ring_nf
    have he : |(x+1)*(u 0-w 0)| ≤ ρ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans h2
    convert he using 2
    ring
  · intro x hx
    have hi : |1-x| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])
    rw [interpolation zero_lt_one hv (restrict hw (by norm_num) le_rfl) hx, hb]
    have he : |(1-x)*(v 0-w 0)| ≤ ρ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans h3
    convert he using 2
    ring

theorem stop {oldU oldQ oldV oldP : ℝ} (hp : Pair f u v w 1 1) (he : 0 < e)
    (ha : Margin e a) (hb : Margin e b)
    (l₁ : |lag a (u 0) (deriv u 0) oldV oldP| ≤ ρ)
    (l₂ : |lag b (v 0) (-deriv v 0) oldU oldQ| ≤ ρ)
    (c₁ : |drift a (v 0) (-deriv v 0) oldV oldP| ≤ σ)
    (c₂ : |drift b (u 0) (deriv u 0) oldU oldQ| ≤ σ) :
    (∀ x ∈ Icc (-1:ℝ) 0, |u x-w x| ≤ (ρ+σ)/e) ∧
    (∀ x ∈ Icc (0:ℝ) 1, |v x-w x| ≤ (ρ+σ)/e) := by
  apply full_field hp
  simpa only [flux,jump,sub_eq_add_neg] using lagged_bound he ha hb l₁ l₂ c₁ c₂

end DDM.InterfaceCheck

namespace DDM.PoissonCertificate
open DDM.Poisson DDM.InterfaceCheck DDM.LearnedRobin
variable {l r x y η h C : ℝ} {g p f u v w : ℝ → ℝ}

def Supports (g p : ℝ → ℝ) (l r : ℝ) := ∀ x ∈ Icc l r, ∀ y ∈ Icc l r,
    (y-x)*p x ≤ g y-g x

theorem secant (hg : ∀ x ∈ Icc l r, HasDerivAt g (p x) x)
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hlt : x < y) :
    ∃ c ∈ Ioo x y, g y-g x = (y-x)*p c := by
  have hd : ∀ t ∈ Icc x y, HasDerivAt g (p t) t :=
    fun t ht => hg t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope g p hlt
    (fun _ ht => (hd _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => hd _ ⟨ht.1.le,ht.2.le⟩)
  exact ⟨z,hz,by rw [he, mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]⟩

theorem increasing (hp : ∀ t ∈ Icc l r, DifferentiableAt ℝ p t ∧ 0 ≤ deriv p t) :
    MonotoneOn p (Icc l r) := by
  intro x hx y hy h
  rcases h.eq_or_lt with rfl|hlt
  · exact le_rfl
  obtain ⟨c,hc,he⟩ := secant (fun t ht => (hp t ht).1.hasDerivAt) hx hy hlt
  have hi : c ∈ Icc l r := ⟨hx.1.trans hc.1.le,hc.2.le.trans hy.2⟩
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr hlt.le) (hp c hi).2 :
    0 ≤ p y - p x)

theorem support (hg : ∀ x ∈ Icc l r, HasDerivAt g (p x) x)
    (hp : ∀ x ∈ Icc l r, DifferentiableAt ℝ p x ∧ 0 ≤ deriv p x) :
    Supports g p l r := by
  intro x hx y hy
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨c,hc,he⟩ := secant hg hx hy h
    have hi : c ∈ Icc l r := ⟨hx.1.trans hc.1.le,hc.2.le.trans hy.2⟩
    rw [he]
    exact mul_le_mul_of_nonneg_left (increasing hp hx hi hc.1.le) (sub_nonneg.mpr h.le)
  · simp
  · obtain ⟨c,hc,he⟩ := secant hg hy hx h
    have hi : c ∈ Icc l r := ⟨hy.1.trans hc.1.le,hc.2.le.trans hx.2⟩
    have hu := mul_le_mul_of_nonneg_left (increasing hp hi hx hc.2.le) (sub_nonneg.mpr h.le)
    linarith only [hu,he]

theorem endpoints (hg : Supports g p l r) (h1 : g l ≤ C) (h2 : g r ≤ C)
    (hx : x ∈ Icc l r) : g x ≤ C := by
  have ha := hx.1.trans hx.2
  rcases le_total 0 (p x) with h|h
  · have he := hg x hx r (right_mem_Icc.mpr ha)
    linarith only [he,h2,mul_nonneg (sub_nonneg.mpr hx.2) h]
  · have he := hg x hx l (left_mem_Icc.mpr ha)
    linarith only [he,h1,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.1) h]

def Defect (f u : ℝ → ℝ) (l r η : ℝ) :=
  ∀ x ∈ Icc l r, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
    |deriv (deriv u) x - f x| ≤ η

def cap (h η : ℝ) (u w : ℝ → ℝ) (x : ℝ) := h*(u x-w x)+η*(x*x)/2

def slope (h η : ℝ) (u w : ℝ → ℝ) (x : ℝ) := h*(deriv u x-deriv w x)+η*x

theorem cap_support (hu : Defect f u l r η) (hw : Solves f l r w)
    (hh : |h| = 1) : Supports (cap h η u w) (slope h η u w) l r := by
  apply support
  · intro x hx
    have ha := (((hu x hx).1.hasDerivAt.sub (hw x hx).1.hasDerivAt).const_mul h).add
      ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul η).div_const 2)
    convert ha using 1
    · rfl
    unfold slope
    ring
  · intro x hx
    have ha := (((hu x hx).2.1.hasDerivAt.sub (hw x hx).2).const_mul h).add
      ((hasDerivAt_id' x).const_mul η)
    refine ⟨ha.differentiableAt, ?_⟩
    have he : deriv (slope h η u w) x =
        h*(deriv (deriv u) x - f x)+η*1 := ha.deriv
    have hm : |h*(deriv (deriv u) x-f x)| ≤ η := by
      rw [abs_mul, hh, one_mul]
      exact (hu x hx).2.2
    rw [he]
    linarith [(abs_le.mp hm).1]

def Candidate (f u v w : ℝ → ℝ) (η : ℝ) :=
  Defect f u (-1) 0 η ∧ Defect f v 0 1 η ∧ Solves f (-1) 1 w ∧
  u (-1) = w (-1) ∧ v 1 = w 1

def budget (u v : ℝ → ℝ) (η x : ℝ) := (|jump u v| + |flux u v| + η*(1-x^2))/2

theorem signed (hp : Candidate f u v w η) (hh : |h| = 1) :
    (∀ x ∈ Icc (-1:ℝ) 0, h*(u x-w x) ≤ budget u v η x) ∧
    (∀ x ∈ Icc (0:ℝ) 1, h*(v x-w x) ≤ budget u v η x) := by
  obtain ⟨hu,hv,hw,hl,hr⟩ := hp
  have hL := cap_support hu (restrict hw le_rfl zero_le_one) hh
  have hR := cap_support hv (restrict hw (by norm_num) le_rfl) hh
  have h1 := hL 0 (by norm_num) (-1) (by norm_num)
  have h2 := hR 0 (by norm_num) 1 (by norm_num)
  have h3 : |h*jump u v| = |jump u v| := by rw [abs_mul, hh, one_mul]
  have h4 : h*flux u v ≤ |flux u v| := by
    exact (le_abs_self _).trans (by rw [abs_mul, hh, one_mul])
  have h5 := abs_le.mp h3.le
  let B := (|jump u v|+|flux u v|+η)/2
  have he : cap h η u w 0 ≤ B ∧ cap h η v w 0 ≤ B := by
    unfold cap slope at h1 h2
    unfold B cap
    unfold jump at h5 ⊢
    unfold flux at h4 ⊢
    rw [hl] at h1
    rw [hr] at h2
    constructor <;> linarith only [h1,h2,h4,h5]
  have h6 : η/2 ≤ B := by unfold B; linarith [abs_nonneg (jump u v),abs_nonneg (flux u v)]
  have h7 : cap h η u w (-1) ≤ B := by simpa [cap,hl] using h6
  have h8 : cap h η v w 1 ≤ B := by simpa [cap,hr] using h6
  constructor
  · intro x hx
    have ht := endpoints hL h7 he.1 hx
    unfold cap B at ht
    unfold budget
    linarith only [ht]
  · intro x hx
    have ht := endpoints hR he.2 h8 hx
    unfold cap B at ht
    unfold budget
    linarith only [ht]

theorem pointwise (hp : Candidate f u v w η) :
    (∀ x ∈ Icc (-1:ℝ) 0, |u x-w x| ≤ budget u v η x) ∧
    (∀ x ∈ Icc (0:ℝ) 1, |v x-w x| ≤ budget u v η x) := by
  have ha := signed hp (show |(1:ℝ)| = 1 by norm_num)
  have hb := signed hp (show |(-1:ℝ)| = 1 by norm_num)
  constructor
  · intro x hx
    exact abs_le.mpr (by constructor <;> linarith only [ha.1 x hx, hb.1 x hx])
  · intro x hx
    exact abs_le.mpr (by constructor <;> linarith only [ha.2 x hx, hb.2 x hx])

theorem certificate {a b e ρ σ oldU oldQ oldV oldP : ℝ} (hp : Candidate f u v w η)
    (he : 0 < e) (ha : Margin e a) (hb : Margin e b)
    (l₁ : |lag a (u 0) (deriv u 0) oldV oldP| ≤ ρ)
    (l₂ : |lag b (v 0) (-deriv v 0) oldU oldQ| ≤ ρ)
    (c₁ : |drift a (v 0) (-deriv v 0) oldV oldP| ≤ σ)
    (c₂ : |drift b (u 0) (deriv u 0) oldU oldQ| ≤ σ) :
    (∀ x ∈ Icc (-1:ℝ) 0, |u x-w x| ≤ (ρ+σ)/e + η*(1-x^2)/2) ∧
    (∀ x ∈ Icc (0:ℝ) 1, |v x-w x| ≤ (ρ+σ)/e + η*(1-x^2)/2) := by
  have h : max |jump u v| |flux u v| ≤ (ρ+σ)/e := by
    simpa only [flux,jump,sub_eq_add_neg] using lagged_bound he ha hb l₁ l₂ c₁ c₂
  have hm : ∀ x, budget u v η x ≤ (ρ+σ)/e + η*(1-x^2)/2 := by
    intro x
    unfold budget
    linarith only [max_le_iff.mp h]
  exact ⟨fun x hx => ((pointwise hp).1 x hx).trans (hm x),
    fun x hx => ((pointwise hp).2 x hx).trans (hm x)⟩

def parabola (η x : ℝ) := η*(1-x*x)/2

theorem parabola_deriv (η x : ℝ) : HasDerivAt (parabola η) (-η*x) x := by
  have h := ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_sub 1).const_mul η).div_const 2
  convert h using 1
  · rfl
  ring

theorem saturates (hη : 0 ≤ η) :
    Candidate (fun _ => 0) (parabola η) (parabola η) (fun _ => 0) η ∧
    jump (parabola η) (parabola η) = 0 ∧ flux (parabola η) (parabola η) = 0 ∧
    ∀ x ∈ Icc (-1:ℝ) 1, |parabola η x| = budget (parabola η) (parabola η) η x := by
  have hd : deriv (parabola η) = fun x => -η*x :=
    funext fun x => (parabola_deriv η x).deriv
  have hu : ∀ l r, Defect (fun _ => 0) (parabola η) l r η := by
    intro l r x _
    refine ⟨(parabola_deriv η x).differentiableAt, ?_⟩
    rw [hd]
    have h := (hasDerivAt_id' x).const_mul (-η)
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.deriv, mul_one, sub_zero, abs_neg, abs_of_nonneg hη]
  have hw : Solves (fun _ => 0) (-1) 1 (fun _ => 0) := by
    intro x _
    simp only [deriv_const']
    exact ⟨differentiableAt_const _, hasDerivAt_const _ _⟩
  refine ⟨⟨hu _ _,hu _ _,hw,by norm_num [parabola],by norm_num [parabola]⟩,
    sub_self _,sub_self _,?_⟩
  intro x hx
  have hm : 0 ≤ 1-x*x := by nlinarith [hx.1,hx.2]
  rw [abs_of_nonneg (show 0 ≤ parabola η x from div_nonneg (mul_nonneg hη hm) (by norm_num))]
  simp [budget, jump, flux, parabola, pow_two]

def residual (f u : ℝ → ℝ) (x : ℝ) := deriv (deriv u) x - f x

def Sampled (f u : ℝ → ℝ) (l r : ℝ) (S : Finset ℝ) (M K δ : ℝ) :=
  (∀ x ∈ Icc l r, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x) ∧
  (∀ x ∈ Icc l r, ∃ y ∈ S, y ∈ Icc l r ∧ |x-y| ≤ δ) ∧
  (∀ x ∈ Icc l r, ∀ y ∈ Icc l r,
    |residual f u x - residual f u y| ≤ K*|x-y|) ∧
  (∑ y ∈ S, (residual f u y)^2) ≤ M^2

theorem from_samples {S : Finset ℝ} {M K δ : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hs : Sampled f u l r S M K δ) : Defect f u l r (M+K*δ) := by
  intro x hx
  obtain ⟨y,hy,hi,he⟩ := hs.2.1 x hx
  have hsq : (residual f u y)^2 ≤ M^2 :=
    (Finset.single_le_sum (f := fun t => (residual f u t)^2)
      (fun t _ => sq_nonneg _) hy).trans hs.2.2.2
  have hm : |residual f u y| ≤ M := by nlinarith [sq_abs (residual f u y)]
  have hq := (hs.2.2.1 x hx y hi).trans (mul_le_mul_of_nonneg_left he hK)
  refine ⟨(hs.1 x hx).1, (hs.1 x hx).2, ?_⟩
  change |residual f u x| ≤ M+K*δ
  calc
    _ = |residual f u y + (residual f u x-residual f u y)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hm hq)

end DDM.PoissonCertificate

namespace DDM.ParallelRobin
open DDM.LearnedRobin
variable {a b s t x y : ℝ}

def den (a s : ℝ) := a + (1-a)*s
def num (a t : ℝ) := a - (1-a)*t
def gain (a s t : ℝ) := num a t / den a s

theorem den_pos (ha : a ∈ Ioo (0:ℝ) 1) (hs : 0 < s) : 0 < den a s :=
  add_pos ha.1 (mul_pos (sub_pos.mpr ha.2) hs)

theorem update_iff (ha : a ∈ Ioo (0:ℝ) 1) (hs : 0 < s) :
    lag a x (s*x) y (t*y) = 0 ↔ x = gain a s t*y := by
  rw [gain, div_mul_eq_mul_div, eq_div_iff (den_pos ha hs).ne']
  unfold lag mix num den
  constructor <;> intro h <;> linarith only [h]

theorem own_ratio (ha : a ∈ Ioo (0:ℝ) 1) (hs : 0 < s) :
    |num a s / den a s| < 1 := by
  rw [abs_div, abs_of_pos (den_pos ha hs), div_lt_one (den_pos ha hs), abs_lt]
  unfold num den
  constructor <;> linarith [ha.1, mul_pos (sub_pos.mpr ha.2) hs]

theorem common (ha : a ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (ht : 0 < t) :
    |gain a s t * gain a t s| < 1 := by
  rw [show gain a s t * gain a t s = num a s / den a s * (num a t / den a t) by
    unfold gain; rw [div_mul_div_comm, div_mul_div_comm, mul_comm (num a t)], abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (own_ratio ha ht).le).trans_lt (own_ratio ha hs)

def tuned (s : ℝ) := s/(1+s)

theorem admissible (hs : 0 < s) : tuned s ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos hs (by linarith), (div_lt_one (by linarith : 0 < 1+s)).mpr (by linarith)⟩

theorem transparent (ht : 0 < t) (s : ℝ) : gain (tuned t) s t = 0 := by
  have hp : 0 < 1+t := by linarith
  have hz : num (tuned t) t = 0 := by
    unfold num tuned
    field_simp
    ring
  rw [gain, hz, zero_div]

def orbit (s t : ℝ) (A B : ℕ → ℝ) (x y : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x,y)
  | n+1 => (gain (A n) s t * (orbit s t A B x y n).2,
             gain (B n) t s * (orbit s t A B x y n).1)

def cross (s t : ℝ) (A B : ℕ → ℝ) (n : ℕ) := gain (A (n+1)) s t * gain (B n) t s

variable {A B : ℕ → ℝ} {q : ℝ}

theorem exact_exchange (hs : 0 < s) (ht : 0 < t)
    (hA : ∀ n, A n ∈ Ioo (0:ℝ) 1) (hB : ∀ n, B n ∈ Ioo (0:ℝ) 1)
    (x y : ℝ) (n : ℕ) :
    let u := orbit s t A B x y n
    let v := orbit s t A B x y (n+1)
    lag (A n) v.1 (s*v.1) u.2 (t*u.2) = 0 ∧
    lag (B n) v.2 (t*v.2) u.1 (s*u.1) = 0 := by
  exact ⟨(update_iff (hA n) hs).mpr rfl, (update_iff (hB n) ht).mpr rfl⟩

theorem stride (s t : ℝ) (A B : ℕ → ℝ) (x y : ℝ) (n : ℕ) :
    orbit s t A B x y (n+2) =
      (cross s t A B n * (orbit s t A B x y n).1,
       cross t s B A n * (orbit s t A B x y n).2) := by
  simp only [orbit, cross, mul_assoc]

def size (p : ℝ × ℝ) := max |p.1| |p.2|

theorem scale {u v : ℝ} (hu : |u| ≤ q) (hv : |v| ≤ q) (p : ℝ × ℝ) :
    size (u*p.1, v*p.2) ≤ q * size p := by
  have hq := (abs_nonneg _).trans hu
  simp only [size, abs_mul]
  exact max_le (mul_le_mul hu (le_max_left ..) (abs_nonneg _) hq)
    (mul_le_mul hv (le_max_right ..) (abs_nonneg _) hq)

theorem uniform_stride (ha : ∀ n, |cross s t A B n| ≤ q)
    (hb : ∀ n, |cross t s B A n| ≤ q) (x y : ℝ) (m k : ℕ) :
    size (orbit s t A B x y (m+2*k)) ≤ q^k * size (orbit s t A B x y m) := by
  have hq := (abs_nonneg _).trans (ha 0)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m+2*(k+1) = m+2*k+2 by omega, stride, pow_succ', mul_assoc]
    exact (scale (ha _) (hb _) _).trans (mul_le_mul_of_nonneg_left ih hq)

theorem size_nonneg (u : ℝ × ℝ) : 0 ≤ size u :=
  (abs_nonneg _).trans (le_max_left ..)

theorem convergence (ha : ∀ n, |cross s t A B n| ≤ q)
    (hb : ∀ n, |cross t s B A n| ≤ q) (hq : q < 1) (x y : ℝ) :
    Tendsto (fun n => size (orbit s t A B x y n)) atTop (𝓝 0) := by
  let z := orbit s t A B x y
  let C := max (size (z 0)) (size (z 1))
  have hp := (abs_nonneg _).trans (ha 0)
  have hd : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    exact (eventually_ge_atTop (2*b)).mono (by intro n hn; omega)
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hp hq).comp hd).mul_const C
  rw [zero_mul] at ht
  apply squeeze_zero (fun _ => size_nonneg _) _ ht
  intro n
  have he : size (z (n%2)) ≤ C := by
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h|h
    · rw [h]; exact le_max_left ..
    · rw [h]; exact le_max_right ..
  have h := (uniform_stride ha hb x y (n%2) (n/2)).trans
    (mul_le_mul_of_nonneg_left he (pow_nonneg hp _))
  rw [Nat.mod_add_div] at h
  exact h

theorem frozen (ha : a ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    Tendsto (fun n => size (orbit s t (fun _ => a) (fun _ => a) x y n)) atTop (𝓝 0) := by
  apply convergence _ _ (common ha hs ht)
  · intro n; exact le_rfl
  · intro n; simp only [cross, mul_comm (gain a t s), le_refl]

theorem law (h : ∀ n, cross s t A B (2*n) = q) (x y : ℝ) (k : ℕ) :
    (orbit s t A B x y (2*k)).1 = q^k*x := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, stride]
    simp only [h, ih, pow_succ', mul_assoc]

theorem criterion (a b s t : ℝ) :
    (∀ x y : ℝ,
      Tendsto (fun n => size (orbit s t (fun _ => a) (fun _ => b) x y n)) atTop (𝓝 0))
        ↔ |gain a s t * gain b t s| < 1 := by
  constructor
  · intro hall
    by_contra! h
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((hall 1 0).eventually (gt_mem_nhds zero_lt_one))
    have h1 := hN (2*N) (by omega)
    have h2 := lt_of_le_of_lt (le_max_left _ _) h1
    change |(orbit s t (fun _ => a) (fun _ => b) 1 0 (2*N)).1| < 1 at h2
    rw [law (q := gain a s t * gain b t s) (fun _ => rfl), mul_one, abs_pow] at h2
    exact (not_lt.mpr (one_le_pow₀ h)) h2
  · intro h x y
    apply convergence _ _ h
    · intro n; exact le_rfl
    · intro n; simp only [cross, mul_comm (gain b t s), le_refl]

def change (n : ℕ) : ℝ := if n%2 = 0 then 9/10 else 1/10

theorem healthy (n : ℕ) : change n ∈ Ioo (0:ℝ) 1 := by
  unfold change
  split <;> norm_num

theorem stable_when_frozen (n : ℕ) (x y : ℝ) :
    Tendsto (fun k => size (orbit 1 10 (fun _ => change n) (fun _ => change n) x y k))
      atTop (𝓝 0) :=
  frozen (healthy n) one_pos (by norm_num) x y

theorem resonance (n : ℕ) : cross 1 10 change change (2*n) = -356/95 := by
  have h : (2*n+1)%2 ≠ 0 := by omega
  norm_num [cross, gain, num, den, change, h, show 2*n%2 = 0 by omega]

theorem grows (h : ∀ n, cross s t A B (2*n) = -356/95) :
    Tendsto (fun k => |(orbit s t A B 1 0 (2*k)).1|) atTop atTop := by
  simp only [law h, mul_one, abs_pow]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem unstable :
    Tendsto (fun k => |(orbit 1 10 (fun _ => 1/10) (fun _ => 9/10) 1 0 (2*k)).1|)
      atTop atTop :=
  grows (fun _ => by norm_num [cross, gain, num, den])

theorem switching :
    Tendsto (fun k => |(orbit 1 10 change change 1 0 (2*k)).1|) atTop atTop :=
  grows resonance

end DDM.ParallelRobin

namespace DDM.ParallelRobin
variable {l r s t a b e : ℝ}

def Band (l r : ℝ) : Prop := 0 < l ∧ l ≤ r ∧ r < 1

def peak (s t l r : ℝ) := max |gain l s t| |gain r s t|

theorem contained (h : Band l r) (ha : a ∈ Icc l r) :
    a ∈ Ioo (0:ℝ) 1 := ⟨h.1.trans_le ha.1,ha.2.trans_lt h.2.2⟩

theorem ordered (hs : 0 < s) (ht : 0 < t) (ha : a ∈ Ioo (0:ℝ) 1)
    (hb : b ∈ Ioo (0:ℝ) 1) (hle : a ≤ b) : gain a s t ≤ gain b s t := by
  rw [gain,gain,div_le_div_iff₀ (den_pos ha hs) (den_pos hb hs)]
  unfold num den
  linarith only [mul_nonneg (sub_nonneg.mpr hle) (add_pos hs ht).le]

theorem ceiling (hs : 0 < s) (ht : 0 < t) (h : Band l r) (ha : a ∈ Icc l r) :
    |gain a s t| ≤ peak s t l r := by
  have hx := ordered hs ht (contained h (left_mem_Icc.mpr h.2.1)) (contained h ha) ha.1
  have hy := ordered hs ht (contained h ha) (contained h (right_mem_Icc.mpr h.2.1)) ha.2
  apply abs_le.mpr
  exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hx),
    hy.trans ((le_abs_self _).trans (le_max_right _ _))⟩

theorem maximizer (h : Band l r) (s t : ℝ) :
    ∃ a ∈ Icc l r, |gain a s t| = peak s t l r := by
  rcases le_total |gain l s t| |gain r s t| with hv | hv
  · exact ⟨r,right_mem_Icc.mpr h.2.1,(max_eq_right hv).symm⟩
  · exact ⟨l,left_mem_Icc.mpr h.2.1,(max_eq_left hv).symm⟩

def Independent (s t l r : ℝ) : Prop :=
  ∀ A B : ℕ → ℝ, (∀ n, A n ∈ Icc l r) → (∀ n, B n ∈ Icc l r) →
    ∀ x y, Tendsto (fun n => size (orbit s t A B x y n)) atTop (𝓝 0)

def Shared (s t l r : ℝ) : Prop :=
  ∀ A : ℕ → ℝ, (∀ n, A n ∈ Icc l r) →
    ∀ x y, Tendsto (fun n => size (orbit s t A A x y n)) atTop (𝓝 0)

theorem sufficient (hs : 0 < s) (ht : 0 < t) (h : Band l r)
    (hp : peak s t l r * peak t s l r < 1) :
    Independent s t l r := by
  intro A B ha hb x y
  apply convergence _ _ hp
  · intro n
    rw [cross, abs_mul]
    exact mul_le_mul (ceiling hs ht h (ha _)) (ceiling ht hs h (hb _)) (abs_nonneg _)
      ((abs_nonneg _).trans (le_max_left ..))
  · intro n
    rw [cross, mul_comm, abs_mul]
    exact mul_le_mul (ceiling hs ht h (ha _)) (ceiling ht hs h (hb _)) (abs_nonneg _)
      ((abs_nonneg _).trans (le_max_left ..))

theorem necessary (h : Band l r) (hj : Shared s t l r) :
    peak s t l r * peak t s l r < 1 := by
  obtain ⟨a,ha,ea⟩ := maximizer h s t
  obtain ⟨b,hb,eb⟩ := maximizer h t s
  let A := fun n : ℕ => if n%2 = 0 then b else a
  have hA : ∀ n, A n ∈ Icc l r := by intro n; unfold A; split <;> assumption
  have hc : ∀ k, cross s t A A (2*k) = gain a s t * gain b t s := by
    intro k
    simp [cross,A,show 2*k%2 = 0 by omega]
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hj A hA 1 0).eventually (gt_mem_nhds zero_lt_one))
  have h2 := lt_of_le_of_lt (le_max_left _ _) (hN (2*N) (by omega))
  change |(orbit s t A A 1 0 (2*N)).1| < 1 at h2
  rw [law hc, mul_one, abs_pow, abs_mul, ea, eb] at h2
  exact lt_of_not_ge (fun hn => (not_lt.mpr (one_le_pow₀ hn)) h2)

theorem shared_iff (hs : 0 < s) (ht : 0 < t) (h : Band l r) :
    Shared s t l r ↔ peak s t l r * peak t s l r < 1 :=
  ⟨necessary h,fun hp A ha => sufficient hs ht h hp A A ha ha⟩

theorem independent_iff (hs : 0 < s) (ht : 0 < t) (h : Band l r) :
    Independent s t l r ↔ peak s t l r * peak t s l r < 1 :=
  ⟨fun hi => necessary h (fun A ha => hi A A ha ha),sufficient hs ht h⟩

theorem first_peak (he : 0 < e) (hh : e ≤ 1/2) : peak 1 10 e (1-e) = 10-11*e := by
  have hx : ∀ p, gain p 1 10 = 11*p-10 := by
    intro p
    unfold gain num den
    rw [show p + (1-p)*1 = 1 by ring, div_one]
    ring
  rw [peak,hx,hx,abs_of_nonpos (by linarith : 11*e-10 ≤ 0),
    max_eq_left (abs_le.mpr (by constructor <;> linarith))]
  ring

theorem second_peak (he : 0 < e) (hh : e ≤ 1/2) :
    peak 10 1 e (1-e) = (1-2*e)/(1+9*e) := by
  have h1 : 0 < 1+9*e := by linarith
  have h2 : 0 < 10-9*e := by linarith
  have hx : gain e 10 1 = -(1-2*e)/(10-9*e) := by
    unfold gain num den
    congr 1 <;> ring
  have hy : gain (1-e) 10 1 = (1-2*e)/(1+9*e) := by
    unfold gain num den
    congr 1 <;> ring
  have hn : 0 ≤ 1-2*e := by linarith
  rw [peak,hx,hy,abs_div,abs_neg,abs_of_nonneg hn,abs_of_pos h2,
    abs_of_nonneg (div_nonneg hn h1.le)]
  exact max_eq_right (div_le_div_of_nonneg_left hn h1 (by linarith))

theorem threshold (he : 0 < e) (hh : e ≤ 1/2) :
    (Shared 1 10 e (1-e) ↔ 22*e^2-40*e+9 < 0) ∧
    (Independent 1 10 e (1-e) ↔ 22*e^2-40*e+9 < 0) := by
  have h : Band e (1-e) := ⟨he,by linarith,by linarith⟩
  have ht : (0:ℝ) < 10 := by norm_num
  rw [shared_iff one_pos ht h, independent_iff one_pos ht h,
    first_peak he hh, second_peak he hh, ← mul_div_assoc, div_lt_one (by linarith : 0 < 1+9*e)]
  constructor <;> constructor <;> intro hu <;> linarith only [hu]

theorem safe_cap : Independent 1 10 (3/10) (1-3/10) :=
  (threshold (by norm_num : (0:ℝ) < 3/10) (by norm_num)).2.mpr (by norm_num)

theorem unsafe_cap : ¬ Shared 1 10 (1/4) (1-1/4) := by
  rw [(threshold (by norm_num : (0:ℝ) < 1/4) (by norm_num)).1]
  norm_num

end DDM.ParallelRobin

namespace DDM.ParallelRobin
open DDM.Poisson DDM.InterfaceCheck DDM.LearnedRobin
variable {s t l r a b ρ x y : ℝ} {A B X Y : ℕ → ℝ}

def leftField (s x : ℝ) := line x (s*x)
def rightField (t y : ℝ) := line y (-(t*y))

theorem left_data (hs : 0 < s) (x : ℝ) :
    Solves (fun _ => 0) (-(1/s)) 0 (leftField s x) ∧ leftField s x (-(1/s)) = 0 ∧
    leftField s x 0 = x ∧ deriv (leftField s x) 0 = s*x := by
  refine ⟨linear_solve _ _ _ _,?_,by simp [leftField,line],by rw [leftField, linear_deriv]⟩
  unfold leftField line
  field_simp
  ring

theorem right_data (ht : 0 < t) (y : ℝ) :
    Solves (fun _ => 0) 0 (1/t) (rightField t y) ∧ rightField t y (1/t) = 0 ∧
    rightField t y 0 = y ∧ -deriv (rightField t y) 0 = t*y := by
  refine ⟨linear_solve _ _ _ _,?_,by simp [rightField,line],
    by rw [rightField, linear_deriv,neg_neg]⟩
  unfold rightField line
  field_simp
  ring

theorem identify (hs : 0 < s) (ht : 0 < t) {u v : ℝ → ℝ}
    (hu : Solves (fun _ => 0) (-(1/s)) 0 u) (hv : Solves (fun _ => 0) 0 (1/t) v)
    (hl : u (-(1/s)) = 0) (hr : v (1/t) = 0) :
    EqOn u (leftField s (u 0)) (Icc (-(1/s)) 0) ∧
    EqOn v (rightField t (v 0)) (Icc 0 (1/t)) ∧
    deriv u 0 = s*u 0 ∧ -deriv v 0 = t*v 0 := by
  obtain ⟨hl1,hl2,hl3,hl4⟩ := left_data hs (u 0)
  obtain ⟨hr1,hr2,hr3,hr4⟩ := right_data ht (v 0)
  have ha : -(1/s) < 0 := by exact neg_neg_of_pos (by positivity)
  have hb : 0 < 1/t := by positivity
  have hx := slope_gap ha hu hl1 (right_mem_Icc.mpr ha.le)
  have hy := slope_gap hb hv hr1 (left_mem_Icc.mpr hb.le)
  rw [hl,hl2,hl3,hl4,sub_self,sub_self,sub_self,zero_div] at hx
  rw [hr,hr2,hr3,sub_self,sub_self,sub_self,zero_div] at hy
  exact ⟨Poisson.unique ha hu hl1 (hl.trans hl2.symm) hl3.symm,
    Poisson.unique hb hv hr1 hr3.symm (hr.trans hr2.symm),sub_eq_zero.mp hx,
    (congrArg Neg.neg (sub_eq_zero.mp hy)).trans hr4⟩

def Implements (s t : ℝ) (A B : ℕ → ℝ) (U V : ℕ → ℝ → ℝ) : Prop :=
  ∀ n, Solves (fun _ => 0) (-(1/s)) 0 (U n) ∧ Solves (fun _ => 0) 0 (1/t) (V n) ∧
  U n (-(1/s)) = 0 ∧ V n (1/t) = 0 ∧
  lag (A n) (U (n+1) 0) (deriv (U (n+1)) 0) (V n 0) (-deriv (V n) 0) = 0 ∧
  lag (B n) (V (n+1) 0) (-deriv (V (n+1)) 0) (U n 0) (deriv (U n) 0) = 0

theorem lift_orbit (hs : 0 < s) (ht : 0 < t) (hA : ∀ n, A n ∈ Ioo (0:ℝ) 1)
    (hB : ∀ n, B n ∈ Ioo (0:ℝ) 1) (x y : ℝ) :
    Implements s t A B (fun n => leftField s (orbit s t A B x y n).1)
      (fun n => rightField t (orbit s t A B x y n).2) := by
  intro n
  obtain ⟨h1,h2,h3,h4⟩ := left_data hs (orbit s t A B x y n).1
  obtain ⟨k1,k2,k3,k4⟩ := right_data ht (orbit s t A B x y n).2
  refine ⟨h1,k1,h2,k2,?_⟩
  dsimp only
  rw [h3,h4,k3,k4,(left_data hs _).2.2.1,(left_data hs _).2.2.2,
    (right_data ht _).2.2.1,(right_data ht _).2.2.2]
  exact exact_exchange hs ht hA hB x y n

theorem divergent_fields :
    ∃ U V, Implements 1 10 change change U V ∧
      Tendsto (fun k => |U (2*k) 0|) atTop atTop := by
  refine ⟨_,_,lift_orbit one_pos (by norm_num : (0:ℝ) < 10) healthy healthy 1 0,?_⟩
  simpa only [leftField,line,zero_mul,add_zero] using switching

theorem physical_error (hs : 0 < s) (h : Band l r) (ha : a ∈ Icc l r)
    (hρ : |lag a x (s*x) y (t*y)| ≤ ρ) :
    |x - gain a s t * y| ≤ ρ/l := by
  have hden := den_pos (contained h ha) hs
  have hd : l ≤ den a s := ha.1.trans
    (le_add_of_nonneg_right (mul_pos (sub_pos.mpr (contained h ha).2) hs).le)
  have he : den a s*(x-gain a s t*y) = lag a x (s*x) y (t*y) := by
    rw [gain,mul_sub,← mul_assoc, mul_div_cancel₀ _ hden.ne']
    unfold lag mix num den
    ring
  apply (le_div_iff₀ h.1).mpr
  rw [← he,abs_mul,abs_of_pos hden] at hρ
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans hρ

theorem perturbed_leg {u v w c P Q E : ℝ}
    (ha : |a| ≤ P) (hb : |b| ≤ Q)
    (h1 : |u-a*v| ≤ c) (h2 : |v-b*w| ≤ c) (h3 : |w| ≤ E) :
    |u| ≤ P*Q*E + (1+P)*c := by
  have step {i j k C M : ℝ} (hg : |i-j*k| ≤ c) (hj : |j| ≤ C) (hk : |k| ≤ M) :
      |i| ≤ c+C*M := by
    have ht := abs_add_le (i-j*k) (j*k)
    rw [sub_add_cancel,abs_mul] at ht
    exact ht.trans (add_le_add hg (mul_le_mul hj hk (abs_nonneg _) ((abs_nonneg _).trans hj)))
  have ht := step h1 ha (step h2 hb h3)
  linarith only [ht]

def Physical (s t ρ : ℝ) (A B X Y : ℕ → ℝ) : Prop :=
  ∀ n, |lag (A n) (X (n+1)) (s*X (n+1)) (Y n) (t*Y n)| ≤ ρ ∧
    |lag (B n) (Y (n+1)) (t*Y (n+1)) (X n) (s*X n)| ≤ ρ

def noise (s t l r ρ : ℝ) := (1+max (peak s t l r) (peak t s l r))*(ρ/l)

theorem perturbed_stride (hs : 0 < s) (ht : 0 < t) (h : Band l r) (hρ : 0 ≤ ρ)
    (ha : ∀ n, A n ∈ Icc l r) (hb : ∀ n, B n ∈ Icc l r)
    (hr : Physical s t ρ A B X Y) (n : ℕ) :
    max |X (n+2)| |Y (n+2)| ≤
      peak s t l r * peak t s l r * max |X n| |Y n| + noise s t l r ρ := by
  have hc := div_nonneg hρ h.1.le
  have h1 := fun i => physical_error hs h (ha i) (hr i).1
  have h2 := fun i => physical_error ht h (hb i) (hr i).2
  apply max_le
  · have hu := perturbed_leg (ceiling hs ht h (ha (n+1))) (ceiling ht hs h (hb n))
      (h1 (n+1)) (h2 n) (le_max_left _ |Y n|)
    exact hu.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_max_left ..)) hc))
  · have hv := perturbed_leg (ceiling ht hs h (hb (n+1))) (ceiling hs ht h (ha n))
      (h2 (n+1)) (h1 n) (le_max_right |X n| _)
    rw [mul_comm (peak t s l r)] at hv
    exact hv.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_max_right ..)) hc))

theorem noisy_rate (hs : 0 < s) (ht : 0 < t) (h : Band l r) (hρ : 0 ≤ ρ)
    (ha : ∀ n, A n ∈ Icc l r) (hb : ∀ n, B n ∈ Icc l r)
    (hr : Physical s t ρ A B X Y) (hq : peak s t l r * peak t s l r < 1) (m k : ℕ) :
    let q := peak s t l r * peak t s l r
    max |X (m+2*k)| |Y (m+2*k)| ≤ q^k * max |X m| |Y m| +
      noise s t l r ρ/(1-q)*(1-q^k) := by
  have hp : ∀ u v, 0 ≤ peak u v l r := fun _ _ => (abs_nonneg _).trans (le_max_left ..)
  apply DDM.Error.tube (e := fun i => max |X (m+2*i)| |Y (m+2*i)|)
    (mul_nonneg (hp _ _) (hp _ _)) hq _ k
  intro i
  rw [show m+2*(i+1) = m+2*i+2 by omega]
  exact perturbed_stride hs ht h hρ ha hb hr _

end DDM.ParallelRobin
```

</details>

<details>
<summary>Rebuild, replay, audit and compare both SHA-256 digests</summary>

After [building the core](#replaying-the-proofs-and-rebuilding-the-figures), save the Python block below as `replay_research.py` at the repository root. Run with the pinned toolchain and the unmodified README. The extra Mathlib targets supply the Poisson integral, harmonic constructions and Tietze extension.

```sh
lake build Mathlib.Analysis.Complex.Harmonic.Poisson Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions Mathlib.Topology.TietzeExtension
lake env python replay_research.py
```

The script writes into a fresh temporary directory. It extracts the single `lean4` fence, verifies the UTF-8 source digest, compiles and replays the module, adapts the [core auditor](Scripts/Audit.lean) to the new module, and writes `research.json` and `links.txt`. The edge digest covers sorted, ungrouped `source -> target` lines with LF endings. Rebuilds that disagree with either recorded digest fail the assertions.

```python
from pathlib import Path
import hashlib, json, os, re, subprocess
import tempfile
root = Path.cwd()
md = (root / "README.md").read_text(encoding="utf-8")
parts = re.findall(r"^```lean4\n(.*?)^```$", md, re.M | re.S)
assert len(parts) == 1, "Expected the research source exactly once"
src = parts[0].encode()
want_source = 'cc088a22854718a010e63d6462135c5f3fb63a8f574bedd3012e27706d6de9ce'
assert hashlib.sha256(src).hexdigest() == want_source
assert not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b", src)
out = Path(tempfile.mkdtemp(prefix="ddm-check-"))
print("Artifacts", out)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)] + paths)
os.chdir(out)
Path("Research.lean").write_bytes(src)
subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                "-o", "Research.olean", "Research.lean"], check=True)
subprocess.run(["leanchecker", "-v", "Research"], check=True)
print("Lean source SHA-256", hashlib.sha256(src).hexdigest())
audit = (root / "Scripts/Audit.lean").read_text(encoding="utf-8").split("#print axioms")[0]
audit = audit.replace("import DDM\n", "import Research\n")
audit = audit.replace("mod == `DDM || mod.getRoot == `DDM", "mod == `Research")
audit = audit.replace("Verification/kernel.json", "research.json")
audit = audit.replace("in DDM modules", "in the research")
ns, names = "", []
for line in src.decode().splitlines():
    if line.startswith("namespace "):
        ns = line.split()[1]
    m = re.match(r"(theorem|def) ([\w.]+)", line)
    if m:
        names.append(ns + "." + m[2])
audit += "".join("#print axioms " + name + "\n" for name in names)
Path("InspectResearch.lean").write_bytes(audit.encode())
subprocess.run(["lean", "InspectResearch.lean"], check=True)
nodes = json.loads(Path("research.json").read_bytes())
records = {n["id"]: n for n in nodes}
assert set(names) <= records.keys()
print(sum(records[n]["kind"] == "theorem" for n in names), "named theorems")
arcs = sorted((n["id"], ref) for n in nodes
              for ref in set(n["typeRefs"] + n["bodyRefs"])
              if ref in records or ref.startswith(("DDM.", "FEMNO.")))
Path("links.txt").write_bytes("".join(f"{s} -> {t}\n" for s, t in arcs).encode())
print(len(names), "named declarations,", len(nodes), "total,", len(arcs), "direct edges")
digest = hashlib.sha256(Path("links.txt").read_bytes()).hexdigest()
print("Edge SHA-256", digest)
assert (len(names), len(nodes), len(arcs)) == (277, 366, 1419)
assert digest == "97a4b3f3bcb19010f5b5ba2a9bae419d554990ebe7c8e7358b4952ebd1d1a55c"
```

</details>

## What one coarse function changes

On a uniform interval mesh, a single trapezoidal basis function removes the mode responsible for slow additive Schwarz convergence. With two cells of overlap and 32 cells on either side, the best fixed relaxation cuts the worst error by only **5.7%** per step. Adding the trapezoid cuts it by **66.7%**. Both percentages refer to the energy norm.

### From element differences to a local solve

Clamp both endpoints of a chain of $2p+k$ linear elements of length $h>0$. Take $p,k\ge 1$ and partition the elements into consecutive sets $A,O,B$ of sizes $p,k,p$. The two patches are $A\cup O$ and $O\cup B$. Each patch has length $H=(p+k)h$ and their full overlap width is $\delta=kh$.

For a nodal error $u$ set $x_i=u_{i+1}-u_i$. Telescoping gives $\sum_i x_i=0$ and $u_j=\sum_{i<j}x_i$. Write $E_F(x)=\sum_{i\in F}x_i^2$, with $E$ denoting all elements. The stiffness form is $\langle x,y\rangle/h$, so $E(x)/h$ is the squared energy norm. We use unscaled inner products throughout. In Lean, `Chain.H` counts elements and `physical_ratio` restores the physical lengths.

Local functions on a patch $F$ correspond to increments supported on $F$ with sum zero. Subtracting the patch mean gives

```math
(P_F x)_i = \begin{cases}
x_i - |F|^{-1}\sum_{j\in F}x_j & i\in F,\\
0 & i\notin F.
\end{cases}
```

The residual is constant on $F$, hence orthogonal to each local test function. This proves the variational equation and the Pythagorean best approximation identity (`local_lift`, `variational`, `minimum`).

### Finding the slow mode

Set $S=P_{A\cup O}+P_{O\cup B}$, $L=\sum_A x_i$ and $R=\sum_B x_i$. Subtracting the two mean energies gives the first identity. The second adds the energy projection onto $w=\mathbf 1_A-\mathbf 1_B$.

```math
\begin{aligned}
\langle x,Sx\rangle &= E(x)+E_O(x)-\frac{L^2+R^2}{p+k},\\
S_2x &= Sx+\frac{L-R}{2p}\,w,\\
\langle x,S_2x\rangle &= \langle x,Sx\rangle+\frac{(L-R)^2}{2p}.
\end{aligned}
```

Cauchy–Schwarz gives $L^2+R^2\le p(E_A+E_B)$. For the second lower bound use $(L+R)^2\le kE_O$. Indeed the excess over $E$ is $E_O-(L+R)^2/[2(p+k)]+k(L-R)^2/[2p(p+k)]$. The projection onto $w$ has energy at most $E_A+E_B$. Putting these together gives

```math
\frac{\delta}{H}E(x)\le \langle x,Sx\rangle\le 2E(x),
\qquad E(x)\le \langle x,S_2x\rangle\le 2E(x).
```

The primitive of $w$ rises on the left, stays flat in the overlap and descends on the right. It satisfies $Sw=(\delta/H)w$. Two opposite increments in $A$ give eigenvalue 1 for $S_2$ when $p\ge 2$. Two opposite increments in $O$ give eigenvalue 2 for both methods when $k\ge 2$.

There is also a constructive stable splitting. Remove the projection $x_0$ onto $w$ first. The remaining two exterior sums coincide. Assign each exterior to its patch and half of each remaining overlap increment to each patch. Both patch sums vanish and $x=x_0+x_L+x_R$ with $E(x_0)+E(x_L)+E(x_R)\le E(x)$ (`stable`).

### Comparing simultaneous and sequential corrections

For $T=S$ set $a=\delta/H$. For $T=S_2$ set $a=1$. Polarization turns the quadratic bounds into an energy estimate. Testing both endpoints proves optimality whenever the modes above exist.

```math
x^{n+1}=(I-\omega T)x^n,\qquad
\omega_*=\frac{2}{2+a},\qquad
E(x^n)\le \left(\frac{2-a}{2+a}\right)^{2n}E(x^0).
```

The bound holds at $\omega_*$ for all positive $p,k$. The minimizer is unique for $S$ if $k\ge2$, and for $S_2$ if also $p\ge 2$. At $\omega_*=2/3$ the two-level bound gives $|u^n_j|^2\le j\,9^{-n}E(x^0)$ (`nodal_two`).

For a sequential sweep $M=(I-P_{O\cup B})(I-P_{A\cup O})$, write $r=p/(p+k)$. After one sweep the increments equal $-R/(p+k)$ on $A$ and $rR/(p+k)$ elsewhere on the chain. The right sum becomes $r^2 R$. Applying Cauchy–Schwarz to each part of the initial chain gives a sharp first-step norm bound $r$. Each further sweep contributes $r^2$.

```math
\boxed{\Vert M^n\Vert_E = r^{2n-1}\quad (n\ge 1)},\qquad r=1-\delta/H .
```

The same initial increments attain equality for every $n$ (`worst_orbit`). Take 1 on $B$ and $-r$ on its complement. The first-step norm and the asymptotic rate differ.

### Independent stiffness matrix check

The table holds $p=32$ fixed. It reports induced energy norms, with optimal fixed weights for the additive methods. The calculation builds local Dirichlet matrices in nodal coordinates, independently of the mean formula.

| Overlap cells $k$ | One level | Two levels | One sequential sweep | Six sequential sweeps |
|---:|---:|---:|---:|---:|
| 2 | 0.942857 | 0.333333 | 0.941176 | 0.513312 |
| 4 | 0.894737 | 0.333333 | 0.888889 | 0.273730 |
| 8 | 0.818182 | 0.333333 | 0.800000 | 0.085899 |
| 16 | 0.714286 | 0.333333 | 0.666667 | 0.011561 |

<details>
<summary>Check nine meshes with NumPy and SciPy</summary>

The common stiffness scale cancels. For the Cholesky factor `R` with `K = R.T @ R`, the largest singular value of `R @ M @ inv(R)` gives the induced energy norm. All 90 scalar comparisons use an absolute tolerance of 2e−11.

```python
import numpy as np
from scipy.linalg import eigvalsh, cholesky, solve, svdvals

def check(p, k):
    n = 2*p + k
    D = np.diff(np.eye(n+1)[:, 1:-1], axis=0)
    K = D.T @ D
    R = cholesky(K)
    I = np.eye(n-1)

    def projection(Z):
        return Z @ solve(Z.T @ K @ Z, Z.T @ K, assume_a="pos")

    L = projection(I[:, :p+k-1])
    B = projection(I[:, p:])
    w = np.cumsum(np.r_[np.ones(p), np.zeros(k), -np.ones(p)])[:-1,None]
    S = L+B
    U = S+projection(w)
    T = (I-B) @ (I-L)
    r = p/(p+k)
    low = k/(p+k)
    def norm(M):
        return svdvals(R @ M @ solve(R, I))[0]

    one = eigvalsh(K @ S, K)[[0,-1]]
    two = eigvalsh(K @ U, K)[[0,-1]]
    rates = [norm(np.linalg.matrix_power(T, j)) for j in (1, 2, 3, 6)]
    actual = [*one, *two, norm(I-2/(2+low)*S), norm(I-2/3*U), *rates]
    theory = [low, 2, 1, 2, (2-low)/(2+low), 1/3, r, r**3, r**5, r**11]
    np.testing.assert_allclose(actual, theory, atol=2e-11, rtol=0)
    print(p, k, *(f"{x:.7f}" for x in actual))

for k in (2, 4, 8, 16):
    check(32, k)
for p in (2, 4, 8, 16, 64):
    check(p, 2)
```

</details>

For context see [Dryja and Widlund (1994) on small overlap](https://doi.org/10.1137/0915040) and [Dolean, Jolivet and Nataf, Chapter 5](https://doi.org/10.1137/1.9781611974065.ch5). The exact constants here are derived for this symmetric two-patch chain. They do not establish a many-subdomain or higher-dimensional bound.

## Why more subdomains need a coarse solve

Keep four elements in each core interval and increase the number of subdomains. A local method can make almost no progress on a tent-shaped error after a fixed number of sweeps. For the same initial error, adding a global coarse solve removes this dependence from the convergence bound. The number of coarse unknowns grows with the number of cores.

### A lower bound for local corrections

Split a uniform one-dimensional chain into $B=2M$ consecutive cores of $L\ge1$ elements each. Each patch contains its own core and one neighboring core on each available side. Start from the displacement whose increments are $+1$ on the first half and $-1$ on the second. It vanishes at both ends. Scaling this tent leaves its relative energy unchanged.

At each step take the **sum** of the exact local Dirichlet corrections and multiply it by a scalar $w_j$. The scalar can change at each sweep. If all increments on a patch agree, subtracting their mean makes its correction zero. Every patch touching a given core extends at most two cores away. Induction therefore leaves all increments outside the central $4j$ cores unchanged after $j$ sweeps (`propagation`). Counting the untouched elements gives

```math
\boxed{\frac{E_j}{E_0}\ge 1-\frac{4j}{B}\qquad(4j\le B)} .
```

Here $E_j$ is the **squared** energy norm up to a common scale. For every fixed $L\ge1$, every sweep count $j$ and every $r<1$, there is a sufficiently long chain on which $E_j>rE_0$ for every choice of these scalars (`no_uniform`). The result concerns this one-level additive iteration. It does not cover every possible local algorithm.

### A uniform two-level estimate

Return to the [mean-subtraction formula](#from-element-differences-to-a-local-solve). Let disjoint cores $F_i$ partition the elements. Enlarge each core to a patch $U_i$ with at most $m$ patches covering any element, where $m>0$. Define

```math
C=I-\sum_i P_{F_i},\qquad T=C+\sum_i P_{U_i}.
```

The coarse correction replaces the increments in each core by their mean. On intervals its primitive interpolates the original nodal values at the coarse nodes (`interpolate`). It is orthogonal to every core correction. The resulting identity is $E(Cx)+\sum_i E(P_{F_i}x)=E(x)$. With no enlargement, $T=I$.

Enlargement increases the projected energy because the local space grows. Summing the element energies on the enlarged patches counts each element at most $m$ times. This yields

```math
E(x)\le\langle x,Tx\rangle\le(1+m)E(x),\qquad
E\left(\left(I-\frac2{m+2}T\right)^j x\right)
\le\left(\frac{m}{m+2}\right)^{2j}E(x).
```

Lean proves the bound by polarization and induction. For the three-core patches above, `three` counts at most three occurrences of each element, including near the endpoints. Thus $\omega=2/5$ guarantees $E_j/E_0\le(9/25)^j$ for every nonzero initial error, independently of the number and size of the cores. This is a sufficient bound for this geometry. It makes no claim about elapsed time or optimality.

For background on the scalability question see [Dolean, Jolivet and Nataf (2015), Chapter 4, §4.1](https://epubs.siam.org/doi/10.1137/1.9781611974065). The finite propagation count and constants above refer to the explicitly specified patches and iteration.

### Global FEM and two reconstructions

On the unit interval, solve the linear finite element problem with unit diffusion, zero endpoints and a point load of 4 at the midpoint. The full solution is $u_h(x)=1-|2x-1|$. Start both methods from zero and use $\omega=2/5$. The code solves each tridiagonal local problem and assembles the coarse correction by linear interpolation. It does not use the mean-subtraction formula to generate the iterates.

| Subdomains | One-level lower bound | One level after 5 sweeps | Two levels after 5 sweeps | Two-level upper bound |
|---:|---:|---:|---:|---:|
| 32 | 0.375000 | 0.800602 | 0.004540 | 0.006047 |
| 64 | 0.687500 | 0.900301 | 0.005293 | 0.006047 |
| 128 | 0.843750 | 0.950151 | 0.005670 | 0.006047 |
| 256 | 0.921875 | 0.975075 | 0.005858 | 0.006047 |
| 512 | 0.960938 | 0.987538 | 0.005952 | 0.006047 |

All entries are ratios of error energies to initial energy. The center columns are numerical results. The two bounding columns follow from the Lean theorems. With 128 subdomains the first five local sweeps barely change the field far from the load.

<details>
<summary>Reproduce the five checks and the three-panel figure · Python</summary>

Save as `patches.py` in an output directory with NumPy, SciPy and Matplotlib installed. Run `python patches.py`. Panels (a) and (b) use 128 subdomains. Panel (a) compares both reconstructions with the global solution after five sweeps. Panel (b) tracks the relative error energy over ten sweeps. Panel (c) compares the one-level result with the propagation bound for five subdomain counts. Outputs include a vector PDF, a 600 dpi PNG and a preview. The common factor in the stiffness matrix cancels from all relative energies.

```python
import numpy as np
from scipy.linalg import solve_banded

def solve_dirichlet(r):
    bands = np.repeat(np.array([[-1.],[2.],[-1.]]), len(r), axis=1)
    return solve_banded((1,1), bands, r)

def experiment(blocks, L=4, steps=10):
    assert blocks >= 2 and blocks % 2 == 0 and L > 0
    N = blocks*L
    x = np.linspace(0., 1., N+1)
    f = np.zeros(N-1)
    f[N//2-1] = 4/N
    u = np.r_[0, solve_dirichlet(f), 0]
    np.testing.assert_allclose(u, 1-np.abs(2*x-1), atol=1e-11, rtol=0)
    fields = np.zeros((2, steps+1, N+1))
    for level in range(2):
        for j in range(steps):
            y = fields[level,j]
            residual = f-(2*y[1:-1]-y[:-2]-y[2:])
            du = np.zeros_like(y)
            for i in range(blocks):
                a, b = max(0,i-1)*L, min(blocks,i+2)*L
                du[a+1:b] += solve_dirichlet(residual[a:b-1])
            if level:
                knots = x[::L]
                R = np.maximum(0, 1-blocks*np.abs(x[1:-1,None]-knots[None,1:-1]))
                correction = solve_dirichlet(L*(R.T @ residual))
                du[1:-1] += R @ correction
            fields[level,j+1] = y + 0.4*du
    ratios = (np.diff(fields-u,axis=2)**2).sum(axis=2)/(np.diff(u)**2).sum()
    j = np.arange(steps+1)
    assert np.all(ratios[0] >= 1-4*j/blocks-1e-10)
    assert np.all(ratios[1] <= (9/25)**j+1e-10)
    return x, u, fields, ratios

sizes = 2**np.arange(5,10)
slow = []
for B in sizes:
    r = experiment(int(B), steps=5)[3][:,5]
    slow.append(r[0])
    print(B, *(f"{v:.10f}" for v in r))
x, u, fields, energy = experiment(128)


import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import ScalarFormatter

font = ("Times New Roman" if "Times New Roman" in matplotlib.font_manager.get_font_names()
        else "STIXGeneral")
plt.rcParams.update({"font.family":font, "mathtext.fontset":"stix", "font.size":8,
    "axes.titlesize":9, "axes.titleweight":"normal", "axes.labelsize":8.5,
    "xtick.labelsize":7.5, "ytick.labelsize":7.5, "legend.fontsize":8,
    "pdf.fonttype":42, "axes.spines.right":False, "axes.spines.top":False,
    "axes.labelpad":3.5, "axes.linewidth":.65, "lines.solid_capstyle":"round",
    "xtick.major.pad":2.3, "ytick.major.pad":2.3, "legend.handlelength":2.3,
    "legend.handletextpad":.55, "legend.columnspacing":1.8})
fig, axes = plt.subplots(1, 3, figsize=(7.2,2.72),dpi=160)
fig.subplots_adjust(left=.079,right=.971,bottom=.319,top=.863,wspace=.57)
a,b,c = axes
fast, plain, grey = "#096699", "#b64a19", "#49505c"
one = dict(color=plain,ls="-",marker="o",ms=3.1,mew=.8,lw=1.1,mfc="white")
two = dict(color=fast,ls="-",marker="s",ms=3.1,mew=.8,lw=1.1,mfc="white")
target, = a.plot(x,u,lw=1.85,color=grey,label="Global FEM")
a.plot(x,fields[0,5],markevery=32,**one)
a.plot(x,fields[1,5],markevery=32,**two)
a.set(xlim=(-.016,1.016),ylim=(-.04,1.08),xticks=np.arange(0,1.1,.25),
      xlabel=r"Position $x$",ylabel=r"Displacement $u_h$")
j = np.arange(11)
line1, = b.semilogy(j,energy[0],label="One level",**one)
line2, = b.semilogy(j,energy[1],label="Two levels",**two)
b.set(xlim=(-.3,10.3),ylim=(1e-5,2.5),yticks=10.**np.arange(-5,1,1),
      xticks=np.arange(0,11,2),xlabel=r"Sweep $j$",ylabel=r"Relative energy $E_j/E_0$")
c.set_xscale("log",base=2)
c.plot(sizes,slow,**one)
lower, = c.plot(sizes,1-20/sizes,"--",color=plain,lw=.95,label="One-level lower bound")
c.set(xticks=sizes, xlim=(28,590),ylim=(.31,1.05),xlabel=r"Number of subdomains $B$",
      ylabel=r"Relative energy $E_5/E_0$")
c.xaxis.set_major_formatter(ScalarFormatter())
titles = ["Field at sweep 5", "Error decay", "One level at sweep 5"]
headers = []
for tag, ax, title in zip("abc", axes, titles):
    ax.tick_params(length=2.6,width=.65)
    ax.tick_params(which="minor",length=1.4,width=.45)
    label = ax.set_title(f"({tag})  {title}", loc="left", pad=6, y=1)
    headers.append(label)
fig.legend(handles=[target,line1,line2,lower], loc="lower center",
           ncol=4, frameon=False, bbox_to_anchor=(.5,.025), borderaxespad=0)
fig.canvas.draw()
for ax,label in zip(axes,headers):
    box = label.get_window_extent()
    assert abs(box.x0-ax.bbox.x0) < 1 and box.x1 < ax.bbox.x1
    assert label.get_size() == 9 and label.get_weight() == "normal"
fig.savefig("patches.pdf",metadata={"CreationDate":None,"ModDate":None})
fig.savefig("patches.png",dpi=600)
fig.savefig("patches-preview.png",dpi=190)
plt.close(fig)
```

</details>

### Checking the many-subdomain proof

`Patches.lean` imports the [mesh proof](#replaying-the-mesh-and-inexact-proofs). Its **38 theorems and 12 definitions** passed compilation, kernel replay and the axiom audit with the pinned toolchain. The replay reports 79 declarations including helpers and 372 direct project references from declaration types and bodies. Only `propext`, `Classical.choice` and `Quot.sound` occur in the axiom reports.

The arrows show selected direct proof references.

```mermaid
flowchart LR
  subgraph Local["One level"]
    no_uniform --> obstruction --> untouched --> propagation --> no_change
  end
  subgraph Coarse["Two levels"]
    uniform --> strip --> three
    uniform --> iterations --> rate --> relaxed --> interval
    interval --> monotone
    interval --> cap --> counting
    rate --> Chain.transfer
    interpolate --> Chain.local_lift
  end
```

After [building the core](#replaying-the-proofs-and-rebuilding-the-figures), save the following Python block as `replay_patches.py` in the repository root and run `lake env python replay_patches.py`. It replays both modules and exports `patches.json` and `edges7.txt` for the new module.

<details>
<summary>Rebuild and audit Patches · Python</summary>

```python
from pathlib import Path
import hashlib, json, os, re, subprocess, tempfile
root = Path.cwd()
md = (root / "README.md").read_text(encoding="utf-8")
out = Path(tempfile.mkdtemp(prefix="ddm-many-"))
print("Artifacts", out)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)] + paths)
os.chdir(out)
modules = [
    ("ClassicalDD", "lean4 ClassicalDD", "5dc2e2fdec8b43b86f04fece24e1dad123e451878fc186abe28a91f343f24cce"),
    ("Patches", "lean4 Patches", "97a3e05dd2a374f18a884ecaac001833f062b1baa980621b8cb8bc5aced31f5d"),
]
for module, tag, digest in modules:
    parts = re.findall(r"^```" + re.escape(tag) + r"\n(.*?)^```$", md, re.M | re.S)
    assert len(parts) == 1
    src = parts[0].encode()
    assert hashlib.sha256(src).hexdigest() == digest
    assert not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b", src)
    Path(module + ".lean").write_bytes(src)
    subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                    "-o", module+".olean", module+".lean"], check=True)
    subprocess.run(["leanchecker", "-v", module], check=True)
    print(module, digest)
audit = (root / "Scripts/Audit.lean").read_text(encoding="utf-8").split("#print axioms")[0]
audit = audit.replace("import DDM\n", "import Patches\n")
audit = audit.replace("mod == `DDM || mod.getRoot == `DDM", "mod == `Patches")
audit = audit.replace("Verification/kernel.json", "patches.json")
audit = audit.replace("in DDM modules", "in the patches")
ns, names = "", []
for line in src.decode().splitlines():
    if line.startswith("namespace "):
        ns = line.split()[1]
    m = re.match(r"(theorem|def) ([\w.]+)", line)
    if m:
        names.append(ns + "." + m[2])
audit += "".join("#print axioms " + name + "\n" for name in names)
Path("InspectPatches.lean").write_bytes(audit.encode())
subprocess.run(["lean", "InspectPatches.lean"], check=True)
nodes = json.loads(Path("patches.json").read_bytes())
records = {n["id"]: n for n in nodes}
assert set(names) <= records.keys()
print(sum(records[n]["kind"] == "theorem" for n in names), "named theorems")
arcs = sorted((n["id"], ref) for n in nodes
              for ref in set(n["typeRefs"] + n["bodyRefs"])
              if ref in records or ref.startswith(("DDM.", "FEMNO.")))
Path("edges7.txt").write_bytes("".join(f"{s} -> {t}\n" for s, t in arcs).encode())
print(len(names), "named declarations,", len(nodes), "total,", len(arcs), "direct edges")
digest = hashlib.sha256(Path("edges7.txt").read_bytes()).hexdigest()
print("Edge SHA-256", digest)
assert (len(names), len(nodes), len(arcs)) == (50, 79, 372)
assert digest == "68b71c6cca2a3df16d910abea76a7146d5a97e5afc1c887db360e2177592fde5"
```

</details>

<details>
<summary>Patches.lean · 38 named theorems</summary>

```lean4 Patches
module
public import ClassicalDD
@[expose] public section
noncomputable section
open Filter Topology
namespace DDM.Patches
open DDM.Chain
variable {I : Type*} [Fintype I] {F U : I → Finset ℕ} {G A B : Finset ℕ}
variable {m : ℝ} {x : ℕ → ℝ}

def total (F : I → Finset ℕ) (x : ℕ → ℝ) := ∑ i, proj (F i) x
def coarse (F : I → Finset ℕ) (x : ℕ → ℝ) := x - total F x
def two (F U : I → Finset ℕ) (x : ℕ → ℝ) := coarse F x + total U x
def count (F : I → Finset ℕ) (j : ℕ) := ∑ i, if j ∈ F i then (1:ℝ) else 0

def Partition (G : Finset ℕ) (F : I → Finset ℕ) :=
  (∀ i, F i ⊆ G) ∧ ∀ j ∈ G, ∃! i, j ∈ F i
def Cover (G : Finset ℕ) (F U : I → Finset ℕ) (m : ℝ) :=
  Partition G F ∧ (∀ i, F i ⊆ U i) ∧ (∀ i, U i ⊆ G) ∧
    0 < m ∧ ∀ j ∈ G, count U j ≤ m

theorem local_energy (h : A ⊆ G) (x : ℕ → ℝ) :
    dot G x (proj A x) = en G (proj A x) := by
  have ho := variational h (inside A x) x
  rw [sub_right,sym G (proj A x) x] at ho
  exact sub_eq_zero.mp ho

theorem local_le (h : A ⊆ G) (x : ℕ → ℝ) :
    dot G x (proj A x) ≤ en A x := by
  rw [formula h,avg,en]
  apply sub_le_self
  rw [←mul_div_assoc]
  exact div_nonneg (mul_self_nonneg _) (by positivity)

theorem monotone (ha : A ⊆ B) (hb : B ⊆ G) (x : ℕ → ℝ) :
    dot G x (proj A x) ≤ dot G x (proj B x) := by
  have h := variational hb (subspace ha (inside A x)) x
  rw [sub_right,sym G (proj A x) x] at h
  have hn := positive G (proj B x-proj A x)
  rw [en,sub_left,sub_right,sub_right,sym G (proj B x) (proj A x)] at hn
  rw [local_energy (ha.trans hb) x] at h ⊢
  rw [local_energy hb]
  unfold en at *
  linarith only [hn,h]

theorem sum_dot (G : Finset ℕ) (F : I → Finset ℕ) (x y : ℕ → ℝ) :
    dot G x (total F y) = ∑ i, dot G x (proj (F i) y) := by
  simp only [dot,total,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem sum_mass (h : ∀ i, F i ⊆ G) (x : ℕ → ℝ) :
    mass G (total F x) = 0 := by
  unfold mass total
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun i _ => conservative (h i) (inside _ x))

theorem sum_symm (h : ∀ i, F i ⊆ G) : Symmetric G (total F) := by
  intro x y
  rw [sum_dot,sum_dot]
  exact Finset.sum_congr rfl (fun i _ => self_adjoint (h i) x y)

end DDM.Patches

namespace DDM.Patches
open DDM.Chain
variable {I : Type*} [Fintype I] {F U : I → Finset ℕ} {G A B : Finset ℕ}
variable {m : ℝ} {x : ℕ → ℝ}

theorem local_total (h : Partition G F) {i : I} {j : ℕ} (hj : j ∈ F i) (x : ℕ → ℝ) :
    total F x j = proj (F i) x j := by
  classical
  obtain ⟨_,_,hu⟩ := h.2 j (h.1 i hj)
  rw [total,Finset.sum_apply,Finset.sum_eq_single i]
  · intro k _ hk
    exact (inside (F k) x).1 j (fun he => hk ((hu _ he).trans (hu i hj).symm))
  · simp

theorem mean (h : Partition G F) {i : I} {j : ℕ} (hj : j ∈ F i) (x : ℕ → ℝ) :
    coarse F x j = avg (F i) x := by
  rw [coarse,Pi.sub_apply,local_total h hj x]
  simp [proj,hj]

theorem nodal (h : Partition G F) (i : I) (x : ℕ → ℝ) :
    mass (F i) (coarse F x) = mass (F i) x := by
  have he : mass (F i) (total F x) = mass (F i) (proj (F i) x) :=
    Finset.sum_congr rfl (fun _ hj => local_total h hj x)
  rw [coarse,mass_sub,he,(inside (F i) x).2,sub_zero]

theorem orthogonal (h : Partition G F) (i : I) {y : ℕ → ℝ} (hy : localSpace (F i) y)
    (x : ℕ → ℝ) : dot G y (coarse F x) = 0 := by
  rw [sym G,enlarge (h.1 i) hy,dot]
  calc
    _ = ∑ j ∈ F i, avg (F i) x * y j :=
      Finset.sum_congr rfl (fun _ hj => by rw [mean h hj])
    _ = 0 := by rw [←Finset.mul_sum,←show mass (F i) y = ∑ j ∈ F i, y j from rfl,hy.2,mul_zero]

theorem projecting (h : Partition G F) (x : ℕ → ℝ) :
    coarse F (coarse F x) = coarse F x := by
  have hz (i : I) : proj (F i) (coarse F x) = 0 := by
    funext j
    by_cases hj : j ∈ F i
    · simp [proj,hj,mean h hj,avg,nodal h i]
    · simp [proj,hj]
  rw [coarse,total,Finset.sum_eq_zero (fun i _ => hz i),sub_zero]

theorem stable (h : Partition G F) (x : ℕ → ℝ) :
    en G (coarse F x) + ∑ i, en G (proj (F i) x) = en G x := by
  have hz : dot G (coarse F x) (total F x) = 0 := by
    rw [sum_dot]
    exact Finset.sum_eq_zero (fun i _ => (sym _ _ _).trans (orthogonal h i (inside _ x) x))
  have hl : dot G x (total F x) = ∑ i, en G (proj (F i) x) := by
    rw [sum_dot]
    exact Finset.sum_congr rfl (fun i _ => local_energy (h.1 i) x)
  have ht : dot G (coarse F x) (coarse F x) = dot G x (coarse F x) := by
    rw [sym G x,coarse,sub_right]
    rw [coarse] at hz
    exact sub_eq_self.mpr hz
  rw [en,ht,←hl,coarse,sub_right,sub_add_cancel,en]

end DDM.Patches

namespace DDM.Patches
open DDM.Chain
variable {I : Type*} [Fintype I] {F U : I → Finset ℕ} {G A B : Finset ℕ}
variable {m : ℝ} {x : ℕ → ℝ}

theorem counting (h : ∀ i, U i ⊆ G) (x : ℕ → ℝ) :
    ∑ i, en (U i) x = ∑ j ∈ G, count U j * (x j * x j) := by
  simp only [count,Finset.sum_mul]
  rw [Finset.sum_comm (s := G)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  symm
  calc
    _ = ∑ j ∈ U i, (if j ∈ U i then (1:ℝ) else 0) * (x j * x j) := by
      symm
      exact Finset.sum_subset (h i) (fun j _ hj => by simp [hj])
    _ = _ := Finset.sum_congr rfl (fun j hj => by simp [hj])

theorem cap (h : Cover G F U m) (x : ℕ → ℝ) :
    dot G x (total U x) ≤ m * en G x := by
  rw [sum_dot]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => local_le (h.2.2.1 i) x)).trans ?_
  rw [counting h.2.2.1,en,dot,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right
    (h.2.2.2.2 j hj) (mul_self_nonneg _))

theorem interval (h : Cover G F U m) (x : ℕ → ℝ) :
    en G x ≤ dot G x (two F U x) ∧ dot G x (two F U x) ≤ (1+m)*en G x := by
  have hn : 0 ≤ dot G x (total F x) := by
    rw [sum_dot]
    exact Finset.sum_nonneg (fun i _ => (local_energy (h.1.1 i) x).symm ▸ positive G _)
  have he : dot G x (total F x) ≤ dot G x (total U x) := by
    rw [sum_dot,sum_dot]
    exact Finset.sum_le_sum (fun i _ => monotone (h.2.1 i) (h.2.2.1 i) x)
  rw [two,add_right,coarse,sub_right,←show en G x = dot G x x from rfl]
  constructor <;> linarith only [he,hn,cap h x]

theorem symmetric (h : Cover G F U m) : Symmetric G (two F U) := by
  intro x y
  rw [two,two,add_right,add_right,coarse,coarse,sub_right,sub_right,sym G x y,
    sum_symm h.1.1 x y,sum_symm h.2.2.1 x y]

theorem conserve (h : Cover G F U m) (x : ℕ → ℝ) :
    mass G (two F U x) = mass G x := by
  rw [two,mass_add,coarse,mass_sub,sum_mass h.1.1,sum_mass h.2.2.1,sub_zero,add_zero]

theorem direct (F : I → Finset ℕ) (x : ℕ → ℝ) : two F F x = x := by
  rw [two,coarse,sub_add_cancel]

end DDM.Patches

namespace DDM.Patches
open DDM.Chain
variable {I : Type*} [Fintype I] {F U : I → Finset ℕ} {G A B : Finset ℕ}
variable {m : ℝ} {x : ℕ → ℝ}

def weight (m : ℝ) := 2/(m+2)
def shrink (m : ℝ) := m/(m+2)

theorem constants (hm : 0 < m) : 0 < shrink m ∧ shrink m < 1 ∧ 0 < weight m := by
  have he : 0 < m+2 := by linarith
  exact ⟨div_pos hm he,(div_lt_one he).mpr (by linarith), div_pos (by norm_num) he⟩

theorem relaxed (h : Cover G F U m) (x : ℕ → ℝ) :
    |dot G x (step (two F U) (weight m) x)| ≤ shrink m * en G x := by
  have hm := h.2.2.2.1
  have hw := (constants hm).2.2
  have hl := mul_le_mul_of_nonneg_left (interval h x).1 hw.le
  have hr := mul_le_mul_of_nonneg_left (interval h x).2 hw.le
  have h1 : weight m + shrink m = 1 := by
    unfold weight shrink
    field_simp
    ring
  have h2 : weight m * (1+m) = 1 + shrink m := by
    unfold weight shrink
    field_simp
    ring
  rw [step,sub_right,Chain.scale,←show en G x = dot G x x from rfl,abs_le]
  constructor
  · linarith only [hr,congrArg (fun y => y * en G x) h2]
  · linarith only [hl,congrArg (fun y => y * en G x) h1]

theorem preserves (h : Cover G F U m) (hx : mass G x = 0) (w : ℝ) :
    mass G (step (two F U) w x) = 0 := by
  rw [step,mass_sub,mass_smul,conserve h,hx,mul_zero,sub_zero]

theorem rate (h : Cover G F U m) (hx : mass G x = 0) :
    en G (step (two F U) (weight m) x) ≤ shrink m ^ 2 * en G x :=
  Chain.transfer (step_sym (symmetric h) _) (fun y _ => relaxed h y)
    (constants h.2.2.2.1).1 hx (preserves h hx _)

theorem iterations (h : Cover G F U m) (hx : mass G x = 0) (n : ℕ) :
    let y := (step (two F U) (weight m))^[n] x
    mass G y = 0 ∧ en G y ≤ (shrink m ^ 2)^n * en G x := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    dsimp only
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ⟨preserves h ih.1 _,(rate h ih.1).trans (mul_le_mul_of_nonneg_left ih.2
      (sq_nonneg _))⟩

theorem limit (h : Cover G F U m) (hx : mass G x = 0) :
    Tendsto (fun n => en G ((step (two F U) (weight m))^[n] x)) atTop (𝓝 0) := by
  obtain ⟨hp,hq,_⟩ := constants h.2.2.2.1
  have hm := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (shrink m))
    (by nlinarith : shrink m^2 < 1)).mul_const (en G x)
  rw [zero_mul] at hm
  exact squeeze_zero (fun _ => positive _ _) (fun n => (iterations h hx n).2) hm

end DDM.Patches

namespace DDM.Patches
open DDM.Chain
variable {I : Type*} [Fintype I] {F U : I → Finset ℕ} {G A B : Finset ℕ}
variable {m : ℝ} {x : ℕ → ℝ}

variable {M L : ℕ}

def cell (L : ℕ) (i : Fin M) :=
  (Finset.range (M*L)).filter fun j => j/L = i.val

def band (L : ℕ) (i : Fin M) :=
  (Finset.range (M*L)).filter fun j => i.val ≤ j/L+1 ∧ j/L ≤ i.val+1

theorem cells (M : ℕ) (hl : 0 < L) :
    Partition (Finset.range (M*L)) (cell (M:=M) L) := by
  refine ⟨fun i => Finset.filter_subset _ _,fun j hj => ?_⟩
  have hlt := (Nat.div_lt_iff_lt_mul hl).mpr (Finset.mem_range.mp hj)
  refine ⟨⟨j/L,hlt⟩, Finset.mem_filter.mpr ⟨hj,rfl⟩, fun i hi => ?_⟩
  exact Fin.ext (Finset.mem_filter.mp hi).2.symm

theorem contiguous (hl : 0 < L) (i : Fin M) :
    cell L i = Finset.Ico (i.val*L) ((i.val+1)*L) := by
  ext j
  rw [cell, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨_,hh⟩
    exact ⟨(Nat.le_div_iff_mul_le hl).mp hh.ge,
      (Nat.div_lt_iff_lt_mul hl).mp (by omega)⟩
  · rintro ⟨h1,h2⟩
    have lo := (Nat.le_div_iff_mul_le hl).mpr h1
    have hi := (Nat.div_lt_iff_lt_mul hl).mpr h2
    exact ⟨lt_of_lt_of_le h2 (Nat.mul_le_mul_right L i.isLt), by omega⟩

theorem subband (L : ℕ) (i : Fin M) : cell L i ⊆ band L i := by
  intro j hj
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨ha,by omega⟩

theorem three (L M j : ℕ) : count (band (M:=M) L) j ≤ 3 := by
  let s := Finset.univ.filter (fun i : Fin M => j ∈ band L i)
  have hc : s.card ≤ (Finset.range 3).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin M => i.val + 1 - j/L)
    · intro i hi
      have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
      apply Finset.mem_range.mpr
      change i.val + 1 - j / L < 3
      omega
    · intro i hi k hk he
      have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
      have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2
      exact Fin.ext (by dsimp only at he; omega)
  have hsum : count (band (M:=M) L) j = (s.card:ℝ) := by
    rw [count,← Finset.sum_filter]
    simp [s]
  rw [hsum]
  rw [Finset.card_range] at hc
  exact_mod_cast hc

theorem strip (M : ℕ) (hl : 0 < L) :
    Cover (Finset.range (M*L)) (cell (M:=M) L) (band L) 3 :=
  ⟨cells M hl,subband L,fun i => Finset.filter_subset _ _,by norm_num,fun j _ => three L M j⟩


theorem interpolate (hl : 0 < L) (r : ℕ) (x : ℕ → ℝ) :
    lift (coarse (cell (M:=M) L) x) (r*L) = lift x (r*L) := by
  have hz (i : Fin M) : lift (proj (cell L i) x) (r*L) = 0 := by
    rw [contiguous hl]
    apply local_lift (inside _ _)
    rcases le_or_gt r i.val with hr | hr
    · exact Or.inl (Nat.mul_le_mul_right L hr)
    · exact Or.inr (Nat.mul_le_mul_right L hr)
  rw [lift,coarse,mass_sub]
  have he : mass (Finset.range (r*L)) (total (cell (M:=M) L) x) = 0 := by
    simp only [mass,total,Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun i _ => hz i)
  rw [he,sub_zero,lift]

theorem uniform (hl : 0 < L) (hx : mass (Finset.range (M*L)) x = 0) (n : ℕ) :
    let T := two (cell (M:=M) L) (band L)
    let y := (step T (2/5))^[n] x
    mass (Finset.range (M*L)) y = 0 ∧
    en (Finset.range (M*L)) y ≤ ((9/25:ℝ)^n)*en (Finset.range (M*L)) x := by
  simpa only [show weight 3 = 2/5 by norm_num [weight],
    show (shrink 3)^2 = 9/25 by norm_num [shrink]] using iterations (strip M hl) hx n

theorem nodal_rate (hl : 0 < L) (hx : mass (Finset.range (M*L)) x = 0) (n : ℕ)
    {j : ℕ} (hj : j ≤ M*L) :
    let T := two (cell (M:=M) L) (band L)
    (lift ((step T (2/5))^[n] x) j)^2 ≤ j * ((9/25:ℝ)^n*en (Finset.range (M*L)) x) :=
  (nodal_error hj _).trans (mul_le_mul_of_nonneg_left (uniform hl hx n).2 (Nat.cast_nonneg _))

end DDM.Patches

namespace DDM.Patches
open DDM.Chain
variable {I : Type*} [Fintype I] {F U : I → Finset ℕ} {G A B : Finset ℕ}
variable {m : ℝ} {x : ℕ → ℝ}

variable {M L : ℕ}

def tent (M L : ℕ) (j : ℕ) : ℝ := if j < M*L then 1 else -1

def plain (M L : ℕ) (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => tent M L
  | n+1 => step (total (band (M:=M+M) L)) (w n) (plain M L w n)

theorem tent_data (M L : ℕ) :
    mass (Finset.range ((M+M)*L)) (tent M L) = 0 ∧
    en (Finset.range ((M+M)*L)) (tent M L) = ↑((M+M)*L) := by
  have he : ∀ j, tent M L j * tent M L j = 1 := by
    intro j
    unfold tent
    split <;> norm_num
  constructor
  · rw [mass, Nat.add_mul,Finset.sum_range_add]
    have h1 : ∑ j ∈ Finset.range (M*L), tent M L j = ∑ _j ∈ Finset.range (M*L), (1:ℝ) :=
      Finset.sum_congr rfl (fun j hj => by simp [tent,Finset.mem_range.mp hj])
    rw [h1]
    simp [tent]
  · simp [en,dot,he]

theorem no_change {j : ℕ} (hj : j ∈ A) (hc : ∀ k ∈ A, x k = x j) :
    proj A x j = 0 := by
  have ha : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨j,hj⟩
  have hs : mass A x = A.card * x j := by
    rw [mass,Finset.sum_congr rfl hc]
    simp
  simp [proj,hj,avg,hs,mul_div_cancel_left₀ _ ha.ne']

theorem propagation (M : ℕ) (hl : 0 < L) (w : ℕ → ℝ) (n : ℕ) (j : ℕ)
    (hj : j/L+2*n < M ∨ M+2*n ≤ j/L) :
    plain M L w n j = tent M L j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have stop (i : Fin (M+M)) : proj (band L i) (plain M L w n) j = 0 := by
      by_cases h : j ∈ band L i
      · apply no_change h
        intro k hk
        have h1 := (Finset.mem_filter.mp h).2
        have h2 := (Finset.mem_filter.mp hk).2
        rw [ih k (by omega),ih j (by omega),tent,tent]
        simp only [← Nat.div_lt_iff_lt_mul hl]
        split <;> split <;> first | rfl | omega
      · exact (inside _ _).1 j h
    rw [plain,step,Pi.sub_apply,Pi.smul_apply,total,Finset.sum_apply,
      Finset.sum_eq_zero (fun i _ => stop i),smul_zero,sub_zero]
    exact ih _ (by omega)


theorem untouched (M : ℕ) (hl : 0 < L) (w : ℕ → ℝ) (n : ℕ)
    (s : Finset ℕ) (hs : ∀ j ∈ s, j/L+2*n < M ∨ M+2*n ≤ j/L) :
    en s (plain M L w n) = (s.card:ℝ) := by
  have ht : ∀ j ∈ s, plain M L w n j * plain M L w n j = 1 := by
    intro j hj
    rw [propagation M hl w n j (hs j hj),tent]
    split <;> norm_num
  rw [en,dot,Finset.sum_congr rfl ht]
  simp

theorem obstruction (hl : 0 < L) (w : ℕ → ℝ) (n : ℕ) (ht : 2*n ≤ M) :
    (↑((M-2*n)*L):ℝ) + ↑((M-2*n)*L) ≤
      en (Finset.range ((M+M)*L)) (plain M L w n) := by
  let A := Finset.range ((M-2*n)*L)
  let B := Finset.Ico ((M+2*n)*L) ((M+M)*L)
  have ha : (M-2*n)*L ≤ (M+2*n)*L := Nat.mul_le_mul_right L (by omega)
  have hb : (M+2*n)*L ≤ (M+M)*L := Nat.mul_le_mul_right L (by omega)
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact (Finset.mem_range.mp hj).not_ge (ha.trans (Finset.mem_Ico.mp hk).1)
  have hs : A ∪ B ⊆ Finset.range ((M+M)*L) := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (ha.trans hb))
    · exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have he := untouched M hl w n A (fun j hj => Or.inl (by
    have := (Nat.div_lt_iff_lt_mul hl).mpr (Finset.mem_range.mp hj)
    omega))
  have hf := untouched M hl w n B (fun j hj =>
    Or.inr ((Nat.le_div_iff_mul_le hl).mpr (Finset.mem_Ico.mp hj).1))
  have hc : B.card = (M-2*n)*L := by
    rw [show B = Finset.Ico _ _ from rfl,Nat.card_Ico,←Nat.sub_mul]
    congr 1
    omega
  rw [hc] at hf
  rw [show A.card = (M-2*n)*L from Finset.card_range _] at he
  rw [←congrArg₂ (· + ·) he hf,en,en,←dot_union hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => mul_self_nonneg _)


theorem no_uniform (hl : 0 < L) (n : ℕ) {r : ℝ} (hr : r < 1) :
    ∃ M : ℕ, 2*n < M ∧ ∀ w : ℕ → ℝ,
      r * en (Finset.range ((M+M)*L)) (tent M L) <
      en (Finset.range ((M+M)*L)) (plain M L w n) := by
  have hp : 0 < 1-r := by linarith
  obtain ⟨M,hm⟩ := exists_nat_gt (max (↑(2*n):ℝ) ((↑(2*n):ℝ)/(1-r)))
  have ht : 2*n < M := by exact_mod_cast (max_lt_iff.mp hm).1
  have hz := (div_lt_iff₀ hp).mp (max_lt_iff.mp hm).2
  refine ⟨M,ht,fun w => ?_⟩
  refine lt_of_lt_of_le ?_ (obstruction hl w n ht.le)
  rw [(tent_data M L).2,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub ht.le]
  linarith only [mul_lt_mul_of_pos_right hz (show (0:ℝ) < L by exact_mod_cast hl)]

end DDM.Patches
```

</details>

## When approximate local solves still contract

The size of an inexact local correction matters even if every subspace is visited. We follow the variational approach of [Xu and Zikatanov (2002), Lemma 4.1 and Theorem 4.2](https://doi.org/10.1090/S0894-0347-02-00398-3). See also [Zhang, §4.3.2, Theorem 4.17 and Corollary 4.21](https://lsec.cc.ac.cn/~zhangcs/pub/course2023/mgnote.pdf#page=128). The Lean statement below specifies the local hypotheses explicitly and uses an ordered list, so repeated visits are allowed.

### Local dissipation

Let $V$ be a nonzero real Hilbert space and $W_i$ closed subspaces with orthogonal projections $P_i$. In a finite sweep visit $1,\ldots,m$ in order. Write $J_i$ for the bounded linear **error update**, $K_i=J_i^*$ and $T=J_m\cdots J_1$. Require, for all $x$, that $J_ix-x\in W_i$ and

```math
\Vert J_i x-(I-P_i)x\Vert^2\le\theta_i\Vert P_i x\Vert^2,\qquad 0\le\theta_i<1.
```

Set $D_i=I-K_iJ_i$. Orthogonality gives

```math
\langle D_i x,x\rangle
=\Vert P_i x\Vert^2-\Vert J_i x-(I-P_i)x\Vert^2
\ge (1-\theta_i)\Vert P_i x\Vert^2.
```

The restriction of $D_i$ to $W_i$ is invertible (`inverse_local`). Its kernel on $V$ is $W_i^\perp$. In particular $J_i=I-\omega_i P_i$ works for $0<\omega_i<2$, and $D_i$ acts on $W_i$ by the factor $\omega_i(2-\omega_i)$ (`damped`, `local_weight`).

### The cost of a decomposition

For $u=\sum_i v_i$ with $v_i\in W_i$ let $w_i=\sum_{j>i}v_j$. Choose the unique $z_i\in W_i$ satisfying

```math
D_i z_i=v_i+(I-K_i)w_i,\qquad d=\sum_i\langle D_i z_i,z_i\rangle.
```

The right side is local because $J_i$ fixes $W_i^\perp$. The recursion `Cost` stores $v_i+w_i=D_i z_i+K_iw_i$ and the remaining cost. A finite cost exists exactly on the algebraic sum of the visited spaces.

Completing a square at each visit yields $2\langle x,u\rangle\le\Vert x\Vert^2-\Vert Tx\Vert^2+d$. For $u=(I-T^*T)x$, the projected intermediate errors attain equality (`bound`, `realize`). When every $u$ has a decomposition, apply uniform boundedness to the functionals $u\mapsto\langle x,u\rangle$ indexed by $\Vert x\Vert^2-\Vert Tx\Vert^2\le 1$. This gives a positive lower bound for the sweep loss on unit vectors (`coercive`). Solving the resulting coercive equation yields an attained minimum cost for each $u$.

```math
\boxed{\Vert T\Vert^2<1\quad\Longleftrightarrow\quad W_1+\cdots+W_m=V}
```

Under this coverage condition let $C$ be the supremum over unit $u$ of the minimum cost. For $c\ge1$, the existence of decompositions costing at most $c\Vert u\Vert^2$ for all $u$ is equivalent to $\Vert T\Vert^2\le 1-1/c$. Taking the least such constant gives

```math
C=\sup_{\Vert u\Vert=1}\min_{\sum_i v_i=u,\ v_i\in W_i}d,\qquad
\boxed{\Vert T\Vert^2=1-\frac1C}.
```

This is a strict **operator norm** criterion. Density of the sum alone does not give the required algebraic coverage. The argument assumes linear local error maps with adjoints and a relative error bound. It does not certify a nonlinear surrogate from test-set accuracy.

### Recovering exact Schwarz

When $J_i=I-P_i$, the sweep is exactly [the sequential correction](DDM/Many.lean). Now $z_i=v_i+P_iw_i$ and orthogonality gives $\Vert z_i\Vert^2=\Vert v_i+w_i\Vert^2-\Vert w_i\Vert^2+\Vert P_i w_i\Vert^2$. Summing cancels the intermediate tail energies.

```math
d=\Vert u\Vert^2+\sum_i\Vert P_i w_i\Vert^2,\qquad C=1+c_0.
```

`exact_cost` proves both directions at the level of individual decompositions. `exact_budget` identifies the admissible constants with the shifted constants of [the exact XZ proof](DDM/XZ.lean).

## Replaying the mesh and inexact proofs

The independent supplement `ClassicalDD.lean` imports `DDM.Many`, `DDM.Robin` and `DDM.XZ`. With Lean 4.36.0 and [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), compilation with warnings as errors, `leanchecker` and the declaration audit passed. The 204 individual axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

| Namespace under `DDM` | Theorems | Definitions | Main checks |
|---|---:|---:|---|
| `Chain` | 116 | 34 | `optimal_one`, `optimal_two`, `worst_orbit`, `nodal_two`, `stable` |
| `InexactXZ` | 43 | 11 | `strict_iff`, `identity`, `exact_product`, `exact_budget` |

Each arrow below follows a direct reference in the proof body. The replay exports **284 declarations** including helpers and **1,295 directed links** from their types or bodies to this supplement and project modules. The JSON retains external library references separately. These counts are independent of the core inventory and its CI.

```mermaid
flowchart LR
  subgraph Mesh["Uniform mesh"]
    optimal_two --> two_bounds --> two_bound --> two_quadratic
    optimal_two --> sharp_top --> overlap_eigen
    sweep_rate --> exact_tail --> exact_powers --> sweep_trace
    worst_orbit --> exact_tail
  end
  subgraph Hilbert["Inexact corrections"]
    identity --> sharp --> coercive --> represent --> inverse_local
    identity --> strict_iff --> coercive
    sharp --> minimum --> realize
    exact_budget --> exact_cost --> charge
  end
```

After [building the core](#replaying-the-proofs-and-rebuilding-the-figures), save the Python block as `replay_grid.py` in the repository root. Run `lake env python replay_grid.py`. It extracts the Lean block, checks its digest, compiles it in a temporary directory, replays the module and checks the proof graph. The directory printed at startup contains `classicaldd.json`, `edges5.txt` and the per-declaration audit source.

<details>
<summary>Replay and export the proof dependencies · Python</summary>

```python
from pathlib import Path
import hashlib, json, os, re, subprocess
import tempfile
root = Path.cwd()
md = (root / "README.md").read_text(encoding="utf-8")
parts = re.findall(r"^```lean4 ClassicalDD\n(.*?)^```$", md, re.M | re.S)
assert len(parts) == 1, "Expected the classicaldd source exactly once"
src = parts[0].encode()
want_source = '5dc2e2fdec8b43b86f04fece24e1dad123e451878fc186abe28a91f343f24cce'
assert hashlib.sha256(src).hexdigest() == want_source
assert not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b", src)
out = Path(tempfile.mkdtemp(prefix="ddm-check-"))
print("Artifacts", out)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)] + paths)
os.chdir(out)
Path("ClassicalDD.lean").write_bytes(src)
subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                "-o", "ClassicalDD.olean", "ClassicalDD.lean"], check=True)
subprocess.run(["leanchecker", "-v", "ClassicalDD"], check=True)
print("Lean source SHA-256", hashlib.sha256(src).hexdigest())
audit = (root / "Scripts/Audit.lean").read_text(encoding="utf-8").split("#print axioms")[0]
audit = audit.replace("import DDM\n", "import ClassicalDD\n")
audit = audit.replace("mod == `DDM || mod.getRoot == `DDM", "mod == `ClassicalDD")
audit = audit.replace("Verification/kernel.json", "classicaldd.json")
audit = audit.replace("in DDM modules", "in the classicaldd")
ns, names = "", []
for line in src.decode().splitlines():
    if line.startswith("namespace "):
        ns = line.split()[1]
    m = re.match(r"(theorem|def) ([\w.]+)", line)
    if m:
        names.append(ns + "." + m[2])
audit += "".join("#print axioms " + name + "\n" for name in names)
Path("InspectClassicalDD.lean").write_bytes(audit.encode())
subprocess.run(["lean", "InspectClassicalDD.lean"], check=True)
nodes = json.loads(Path("classicaldd.json").read_bytes())
records = {n["id"]: n for n in nodes}
assert set(names) <= records.keys()
print(sum(records[n]["kind"] == "theorem" for n in names), "named theorems")
arcs = sorted((n["id"], ref) for n in nodes
              for ref in set(n["typeRefs"] + n["bodyRefs"])
              if ref in records or ref.startswith(("DDM.", "FEMNO.")))
Path("edges5.txt").write_bytes("".join(f"{s} -> {t}\n" for s, t in arcs).encode())
print(len(names), "named declarations,", len(nodes), "total,", len(arcs), "direct edges")
digest = hashlib.sha256(Path("edges5.txt").read_bytes()).hexdigest()
print("Edge SHA-256", digest)
assert (len(names), len(nodes), len(arcs)) == (204, 284, 1295)
assert digest == "95f93d9d71516c904c1ac2aa35bde8693161bd09477a47d6b1b0c3bfa756fdef"
```

</details>

<details>
<summary>ClassicalDD.lean · 159 named theorems</summary>

```lean4 ClassicalDD
module
public import DDM.Many
public import DDM.Robin
public import DDM.XZ

@[expose] public section
noncomputable section
open Filter Topology
namespace DDM.Chain
variable {A O B F G : Finset ℕ} {x y : ℕ → ℝ} {p k : ℕ} {a b c : ℝ}

def mass (F : Finset ℕ) (x : ℕ → ℝ) := ∑ i ∈ F, x i
def dot (F : Finset ℕ) (x y : ℕ → ℝ) := ∑ i ∈ F, x i * y i
def en (F : Finset ℕ) (x : ℕ → ℝ) := dot F x x
def inc (u : ℕ → ℝ) (i : ℕ) := u (i+1) - u i
def lift (x : ℕ → ℝ) (n : ℕ) := mass (Finset.range n) x

theorem telescope (u : ℕ → ℝ) (n : ℕ) : lift (inc u) n = u n - u 0 :=
  Finset.sum_range_sub u n

theorem grounded (x : ℕ → ℝ) : lift x 0 = 0 := by simp [lift,mass]

theorem invert (x : ℕ → ℝ) : inc (lift x) = x := by
  funext i
  simp [inc,lift,mass,Finset.sum_range_succ]

theorem clamped {N : ℕ} (hx : mass (Finset.range N) x = 0) :
    lift x 0 = 0 ∧ lift x N = 0 ∧ inc (lift x) = x := ⟨grounded x, hx, invert x⟩

theorem stiffness (F : Finset ℕ) (u v : ℕ → ℝ) (h : ℝ) :
    (∑ i ∈ F, h * ((inc u i)/h) * ((inc v i)/h)) = dot F (inc u) (inc v)/h := by
  unfold dot
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hz : h = 0
  · simp [hz]
  field_simp

theorem mass_add (F : Finset ℕ) (x y : ℕ → ℝ) :
    mass F (x+y) = mass F x + mass F y := by simp [mass,Finset.sum_add_distrib]

theorem mass_sub (F : Finset ℕ) (x y : ℕ → ℝ) :
    mass F (x-y) = mass F x - mass F y := by simp [mass,Finset.sum_sub_distrib]

theorem mass_smul (F : Finset ℕ) (a : ℝ) (x : ℕ → ℝ) :
    mass F (a • x) = a * mass F x := by simp [mass,Finset.mul_sum]

theorem mass_union (hd : Disjoint F G) (x : ℕ → ℝ) :
    mass (F ∪ G) x = mass F x + mass G x := Finset.sum_union hd

theorem dot_union (hd : Disjoint F G) (x y : ℕ → ℝ) :
    dot (F ∪ G) x y = dot F x y + dot G x y := Finset.sum_union hd

theorem sym (F : Finset ℕ) (x y : ℕ → ℝ) : dot F x y = dot F y x := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem add_right (F : Finset ℕ) (x y z : ℕ → ℝ) :
    dot F x (y+z) = dot F x y + dot F x z := by simp [dot,mul_add,Finset.sum_add_distrib]

theorem sub_right (F : Finset ℕ) (x y z : ℕ → ℝ) :
    dot F x (y-z) = dot F x y - dot F x z := by simp [dot,mul_sub,Finset.sum_sub_distrib]

theorem scale (F : Finset ℕ) (x y : ℕ → ℝ) (a : ℝ) :
    dot F x (a • y) = a * dot F x y := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_left_comm]

theorem positive (F : Finset ℕ) (x : ℕ → ℝ) : 0 ≤ en F x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem vanish (hx : en F x = 0) : ∀ i ∈ F, x i = 0 := by
  intro i hi
  have he : x i*x i ≤ en F x := Finset.single_le_sum
    (f := fun j => x j*x j) (fun _ _ => mul_self_nonneg _) hi
  nlinarith only [he,hx]

theorem cauchy (F : Finset ℕ) (x : ℕ → ℝ) : mass F x ^ 2 ≤ F.card * en F x := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) x
  simpa [mass,en,dot,sq] using h

def localSpace (F : Finset ℕ) (x : ℕ → ℝ) :=
  (∀ i ∉ F, x i = 0) ∧ mass F x = 0

def avg (F : Finset ℕ) (x : ℕ → ℝ) := mass F x / (F.card:ℝ)

def proj (F : Finset ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  if i ∈ F then x i - avg F x else 0

theorem inside (F : Finset ℕ) (x : ℕ → ℝ) : localSpace F (proj F x) := by
  refine ⟨fun i hi => by simp [proj,hi],?_⟩
  unfold mass
  have h := Finset.sum_congr (s₁ := F) (s₂ := F) (f := proj F x)
    (g := fun i => x i - avg F x) rfl (fun i hi => by simp [proj,hi])
  rw [h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  by_cases he : F = ∅
  · simp [he]
  have hm : (F.card:ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  rw [avg,mul_div_cancel₀ _ hm]
  exact sub_self _

theorem enlarge (h : F ⊆ G) (hy : localSpace F y) (x : ℕ → ℝ) :
    dot G x y = dot F x y := by
  symm
  exact Finset.sum_subset h fun i _ hi => by rw [hy.1 _ hi, mul_zero]

theorem conservative (h : F ⊆ G) (hy : localSpace F y) : mass G y = 0 := by
  rw [← hy.2]
  exact (Finset.sum_subset h fun i _ hi => hy.1 i hi).symm

theorem formula (h : F ⊆ G) (x y : ℕ → ℝ) :
    dot G x (proj F y) = dot F x y - mass F x * avg F y := by
  rw [enlarge h (inside F y), dot,dot,mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  simp [proj,hi,mul_sub]

theorem variational (h : F ⊆ G) (hy : localSpace F y) (x : ℕ → ℝ) :
    dot G y (x-proj F x) = 0 := by
  rw [sub_right,formula h,hy.2,zero_mul,sub_zero,sym G,enlarge h hy,sym F,sub_self]

theorem minimum (h : F ⊆ G) (hy : localSpace F y) (x : ℕ → ℝ) :
    en G (x-y) = en G (x-proj F x) + en G (proj F x-y) := by
  have hv := variational h hy x
  have hw := variational h (inside F x) x
  simp only [en,sub_right,sym G (_ - _) _,sub_right] at *
  linarith only [hv,hw,sym G x y,sym G x (proj F x),sym G y (proj F x)]

end DDM.Chain

namespace DDM.Chain
variable {A O B F G : Finset ℕ} {x y : ℕ → ℝ} {p k : ℕ} {a b c : ℝ}

def Grid (A O B : Finset ℕ) : Prop :=
  Disjoint A O ∧ Disjoint A B ∧ Disjoint O B ∧
    A.card = B.card ∧ A.Nonempty ∧ O.Nonempty

def allE (A O B : Finset ℕ) := A ∪ O ∪ B
def width (F : Finset ℕ) : ℝ := F.card
def H (A O : Finset ℕ) := width A + width O
def low (A O : Finset ℕ) := width O / H A O
def ratio (A O : Finset ℕ) := width A / H A O

theorem width_pos (h : F.Nonempty) : 0 < width F := by
  unfold width
  exact_mod_cast Finset.card_pos.mpr h

theorem counts (h : Grid A O B) : 0 < width A ∧ 0 < width O ∧ width B = width A :=
  ⟨width_pos h.2.2.2.2.1,width_pos h.2.2.2.2.2,by simp [width,h.2.2.2.1]⟩

theorem Hpos (h : Grid A O B) : 0 < H A O := add_pos (counts h).1 (counts h).2.1

theorem fractions (h : Grid A O B) :
    0 < low A O ∧ 0 < ratio A O ∧ low A O + ratio A O = 1 := by
  refine ⟨div_pos (counts h).2.1 (Hpos h),div_pos (counts h).1 (Hpos h),?_⟩
  rw [low,ratio,←add_div,add_comm,← H,div_self (Hpos h).ne']

theorem cardinal (h : Grid A O B) :
    ((A ∪ O).card : ℝ) = H A O ∧ ((O ∪ B).card : ℝ) = H A O := by
  simp only [Finset.card_union_of_disjoint h.1, Finset.card_union_of_disjoint h.2.2.1,
    Nat.cast_add,H,width,h.2.2.2.1,add_comm,and_self]

theorem in_left (A O B : Finset ℕ) : A ∪ O ⊆ allE A O B := Finset.subset_union_left

theorem in_right (A O B : Finset ℕ) : O ∪ B ⊆ allE A O B := by
  rw [allE,Finset.union_assoc]
  exact Finset.subset_union_right

theorem outer (h : Grid A O B) : Disjoint (A ∪ O) B :=
  Finset.disjoint_union_left.mpr ⟨h.2.1,h.2.2.1⟩

theorem decompose (h : Grid A O B) (x : ℕ → ℝ) :
    mass (allE A O B) x = mass A x + mass O x + mass B x := by
  rw [allE,mass_union (outer h),mass_union h.1]

theorem partition (h : Grid A O B) (x : ℕ → ℝ) :
    en (allE A O B) x = en A x + en O x + en B x := by
  unfold en
  rw [allE,dot_union (outer h),dot_union h.1]

def sumOp (A O B : Finset ℕ) (x : ℕ → ℝ) := proj (A ∪ O) x + proj (O ∪ B) x

theorem sum_balanced (A O B : Finset ℕ) (x : ℕ → ℝ) :
    mass (allE A O B) (sumOp A O B x) = 0 := by
  rw [sumOp,mass_add,conservative (in_left A O B) (inside _ _),
    conservative (in_right A O B) (inside _ _),zero_add]

theorem self_adjoint (h : F ⊆ G) (x y : ℕ → ℝ) :
    dot G x (proj F y) = dot G y (proj F x) := by
  rw [formula h,formula h,sym F,avg,avg]
  ring

theorem sum_sym (A O B : Finset ℕ) (x y : ℕ → ℝ) :
    dot (allE A O B) x (sumOp A O B y) = dot (allE A O B) y (sumOp A O B x) := by
  rw [sumOp,sumOp,add_right,add_right,self_adjoint (in_left A O B),self_adjoint (in_right A O B)]

theorem sums (h : Grid A O B) (hx : mass (allE A O B) x = 0) :
    mass (A ∪ O) x = -mass B x ∧ mass (O ∪ B) x = -mass A x := by
  rw [decompose h] at hx
  rw [mass_union h.1, mass_union h.2.2.1]
  constructor <;> linarith

theorem quadratic (h : Grid A O B) (hx : mass (allE A O B) x = 0) :
    dot (allE A O B) x (sumOp A O B x) =
    en (allE A O B) x + en O x - (mass A x ^ 2 + mass B x ^ 2)/H A O := by
  rw [sumOp, add_right, formula (in_left A O B), formula (in_right A O B),
    avg,avg,(cardinal h).1,(cardinal h).2,(sums h hx).1,(sums h hx).2,
    dot_union h.1,dot_union h.2.2.1,partition h]
  unfold en
  ring

theorem one_bound (h : Grid A O B) (hx : mass (allE A O B) x = 0) :
    low A O * en (allE A O B) x ≤ dot (allE A O B) x (sumOp A O B x) ∧
    dot (allE A O B) x (sumOp A O B x) ≤ 2 * en (allE A O B) x := by
  have h1 : mass A x ^ 2 + mass B x ^ 2 ≤ width A * (en A x+en B x) := by
    rw [mul_add]
    have he : mass B x ^ 2 ≤ width B * en B x := cauchy B x
    rw [(counts h).2.2] at he
    exact add_le_add (cauchy A x) he
  rw [quadratic h hx, partition h]
  have hH := Hpos h
  constructor
  · rw [low,div_mul_eq_mul_div,le_sub_iff_add_le,← add_div,div_le_iff₀ hH]
    unfold H at *
    linarith only [h1,mul_nonneg hH.le (positive O x),mul_nonneg (counts h).1.le (positive O x)]
  · have ht : 0 ≤ (mass A x ^ 2 + mass B x ^ 2)/H A O := by positivity
    linarith [positive A x,positive B x]

end DDM.Chain

namespace DDM.Chain
variable {A O B F G : Finset ℕ} {x y : ℕ → ℝ} {p k : ℕ} {a b c : ℝ}

def mark (F : Finset ℕ) (i : ℕ) : ℝ := if i ∈ F then 1 else 0
def slow (A B : Finset ℕ) := mark A - mark B

theorem mark_on (F : Finset ℕ) : mass F (mark F) = width F := by
  have h := Finset.sum_congr (s₁:=F) (s₂:=F) (f:=mark F) (g:=fun _ => (1:ℝ)) rfl
    (fun i hi => by simp [mark,hi])
  simpa [mass,width] using h

theorem mark_off (h : Disjoint F G) : mass F (mark G) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact ite_eq_right (Finset.disjoint_left.mp h hi)

theorem sample (h : F ⊆ G) (x : ℕ → ℝ) : dot G x (mark F) = mass F x := by
  calc
    _ = ∑ i ∈ F, x i * mark F i := by
      symm
      exact Finset.sum_subset h fun i _ hi => by simp [mark,hi]
    _ = _ := Finset.sum_congr rfl fun i hi => by simp [mark,hi]

theorem moment (A O B : Finset ℕ) (x : ℕ → ℝ) :
    dot (allE A O B) x (slow A B) = mass A x-mass B x := by
  have h1 : A ⊆ allE A O B := Finset.subset_union_left.trans (in_left A O B)
  have h2 : B ⊆ allE A O B := Finset.subset_union_right
  rw [slow,sub_right,sample h1,sample h2]

theorem slow_mass (h : Grid A O B) :
    mass A (slow A B) = width A ∧ mass O (slow A B) = 0 ∧ mass B (slow A B) = -width A := by
  rw [slow,mass_sub,mass_sub,mass_sub,mark_on,mark_off h.2.1,mark_off h.1.symm,
    mark_off h.2.2.1,mark_off h.2.1.symm,mark_on,(counts h).2.2]
  simp

theorem slow_live (h : Grid A O B) :
    mass (allE A O B) (slow A B) = 0 ∧ en (allE A O B) (slow A B) = 2*width A := by
  obtain ⟨ha,ho,hb⟩ := slow_mass h
  rw [decompose h,en,moment,ha,ho,hb]
  constructor <;> ring

theorem slow_eigen (h : Grid A O B) :
    sumOp A O B (slow A B) = low A O • slow A B := by
  have hx := (slow_live h).1
  have ha : avg (A ∪ O) (slow A B) = ratio A O := by
    rw [avg,(cardinal h).1,(sums h hx).1,(slow_mass h).2.2,neg_neg,ratio]
  have hb : avg (O ∪ B) (slow A B) = -ratio A O := by
    rw [avg,(cardinal h).2,(sums h hx).2,(slow_mass h).1,neg_div,ratio]
  have he := (fractions h).2.2
  funext i
  simp only [sumOp,Pi.add_apply,proj,ha,hb,Pi.smul_apply,smul_eq_mul]
  by_cases ia : i ∈ A
  · have io := Finset.disjoint_left.mp h.1 ia
    have ib := Finset.disjoint_left.mp h.2.1 ia
    simp [slow,mark,ia,io,ib]
    linarith
  by_cases io : i ∈ O
  · have ib := Finset.disjoint_left.mp h.2.2.1 io
    simp [slow,mark,ia,io,ib]
  by_cases ib : i ∈ B
  · simp [slow,mark,ia,io,ib]
    linarith
  · simp [slow,mark,ia,io,ib]

def level (A B : Finset ℕ) (x : ℕ → ℝ) :=
  ((mass A x - mass B x)/(2*width A)) • slow A B

def twoOp (A O B : Finset ℕ) (x : ℕ → ℝ) := sumOp A O B x + level A B x

theorem coarse_variational (h : Grid A O B) (x : ℕ → ℝ) (c : ℝ) :
    dot (allE A O B) (c • slow A B) (x - level A B x) = 0 := by
  have hp : 2*width A ≠ 0 := (mul_pos (by norm_num) (counts h).1).ne'
  have he : dot (allE A O B) (slow A B) (slow A B) = 2*width A := (slow_live h).2
  rw [sym,scale, sym _ (_ - _) _,sub_right,level,scale,he,div_mul_cancel₀ _ hp,
    sym _ (slow _ _) x, moment,sub_self,mul_zero]

theorem two_balanced (h : Grid A O B) (x : ℕ → ℝ) :
    mass (allE A O B) (twoOp A O B x) = 0 := by
  rw [twoOp,mass_add,sum_balanced,level,mass_smul,(slow_live h).1,mul_zero,zero_add]

theorem two_sym (A O B : Finset ℕ) (x y : ℕ → ℝ) :
    dot (allE A O B) x (twoOp A O B y) = dot (allE A O B) y (twoOp A O B x) := by
  rw [twoOp,twoOp,add_right,add_right,sum_sym,level,level,scale,scale,moment,moment]
  ring

theorem two_quadratic (h : Grid A O B) (hx : mass (allE A O B) x = 0) :
    dot (allE A O B) x (twoOp A O B x) =
      en (allE A O B) x + en O x - (mass A x ^ 2 + mass B x ^ 2)/H A O +
      (mass A x - mass B x)^2/(2*width A) := by
  rw [twoOp,add_right,quadratic h hx,level,scale,moment]
  ring

theorem two_bound (h : Grid A O B) (hx : mass (allE A O B) x = 0) :
    en (allE A O B) x ≤ dot (allE A O B) x (twoOp A O B x) ∧
    dot (allE A O B) x (twoOp A O B x) ≤ 2*en (allE A O B) x := by
  have hp := (counts h).1
  have hk := (counts h).2.1
  have hH := Hpos h
  have hc : (mass A x + mass B x)^2 ≤ width O * en O x := by
    rw [decompose h] at hx
    rw [show mass A x + mass B x = -mass O x by linarith, neg_sq]
    exact cauchy O x
  have hd : (mass A x - mass B x)^2 ≤ 2*width A*(en A x + en B x) := by
    have he : mass B x ^ 2 ≤ width B * en B x := cauchy B x
    rw [(counts h).2.2] at he
    have hf : mass A x ^ 2 ≤ width A * en A x := cauchy A x
    linarith only [sq_nonneg (mass A x + mass B x),he,hf]
  rw [two_quadratic h hx]
  constructor
  · have he : (mass A x ^ 2 + mass B x ^ 2)/H A O ≤
        en O x + (mass A x-mass B x)^2/(2*width A) := by
      have hs := div_le_div_of_nonneg_left (sq_nonneg (mass A x - mass B x))
        (by positivity : 0 < 2*width A) (by unfold H; linarith : 2*width A ≤ 2*H A O)
      apply le_trans _ (add_le_add le_rfl hs)
      field_simp
      unfold H
      linarith only [hc,mul_nonneg hp.le (positive O x),mul_nonneg hk.le (positive O x)]
    linarith only [he]
  · have hh := (div_le_iff₀ (by positivity : 0 < 2*width A)).mpr
      (show (mass A x - mass B x)^2 ≤ (en A x + en B x)*(2*width A) by rwa [mul_comm _ (2*_)])
    have he : 0 ≤ (mass A x ^ 2 + mass B x ^ 2)/H A O := by positivity
    linarith only [hh,he,partition h x]

end DDM.Chain

namespace DDM.Chain
variable {A O B F G : Finset ℕ} {x y : ℕ → ℝ} {p k : ℕ} {a b c : ℝ}

def left (p : ℕ) := Finset.Ico 0 p
def shared (p k : ℕ) := Finset.Ico p (p+k)
def right (p k : ℕ) := Finset.Ico (p+k) (p+k+p)

theorem mesh (hp : 0 < p) (hk : 0 < k) :
    Grid (left p) (shared p k) (right p k) := by
  unfold left shared right
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [Finset.disjoint_left, Finset.mem_Ico]; omega
  · simp only [Finset.disjoint_left, Finset.mem_Ico]; omega
  · simp only [Finset.disjoint_left, Finset.mem_Ico]; omega
  · rw [Nat.card_Ico, Nat.card_Ico]; omega
  · exact ⟨0,Finset.mem_Ico.mpr ⟨le_rfl,hp⟩⟩
  · exact ⟨p,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩

theorem mesh_edges (p k : ℕ) :
    allE (left p) (shared p k) (right p k) = Finset.range (p+k+p) := by
  unfold allE left shared right
  rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega),
    Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  ext i
  simp

theorem mesh_size (p k : ℕ) :
    width (left p) = p ∧ width (shared p k) = k := by
  simp [width,left,shared,Nat.card_Ico]

theorem physical_ratio (p k : ℕ) {h : ℝ} (hh : 0 < h) :
    low (left p) (shared p k) = ((k:ℝ)*h)/(((p:ℝ)+k)*h) := by
  rw [low,H,(mesh_size p k).1,(mesh_size p k).2, mul_div_mul_right _ _ hh.ne']

theorem local_lift {i l r : ℕ} (hx : localSpace (Finset.Ico l r) x)
    (hi : i ≤ l ∨ r ≤ i) : lift x i = 0 := by
  rcases hi with hi|hi
  · unfold lift mass
    apply Finset.sum_eq_zero
    intro j hj
    exact hx.1 j (by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega)
  · apply conservative _ hx
    intro j hj
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le hi)

theorem subspace (h : F ⊆ G) (hx : localSpace F x) : localSpace G x :=
  ⟨fun i hi => hx.1 i fun h0 => hi (h h0),conservative h hx⟩

theorem away (h : Disjoint F G) (hx : localSpace F x) : mass G x = 0 :=
  Finset.sum_eq_zero fun i hi => hx.1 i (Finset.disjoint_right.mp h hi)

theorem fixed (hx : localSpace F x) : proj F x = x := by
  funext i
  by_cases hi : i ∈ F
  · simp [proj,hi,avg,hx.2]
  · simp [proj,hi,hx.1 i hi]

theorem invisible (h : Disjoint F G) (hx : localSpace F x) : proj G x = 0 := by
  funext i
  by_cases hi : i ∈ G
  · simp [proj,hi,avg,away h hx,hx.1 i (Finset.disjoint_right.mp h hi)]
  · simp [proj,hi]

theorem bubble (h : 1 < F.card) : ∃ x, localSpace F x ∧ 0 < en F x := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp h
  let x := fun t : ℕ => (if t = i then (1:ℝ) else 0) - (if t = j then 1 else 0)
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro t ht
    have h1 : t ≠ i := by rintro rfl; exact ht hi
    have h2 : t ≠ j := by rintro rfl; exact ht hj
    simp [x,h1,h2]
  · simp [mass,x,Finset.sum_sub_distrib,hi,hj]
  · refine lt_of_le_of_ne (positive F x) ?_
    intro he
    have hz := vanish he.symm i hi
    simp [x,hij] at hz

theorem overlap_eigen (h : Grid A O B) (hx : localSpace O x) :
    sumOp A O B x = (2:ℝ) • x ∧ twoOp A O B x = (2:ℝ) • x := by
  have hs : sumOp A O B x = (2:ℝ) • x := by
    rw [sumOp, fixed (subspace Finset.subset_union_right hx),
      fixed (subspace Finset.subset_union_left hx),two_smul ℝ]
  refine ⟨hs,?_⟩
  rw [twoOp,hs,level,away h.1.symm hx,away h.2.2.1 hx]
  simp

theorem exterior_eigen (h : Grid A O B) (hx : localSpace A x) :
    twoOp A O B x = x := by
  have hd := Finset.disjoint_union_right.mpr ⟨h.1,h.2.1⟩
  rw [twoOp,sumOp,fixed (subspace Finset.subset_union_left hx),
    invisible hd hx,level,hx.2,away h.2.1 hx]
  simp

def Mode (F : Finset ℕ) (T : (ℕ → ℝ) → ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ x, mass F x = 0 ∧ 0 < en F x ∧ T x = a • x

theorem sharp_low (h : Grid A O B) :
    Mode (allE A O B) (sumOp A O B) (low A O) := by
  refine ⟨slow A B,(slow_live h).1,?_,slow_eigen h⟩
  rw [(slow_live h).2]
  exact mul_pos (by norm_num) (counts h).1

theorem sharp_two (h : Grid A O B) (ha : 1 < A.card) :
    Mode (allE A O B) (twoOp A O B) 1 := by
  obtain ⟨x,hx,hp⟩ := bubble ha
  have hh : A ⊆ allE A O B := Finset.subset_union_left.trans (in_left A O B)
  refine ⟨x,conservative hh hx,?_,by rw [exterior_eigen h hx,one_smul]⟩
  unfold en
  rwa [enlarge hh hx]

theorem sharp_top (h : Grid A O B) (ho : 1 < O.card) :
    Mode (allE A O B) (sumOp A O B) 2 ∧ Mode (allE A O B) (twoOp A O B) 2 := by
  obtain ⟨x,hx,hp⟩ := bubble ho
  have hh : O ⊆ allE A O B := Finset.subset_union_right.trans (in_left A O B)
  have he : 0 < en (allE A O B) x := by unfold en; rwa [enlarge hh hx]
  exact ⟨⟨x,conservative hh hx,he,(overlap_eigen h hx).1⟩,
    ⟨x,conservative hh hx,he,(overlap_eigen h hx).2⟩⟩

end DDM.Chain

namespace DDM.Chain
variable {A O B F G : Finset ℕ} {x y : ℕ → ℝ} {p k : ℕ} {a b c : ℝ}

variable {T : (ℕ → ℝ) → ℕ → ℝ} {q ω : ℝ}

def Symmetric (F : Finset ℕ) (T : (ℕ → ℝ) → ℕ → ℝ) :=
  ∀ x y, dot F x (T y) = dot F y (T x)

def Bounds (F : Finset ℕ) (T : (ℕ → ℝ) → ℕ → ℝ) (a : ℝ) :=
  Symmetric F T ∧ ∀ x, mass F x = 0 → mass F (T x) = 0 ∧
    a * en F x ≤ dot F x (T x) ∧ dot F x (T x) ≤ 2 * en F x

theorem one_bounds (h : Grid A O B) :
    Bounds (allE A O B) (sumOp A O B) (low A O) :=
  ⟨sum_sym A O B,fun x hx => ⟨sum_balanced A O B x,one_bound h hx⟩⟩

theorem two_bounds (h : Grid A O B) :
    Bounds (allE A O B) (twoOp A O B) 1 := by
  refine ⟨two_sym A O B,fun x hx => ⟨two_balanced h x,?_⟩⟩
  rw [one_mul]
  exact two_bound h hx

theorem add_left (F : Finset ℕ) (x y z : ℕ → ℝ) :
    dot F (x+y) z = dot F x z + dot F y z := by
  rw [sym,add_right,sym F z x,sym F z y]

theorem sub_left (F : Finset ℕ) (x y z : ℕ → ℝ) :
    dot F (x-y) z = dot F x z - dot F y z := by
  rw [sym,sub_right,sym F z x,sym F z y]

theorem scale_left (F : Finset ℕ) (x y : ℕ → ℝ) (c : ℝ) :
    dot F (c • x) y = c * dot F x y := by rw [sym,scale,sym]

theorem homogeneous (F : Finset ℕ) (x : ℕ → ℝ) (c : ℝ) :
    en F (c • x) = c^2 * en F x := by rw [en,en,scale_left,scale,sq,mul_assoc]

theorem polar (ht : Symmetric F T) (x y : ℕ → ℝ) :
    dot F (x+y) (T (x+y)) - dot F (x-y) (T (x-y)) = 4*dot F y (T x) := by
  rw [add_left,sub_left,ht x (x+y),ht y (x+y),ht x (x-y),ht y (x-y),
    add_left,add_left,sub_left,sub_left,ht x y]
  ring

theorem parallelogram (F : Finset ℕ) (x y : ℕ → ℝ) :
    en F (x+y) + en F (x-y) = 2*(en F x+en F y) := by
  unfold en
  simp only [add_left,sub_left,add_right,sub_right]
  ring

theorem transfer (ht : Symmetric F T)
    (hb : ∀ z, mass F z = 0 → |dot F z (T z)| ≤ q*en F z)
    (hq : 0 < q) (hx : mass F x = 0) (hy : mass F (T x) = 0) :
    en F (T x) ≤ q^2 * en F x := by
  have hp := (abs_le.mp (hb (T x + q • x) (by rw [mass_add,mass_smul,hx,hy];ring))).2
  have hm := (abs_le.mp (hb (T x - q • x) (by rw [mass_sub,mass_smul,hx,hy];ring))).1
  have hc := polar ht (T x) (q • x)
  rw [ht (q • x) (T x)] at hc
  have he : dot F (T x) (T (q • x)) = q * en F (T x) := by
    rw [ht,scale_left,ht x (T x),en]
  rw [he] at hc
  have hn := parallelogram F (T x) (q • x)
  rw [homogeneous] at hn
  apply le_of_mul_le_mul_left _ hq
  linarith only [hp,hm,hc,congrArg (fun v => q*v) hn]

def step (T : (ℕ → ℝ) → ℕ → ℝ) (ω : ℝ) (x : ℕ → ℝ) := x - ω • T x
def optimum (a : ℝ) := 2/(2+a)
def factor (a : ℝ) := (2-a)/(2+a)

theorem step_sym (ht : Symmetric F T) (ω : ℝ) : Symmetric F (step T ω) := by
  intro x y
  rw [step,step,sub_right,sub_right,scale,scale,ht x y,sym F x y]

theorem step_live (ht : Bounds F T a) (ω : ℝ) (hx : mass F x = 0) :
    mass F (step T ω x) = 0 := by
  rw [step,mass_sub,mass_smul,hx,(ht.2 x hx).1]
  ring

theorem factor_range (ha : 0 < a) (hu : a < 2) : 0 < factor a ∧ factor a < 1 := by
  unfold factor
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith : 0 < 2+a)).mpr
    (by linarith)⟩

theorem rayleigh (ht : Bounds F T a) (ha : 0 < a) (hx : mass F x = 0) :
    |dot F x (step T (optimum a) x)| ≤ factor a * en F x := by
  obtain ⟨_,hl,hu⟩ := ht.2 x hx
  rw [step,sub_right,scale,← en,optimum,factor,abs_le]
  have hd : 0 < 2+a := by linarith
  constructor <;> field_simp <;> linarith only [hl,hu]

theorem energy_rate (ht : Bounds F T a) (ha : 0 < a) (hu : a < 2)
    (hx : mass F x = 0) :
    en F (step T (optimum a) x) ≤ factor a ^ 2 * en F x :=
  transfer (step_sym ht.1 _) (fun _ hz => rayleigh ht ha hz)
    (factor_range ha hu).1 hx (step_live ht _ hx)

theorem iterate_rate (ht : Bounds F T a) (ha : 0 < a) (hu : a < 2)
    (hx : mass F x = 0) (n : ℕ) :
    mass F ((step T (optimum a))^[n] x) = 0 ∧
    en F ((step T (optimum a))^[n] x) ≤ (factor a ^ 2)^n * en F x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ⟨step_live ht _ ih.1, (energy_rate ht ha hu ih.1).trans
      (mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _))⟩

theorem converge (ht : Bounds F T a) (ha : 0 < a) (hu : a < 2)
    (hx : mass F x = 0) :
    Tendsto (fun n => en F ((step T (optimum a))^[n] x)) atTop (𝓝 0) := by
  obtain ⟨hp,hq⟩ := factor_range ha hu
  have hm := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (factor a))
    (by nlinarith : factor a^2 < 1)).mul_const (en F x)
  rw [zero_mul] at hm
  exact squeeze_zero (fun _ => positive _ _) (fun n => (iterate_rate ht ha hu hx n).2) hm

end DDM.Chain

namespace DDM.Chain
variable {A O B F G : Finset ℕ} {x y : ℕ → ℝ} {p k : ℕ} {a b c : ℝ}

variable {T : (ℕ → ℝ) → ℕ → ℝ} {q ω : ℝ}

def Guarantee (F : Finset ℕ) (T : (ℕ → ℝ) → ℕ → ℝ) (ω q : ℝ) :=
  ∀ x, mass F x = 0 → en F (step T ω x) ≤ q^2 * en F x

theorem endpoint (ht : Mode F T a) (hg : Guarantee F T ω q) (hq : 0 ≤ q) :
    |1-ω*a| ≤ q := by
  obtain ⟨x,hx,hp,he⟩ := ht
  have hm := hg x hx
  have hs : step T ω x = (1-ω*a) • x := by
    rw [step,he,sub_smul,one_smul,mul_smul]
  rw [hs,homogeneous] at hm
  have h := le_of_mul_le_mul_right hm hp
  nlinarith [sq_abs (1-ω*a)]

theorem optimality (ha : 0 < a) (hl : Mode F T a) (hu : Mode F T 2)
    (hg : Guarantee F T ω q) (hq : 0 ≤ q) :
    factor a ≤ q ∧ (q = factor a → ω = optimum a) := by
  have h1 := (abs_le.mp (endpoint hl hg hq)).2
  have h2 := (abs_le.mp (endpoint hu hg hq)).1
  have hd : 0 < 2+a := by linarith
  constructor
  · rw [factor,div_le_iff₀ hd]
    linarith only [h1,mul_le_mul_of_nonneg_left h2 ha.le]
  · intro he
    have hc : q*(2+a) = 2-a := (eq_div_iff hd.ne').mp he
    have hω : ω*a = 1-q := by linarith only [h1,mul_le_mul_of_nonneg_left h2 ha.le,hc]
    rw [optimum,eq_div_iff hd.ne']
    apply (mul_left_cancel₀ ha.ne')
    linarith only [hc,congrArg (fun t => (2+a)*t) hω]

def Sharp (F : Finset ℕ) (T : (ℕ → ℝ) → ℕ → ℝ) (a : ℝ) :=
  Guarantee F T (optimum a) (factor a) ∧
  ∀ ω q : ℝ, 0 ≤ q → Guarantee F T ω q →
    factor a ≤ q ∧ (q = factor a → ω = optimum a)

theorem sharp (ht : Bounds F T a) (ha : 0 < a) (hu : a < 2)
    (hl : Mode F T a) (hh : Mode F T 2) : Sharp F T a :=
  ⟨fun _ hx => energy_rate ht ha hu hx, fun _ _ hq hg => optimality ha hl hh hg hq⟩

theorem optimal_one (h : Grid A O B) (ho : 1 < O.card) :
    Sharp (allE A O B) (sumOp A O B) (low A O) := by
  obtain ⟨h1,h2,h3⟩ := fractions h
  exact sharp (one_bounds h) h1 (by linarith) (sharp_low h) (sharp_top h ho).1

theorem optimal_two (h : Grid A O B) (ha : 1 < A.card) (ho : 1 < O.card) :
    Sharp (allE A O B) (twoOp A O B) 1 :=
  sharp (two_bounds h) one_pos (by norm_num) (sharp_two h ha) (sharp_top h ho).2

theorem factor_two : optimum 1 = 2/3 ∧ factor 1 = 1/3 := by norm_num [factor,optimum]

theorem corrected (h : Grid A O B) (hx : mass (allE A O B) x = 0) (n : ℕ) :
    en (allE A O B) ((step (twoOp A O B) (2/3))^[n] x) ≤
      (1/9:ℝ)^n * en (allE A O B) x := by
  have ht := (iterate_rate (two_bounds h) one_pos (by norm_num) hx n).2
  rw [factor_two.1,factor_two.2,show ((1:ℝ)/3)^2 = 1/9 by norm_num] at ht
  exact ht

theorem gap_one {p k : ℕ} (hp : 0 < p) (hk : 0 < k) :
    factor (low (left p) (shared p k)) = (2*(p:ℝ)+k)/(2*(p:ℝ)+3*k) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [factor,low,H,(mesh_size p k).1,(mesh_size p k).2]
  field_simp
  ring

end DDM.Chain

namespace DDM.Chain
variable {A O B F G : Finset ℕ} {x y : ℕ → ℝ} {p k : ℕ} {a b c : ℝ}

def solve (F : Finset ℕ) (x : ℕ → ℝ) := x - proj F x
def sweep (A O B : Finset ℕ) (x : ℕ → ℝ) := solve (O ∪ B) (solve (A ∪ O) x)

theorem solve_const {i : ℕ} (hi : i ∈ F) (x : ℕ → ℝ) : solve F x i = avg F x := by
  simp [solve,proj,hi]

theorem solve_out {i : ℕ} (hi : i ∉ F) (x : ℕ → ℝ) : solve F x i = x i := by
  simp [solve,proj,hi]

theorem solve_mass (h : F ⊆ G) (x : ℕ → ℝ) : mass G (solve F x) = mass G x := by
  rw [solve,mass_sub,conservative h (inside _ _),sub_zero]

theorem sweep_mass (A O B : Finset ℕ) (x : ℕ → ℝ) :
    mass (allE A O B) (sweep A O B x) = mass (allE A O B) x := by
  rw [sweep,solve_mass (in_right A O B),solve_mass (in_left A O B)]

theorem constant_sum (hx : ∀ i ∈ F, x i = a) : mass F x = width F * a := by
  rw [mass,Finset.sum_congr rfl hx,Finset.sum_const,nsmul_eq_mul,width]

theorem constant_energy (hx : ∀ i ∈ F, x i = a) : en F x = width F * a^2 := by
  rw [en,dot]
  have hs : ∀ i ∈ F, x i*x i = a^2 := fun i hi => by rw [hx i hi,sq]
  rw [Finset.sum_congr rfl hs,Finset.sum_const,nsmul_eq_mul,width]

theorem first_trace (h : Grid A O B) (hx : mass (allE A O B) x = 0) :
    avg (A ∪ O) x = -(mass B x/H A O) := by
  rw [avg,(cardinal h).1,(sums h hx).1,neg_div]

theorem second_trace (h : Grid A O B) (hx : mass (allE A O B) x = 0) :
    avg (O ∪ B) (solve (A ∪ O) x) = ratio A O * (mass B x/H A O) := by
  have hs : mass (allE A O B) (solve (A ∪ O) x) = 0 := (solve_mass (in_left A O B) x).trans hx
  have hc : ∀ i ∈ A, solve (A ∪ O) x i = -(mass B x/H A O) :=
    fun _ hi => (solve_const (Finset.mem_union_left O hi) x).trans (first_trace h hx)
  rw [avg,(sums h hs).2,(cardinal h).2,constant_sum hc,ratio]
  ring

theorem sweep_values (h : Grid A O B) (hx : mass (allE A O B) x = 0) :
    (∀ i ∈ A, sweep A O B x i = -(mass B x/H A O)) ∧
    (∀ i ∈ O ∪ B, sweep A O B x i = ratio A O * (mass B x/H A O)) := by
  constructor
  · intro i hi
    have he := Finset.disjoint_left.mp (Finset.disjoint_union_right.mpr ⟨h.1,h.2.1⟩) hi
    rw [sweep,solve_out he,solve_const (Finset.mem_union_left O hi),first_trace h hx]
  · intro i hi
    rw [sweep, solve_const hi, second_trace h hx]

theorem sweep_trace (h : Grid A O B) (hx : mass (allE A O B) x = 0) :
    mass B (sweep A O B x) = ratio A O ^ 2 * mass B x := by
  rw [constant_sum (fun i hi => (sweep_values h hx).2 i (Finset.mem_union_right O hi)),
    (counts h).2.2,ratio]
  ring

theorem sweep_energy (h : Grid A O B) (hx : mass (allE A O B) x = 0) :
    en (allE A O B) (sweep A O B x) =
      (mass B x / H A O)^2 * (width A + H A O * ratio A O ^ 2) := by
  have he : Disjoint A (O ∪ B) := Finset.disjoint_union_right.mpr ⟨h.1,h.2.1⟩
  have hu : en (allE A O B) (sweep A O B x) =
      en A (sweep A O B x) + en (O ∪ B) (sweep A O B x) := by
    unfold en
    rw [allE,Finset.union_assoc,dot_union he]
  rw [hu,constant_energy (sweep_values h hx).1,constant_energy (sweep_values h hx).2,
    show width (O ∪ B) = H A O from (cardinal h).2]
  ring

theorem sweep_bound (h : Grid A O B) (hx : mass (allE A O B) x = 0) :
    en (allE A O B) (sweep A O B x) ≤ ratio A O ^ 2 * en (allE A O B) x := by
  have h1 := cauchy (A ∪ O) x
  rw [(cardinal h).1,(sums h hx).1,neg_sq] at h1
  have h2 : mass B x ^ 2 ≤ width B * en B x := cauchy B x
  rw [(counts h).2.2] at h2
  have ht : en (allE A O B) x = en (A ∪ O) x + en B x := dot_union (outer h) x x
  have hh := Hpos h
  have hp := (counts h).1
  rw [sweep_energy h hx,ht,ratio]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h1 hp.le,mul_le_mul_of_nonneg_left h2 hh.le]

theorem exact_powers (h : Grid A O B) (hx : mass (allE A O B) x = 0) (n : ℕ) :
    mass (allE A O B) ((sweep A O B)^[n] x) = 0 ∧
    mass B ((sweep A O B)^[n] x) = (ratio A O ^ 2)^n * mass B x := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    rw [Function.iterate_succ_apply',sweep_mass,ih.1,sweep_trace h ih.1,ih.2,pow_succ' (ratio A O ^ 2) n,mul_assoc]
    exact ⟨rfl,rfl⟩

theorem exact_tail (h : Grid A O B) (hx : mass (allE A O B) x = 0) (n : ℕ) :
    en (allE A O B) ((sweep A O B)^[n+1] x) =
    ((ratio A O ^ 2)^n)^2 * en (allE A O B) (sweep A O B x) := by
  obtain ⟨hz,he⟩ := exact_powers h hx n
  rw [Function.iterate_succ_apply',sweep_energy h hz,sweep_energy h hx,he]
  ring

theorem sweep_rate (h : Grid A O B) (hx : mass (allE A O B) x = 0) (n : ℕ) :
    en (allE A O B) ((sweep A O B)^[n+1] x) ≤
    (ratio A O ^ (2*n+1))^2 * en (allE A O B) x := by
  rw [exact_tail h hx,pow_succ (ratio A O) (2*n),pow_mul,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sweep_bound h hx) (sq_nonneg _)

end DDM.Chain

namespace DDM.Chain
variable {A O B F G : Finset ℕ} {x y : ℕ → ℝ} {p k : ℕ} {a b c : ℝ}

def worst (A O B : Finset ℕ) := mark B - ratio A O • mark (A ∪ O)

theorem worst_data (h : Grid A O B) :
    mass (allE A O B) (worst A O B) = 0 ∧ mass B (worst A O B) = width A ∧
    en (allE A O B) (worst A O B) = width A + H A O * ratio A O ^ 2 := by
  have hl : ∀ i ∈ A ∪ O, worst A O B i = -ratio A O := by
    intro i hi
    have he := Finset.disjoint_left.mp (outer h) hi
    simp [worst,mark,hi,he]
  have hr : ∀ i ∈ B, worst A O B i = 1 := by
    intro i hi
    have he := Finset.disjoint_right.mp (outer h) hi
    simp [worst,mark,hi,he]
  have he : en (allE A O B) (worst A O B) =
      en (A ∪ O) (worst A O B) + en B (worst A O B) := dot_union (outer h) _ _
  have hp := Hpos h
  rw [he,allE,mass_union (outer h),constant_sum hl,constant_sum hr,constant_energy hl,
    constant_energy hr,show width (A ∪ O) = H A O from (cardinal h).1,(counts h).2.2]
  simp only [ratio,mul_neg,mul_div_cancel₀ _ hp.ne',mul_one,add_neg_cancel,neg_sq,one_pow,add_comm,and_self]

theorem worst_orbit (h : Grid A O B) :
    ∃ x, mass (allE A O B) x = 0 ∧ 0 < en (allE A O B) x ∧
      ∀ n : ℕ, en (allE A O B) ((sweep A O B)^[n+1] x) =
        (ratio A O ^ (2*n+1))^2 * en (allE A O B) x := by
  obtain ⟨hx,hb,he⟩ := worst_data h
  refine ⟨worst A O B,hx,?_,?_⟩
  · rw [he]
    exact add_pos_of_pos_of_nonneg (counts h).1 (mul_nonneg (Hpos h).le (sq_nonneg _))
  · intro n
    rw [exact_tail h hx,sweep_energy h hx,hb,he,pow_succ (ratio A O) (2*n),
      pow_mul,mul_pow,mul_assoc]
    rfl

theorem sweep_limit (h : Grid A O B) (hx : mass (allE A O B) x = 0) :
    Tendsto (fun n => en (allE A O B) ((sweep A O B)^[n] x)) atTop (𝓝 0) := by
  obtain ⟨h1,h2,h3⟩ := fractions h
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (ratio A O))
    (by nlinarith : ratio A O ^ 2 < 1)
  have hm := (ht.pow 2).mul_const (en (allE A O B) (sweep A O B x))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul] at hm
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact hm.congr' (Eventually.of_forall fun n => (exact_tail h hx n).symm)

theorem nodal_error {N i : ℕ} (hi : i ≤ N) (x : ℕ → ℝ) :
    (lift x i)^2 ≤ (i:ℝ) * en (Finset.range N) x := by
  have ht : en (Finset.range i) x ≤ en (Finset.range N) x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) (fun _ _ _ => mul_self_nonneg _)
  have hc := cauchy (Finset.range i) x
  rw [Finset.card_range] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))

theorem nodal_two (hp : 0 < p) (hk : 0 < k)
    (hx : mass (Finset.range (p+k+p)) x = 0) (n : ℕ) {i : ℕ} (hi : i ≤ p+k+p) :
    let T := twoOp (left p) (shared p k) (right p k)
    (lift ((step T (2/3))^[n] x) i)^2 ≤ i * ((1/9:ℝ)^n * en (Finset.range (p+k+p)) x) := by
  have hb := corrected (mesh hp hk) (x := x) (by rwa [mesh_edges]) n
  rw [mesh_edges] at hb
  exact (nodal_error hi _).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))

end DDM.Chain

namespace DDM.Chain
variable {A O B F G : Finset ℕ} {x y : ℕ → ℝ} {p k : ℕ} {a b c : ℝ}

def half (A O : Finset ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  if i ∈ A then x i else if i ∈ O then x i/2 else 0

theorem half_mass (h : Disjoint A O) (x : ℕ → ℝ) :
    mass (A ∪ O) (half A O x) = mass A x + mass O x/2 := by
  rw [mass_union h]
  have hl : mass A (half A O x) = mass A x := Finset.sum_congr rfl
    (fun i hi => by simp [half,hi])
  rw [hl]
  apply congrArg (fun t => mass A x + t)
  unfold mass
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun i hi => by simp [half,hi,Finset.disjoint_right.mp h hi])

theorem half_local (h : Disjoint A O) (hx : mass A x + mass O x/2 = 0) :
    localSpace (A ∪ O) (half A O x) := by
  refine ⟨?_,(half_mass h x).trans hx⟩
  intro i hi
  simp only [Finset.mem_union,not_or] at hi
  simp [half,hi]

theorem outside_slow (_h : Grid A O B) {i : ℕ} (hi : i ∉ allE A O B) :
    slow A B i = 0 := by
  have ha : i ∉ A := fun h1 => hi ((in_left A O B) (Finset.mem_union_left O h1))
  have hb : i ∉ B := fun h1 => hi (Finset.mem_union_right _ h1)
  simp [slow,mark,ha,hb]

theorem remainder (h : Grid A O B) (hx : localSpace (allE A O B) x) :
    localSpace (allE A O B) (x-level A B x) ∧
      mass A (x-level A B x) = mass B (x-level A B x) ∧
      en (allE A O B) (level A B x) + en (allE A O B) (x-level A B x) =
        en (allE A O B) x := by
  have he : dot (allE A O B) (level A B x) (x-level A B x) = 0 :=
    coarse_variational h x _
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    simp [level,hx.1 i hi,outside_slow h hi]
  · rw [mass_sub,hx.2,level,mass_smul,(slow_live h).1,mul_zero,sub_self]
  · rw [← sub_eq_zero, ← moment A O B]
    have hc := coarse_variational h x 1
    rw [sym]
    rwa [one_smul] at hc
  · rw [sub_right] at he
    simp only [en,sub_left,sub_right]
    rw [sym _ x (level _ _ _)]
    linarith only [he]

theorem divide (h : Grid A O B) (hx : localSpace (allE A O B) x)
    (hb : mass A x = mass B x) :
    localSpace (A ∪ O) (half A O x) ∧ localSpace (O ∪ B) (half B O x) ∧
    half A O x + half B O x = x ∧
    en (allE A O B) (half A O x) + en (allE A O B) (half B O x) ≤ en (allE A O B) x := by
  have hm := hx.2
  rw [decompose h] at hm
  refine ⟨half_local h.1 (by linarith),?_,?_,?_⟩
  · rw [Finset.union_comm O B]
    exact half_local h.2.2.1.symm (by linarith)
  · funext i
    by_cases ia : i ∈ A
    · simp [half,ia,Finset.disjoint_left.mp h.1 ia,Finset.disjoint_left.mp h.2.1 ia]
    by_cases ib : i ∈ B
    · simp [half,ia,ib,Finset.disjoint_right.mp h.2.2.1 ib]
    by_cases io : i ∈ O
    · simp [half,ia,ib,io]
    · simp [half,ia,ib,io,hx.1 i (by simp [allE,ia,ib,io])]
  · unfold en dot
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    by_cases ia : i ∈ A
    · simp [half,ia,Finset.disjoint_left.mp h.1 ia,Finset.disjoint_left.mp h.2.1 ia]
    by_cases ib : i ∈ B
    · simp [half,ia,ib,Finset.disjoint_right.mp h.2.2.1 ib]
    have io : i ∈ O := by simpa [allE,ia,ib] using hi
    simp only [half,ite_eq_right ia,ite_eq_right ib,ite_eq_left io]
    nlinarith [sq_nonneg (x i)]

theorem stable (h : Grid A O B) (hx : localSpace (allE A O B) x) :
    ∃ c : ℝ, ∃ u v : ℕ → ℝ, localSpace (A ∪ O) u ∧ localSpace (O ∪ B) v ∧
      c • slow A B + (u+v) = x ∧
      en (allE A O B) (c • slow A B) + en (allE A O B) u + en (allE A O B) v ≤
        en (allE A O B) x := by
  obtain ⟨hl,he,hc⟩ := remainder h hx
  obtain ⟨hu,hv,hd,ht⟩ := divide h hl he
  refine ⟨(mass A x-mass B x)/(2*width A),_,_,hu,hv,?_,?_⟩
  · rw [hd]
    exact add_sub_cancel _ _
  · rw [add_assoc]
    exact (add_le_add le_rfl ht).trans_eq hc

end DDM.Chain

namespace DDM.InexactXZ
open DDM.Projection
variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {P : Submodule ℝ V} [P.HasOrthogonalProjection] {Q R : V →L[ℝ] V}

def Local (P : Submodule ℝ V) [P.HasOrthogonalProjection] (Q R : V →L[ℝ] V) : Prop :=
  (∀ x y, inner ℝ (Q x) y = inner ℝ x (R y)) ∧ (∀ x, Q x-x ∈ P) ∧
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ x, ‖Q x-correct P x‖^2 ≤ θ*‖P.starProjection x‖^2

def change (Q : V →L[ℝ] V) (x : V) := ‖x‖^2-‖Q x‖^2
def defect (Q R : V →L[ℝ] V) := ContinuousLinearMap.id ℝ V - R.comp Q

theorem pairing (h : Local P Q R) (x y : V) :
    inner ℝ x (defect Q R y) = inner ℝ x y - inner ℝ (Q x) (Q y) := by
  change inner ℝ x (y - R (Q y)) = _
  rw [inner_sub_right, h.1]

theorem defect_apply (h : Local P Q R) (x : V) :
    inner ℝ (defect Q R x) x = change Q x := by
  rw [real_inner_comm,pairing h,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,change]

theorem loss_formula (h : Local P Q R) (x : V) :
    change Q x = ‖P.starProjection x‖^2 - ‖Q x-correct P x‖^2 := by
  have hu : Q x-correct P x ∈ P := by
    rw [correct,← sub_add]
    exact P.add_mem (h.2.1 x) (P.starProjection_apply_mem _)
  have ho : inner ℝ (correct P x) (Q x-correct P x) = 0 :=
    P.starProjection_inner_eq_zero x _ hu
  rw [inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm] at ho
  rw [change,norm_sub_sq_real]
  linarith only [ho,energy P x]

theorem dissipation (h : Local P Q R) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ x, γ * ‖P.starProjection x‖^2 ≤ change Q x := by
  obtain ⟨θ,h0,h1,ht⟩ := h.2.2
  refine ⟨1-θ,by linarith,by linarith,fun x => ?_⟩
  rw [loss_formula h]
  linarith only [ht x]

theorem change_nonneg (h : Local P Q R) (x : V) : 0 ≤ change Q x := by
  obtain ⟨γ,hg,_,hb⟩ := dissipation h
  exact (mul_nonneg hg.le (sq_nonneg _)).trans (hb x)

theorem complement_fixed (h : Local P Q R) (x : V) :
    Q (correct P x) = correct P x := by
  have he : P.starProjection (correct P x) = 0 := by
    rw [correct,map_sub,Submodule.starProjection_eq_self_iff.mpr
      (P.starProjection_apply_mem x),sub_self]
  obtain ⟨θ,_,_,ht⟩ := h.2.2
  have hv := ht (correct P x)
  rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0),mul_zero,
    show correct P (correct P x) = correct P x by unfold correct at he ⊢; rw [he,sub_zero]] at hv
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv (sq_nonneg _))))

theorem reverse_local (h : Local P Q R) (y : V) : R y-y ∈ P := by
  let z := R y-y
  have hm : inner ℝ (correct P z) z = 0 := by
    change inner ℝ (correct P z) (R y-y) = 0
    rw [inner_sub_right,← h.1,complement_fixed h,sub_self]
  have ho : inner ℝ (correct P z) (P.starProjection z) = 0 :=
    P.starProjection_inner_eq_zero z _ (P.starProjection_apply_mem _)
  have ht : ‖correct P z‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 2 [correct]
    rw [inner_sub_right,hm,ho,sub_self]
  have he : z = P.starProjection z := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))
  change z ∈ P
  rw [he]
  exact P.starProjection_apply_mem z

theorem range_local (h : Local P Q R) (x : V) : defect Q R x ∈ P := by
  change x-R (Q x) ∈ P
  rw [← sub_add_sub_cancel x (Q x) (R (Q x))]
  exact P.add_mem (by simpa only [neg_sub] using P.neg_mem (h.2.1 x))
    (by simpa only [neg_sub] using P.neg_mem (reverse_local h (Q x)))

theorem local_kernel (h : Local P Q R) {x : V} (hx : x ∈ P) (he : defect Q R x = 0) :
    x = 0 := by
  obtain ⟨γ,hg,_,hb⟩ := dissipation h
  have hm := hb x
  rw [Submodule.starProjection_eq_self_iff.mpr hx,←defect_apply h,he,inner_zero_left] at hm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (le_of_mul_le_mul_left (by rwa [mul_zero]) hg) (sq_nonneg _)))

def relax (P : Submodule ℝ V) [P.HasOrthogonalProjection] (ω : ℝ) :=
  ContinuousLinearMap.id ℝ V - ω • P.starProjection

theorem damped (P : Submodule ℝ V) [P.HasOrthogonalProjection] {ω : ℝ}
    (h1 : 0 < ω) (h2 : ω < 2) : Local P (relax P ω) (relax P ω) := by
  refine ⟨?_,?_,(1-ω)^2,sq_nonneg _,by nlinarith,?_⟩
  · intro x y
    have hx := P.starProjection_inner_eq_zero x _ (P.starProjection_apply_mem y)
    have hy := P.starProjection_inner_eq_zero y _ (P.starProjection_apply_mem x)
    rw [inner_sub_left,sub_eq_zero] at hx
    rw [inner_sub_left,real_inner_comm _ y,real_inner_comm _ (P.starProjection y),sub_eq_zero] at hy
    change inner ℝ (x - ω • P.starProjection x) y = inner ℝ x (y - ω • P.starProjection y)
    rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hx,hy]
  · intro x
    change x - ω • P.starProjection x - x ∈ P
    rw [sub_right_comm,sub_self,zero_sub]
    exact P.neg_mem (P.smul_mem _ (P.starProjection_apply_mem _))
  · intro x
    have he : relax P ω x - correct P x = (1-ω) • P.starProjection x := by
      change x - ω • P.starProjection x - (x - P.starProjection x) = _
      rw [sub_smul,one_smul]
      abel
    rw [he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem onto [CompleteSpace V] (L : V →L[ℝ] V) {γ : ℝ} (hg : 0 < γ)
    (hb : ∀ x, γ * ‖x‖^2 ≤ inner ℝ (L x) x) (u : V) : ∃ x, L x = u := by
  let B := (innerSL ℝ).comp L
  have hc : IsCoercive B := by
    refine ⟨γ,hg,fun x => ?_⟩
    change γ * ‖x‖ * ‖x‖ ≤ inner ℝ (L x) x
    rw [mul_assoc,←sq]
    exact hb x
  obtain ⟨x,hx,_⟩ := weak_solution hc u
  refine ⟨x,?_⟩
  have he := hx (L x-u)
  change inner ℝ (L x) (L x-u) = _ at he
  have hz : ‖L x-u‖^2 = 0 := by
    rw [←real_inner_self_eq_norm_sq,inner_sub_left,he,sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

theorem inverse_local [CompleteSpace V] (h : Local P Q R) {u : V} (hu : u ∈ P) :
    ∃! z, z ∈ P ∧ defect Q R z = u := by
  let L := defect Q R + (ContinuousLinearMap.id ℝ V - P.starProjection)
  obtain ⟨γ,hg,h1,hb⟩ := dissipation h
  have hc : ∀ x, γ * ‖x‖^2 ≤ inner ℝ (L x) x := by
    intro x
    have ho : inner ℝ (correct P x) (P.starProjection x) = 0 :=
      P.starProjection_inner_eq_zero x _ (P.starProjection_apply_mem x)
    have he : inner ℝ (correct P x) x = ‖correct P x‖^2 := by
      rw [←real_inner_self_eq_norm_sq]
      conv => rhs; arg 3; rw [correct]
      rw [inner_sub_right,ho,sub_zero]
    change γ*‖x‖^2 ≤ inner ℝ (defect Q R x + correct P x) x
    rw [inner_add_left,defect_apply h,he]
    linarith only [hb x,congrArg (fun t => γ*t) (energy P x),
      mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖correct P x‖)]
  obtain ⟨z,hz⟩ := onto L hg hc u
  change defect Q R z + (z - P.starProjection z) = u at hz
  have hm : z ∈ P := by
    have he : z = (u - defect Q R z) + P.starProjection z := by rw [←hz]; abel
    rw [he]
    exact P.add_mem (P.sub_mem hu (range_local h z)) (P.starProjection_apply_mem _)
  rw [Submodule.starProjection_eq_self_iff.mpr hm,sub_self,add_zero] at hz
  refine ⟨z,⟨hm,hz⟩,fun y hy => ?_⟩
  exact sub_eq_zero.mp (local_kernel h (P.sub_mem hy.1 hm) (by rw [map_sub,hy.2,hz,sub_self]))

end DDM.InexactXZ

namespace DDM.InexactXZ
open DDM.Projection
variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {P : Submodule ℝ V} [P.HasOrthogonalProjection] {Q R : V →L[ℝ] V}

theorem cross (h : Local P Q R) (x z : V) :
    change Q (x-z) = change Q x - 2*inner ℝ x (defect Q R z) + change Q z := by
  rw [pairing h,change,change,change,map_sub,norm_sub_sq_real,norm_sub_sq_real]
  ring

theorem payment (h : Local P Q R) (x : V) :
    defect Q R (P.starProjection x) = defect Q R x ∧
    change Q (P.starProjection x) = change Q x := by
  have hn : ∀ y, inner ℝ (x - P.starProjection x) (defect Q R y) = 0 :=
    fun y => P.starProjection_inner_eq_zero x _ (range_local h y)
  have hs : ∀ y z, inner ℝ y (defect Q R z) = inner ℝ z (defect Q R y) := by
    intro y z
    rw [pairing h,pairing h,real_inner_comm y z,real_inner_comm (Q y) (Q z)]
  have he : defect Q R (x-P.starProjection x) = 0 := by
    let v := defect Q R (x-P.starProjection x)
    have ht : inner ℝ v v = 0 := (hs v (x-P.starProjection x)).trans (hn v)
    rw [real_inner_self_eq_norm_sq] at ht
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht)
  rw [map_sub,sub_eq_zero] at he
  refine ⟨he.symm,?_⟩
  have ht := hn x
  rw [inner_sub_left,sub_eq_zero] at ht
  rw [← defect_apply h,← defect_apply h,←he,real_inner_comm,←ht,real_inner_comm]

variable (W : I → Submodule ℝ V) [∀ i, (W i).HasOrthogonalProjection]
variable (J K : I → V →L[ℝ] V)

def Sweep : List I → V →L[ℝ] V
  | [] => ContinuousLinearMap.id ℝ V
  | i::l => (Sweep l).comp (J i)

def Loss : List I → V →L[ℝ] V
  | [] => 0
  | i::l => defect (J i) (K i) + (K i).comp ((Loss l).comp (J i))

def Cost : List I → V → ℝ → Prop
  | [], u, d => u = 0 ∧ d = 0
  | i::l, u, d => ∃ w z e, z ∈ W i ∧ u = defect (J i) (K i) z + K i w ∧
      Cost l w e ∧ d = change (J i) z + e

def Valid : Prop := ∀ i, Local (W i) (J i) (K i)

theorem telescope (i : I) (l : List I) (x : V) :
    change (Sweep J (i::l)) x = change (J i) x + change (Sweep J l) (J i x) := by
  simp only [change,Sweep,ContinuousLinearMap.comp_apply]
  ring

theorem positive (h : Valid W J K) (l : List I) (x : V) : 0 ≤ change (Sweep J l) x := by
  induction l generalizing x with
  | nil => simp [Sweep,change]
  | cons i l ih => rw [telescope]; exact add_nonneg (change_nonneg (h i) x) (ih _)

theorem quadratic (h : Valid W J K) (l : List I) (x : V) :
    inner ℝ (Loss J K l x) x = change (Sweep J l) x := by
  induction l generalizing x with
  | nil => simp [Loss,Sweep,change]
  | cons i l ih =>
    rw [Loss,telescope]
    change inner ℝ (defect (J i) (K i) x + K i (Loss J K l (J i x))) x = _
    rw [inner_add_left,defect_apply (h i),real_inner_comm _ (K i _),
      ←(h i).1,real_inner_comm _ (J i x),ih]

theorem bound (h : Valid W J K) (l : List I) (x : V) {u : V} {d : ℝ}
    (hs : Cost W J K l u d) :
    2*inner ℝ x u ≤ change (Sweep J l) x + d := by
  induction l generalizing x u d with
  | nil =>
    rw [Cost] at hs
    simp [hs.1,hs.2,Sweep,change]
  | cons i l ih =>
    rw [Cost] at hs
    obtain ⟨w,z,e,_,rfl,ht,rfl⟩ := hs
    have hz := change_nonneg (h i) (x-z)
    rw [cross (h i)] at hz
    rw [inner_add_right,←(h i).1,telescope]
    linarith only [hz,ih (J i x) ht]

theorem realize (h : Valid W J K) (l : List I) (x : V) :
    Cost W J K l (Loss J K l x) (change (Sweep J l) x) := by
  induction l generalizing x with
  | nil => simp [Cost,Sweep,Loss,change]
  | cons i l ih =>
    rw [Cost]
    refine ⟨_,(W i).starProjection x,_,(W i).starProjection_apply_mem _,?_,ih (J i x),?_⟩
    · rw [Loss,(payment (h i) x).1]
      rfl
    · rw [telescope,(payment (h i) x).2]

theorem represent [CompleteSpace V] (h : Valid W J K) (l : List I) (u : V) :
    (∃ d, Cost W J K l u d) ↔ u ∈ XZ.total W l := by
  induction l generalizing u with
  | nil => simp [Cost,XZ.total]
  | cons i l ih =>
    rw [XZ.total,Submodule.mem_sup]
    constructor
    · rintro ⟨d,hd⟩
      rw [Cost] at hd
      obtain ⟨w,z,e,_,rfl,ht,_⟩ := hd
      exact ⟨defect (J i) (K i) z + (K i w-w),
        (W i).add_mem (range_local (h i) z) (reverse_local (h i) w),
        w,(ih w).mp ⟨e,ht⟩,by abel⟩
    · rintro ⟨v,hv,w,hw,rfl⟩
      obtain ⟨e,ht⟩ := (ih w).mpr hw
      obtain ⟨z,⟨hz,he⟩,_⟩ :=
        inverse_local (h i) ((W i).sub_mem hv (reverse_local (h i) w))
      exact ⟨_,w,z,e,hz,by rw [he]; abel,ht,rfl⟩

end DDM.InexactXZ

namespace DDM.InexactXZ
open DDM.Projection
variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {P : Submodule ℝ V} [P.HasOrthogonalProjection] {Q R : V →L[ℝ] V}
variable (W : I → Submodule ℝ V) [∀ i, (W i).HasOrthogonalProjection]
variable (J K : I → V →L[ℝ] V)

def Budget (l : List I) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∀ u, ∃ d, Cost W J K l u d ∧ d ≤ c * ‖u‖^2

omit [∀ i, (W i).HasOrthogonalProjection] in
theorem rescale (l : List I) {u : V} {d : ℝ} (hs : Cost W J K l u d) (a : ℝ) :
    Cost W J K l (a • u) (a^2*d) := by
  induction l generalizing u d with
  | nil =>
    rw [Cost] at hs
    simp [Cost,hs.1,hs.2]
  | cons i l ih =>
    rw [Cost] at hs ⊢
    obtain ⟨w,z,e,hz,rfl,ht,rfl⟩ := hs
    refine ⟨a • w, a • z, a^2 * e,(W i).smul_mem a hz,?_,ih ht,?_⟩
    · rw [smul_add,map_smul,map_smul]
    · rw [change,change,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]
      ring

theorem scale (L : V →L[ℝ] V) (x : V) (a : ℝ) :
    change L (a • x) = a^2 * change L x := by
  rw [change,change,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,mul_sub]

theorem dominates (h : Valid W J K) (l : List I) {u : V} {d : ℝ}
    (hs : Cost W J K l u d) : ‖u‖^2 ≤ d := by
  have he := bound W J K h l u hs
  rw [real_inner_self_eq_norm_sq,change] at he
  linarith only [he,sq_nonneg ‖Sweep J l u‖]

theorem necessary (h : Valid W J K) (l : List I) {c : ℝ} (hc : Budget W J K l c)
    (x : V) : ‖x‖^2 ≤ c*change (Sweep J l) x := by
  obtain ⟨d,hs,hd⟩ := hc.2 x
  have he := bound W J K h l (c • x) hs
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,scale] at he
  apply (mul_le_mul_iff_right₀ (show 0 < c by linarith [hc.1])).mp
  linarith only [he,hd]

variable [CompleteSpace V]

theorem solve (h : Valid W J K) (l : List I) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x, ‖x‖^2 ≤ c*change (Sweep J l) x) (u : V) :
    ∃ x, Loss J K l x = u := by
  apply onto _ (inv_pos.mpr hc) _ u
  intro x
  rw [quadratic W J K h,inv_mul_le_iff₀ hc]
  exact hb x

theorem threshold (h : Valid W J K) (l : List I) {c : ℝ} (hc : 1 ≤ c) :
    Budget W J K l c ↔ ∀ x, ‖x‖^2 ≤ c*change (Sweep J l) x := by
  refine ⟨necessary W J K h l,fun hb => ⟨hc,fun u => ?_⟩⟩
  have hp : 0 < c := by linarith
  obtain ⟨x,rfl⟩ := solve W J K h l hp hb u
  refine ⟨_,realize W J K h l x,?_⟩
  have hs := sq_nonneg ‖x-c • Loss J K l x‖
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,quadratic W J K h,
    norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_pow] at hs
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hs,hb x]

theorem norm_iff (h : Valid W J K) (l : List I) {c : ℝ} (hc : 1 ≤ c) :
    Budget W J K l c ↔ ‖Sweep J l‖^2 ≤ 1-1/c := by
  have hp : 0 < c := by linarith
  have hr : 0 ≤ 1-1/c := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  rw [threshold W J K h l hc,XZ.op_sq _ hr]
  apply forall_congr'
  intro x
  rw [change,sub_mul,one_mul,le_sub_comm,one_div,inv_mul_le_iff₀ hp]

theorem coercive (h : Valid W J K) (l : List I) (cover : XZ.total W l = ⊤) :
    ∃ c : ℝ, Budget W J K l c := by
  have hs : ∀ u, ∃ d, Cost W J K l u d :=
    fun u => (represent W J K h l u).mpr (by rw [cover];trivial)
  let F := fun z : {x : V // change (Sweep J l) x ≤ 1} => innerSL ℝ z.val
  have he : ∀ u : V, ∃ C, ∀ i, ‖F i u‖ ≤ C := by
    intro u
    obtain ⟨d,hd⟩ := hs u
    refine ⟨(1+d)/2,fun ⟨x,hx⟩ => ?_⟩
    change ‖inner ℝ x u‖ ≤ _
    rw [Real.norm_eq_abs,abs_le]
    have ha := bound W J K h l ((-1 : ℝ) • x) hd
    rw [real_inner_smul_left,scale] at ha
    constructor <;> linarith only [ha,hx,bound W J K h l x hd]
  obtain ⟨M,hm⟩ := banach_steinhaus (g := F) he
  have hc : 1 ≤ 1+M^2 := le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨_,(threshold W J K h l hc).mpr (fun x => ?_)⟩
  rcases (positive W J K h l x).eq_or_lt with h0|h0
  · obtain ⟨d,hd⟩ := hs x
    rw [←h0,mul_zero]
    by_contra! hp
    have ht := bound W J K h l (((d+1)/‖x‖^2) • x) hd
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,scale,←h0,mul_zero,
      div_mul_cancel₀ _ hp.ne'] at ht
    linarith only [ht,dominates W J K h l hd,hp]
  · let r := Real.sqrt (change (Sweep J l) x)
    have hr : 0 < r := Real.sqrt_pos.mpr h0
    have ht : r^2 = change (Sweep J l) x := Real.sq_sqrt h0.le
    have hd : change (Sweep J l) (r⁻¹ • x) ≤ 1 := by
      rw [scale,inv_pow,ht,inv_mul_cancel₀ h0.ne']
    have hb := hm ⟨_,hd⟩
    change ‖innerSL ℝ (r⁻¹ • x)‖ ≤ M at hb
    rw [innerSL_apply_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr] at hb
    have hm' := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow,ht] at hm'
    linarith only [hm',h0]

end DDM.InexactXZ

namespace DDM.InexactXZ
open DDM.Projection
variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {P : Submodule ℝ V} [P.HasOrthogonalProjection] {Q R : V →L[ℝ] V}
variable (W : I → Submodule ℝ V) [∀ i, (W i).HasOrthogonalProjection]
variable (J K : I → V →L[ℝ] V)

def costs (l : List I) : Set ℝ :=
  {d | ∃ u : V, ‖u‖ = 1 ∧ d = sInf {r | Cost W J K l u r}}

variable [CompleteSpace V]

theorem minimum (h : Valid W J K) (l : List I) {c : ℝ} (hc : Budget W J K l c) (u : V) :
    IsLeast {d | Cost W J K l u d} (sInf {d | Cost W J K l u d}) := by
  obtain ⟨x,rfl⟩ := solve W J K h l (show 0 < c by linarith [hc.1]) (necessary W J K h l hc) u
  have he : IsLeast {d | Cost W J K l (Loss J K l x) d} (change (Sweep J l) x) := by
    refine ⟨realize W J K h l x,fun d hd => ?_⟩
    have ht := bound W J K h l x (show Cost W J K l (Loss J K l x) d from hd)
    rw [real_inner_comm,quadratic W J K h] at ht
    linarith only [ht]
  rw [he.csInf_eq]
  exact he

theorem strict_iff (h : Valid W J K) (l : List I) :
    ‖Sweep J l‖^2 < 1 ↔ XZ.total W l = ⊤ := by
  constructor
  · intro hs
    let c := 1/(1-‖Sweep J l‖^2)
    have hp : 0 < 1-‖Sweep J l‖^2 := sub_pos.mpr hs
    have hc : 1 ≤ c := (le_div_iff₀ hp).mpr (by linarith [sq_nonneg ‖Sweep J l‖])
    have he : Budget W J K l c := (norm_iff W J K h l hc).mpr (by
      unfold c
      rw [one_div,one_div,inv_inv,sub_sub_cancel])
    apply eq_top_iff.mpr
    intro u _
    obtain ⟨d,hd,_⟩ := he.2 u
    exact (represent W J K h l u).mp ⟨d,hd⟩
  · intro hs
    obtain ⟨c,hc⟩ := coercive W J K h l hs
    exact ((norm_iff W J K h l hc.1).mp hc).trans_lt
      (sub_lt_self _ (one_div_pos.mpr (by linarith [hc.1])))

theorem sharp [Nontrivial V] (h : Valid W J K) (l : List I) (ht : XZ.total W l = ⊤) :
    IsLeast {c | Budget W J K l c} (sSup (costs W J K l)) := by
  obtain ⟨C,hC⟩ := coercive W J K h l ht
  have ub (c : ℝ) (hc : Budget W J K l c) : c ∈ upperBounds (costs W J K l) := by
    rintro r ⟨u,hu,rfl⟩
    obtain ⟨d,hd,hb⟩ := hc.2 u
    rw [hu,one_pow,mul_one] at hb
    exact ((minimum W J K h l hC u).2 hd).trans hb
  have hb : BddAbove (costs W J K l) := ⟨C,ub C hC⟩
  have unit (v : V) (hv : ‖v‖ = 1) : sInf {d | Cost W J K l v d} ∈ costs W J K l :=
    ⟨v,hv,rfl⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have he := unit ((‖x‖⁻¹:ℝ) • x) (norm_smul_inv_norm hx)
  have hl := dominates W J K h l (minimum W J K h l hC ((‖x‖⁻¹:ℝ) • x)).1
  rw [show ‖(‖x‖⁻¹:ℝ) • x‖ = 1 from norm_smul_inv_norm hx,one_pow] at hl
  refine ⟨⟨hl.trans (le_csSup hb he), fun u => ?_⟩,fun c hc => csSup_le ⟨_,he⟩ (ub c hc)⟩
  by_cases hz : u = 0
  · subst u
    obtain ⟨d,hd,hb'⟩ := hC.2 0
    exact ⟨d,hd,by simpa using hb'⟩
  · let v := (‖u‖⁻¹:ℝ) • u
    have le := le_csSup hb (unit v (norm_smul_inv_norm hz))
    have split := rescale W J K l (minimum W J K h l hC v).1 ‖u‖
    rw [show ‖u‖ • v = u by unfold v; rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]] at split
    refine ⟨_,split,?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right le (sq_nonneg _)

theorem identity [Nontrivial V] (h : Valid W J K) (l : List I) (ht : XZ.total W l = ⊤) :
    ‖Sweep J l‖^2 = 1-1/sSup (costs W J K l) := by
  let r := ‖Sweep J l‖^2
  have hp : 0 < 1-r := sub_pos.mpr ((strict_iff W J K h l).mpr ht)
  have nr : 0 ≤ r := sq_nonneg _
  have h0 : 1 ≤ 1/(1-r) := (le_div_iff₀ hp).mpr (by linarith)
  have eq : 1-1/(1/(1-r)) = r := by rw [one_div,one_div,inv_inv,sub_sub_cancel]
  have hl := sharp W J K h l ht
  have hs : Budget W J K l (sSup (costs W J K l)) := hl.1
  have he := hl.2 (show Budget W J K l (1/(1-r)) from
    (norm_iff W J K h l h0).mpr (le_of_eq eq.symm))
  refine le_antisymm ((norm_iff W J K h l hs.1).mp hs) ?_
  calc
    _ ≤ 1-1/(1/(1-r)) := sub_le_sub_left
      (one_div_le_one_div_of_le (by linarith [hs.1]) he) _
    _ = _ := eq

end DDM.InexactXZ

namespace DDM.InexactXZ
open DDM.Projection
variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {P : Submodule ℝ V} [P.HasOrthogonalProjection] {Q R : V →L[ℝ] V}

theorem relax_apply (P : Submodule ℝ V) [P.HasOrthogonalProjection] (ω : ℝ) (x : V) :
    relax P ω x = x - ω • P.starProjection x := rfl

theorem on_local {z : V} (hz : z ∈ P) (ω : ℝ) : relax P ω z = (1-ω) • z := by
  rw [relax_apply,Submodule.starProjection_eq_self_iff.mpr hz,sub_smul,one_smul]

theorem local_weight {z : V} (hz : z ∈ P) (ω : ℝ) :
    defect (relax P ω) (relax P ω) z = (ω*(2-ω)) • z ∧
    change (relax P ω) z = ω*(2-ω)*‖z‖^2 := by
  constructor
  · change z-relax P ω (relax P ω z) = _
    rw [on_local hz,map_smul,on_local hz,smul_smul]
    rw [show ω*(2-ω) = 1-(1-ω)*(1-ω) by ring,sub_smul,one_smul]
  · rw [change,on_local hz,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring

theorem exact_step (P : Submodule ℝ V) [P.HasOrthogonalProjection] (x : V) :
    relax P 1 x = correct P x := by rw [relax_apply,one_smul,correct]

theorem join_local {u w : V} (hu : u-w ∈ P) :
    u-correct P w ∈ P := by
  rw [correct,←sub_add]
  exact P.add_mem hu (P.starProjection_apply_mem _)

theorem charge {w z : V} (hz : z ∈ P) :
    ‖z+correct P w‖^2 + ‖P.starProjection w‖^2 = ‖z‖^2 + ‖w‖^2 := by
  have he : inner ℝ (correct P w) z = 0 := P.starProjection_inner_eq_zero w z hz
  rw [add_comm z,norm_add_sq_real,he]
  linarith only [energy P w]

variable (W : I → Submodule ℝ V) [∀ i, (W i).HasOrthogonalProjection]

def exactMap (i : I) : V →L[ℝ] V := relax (W i) 1

theorem exact_valid : Valid W (exactMap W) (exactMap W) :=
  fun _ => damped _ one_pos (by norm_num)

theorem exact_product (l : List I) (x : V) :
    Sweep (exactMap W) l x = DDM.Many.sequential W l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [Sweep,ContinuousLinearMap.comp_apply,ih,DDM.Many.sequential,exactMap,exact_step]

theorem exact_head (i : I) {z : V} (hz : z ∈ W i) :
    defect (exactMap W i) (exactMap W i) z = z ∧ change (exactMap W i) z = ‖z‖^2 := by
  simpa [exactMap,show (2:ℝ)-1 = 1 by norm_num] using local_weight hz 1

theorem exact_cost (l : List I) (u : V) (d : ℝ) :
    Cost W (exactMap W) (exactMap W) l u d ↔ XZ.Split W l u (d-‖u‖^2) := by
  induction l generalizing u d with
  | nil =>
    simp only [Cost,XZ.Split]
    constructor <;> rintro ⟨rfl,h⟩ <;> simp_all
  | cons i l ih =>
    rw [Cost,XZ.Split]
    constructor
    · rintro ⟨w,z,e,hz,rfl,ht,rfl⟩
      rw [(exact_head W i hz).1,(exact_head W i hz).2,exactMap,exact_step]
      refine ⟨w,e-‖w‖^2,?_,(ih w e).mp ht,?_⟩
      · rw [correct,add_sub_assoc,sub_right_comm,sub_self,zero_sub]
        exact (W i).add_mem hz ((W i).neg_mem ((W i).starProjection_apply_mem _))
      · linarith only [charge (w:=w) hz]
    · rintro ⟨w,e,hv,ht,he⟩
      have hz := join_local hv
      refine ⟨w,u-correct (W i) w,e+‖w‖^2,hz,?_,(ih w _).mpr ?_,?_⟩
      · rw [(exact_head W i hz).1,exactMap,exact_step,sub_add_cancel]
      · rwa [add_sub_cancel_right]
      · have hb := charge (w:=w) hz
        rw [sub_add_cancel] at hb
        rw [(exact_head W i hz).2]
        linarith only [hb,he]

theorem exact_budget (l : List I) (c : ℝ) :
    Budget W (exactMap W) (exactMap W) l (1+c) ↔ XZ.Admissible W l c := by
  constructor
  · rintro ⟨hc,hs⟩
    refine ⟨by linarith,fun u => ?_⟩
    obtain ⟨d,hd,hb⟩ := hs u
    exact ⟨_,(exact_cost W l u d).mp hd,by linarith only [hb]⟩
  · rintro ⟨hc,hs⟩
    refine ⟨by linarith,fun u => ?_⟩
    obtain ⟨d,hd,hb⟩ := hs u
    exact ⟨d+‖u‖^2,(exact_cost W l u _).mpr (by rwa [add_sub_cancel_right]),
      by linarith only [hb]⟩

end DDM.InexactXZ
```

</details>

## How interface weights affect three solvers

Consider a left bar with stiffness $D=4$ and a right bar with stiffness $N=1$. Use one interface unknown. Giving each side half the weight produces a preconditioned BDDC eigenvalue of $25/16$. Using a half step in the Dirichlet–Neumann iteration multiplies the error by $-3/2$. The iteration diverges. The different outcomes follow from an exact identity between the two operators.

### From element stiffness to interface stiffness

On one bar put $k_i=E_i A_i/h_i>0$ and prescribe a displacement difference $s$ between its ends. The minimizing element increments $y_i$ carry equal force. Write $K$ for the condensed stiffness. For every increment field $x$ with $\sum_i x_i=s$,

```math
K=\left(\sum_i k_i^{-1}\right)^{-1},\qquad
y_i=\frac{Ks}{k_i},\qquad
\sum_i k_i x_i^2=Ks^2+\sum_i k_i(x_i-y_i)^2.
```

Expanding the last sum cancels the cross term because $\sum_i(x_i-y_i)=0$. This gives the exact minimum and uniqueness on the elements. The proof uses the [nodal reconstruction](#from-element-differences-to-a-local-solve) to attain the minimum with the prescribed endpoints (`force`, `split`, `unique`, `nodal_min`).

Let $k_i'$ be reference stiffnesses satisfying $a k_i'\le k_i\le b k_i'$ with $0<a\le b$. Minimization at fixed trace gives $a K'\le K\le b K'$. This comparison also holds for general SPD block matrices. First sum the weighted nonnegative element forms (`assembly`). For the lower bound evaluate the reference energy at the true minimizing interior field. For the upper bound evaluate the true energy at the reference minimizer. The resulting Schur complements inherit the same inequalities (`schur_transfer`, [Schur.minimum](DDM/Schur.lean)).

### An explicit bound for the averaging projection

Use the [primal and dual matrices](#bddc-and-feti-dp-at-eigenvalue-one) defined above. On the space of unassembled coordinates let $A,H$ be symmetric positive definite with $aH\preceq A\preceq bH$. Write $A[x]=x^\top A x$. Given a full-column-rank injection $P$, average in the reference energy,

```math
L_H=(P^\top H P)^{-1}P^\top H,\qquad E=P L_H.
```

Then $L_H P=I$ and $u=Ex$ satisfies $u^\top H(x-u)=0$. For $y=(a+b)x-2au$ and $z=(a+b)x-2bu$, expansion gives

```math
b(A-aH)[y]+a(bH-A)[z]
=(b-a)\big((a+b)^2 A[x]-4ab A[u]\big).
```

The left side is nonnegative. If $a=b$, use $A=aH$ and orthogonality directly. The same argument applies to $x-u$, so both $E$ and $I-E$ satisfy the bound

```math
\max\{A[Ex],A[(I-E)x]\}\le C A[x],
\qquad C=\frac{(a+b)^2}{4ab}.
```

For independent jump rows $B$ start with $L_0P=I$, $BR=I$, $BP=0$ and $PL_0+RB=I$. Set $Q=(I-E)R$. Direct multiplication gives $BQ=I$ and $QB=I-E$. Lean applies the two projection bounds to show that every real eigenpair of each preconditioned matrix has eigenvalue in $[1,C]$ (`primal_bound`, `dual_bound`). Computing the full reference inverse can be expensive. This construction leaves the efficient approximation of that inverse open.

For the classical framework see [Pechstein and Dohrmann (2017), §2.3, Theorem 2.9](https://etna.ricam.oeaw.ac.at/vol.46.2017/pp273-336.dir/pp273-336.pdf). The relation between angles in two inner products is treated by [Lin and Sinnamon, Theorems 2.4 and 2.6](https://www.math.uwo.ca/faculty/sinnamon/pdf/wielandt.pdf). The expansion above gives a direct proof using the real SPD hypotheses stated here.

### An attained bound and a divergent iteration

Take $A=\operatorname{diag}(D,N)$ with $D,N>0$, $P=(1,1)^\top$, $B=(1,-1)$, $L=(t,1-t)$ and $Q=(1-t,-t)^\top$. The two preconditioned matrices reduce to the same scalar. For D–N let the left side receive displacement and let the right side receive force. The complementary weight $\omega=1-t$ gives the signed error multiplier $m$.

```math
\begin{aligned}
m &= 1-(1-t)(D+N)/N,\\
\lambda_P=\lambda_D
 &= 1+\frac{((D+N)t-D)^2}{DN}
  = 1+\frac ND m^2.
\end{aligned}
```

* With $D=a,N=b,H=I$, arithmetic averaging gives $\lambda=C$. This attains the **eigenvalue** bound (`attained`). Each one-dimensional matrix has condition number 1.
* The unique minimizing weight is $t=D/(D+N)$. Both eigenvalues equal 1 and an exact D–N step reaches equilibrium for every initial displacement (`best`, `balanced`).
* With reference stiffnesses $d,n>0$ use $t=d/(d+n)$. Elementwise bounds give $\lambda\le C$ (`from_elements`). The factor $N/D$ in `link` explains how the corresponding D–N iteration can still diverge.

### A safe weight from bounds alone

Suppose $ad\le D\le bd$ and $an\le N\le bn$. The smallest and largest values of $1+D/N$ occur at opposite corners. For any nonnegative fixed $\omega$, the worst absolute multiplier is $\max(1-\omega l,\omega h-1)$. Equalizing those terms gives

```math
l=1+\frac{ad}{bn},\qquad h=1+\frac{bd}{an},\qquad
\boxed{\omega_*=\frac2{l+h},\quad q_*=\frac{h-l}{h+l}<1}.
```

For $d=n=a=1$ and $b=4$ we get $\omega_*=8/25$ and $q_*=3/5$. This solves the minimax problem over the entire scalar box (`corner_test`, `minimax`, `contrast`). Tighter information on a particular pair can improve the rate.

For matrix Schur complements assume a **common** SPD reference $H$ with $adH\preceq D\preceq bdH$ and $anH\preceq N\preceq bnH$. Apply the scalar result to $D[v]/H[v]$ and $N[v]/H[v]$ for each nonzero $v$. The [polarization proof](DDM/SharpDN.lean) converts this quadratic bound into a norm estimate. For the affine D–N iteration with the exact equilibrium subtracted,

```math
e_{j+1}=e_j-\omega_* N^{-1}(N+D)e_j,\qquad
N[e_j]\le q_*^{2j} N[e_0].
```

`matrix_step` and `many_steps` require no commutation of $D$ and $N$. They give a uniform rate, without asserting equality for a given mesh.

### A two-dimensional interface check

Join two unit squares along a vertical edge. Set zero Dirichlet data on the outer boundary. Use an $n$ by $n$ square grid on each half with a diagonal in every cell. On the left set the diffusion coefficient to 4 below midheight and 1 above. Reverse these values on the right. The reference diffusion is 1 throughout. Each square contributes half its coefficient to each side in the P1 energy. The diagonal contributes zero.

Condense both interiors and use the reference average. In the table $\lambda_{\max}$ and $\kappa$ refer to the primal preconditioned spectrum. The last two columns give the induced D–N norm in the receiving energy. Values are rounded.

| Free interface nodes | $\lambda_{\max}$ | $\kappa$ | $\omega=1/2$ | $\omega=8/25$ |
|---:|---:|---:|---:|---:|
| 3 | 1.542204 | 1.542204 | 1.456637 | 0.598227 |
| 7 | 1.562499 | 1.562499 | 1.499998 | 0.600000 |
| 11 | 1.562500 | 1.562500 | 1.500000 | 0.600000 |
| 15 | 1.562500 | 1.562500 | 1.500000 | 0.600000 |
| 23 | 1.562500 | 1.562500 | 1.500000 | 0.600000 |

The primal and dual spectra agree to absolute tolerance 2e−10. Averaging with the exact energy gives unit eigenvalues in this full-interface test. The mesh assembly and floating-point results are numerical checks. The Lean proofs quantify over matrices satisfying the stated hypotheses.

<details>
<summary>Assemble the two meshes and check both spectra · Python with NumPy and SciPy</summary>

```python
import numpy as np
from scipy.linalg import block_diag, cholesky, eigvalsh, solve

def schur(n, side):
    # Local horizontal coordinate increases toward the shared edge on both sides.
    K = np.zeros(((n+1)**2,)*2)
    for j in range(n):
        for i in range(n):
            c = 4. if (side == 1 and j < n//2) or (side == 2 and j >= n//2) else 1.
            z = i + j*(n+1)
            a, b, c0, d = z, z+1, z+n+1, z+n+2
            for u, v in ((a,b), (a,c0), (b,d), (c0,d)):
                K[u,u] += c/2
                K[v,v] += c/2
                K[u,v] -= c/2
                K[v,u] -= c/2
    F = np.arange((n+1)**2).reshape(n+1,n+1)[1:-1,1:]
    C, T = F[:,:-1].ravel(), F[:,-1]
    B = K[np.ix_(C,T)]
    return K[np.ix_(T,T)] - B.T @ solve(K[np.ix_(C,C)], B, assume_a="pos")

def spectrum(U, V):
    R = cholesky(U)
    return eigvalsh(R @ V @ R.T)

for n in (4, 8, 12, 16, 24):
    D, N, H = (schur(n,i) for i in (1,2,0))
    I = np.eye(n-1)
    A = block_diag(D,N)
    G = block_diag(H,H)
    P, B = np.vstack((I,I)), np.hstack((I,-I))
    R = np.vstack((I,0*I))
    pair = eigvalsh(A,G)
    assert pair.min() > 1-1e-10 and pair.max() < 4+1e-10
    for W in (A,G):
        L = solve(P.T@W@P,P.T@W,assume_a="pos")
        Q = R-P@L@R
        primal = spectrum(L@solve(A,L.T,assume_a="pos"),P.T@A@P)
        dual = spectrum(Q.T@A@Q,B@solve(A,B.T,assume_a="pos"))
        np.testing.assert_allclose(primal,dual,rtol=0,atol=2e-10)
        assert primal.min() > 1-1e-10 and primal.max() < 25/16+1e-10
        if W is A:
            np.testing.assert_allclose(primal,1.,rtol=0,atol=2e-10)
    vals = 1 + eigvalsh(D,N)
    norms = [np.max(np.abs(1-w*vals)) for w in (1/2,8/25)]
    assert norms[1] < 3/5+1e-10
    print(n-1, *(f"{x:.7f}" for x in
          (primal.min(),primal.max(),primal.max()/primal.min(),*norms)))
```

</details>

## Replaying the interface weight proofs

The module `Averaging.lean` imports both `Companion` and `ClassicalDD` alongside the [scalar D–N](DDM/Bar.lean), [modal](DDM/Modes.lean) and [matrix](DDM/SharpDN.lean) proofs. Under the pinned versions, Lean compiled **56 named theorems and 22 definitions** with warnings as errors. Kernel replay and axiom checks passed. The exported graph contains 105 declarations including helpers and 361 directed references to project declarations from the new types or bodies. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`.

The following arrows point to constants directly referenced in the Lean proof bodies. For instance, the nodal minimum uses reconstruction from the overlapping mesh proof. The matrix convergence estimate uses the same corner test as the two-bar example.

```mermaid
flowchart LR
  subgraph Energy["Reference averaging"]
    primal_bound --> estimates --> estimate --> algebra
    dual_bound --> estimates
    dual_bound --> complement --> left_inverse --> gram
    from_elements --> value_bound --> estimates
    from_elements --> transfer --> transfer_lower
  end
  subgraph Rate["Relaxation"]
    many_steps --> matrix_step --> minimax --> corner_test
    contrast --> corner_test
    matrix_step --> SharpDN.uniform_iff
    minimax --> Modes.optimum
  end
  subgraph Mesh["Elimination"]
    nodal_min --> Chain.telescope
    nodal_min --> Chain.invert
    schur_transfer --> Schur.minimum
    balanced --> FEMNO.one_step
  end
```

[Build the core](#replaying-the-proofs-and-rebuilding-the-figures) first. Save the following Python block as `replay_weights.py` next to the README. The script checks the source hashes of all three modules, compiles them in order and runs `leanchecker` on each. It audits the new declarations and exports `averaging.json` and `edges6.txt` to the printed temporary directory.

```sh
lake build Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff Mathlib.Algebra.Polynomial.Roots Mathlib.Tactic.FinCases
lake env python replay_weights.py
```

<details>
<summary>Replay the three modules and audit Averaging · Python</summary>

```python
from pathlib import Path
import hashlib, json, os, re, subprocess, tempfile
root = Path.cwd()
md = (root / "README.md").read_text(encoding="utf-8")
out = Path(tempfile.mkdtemp(prefix="ddm-interface-"))
print("Artifacts", out)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)] + paths)
os.chdir(out)
modules = [
    ("Companion", "lean", "f2e142220813ea68c2d85443fcfcca8454faedcae43baedc365509e71a8caef6"),
    ("ClassicalDD", "lean4 ClassicalDD", "5dc2e2fdec8b43b86f04fece24e1dad123e451878fc186abe28a91f343f24cce"),
    ("Averaging", "lean4 Averaging", "b9d1959422a547e5abf2d9c970f7c0e67fde6ab2fbc32bbebdbda2dc8c23adab"),
]
for module, tag, digest in modules:
    parts = re.findall(r"^```" + re.escape(tag) + r"\n(.*?)^```$", md, re.M | re.S)
    assert len(parts) == 1
    src = parts[0].encode()
    assert hashlib.sha256(src).hexdigest() == digest
    assert not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b", src)
    Path(module + ".lean").write_bytes(src)
    subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                    "-o", module+".olean", module+".lean"], check=True)
    subprocess.run(["leanchecker", "-v", module], check=True)
    print(module, digest)
audit = (root / "Scripts/Audit.lean").read_text(encoding="utf-8").split("#print axioms")[0]
audit = audit.replace("import DDM\n", "import Averaging\n")
audit = audit.replace("mod == `DDM || mod.getRoot == `DDM", "mod == `Averaging")
audit = audit.replace("Verification/kernel.json", "averaging.json")
audit = audit.replace("in DDM modules", "in the averaging")
ns, names = "", []
for line in src.decode().splitlines():
    if line.startswith("namespace "):
        ns = line.split()[1]
    m = re.match(r"(theorem|def) ([\w.]+)", line)
    if m:
        names.append(ns + "." + m[2])
audit += "".join("#print axioms " + name + "\n" for name in names)
Path("InspectAveraging.lean").write_bytes(audit.encode())
subprocess.run(["lean", "InspectAveraging.lean"], check=True)
nodes = json.loads(Path("averaging.json").read_bytes())
records = {n["id"]: n for n in nodes}
assert set(names) <= records.keys()
print(sum(records[n]["kind"] == "theorem" for n in names), "named theorems")
arcs = sorted((n["id"], ref) for n in nodes
              for ref in set(n["typeRefs"] + n["bodyRefs"])
              if ref in records or ref.startswith(("DDM.", "FEMNO.")))
Path("edges6.txt").write_bytes("".join(f"{s} -> {t}\n" for s, t in arcs).encode())
print(len(names), "named declarations,", len(nodes), "total,", len(arcs), "direct edges")
digest = hashlib.sha256(Path("edges6.txt").read_bytes()).hexdigest()
print("Edge SHA-256", digest)
assert (len(names), len(nodes), len(arcs)) == (78, 105, 361)
assert digest == "27e2c5619a2ee8d90ee0373b1e47d443039d6a3e12fbd330c70233b08f124899"
```

</details>

<details>
<summary>Averaging.lean · 56 named theorems</summary>

```lean4 Averaging
module
public import Companion
public import ClassicalDD
public import DDM.Bar
public import DDM.Modes
public import DDM.SharpDN
@[expose] public section
noncomputable section
open Matrix
namespace DDM.Averaging
open DDM.MatrixEnergy DDM.Complement
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]
variable {A H E : Matrix V V ℝ} {a b : ℝ} {x u : V → ℝ}

def constant (a b : ℝ) := (a+b)^2 / (4*a*b)

def Comparison (A H : Matrix V V ℝ) (a b : ℝ) : Prop :=
  A.PosDef ∧ H.PosDef ∧ 0 < a ∧ a ≤ b ∧
    ∀ x, a * Q H x ≤ Q A x ∧ Q A x ≤ b * Q H x

def Normal (H E : Matrix V V ℝ) : Prop :=
  ∀ x, (E *ᵥ x) ⬝ᵥ (H *ᵥ x) = Q H (E *ᵥ x)

theorem expansion (ha : A.PosDef) (x u : V → ℝ) (s t : ℝ) :
    Q A (s • x - t • u) =
    s^2 * Q A x - 2*s*t*(u ⬝ᵥ (A *ᵥ x)) + t^2 * Q A u := by
  rw [expand ha]
  simp only [mulVec_smul,Q,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem algebra (ha : A.PosDef) (hh : H.PosDef)
    (hu : u ⬝ᵥ (H *ᵥ x) = Q H u) (a b : ℝ) :
    let y := (a+b) • x - (2*a) • u
    let z := (a+b) • x - (2*b) • u
    b*(Q A y-a*Q H y) + a*(b*Q H z-Q A z) =
      (b-a)*((a+b)^2 * Q A x-4*a*b * Q A u) := by
  dsimp only
  rw [expansion ha,expansion hh,expansion hh,expansion ha,hu]
  ring

theorem estimate (h : Comparison A H a b) (hu : u ⬝ᵥ (H *ᵥ x) = Q H u) :
    Q A u ≤ constant a b * Q A x := by
  obtain ⟨ha,hh,h0,h1,he⟩ := h
  have hb : 0 < b := h0.trans_le h1
  rcases h1.eq_or_lt with rfl | h1
  · have hn := nonneg hh.posSemidef (x-u)
    rw [diff hh,hu] at hn
    have hc : constant a a = 1 := by unfold constant; field_simp; ring
    rw [hc,one_mul]
    exact (he u).2.trans ((mul_le_mul_of_nonneg_left (by linarith only [hn]) h0.le).trans
      (he x).1)
  · rw [constant,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have hn : 0 ≤ (b-a)*((a+b)^2 * Q A x-4*a*b * Q A u) := by
      rw [← algebra ha hh hu]
      exact add_nonneg (mul_nonneg hb.le (sub_nonneg.mpr (he _).1))
        (mul_nonneg h0.le (sub_nonneg.mpr (he _).2))
    rw [mul_comm (Q A u)]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (sub_pos.mpr h1))

theorem estimates (h : Comparison A H a b) (he : Normal H E) :
    Controls A E (constant a b) := fun y => estimate h (he y)

theorem other [DecidableEq V] (hh : H.PosDef) (he : Normal H E) :
    Normal H (1-E) := by
  intro y
  rw [sub_mulVec,one_mulVec,diff hh,sub_dotProduct,he y]
  unfold Q
  ring

end DDM.Averaging

namespace DDM.Averaging
open DDM.MatrixEnergy DDM.Complement
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]
variable {A H E : Matrix V V ℝ} {a b : ℝ} {x u : V → ℝ}

variable {P : Matrix V I ℝ} {L : Matrix I V ℝ} {B : Matrix J V ℝ}
variable {R : Matrix V J ℝ} [DecidableEq I] [DecidableEq J] [DecidableEq V]

omit [DecidableEq I] [DecidableEq V] in
theorem gram (hh : H.PosDef) (hp : Function.Injective P.mulVec) :
    (Pᵀ * H * P).PosDef := by
  simpa using hh.conjTranspose_mul_mul_same hp

def average (H : Matrix V V ℝ) (P : Matrix V I ℝ) : Matrix I V ℝ :=
  (Pᵀ * H * P)⁻¹ * (Pᵀ * H)

omit [DecidableEq V] in
theorem left_inverse (hh : H.PosDef) (hp : Function.Injective P.mulVec) :
    average H P * P = 1 := by
  have hu := (Pᵀ * H * P).isUnit_iff_isUnit_det.mp (gram hh hp).isUnit
  rw [average,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu]

omit [DecidableEq V] in
theorem equations (hh : H.PosDef) (hp : Function.Injective P.mulVec) :
    Pᵀ * H * (P * average H P) = Pᵀ * H := by
  have hu := (Pᵀ * H * P).isUnit_iff_isUnit_det.mp (gram hh hp).isUnit
  rw [← Matrix.mul_assoc,average,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul]

omit [DecidableEq I] [DecidableEq V] in
theorem normal_of_eq (h : Pᵀ * H * (P * L) = Pᵀ * H) : Normal H (P * L) := by
  intro x
  have aux (y : V → ℝ) : ((P * L) *ᵥ x) ⬝ᵥ (H *ᵥ y) =
      (L *ᵥ x) ⬝ᵥ ((Pᵀ * H) *ᵥ y) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm]
  rw [Q,aux,aux,mulVec_mulVec _ (Pᵀ * H),h]

omit [DecidableEq V] in
theorem average_normal (hh : H.PosDef) (hp : Function.Injective P.mulVec) :
    Normal H (P * average H P) := normal_of_eq (equations hh hp)

omit [DecidableEq V] in
theorem inject (hl : L * P = 1) : Function.Injective P.mulVec := by
  intro x y he
  simpa only [mulVec_mulVec,hl,one_mulVec] using congrArg L.mulVec he

def liftJump (H : Matrix V V ℝ) (P : Matrix V I ℝ) (R : Matrix V J ℝ) :=
  (1-P * average H P)*R

omit [Fintype J] in
theorem lift_right (hb : B * R = 1) (hz : B * P = 0) :
    B * liftJump H P R = 1 := by
  rw [liftJump,← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
    hz, Matrix.zero_mul,sub_zero,hb]

omit [DecidableEq J] in
theorem complement (hh : H.PosDef) (hl : L * P = 1) (hs : P * L + R * B = 1) :
    liftJump H P R * B = 1 - P * average H P := by
  have he : R * B = 1 - P * L := eq_sub_of_add_eq' hs
  have h0 : (1 - P * average H P)*P = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,left_inverse hh (inject hl),
      Matrix.mul_one,sub_self]
  rw [liftJump,Matrix.mul_assoc,he,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc _ P L,
    h0,Matrix.zero_mul,sub_zero]

theorem primal_bound (h : Comparison A H a b) (hp : Function.Injective P.mulVec)
    {r : ℝ} {v : I → ℝ} (hv : v ≠ 0)
    (he : primal A P (average H P) *ᵥ v = r • v) :
    1 ≤ r ∧ r ≤ constant a b :=
  primal_interval h.1 (left_inverse h.2.1 hp) (estimates h (average_normal h.2.1 hp)) hv he

theorem dual_bound (h : Comparison A H a b) (hl : L * P = 1) (hb : B * R = 1)
    (hz : B * P = 0) (hs : P * L + R * B = 1) {r : ℝ} {v : J → ℝ} (hv : v ≠ 0)
    (he : dual A (liftJump H P R) B *ᵥ v = r • v) :
    1 ≤ r ∧ r ≤ constant a b := by
  refine dual_interval h.1 (lift_right hb hz) ?_ hv he
  rw [complement h.2.1 hl hs]
  exact estimates h (other h.2.1 (average_normal h.2.1 (inject hl)))

end DDM.Averaging

namespace DDM.Averaging
open DDM.MatrixEnergy DDM.Complement
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]
variable {A H E : Matrix V V ℝ} {a b : ℝ} {x u : V → ℝ}

def pair (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,0;0,b]
def copy : Matrix (Fin 2) (Fin 1) ℝ := !![1;1]
def jump : Matrix (Fin 1) (Fin 2) ℝ := !![1,-1]
def blend (t : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := !![t,1-t]
def distribute (t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := !![1-t;-t]
def value (a b t : ℝ) := 1+((a+b)*t-a)^2/(a*b)

theorem relations (t : ℝ) :
    blend t * copy = 1 ∧ jump * distribute t = 1 ∧
    copy * blend t + distribute t * jump = 1 ∧ jump * copy = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [blend,copy,jump,distribute,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem pair_pos (ha : 0 < a) (hb : 0 < b) : (pair a b).PosDef := by
  have he : pair a b = diagonal ![a,b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pair]
  rw [he]
  apply PosDef.diagonal
  intro i
  fin_cases i <;> simpa

theorem pair_inverse (ha : 0 < a) (hb : 0 < b) :
    (pair a b)⁻¹ = pair a⁻¹ b⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pair,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,ha.ne',hb.ne']

theorem primal_value (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    primal (pair a b) copy (blend t) = !![value a b t] := by
  rw [primal,pair_inverse ha hb,show (blend t)ᵀ = !![t;1-t] from by ext i j; fin_cases i <;> fin_cases j <;> rfl]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [blend,copy,pair,value,Matrix.mul_apply,Fin.sum_univ_two]
  field_simp
  ring

theorem dual_value (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    dual (pair a b) (distribute t) jump = !![value a b t] := by
  rw [dual,pair_inverse ha hb,show jumpᵀ = !![(1:ℝ);-1] from by ext i j; fin_cases i <;> fin_cases j <;> rfl]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [distribute,jump,pair,value,Matrix.mul_apply,Fin.sum_univ_two]
  field_simp
  ring

theorem equal_value (ha : 0 < a) (hb : 0 < b) :
    value a b (1/2) = constant a b := by
  unfold value constant
  field_simp
  ring

theorem best (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    1 ≤ value a b t ∧ (value a b t = 1 ↔ t = a/(a+b)) := by
  have hs : 0 < a+b := by positivity
  have hp : 0 < a*b := by positivity
  unfold value
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · rw [add_eq_left,div_eq_zero_iff,or_iff_left hp.ne',sq_eq_zero_iff,sub_eq_zero,
      eq_div_iff hs.ne',mul_comm]


theorem pair_energy (a b : ℝ) (y : Fin 2 → ℝ) :
    Q (pair a b) y = a*(y 0)^2+b*(y 1)^2 := by
  simp [Q,pair,dotProduct,mulVec,Fin.sum_univ_two]
  ring

theorem pair_comparison (ha : 0 < a) (ho : a ≤ b) :
    Comparison (pair a b) 1 a b := by
  refine ⟨pair_pos ha (ha.trans_le ho), PosDef.one, ha, ho, fun y => ?_⟩
  have hi : Q (1 : Matrix (Fin 2) (Fin 2) ℝ) y = (y 0)^2+(y 1)^2 := by
    simp [Q,dotProduct,Fin.sum_univ_two,pow_two]
  rw [hi,pair_energy]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ho (sq_nonneg (y 1))]
  · linarith only [mul_le_mul_of_nonneg_right ho (sq_nonneg (y 0))]

theorem equal_equations :
    copyᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (copy * blend (1/2)) = copyᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j <;>
    norm_num [copy,blend,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem equal_average : average 1 copy = blend (1/2) := by
  have he := equal_equations
  rw [← Matrix.mul_assoc] at he
  have hi := inject (relations (1/2)).1
  have hu := (copyᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * copy).isUnit_iff_isUnit_det.mp (gram PosDef.one hi).isUnit
  rw [average]
  refine (congrArg (fun M => (copyᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * copy)⁻¹ * M) he.symm).trans
    ?_
  change (_ * (copyᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * copy * blend (1/2))) = _
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

theorem attained (ha : 0 < a) (ho : a ≤ b) :
    Comparison (pair a b) 1 a b ∧
    primal (pair a b) copy (average 1 copy) = !![constant a b] ∧
    dual (pair a b) (liftJump 1 copy (distribute (1/2))) jump = !![constant a b] := by
  have hb := ha.trans_le ho
  have he : liftJump 1 copy (distribute (1/2)) = distribute (1/2) := by
    rw [liftJump,equal_average,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
    have hz : blend (1/2) * distribute (1/2) = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      norm_num [blend,distribute,Matrix.mul_apply,Fin.sum_univ_two]
    rw [hz,Matrix.mul_zero,sub_zero]
  rw [equal_average,he,primal_value ha hb,dual_value ha hb,equal_value ha hb]
  exact ⟨pair_comparison ha ho,rfl,rfl⟩

end DDM.Averaging

namespace DDM.Averaging
open DDM.MatrixEnergy DDM.Complement
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]
variable {A H E : Matrix V V ℝ} {a b : ℝ} {x u : V → ℝ}

def compliance (F : Finset ℕ) (k : ℕ → ℝ) : ℝ := ∑ i ∈ F, (k i)⁻¹
def stiffness (F : Finset ℕ) (k : ℕ → ℝ) : ℝ := (compliance F k)⁻¹
def energy (F : Finset ℕ) (k x : ℕ → ℝ) : ℝ := ∑ i ∈ F, k i * (x i)^2
def harmonic (F : Finset ℕ) (k : ℕ → ℝ) (s : ℝ) (i : ℕ) :=
  (s * stiffness F k) * (k i)⁻¹

variable {F : Finset ℕ} {k : ℕ → ℝ}
def Material (F : Finset ℕ) (k : ℕ → ℝ) := F.Nonempty ∧ ∀ i ∈ F, 0 < k i

theorem compliance_pos (hk : Material F k) : 0 < compliance F k :=
  Finset.sum_pos (fun i hi => inv_pos.mpr (hk.2 i hi)) hk.1

theorem stiffness_pos (hk : Material F k) : 0 < stiffness F k :=
  inv_pos.mpr (compliance_pos hk)

theorem drop (hk : Material F k) (s : ℝ) :
    DDM.Chain.mass F (harmonic F k s) = s := by
  unfold DDM.Chain.mass harmonic
  rw [← Finset.mul_sum,← show compliance F k = ∑ i ∈ F, (k i)⁻¹ from rfl,
      stiffness,mul_assoc,inv_mul_cancel₀ (compliance_pos hk).ne',mul_one]

theorem force (hk : Material F k) (s : ℝ) {i : ℕ} (hi : i ∈ F) :
    k i * harmonic F k s i = stiffness F k * s := by
  unfold harmonic
  rw [mul_left_comm,mul_inv_cancel₀ (hk.2 i hi).ne',mul_one,mul_comm]

theorem work (hk : Material F k) (s : ℝ) (y : ℕ → ℝ) :
    (∑ i ∈ F, k i * harmonic F k s i * y i) = stiffness F k * s * DDM.Chain.mass F y := by
  rw [DDM.Chain.mass,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => by rw [force hk s hi])

theorem condensed (hk : Material F k) (s : ℝ) :
    energy F k (harmonic F k s) = stiffness F k * s^2 := by
  simpa only [energy,pow_two,← mul_assoc,drop hk s] using work hk s (harmonic F k s)

theorem split (hk : Material F k) {s : ℝ} {y : ℕ → ℝ} (hy : DDM.Chain.mass F y = s) :
    energy F k y = stiffness F k * s^2 + energy F k (y-harmonic F k s) := by
  have h1 := work hk s y
  rw [hy] at h1
  have h2 := condensed hk s
  have h3 : energy F k (y-harmonic F k s) =
      energy F k y - 2 * (∑ i ∈ F, k i * harmonic F k s i * y i)
        + energy F k (harmonic F k s) := by
    rw [energy,energy,energy,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.sub_apply]
    ring
  rw [h3,h1,h2]
  ring

end DDM.Averaging

namespace DDM.Averaging
open DDM.MatrixEnergy DDM.Complement
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]
variable {A H E : Matrix V V ℝ} {a b : ℝ} {x u : V → ℝ}

variable {F : Finset ℕ} {k : ℕ → ℝ}

theorem energy_nonneg (hk : Material F k) (y : ℕ → ℝ) : 0 ≤ energy F k y :=
  Finset.sum_nonneg (fun i hi => mul_nonneg (hk.2 i hi).le (sq_nonneg _))

theorem minimize (hk : Material F k) {s : ℝ} {y : ℕ → ℝ} (hy : DDM.Chain.mass F y = s) :
    stiffness F k * s^2 ≤ energy F k y := by
  rw [split hk hy]
  exact le_add_of_nonneg_right (energy_nonneg hk _)

theorem unique (hk : Material F k) {s : ℝ} {y : ℕ → ℝ} (hy : DDM.Chain.mass F y = s)
    (he : energy F k y = stiffness F k * s^2) :
    ∀ i ∈ F, y i = harmonic F k s i := by
  have h0 := split hk hy
  rw [he,eq_comm,add_eq_left] at h0
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (s := F)
    (f := fun i => k i * ((y-harmonic F k s) i)^2)
    (fun i hi => mul_nonneg (hk.2 i hi).le (sq_nonneg _))).mp h0
  intro i hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (hj i hi)).resolve_left (hk.2 i hi).ne'))

theorem nodal_min {n : ℕ} (hk : Material (Finset.range n) k) (s : ℝ) :
    IsLeast {d | ∃ u : ℕ → ℝ, u 0 = 0 ∧ u n = s ∧
      energy (Finset.range n) k (DDM.Chain.inc u) = d}
      (stiffness (Finset.range n) k * s^2) := by
  constructor
  · refine ⟨DDM.Chain.lift (harmonic (Finset.range n) k s),DDM.Chain.grounded _,drop hk s,?_⟩
    rw [DDM.Chain.invert,condensed hk]
  · rintro d ⟨u,h0,hn,rfl⟩
    apply minimize hk
    change DDM.Chain.lift (DDM.Chain.inc u) n = _
    rw [DDM.Chain.telescope,h0,hn,sub_zero]

theorem transfer_lower {k' : ℕ → ℝ} (hk : Material F k) (hl : Material F k')
    (ha : 0 ≤ a) (hc : ∀ i ∈ F, a*k' i ≤ k i) :
    a * stiffness F k' ≤ stiffness F k := by
  let y := harmonic F k 1
  have he := minimize hl (drop hk 1)
  simp only [one_pow,mul_one] at he
  refine (mul_le_mul_of_nonneg_left he ha).trans ?_
  have hm : a * energy F k' y ≤ energy F k y := by
    rw [energy,energy,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)
  simpa only [y,condensed hk,one_pow,mul_one] using hm

theorem transfer {k' : ℕ → ℝ} (hk : Material F k) (hl : Material F k')
    (ha : 0 < a) (hb : 0 < b) (hc : ∀ i ∈ F, a*k' i ≤ k i ∧ k i ≤ b*k' i) :
    a * stiffness F k' ≤ stiffness F k ∧ stiffness F k ≤ b * stiffness F k' := by
  refine ⟨transfer_lower hk hl ha.le (fun i hi => (hc i hi).1), ?_⟩
  rw [← inv_mul_le_iff₀ hb]
  exact transfer_lower hl hk (inv_pos.mpr hb).le
    (fun i hi => (inv_mul_le_iff₀ hb).mpr (hc i hi).2)

end DDM.Averaging

namespace DDM.Averaging
open DDM.MatrixEnergy DDM.Complement
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]
variable {A H E : Matrix V V ℝ} {a b : ℝ} {x u : V → ℝ}

variable {D N d n : ℝ}

theorem model (hd : 0 < d) (hn : 0 < n) :
    Normal (pair d n) (copy * blend (d/(d+n))) := by
  apply normal_of_eq
  have hp : 0 < d+n := by positivity
  rw [show copyᵀ = !![(1:ℝ),1] from by ext i j; fin_cases i; fin_cases j <;> rfl]
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [copy,blend,pair,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp
  ring

theorem both (ha : 0 < a) (ho : a ≤ b) (hd : 0 < d) (hn : 0 < n)
    (hl : a*d ≤ D ∧ D ≤ b*d) (hr : a*n ≤ N ∧ N ≤ b*n) :
    Comparison (pair D N) (pair d n) a b := by
  refine ⟨pair_pos ((mul_pos ha hd).trans_le hl.1) ((mul_pos ha hn).trans_le hr.1),
    pair_pos hd hn,ha,ho,fun y => ?_⟩
  rw [pair_energy,pair_energy,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right hl.1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hr.1 (sq_nonneg _)),
    add_le_add (mul_le_mul_of_nonneg_right hl.2 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hr.2 (sq_nonneg _))⟩

theorem value_bound (ha : 0 < a) (ho : a ≤ b) (hd : 0 < d) (hn : 0 < n)
    (hl : a*d ≤ D ∧ D ≤ b*d) (hr : a*n ≤ N ∧ N ≤ b*n) :
    1 ≤ value D N (d/(d+n)) ∧ value D N (d/(d+n)) ≤ constant a b := by
  have hc := both ha ho hd hn hl hr
  have hz : (fun _ : Fin 1 => (1:ℝ)) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h 0)
  refine primal_interval hc.1 (relations (d/(d+n))).1 (estimates hc (model hd hn)) hz ?_
  rw [primal_value ((mul_pos ha hd).trans_le hl.1) ((mul_pos ha hn).trans_le hr.1)]
  ext i
  fin_cases i
  simp [mulVec,dotProduct]


variable {F G : Finset ℕ} {k m l q : ℕ → ℝ}

theorem from_elements (ha : 0 < a) (ho : a ≤ b)
    (hk : Material F k) (hm : Material G m) (hl : Material F l) (hq : Material G q)
    (hc : ∀ i ∈ F, a*l i ≤ k i ∧ k i ≤ b*l i)
    (he : ∀ i ∈ G, a*q i ≤ m i ∧ m i ≤ b*q i) :
    let t := stiffness F l / (stiffness F l + stiffness G q)
    let A := pair (stiffness F k) (stiffness G m)
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ constant a b ∧ primal A copy (blend t) = !![r] ∧
      dual A (distribute t) jump = !![r] := by
  have h := value_bound ha ho (stiffness_pos hl) (stiffness_pos hq)
    (transfer hk hl ha (ha.trans_le ho) hc) (transfer hm hq ha (ha.trans_le ho) he)
  exact ⟨_,h.1,h.2,primal_value (stiffness_pos hk) (stiffness_pos hm) _,
    dual_value (stiffness_pos hk) (stiffness_pos hm) _⟩

theorem balanced (hk : Material F k) (hm : Material G m) (f x : ℝ) :
    let D := stiffness F k
    let N := stiffness G m
    let t := D/(D+N)
    value D N t = 1 ∧
    FEMNO.step D N f (1-t) x 0 = f/(D+N) := by
  have hd := stiffness_pos hk
  have hn := stiffness_pos hm
  have hs := (add_pos hd hn).ne'
  dsimp only
  refine ⟨(best hd hn _).2.mpr rfl,?_⟩
  rw [show 1 - stiffness F k / (stiffness F k + stiffness G m) =
    stiffness G m / (stiffness F k + stiffness G m) by field_simp;ring]
  exact FEMNO.one_step hn.ne' hs (FEMNO.equilibrium hs f) x

end DDM.Averaging

namespace DDM.Averaging
open DDM.MatrixEnergy DDM.Complement
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]
variable {A H E : Matrix V V ℝ} {a b : ℝ} {x u : V → ℝ}

variable {D N d n t g r : ℝ}

theorem link (hd : 0 < D) (hn : 0 < N) (t : ℝ) :
    value D N t = 1 + (N/D)*(FEMNO.factor D N (1-t))^2 := by
  unfold value FEMNO.factor
  field_simp
  ring

def lo (a b d n : ℝ) := 1+(a*d)/(b*n)
def hi (a b d n : ℝ) := 1+(b*d)/(a*n)
def Data (a b d n : ℝ) := 0 < a ∧ a ≤ b ∧ 0 < d ∧ 0 < n
def Safe (a b d n g r : ℝ) :=
  ∀ D N : ℝ, a*d ≤ D → D ≤ b*d → a*n ≤ N → N ≤ b*n → |FEMNO.factor D N g| ≤ r

theorem endpoints (h : Data a b d n)
    (hd : a*d ≤ D) (hd' : D ≤ b*d) (hn : a*n ≤ N) (hn' : N ≤ b*n) :
    lo a b d n ≤ 1+D/N ∧ 1+D/N ≤ hi a b d n := by
  obtain ⟨ha,_,hp,hq⟩ := h
  have he := (mul_pos ha hq).trans_le hn
  exact ⟨add_le_add le_rfl (div_le_div₀ ((mul_pos ha hp).le.trans hd) hd he hn'),
    add_le_add le_rfl (div_le_div₀ (((mul_pos ha hp).le.trans hd).trans hd') hd' (mul_pos ha hq) hn)⟩

theorem ordered (h : Data a b d n) :
    0 < lo a b d n ∧ lo a b d n ≤ hi a b d n := by
  obtain ⟨ha,ho,hd,hn⟩ := h
  have hb := ha.trans_le ho
  refine ⟨by unfold lo; positivity,?_⟩
  exact (endpoints ⟨ha,ho,hd,hn⟩ le_rfl (mul_le_mul_of_nonneg_right ho hd.le)
    le_rfl (mul_le_mul_of_nonneg_right ho hn.le)).1.trans
    (endpoints ⟨ha,ho,hd,hn⟩ le_rfl (mul_le_mul_of_nonneg_right ho hd.le)
    le_rfl (mul_le_mul_of_nonneg_right ho hn.le)).2

theorem factor_write (hn : 0 < N) (D g : ℝ) :
    FEMNO.factor D N g = 1-g*(1+D/N) := by unfold FEMNO.factor; field_simp; ring

theorem corner_test (h : Data a b d n) (hg : 0 ≤ g) :
    Safe a b d n g r ↔ DDM.Modes.worst (lo a b d n) (hi a b d n) 0 g ≤ r := by
  rw [DDM.Modes.worst,sub_zero,add_zero,max_le_iff]
  obtain ⟨ha,ho,hd,hn⟩ := h
  have hl := mul_le_mul_of_nonneg_right ho hd.le
  have hr := mul_le_mul_of_nonneg_right ho hn.le
  constructor
  · intro hs
    have hu := hs _ _ le_rfl hl hr le_rfl
    have hv := hs _ _ hl le_rfl le_rfl hr
    rw [factor_write (mul_pos (ha.trans_le ho) hn),abs_le] at hu
    rw [factor_write (mul_pos ha hn),abs_le] at hv
    exact ⟨hu.2,by unfold hi; linarith only [hv.1]⟩
  · rintro ⟨h1,h2⟩ D N hD hD' hN hN'
    have he := endpoints ⟨ha,ho,hd,hn⟩ hD hD' hN hN'
    rw [factor_write ((mul_pos ha hn).trans_le hN),abs_le]
    constructor
    · linarith only [h2,mul_le_mul_of_nonneg_left he.2 hg]
    · linarith only [h1,mul_le_mul_of_nonneg_left he.1 hg]


def robust (a b d n : ℝ) := 2 / (lo a b d n + hi a b d n)
def radius (a b d n : ℝ) := (hi a b d n-lo a b d n) / (lo a b d n+hi a b d n)

theorem minimax (h : Data a b d n) :
    0 < robust a b d n ∧ radius a b d n < 1 ∧
    Safe a b d n (robust a b d n) (radius a b d n) ∧
    ∀ g r : ℝ, 0 ≤ g → Safe a b d n g r → radius a b d n ≤ r := by
  obtain ⟨hp,ho⟩ := ordered h
  have hs : 0 < lo a b d n + hi a b d n := by linarith
  have hg : 0 < robust a b d n := div_pos (by norm_num) hs
  refine ⟨hg, (div_lt_iff₀ hs).mpr (by linarith), (corner_test h hg.le).mpr ?_, ?_⟩
  · have he := (DDM.Modes.optimum ho le_rfl hp 0).1
    rw [mul_zero,add_zero] at he
    exact he.le
  · intro w q hw he
    have hl := (DDM.Modes.optimum ho le_rfl hp w).2
    rw [mul_zero,add_zero] at hl
    exact hl.trans ((corner_test h hw).mp he)

theorem contrast :
    value 4 1 (1/2) = 25/16 ∧ FEMNO.factor (4:ℝ) 1 (1/2) = -3/2 ∧
    robust 1 4 1 1 = 8/25 ∧ radius 1 4 1 1 = 3/5 ∧ Safe 1 4 1 1 (8/25) (3/5) := by
  refine ⟨?_,?_,?_,?_,(corner_test (by norm_num [Data]) (by norm_num)).mpr ?_⟩ <;>
    norm_num [value,FEMNO.factor,robust,radius,lo,hi,DDM.Modes.worst]

end DDM.Averaging

namespace DDM.Averaging
open DDM.MatrixEnergy DDM.Complement
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]
variable {A H E : Matrix V V ℝ} {a b : ℝ} {x u : V → ℝ}

variable {U U' : Matrix I I ℝ} {C C' : Matrix I V ℝ} {Z Z' : Matrix V V ℝ}

theorem schur_transfer [DecidableEq I]
    (h : Comparison (fromBlocks U C Cᴴ Z) (fromBlocks U' C' C'ᴴ Z') a b) :
    Comparison (Schur.S U C Z) (Schur.S U' C' Z') a b := by
  obtain ⟨hk,hl,ha,ho,hb⟩ := h
  refine ⟨Schur.positive hk,Schur.positive hl,ha,ho,fun v => ?_⟩
  have step (u : I → ℝ) :
      a * Schur.energy (fromBlocks U' C' C'ᴴ Z') (Sum.elim u v) ≤
          Schur.energy (fromBlocks U C Cᴴ Z) (Sum.elim u v) ∧
      Schur.energy (fromBlocks U C Cᴴ Z) (Sum.elim u v) ≤
          b * Schur.energy (fromBlocks U' C' C'ᴴ Z') (Sum.elim u v) := by
    simpa only [Schur.energy,star_trivial,Q] using hb (Sum.elim u v)
  have h1 := Schur.minimum hk v
  have h2 := Schur.minimum hl v
  obtain ⟨u,he⟩ := h1.1
  obtain ⟨w,hf⟩ := h2.1
  have hr := (mul_le_mul_of_nonneg_left (h2.2 (Set.mem_range_self u)) ha.le).trans (step u).1
  have hs := (h1.2 (Set.mem_range_self w)).trans (step w).2
  dsimp only at he hf
  rw [he] at hr
  rw [hf] at hs
  simpa only [Schur.energy,star_trivial,Q] using And.intro hr hs

variable {D₀ N₀ : Matrix V V ℝ} {f₀ g₀ z₀ : V → ℝ}

theorem matrix_step [DecidableEq V] {d n : ℝ} (h : Data a b d n)
    (hd : Comparison D₀ H (a*d) (b*d)) (hn : Comparison N₀ H (a*n) (b*n))
    (hz : (N₀ + D₀) *ᵥ z₀ = f₀ + g₀) :
    DDM.SharpDN.Uniform N₀ D₀ f₀ g₀ z₀ (robust a b d n) (radius a b d n) := by
  have he := ordered h
  have hr : 0 ≤ radius a b d n := div_nonneg (sub_nonneg.mpr he.2)
    (add_pos he.1 (he.1.trans_le he.2)).le
  rw [DDM.SharpDN.uniform_iff hn.1 hd.1.posSemidef hz hr]
  intro v
  by_cases hv : v = 0
  · simp [hv,Q]
  have hh := DDM.SharpDN.positive hd.2.1 hv
  have hn0 := DDM.SharpDN.positive hn.1 hv
  have control (B : Matrix V V ℝ) (c : ℝ) (hs : Comparison B H (a*c) (b*c)) :
      a*c ≤ Q B v / Q H v ∧ Q B v / Q H v ≤ b*c :=
    ⟨(le_div_iff₀ hh).mpr (hs.2.2.2.2 v).1,(div_le_iff₀ hh).mpr (hs.2.2.2.2 v).2⟩
  have hl := control D₀ d hd
  have hj := control N₀ n hn
  have hs := (minimax h).2.2.1 _ _ hl.1 hl.2 hj.1 hj.2
  rw [factor_write (div_pos hn0 hh),div_div_div_cancel_right₀ hh.ne'] at hs
  have eq : Q (N₀+D₀) v = Q N₀ v + Q D₀ v := by rw [Q,Q,Q,add_mulVec,dotProduct_add]
  rw [eq,show Q N₀ v - robust a b d n * (Q N₀ v + Q D₀ v) =
    (1-robust a b d n*(1+Q D₀ v/Q N₀ v))*Q N₀ v by field_simp,
    abs_mul,abs_of_pos hn0]
  exact mul_le_mul_of_nonneg_right hs hn0.le


theorem many_steps [DecidableEq V] {d n : ℝ} (h : Data a b d n)
    (hd : Comparison D₀ H (a*d) (b*d)) (hn : Comparison N₀ H (a*n) (b*n))
    (hz : (N₀ + D₀) *ᵥ z₀ = f₀ + g₀) (x : V → ℝ) (j : ℕ) :
    Q N₀ ((DDM.SharpDN.update N₀ D₀ f₀ g₀ (robust a b d n))^[j] x-z₀) ≤
      (radius a b d n ^ 2)^j * Q N₀ (x-z₀) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (matrix_step h hd hn hz _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

theorem assembly (ha : 0 < a) (ho : a ≤ b) (hk : A.PosDef) (hl : H.PosDef)
    (e : I → (V → ℝ) → ℝ) (k m : I → ℝ)
    (he : ∀ i x, 0 ≤ e i x) (hm : ∀ i, a*m i ≤ k i ∧ k i ≤ b*m i)
    (ht : ∀ x, Q A x = ∑ i, k i * e i x) (hs : ∀ x, Q H x = ∑ i, m i * e i x) :
    Comparison A H a b := by
  refine ⟨hk,hl,ha,ho,fun y => ?_⟩
  rw [ht,hs,Finset.mul_sum,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro i _ <;> rw [←mul_assoc]
  · exact mul_le_mul_of_nonneg_right (hm i).1 (he i y)
  · exact mul_le_mul_of_nonneg_right (hm i).2 (he i y)

end DDM.Averaging
```

</details>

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

The core [inventory](TheoremInventory.json) lists 457 named theorems and 186 definitions across 51 modules. The [classical index](References/ClassicIndex.md) groups 302 theorems and 105 definitions. The [dependency graph](dependency_graph.json) records references in Lean types and proof terms. The [historical bibliography](References/Classical.md) and [citation audit](References/Identifiers.md) track sources separately.

Download [the offline explorer](Website/index.html) and open the file in a browser. Select **Stopping test** to vary the overlap and sweep count. See the [graph conventions](GRAPH_SPEC.md) and [mathematical blueprints](Blueprint/README.md) for the meaning of each link.

## Replaying the proofs and rebuilding the figures

The [first supplement](#replaying-the-additional-proofs), [transmission proofs](#replaying-the-transmission-proofs), [mesh and inexact proofs](#replaying-the-mesh-and-inexact-proofs), [many-subdomain proof](#checking-the-many-subdomain-proof), [assembled Schur proofs](#checking-the-assembled-schur-proofs) and [interface weight proofs](#replaying-the-interface-weight-proofs) each have a separate replay script. The project pins Lean 4.36.0 and [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With elan and Python installed, run the kernel checks from the repository root.

```sh
python Scripts/verify.py --cache
```

Use Python 3.13 and install the requirements below. The expandable calculations above reproduce the numerical values in Figures 1–6 and 8–9. Run each snippet separately from the repository root. The commands below check the rational cases and regenerate the plots for Figures 7, 10, 11, S1 and S2.

```sh
python -m pip install -r Figures/requirements.txt
python Experiments/check.py --check
python Figures/render.py
```

[Figure formulas and data checks](Figures/README.md) · [Build log](Verification/build.txt) · [Module replay](Verification/replay.txt) · [CI](https://github.com/cyhcyh070126-bot/Lean-DDM/actions) · [Research log](PROGRESS.md)

## Geometries and algorithms still open in Lean-DDM

The continuous geometric proofs cover intervals, rectangles and a centered disk intersecting a square. For the last geometry the proof uses reflection in a diameter. Moving that cut calls for a different harmonic measure bound. Further work includes trace spaces on general domains, scalable coarse decompositions on multidimensional meshes with many subdomains and switching tests for coupled matrix-valued interface maps. For FETI and BDDC, the reference-energy estimate covers full-rank SPD systems. We still need mesh bounds for local face and edge averaging, singular subdomain energies with primal constraints and a projected Krylov iteration. For learned fields, the full residual test requires FE access. A cheaper certified decision using only partial measurements is still open here. See the [core roadmap](ROADMAP.md). The repository makes no claim of mathematical priority.

The [MIT LAMM project](https://github.com/lamm-mit/multiscale-fracture-lean) inspired the module tree and the separation of mathematical statements from numerical checks. See the [visualization notice](ThirdParty/LAMM/NOTICE). [Lean-PF](https://github.com/dazhizhao/Lean-PF) inspired the pairing of each result with its formula and figure. The scientific figures use Lean-DDM's own models and computations.
