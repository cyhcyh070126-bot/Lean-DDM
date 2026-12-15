# Formalizing Schwarz Domain Decomposition in Lean 4

How do we know that local solves recover the global finite element field? On one Poisson problem we compare three classical methods, change the overlap and loading, then replace one interface reaction with a trained neural operator.

**Lean-DDM** develops the mathematics of Schwarz iteration, transmission conditions and subspace correction in Lean 4 and Mathlib. The proofs specify the assumptions behind convergence and stopping tests. The numerical experiments check what happens on a given mesh when those assumptions or the measured quantities change.

[Full-field comparison](#three-reconstructions-against-one-global-solve) · [Refinement and modes](#when-the-sweep-counts-change) · [Stopping theorem](#a-stopping-rule-that-accounts-for-overlap) · [Matched FE–NO test](#a-learned-reaction-on-the-same-poisson-problem) · [Inexact fields](#what-the-interface-test-can-miss) · [Accept or fall back](#accepting-a-learned-field-or-taking-an-fe-step) · [Sharp rate](#the-exact-rate-with-a-common-subspace) · [FETI](#floating-subdomains-and-the-feti-projection) · [BDDC](#bddc-and-feti-dp-at-eigenvalue-one) · [Additional proofs](#replaying-the-additional-proofs) · [Proof atlas](#from-classical-sources-to-lean-declarations) · [Verification](Verification/README.md)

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

The [additional proofs](#replaying-the-additional-proofs) have their own replay script. The project pins Lean 4.36.0 and [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With elan and Python installed, run the kernel checks from the repository root.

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

The continuous geometric proofs cover intervals and rectangles. The supplement settles the sharp two-space rate with a common intersection and treats the algebra of floating interfaces and complementary projections. The next geometric tasks are Schwarz's original disk-and-square construction, general trace spaces and mesh-independent decompositions. For FETI and BDDC, the open work includes bounding the projection constants on concrete meshes and tracking coarse constraints through a projected Krylov iteration. For learned fields, the full residual test requires FE access. A cheaper certified decision using only partial measurements is still open here. See the [core roadmap](ROADMAP.md). The repository makes no claim of mathematical priority.

The [MIT LAMM project](https://github.com/lamm-mit/multiscale-fracture-lean) inspired the module tree and the separation of mathematical statements from numerical checks. See the [visualization notice](ThirdParty/LAMM/NOTICE). [Lean-PF](https://github.com/dazhizhao/Lean-PF) inspired the pairing of each result with its formula and figure. The scientific figures use Lean-DDM's own models and computations.
