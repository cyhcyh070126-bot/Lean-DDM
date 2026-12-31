# Discrete stress recovery and Schwarz iteration

On a two-edge interface, changing the transfer rule alone shifts the equilibrium trace by 12.78%, even with exact element stresses. With approximate fields, a further error can persist after the interface update has nearly vanished.

Discrete virtual work gives the signed reaction. We use a bound on the reconstructed displacement error to test learned responses and accelerated trials against the monolithic discrete solution on the same mesh. The five Lean modules appear below.

[Transfer obstruction](#a-trace-mode-that-edge-averaging-misses) · [Energy identity](#a-certificate-for-the-reconstructed-field) · [Guarded iteration](#acceptance-test-for-a-predicted-reaction) · [IQN-ILS](#testing-an-accelerated-trace) · [Experiment](#an-elasticity-experiment-with-two-independent-assemblies) · [Proof graph](#proof-dependencies) · [Replay](#reproduce-the-results) · [Main study](../../README.md)

<p align="center"><a href="fields.svg"><picture><source media="(max-width: 680px)" srcset="fields-mobile.svg"><img src="fields.svg" width="1080" alt="One common mesh and scale for global FE, face transfer, a learned response and a guarded accelerated solution"></picture></a></p>

**Fig. 1.** The dashed rectangle is the original domain. Orange marks the interface in the decomposed solves. The displayed coordinates are $X+0.65u_h$. Colors interpolate the nodal displacement magnitudes $\lvert u_h\rvert$ on the deformed triangles. The numbers beneath the panels measure the energy norm of the displacement error using the global stiffness $A$. Panels (b) and (c) isolate two different failure mechanisms. All learned panels use seed 17. Colors show the magnitude of the nodal displacement. The deformation is drawn at 65% of its computed value. [Figure scripts](../../docs/FIGURES.md#supplementary-plots)

## Mechanical model and sign convention

Take finite real vectors of interior displacements $u$, interface displacements $x$ and element strains. The left substructure has homogeneous essential constraints and no internal loads. The right substructure is solved exactly. The trace uses matching degrees of freedom. All loads enter through the condensed right hand side $f$. Write $Q_M(b)=b^TMb$.

```math
\begin{gathered} k=Gu+Tx,\quad C=C^T\succeq0,\\[7pt] G^TC(GH+T)=0,\quad L=GH+T. \end{gathered}
```

Here $C$ includes integration weights. Represent a stress by $p$ in strain coordinates, so $Cp$ is the integrated stress vector. In the experiment, the network outputs physical stresses, and the conversion uses the material compliance before weighting. A statically admissible vector satisfies $G^TCp=0$. For every interior test $b$ and trace test $a$,

```math
\begin{aligned} (Gb+Ta)^TCp&=a^T r(p),\\[7pt] r(p)&=T^TCp. \end{aligned}
```

The two outward reactions add in equilibrium. Thus $r(Lx)=Dx$, $D=T^TCL=L^TCL\succeq0$ and $(N+D)z=f$, where $N=N^T\succ0$ is the right Schur operator and $z$ the unique reference trace. If $G^TCG\succ0$, solving for $H$ gives

```math
\begin{aligned} H&=-(G^TCG)^{-1}G^TCT,\\[7pt] D&=T^TCT\\[7pt]
&\quad-(G^TCT)^T(G^TCG)^{-1}(G^TCT). \end{aligned}
```

`WeakReaction.extension_harmonic` and `schur_eq` connect this construction to [the original Schur complement](../../DDM/Schur.lean). The subsequent energy proofs only need a harmonic extension. They permit a singular left Schur block. The right anchor guarantees uniqueness on the trace.

## A trace mode that edge averaging misses

On each straight edge, a constant traction integrated against the two linear endpoint basis functions gives **the same half-edge load at both endpoints**. Let $B$ be the unsigned incidence matrix, with a column per edge and displacement component. Absorb half the edge length and traction into $w$. For each column $i$, write its endpoints as $l_i,r_i$. Then

```math
\begin{gathered} a^TBw=\sum_i (a_{l_i}+a_{r_i})w_i=0\\[7pt]
\text{if}\quad a_{l_i}=-a_{r_i}. \end{gathered}
```

Every open path admits $a_j=(-1)^j b$ for any component vector $b$. On two edges, $a=(b,-b,b)$. The cancellation holds for arbitrary edge values, including perfectly evaluated one-sided stresses. Contrast this with the work $a^TDz$ required by the FE solution. If $Nx+Bw=f$, subtraction gives $a^TN(x-z)=a^TDz$. Cauchy–Schwarz implies

```math
\boxed{(a^TDz)^2\le Q_N(a)\,Q_{N+D}(x-z).}
```

This holds at **every** equilibrium of that transfer, independently of how a solver gets there. One can manufacture an incompatible problem by choosing $z=a$, $Q_D(a)>0$ and $f=(N+D)a$. The correct trace cannot satisfy the face equations. For any other transfer with $Nx+v=f$, `ReactionGuard.transfer_iff` proves that $x=z$ exactly when $v=r(Lx)$.

There is also a statement about the iterates themselves. Put $m(x)=a^TN(x-z)-a^TDz$. A relaxed Dirichlet–Neumann iteration can use any sequence of half-edge loads $w_n$,

```math
\begin{gathered} Nv_n=Nx_n+Bw_n-f,\\[7pt] x_{n+1}=x_n-\omega v_n. \end{gathered}
```

The cancellation gives $a^TNv_n=m(x_n)$, hence $m(x_n)=(1-\omega)^nm(x_0)$. When $|1-\omega|<1$, this tends to zero. If $a^TDz\ne0$, the trace energy error cannot tend to zero. This is `FaceObstruction.cannot_converge`. The recurrence applies to the displayed iteration. The equilibrium obstruction also applies to an accelerator that reaches the same face balance.

On the test mesh the two alternating components form the columns of $P=[I,-I,I]^T$. The script chooses $a=P(P^TNP)^{-1}P^TDz$ and checks the work identity with rationals. The resulting energy **norm** floor is **0.0577814**. The actual face equilibrium gives **0.243250**. The face stiffness has rank four, and the weak FE stiffness has rank six. The calculation solves the face equation directly and checks the mode recurrence at 33 iterates. The exact reference enters this diagnostic only.

The argument concerns straight edges, linear trace functions, endpoint loads from edgewise constants and a nonzero missing work. A different traction space, quadrature convention, nodal transfer or constraint can change the range. The argument alone gives no conclusion for another implementation.

## A certificate for the reconstructed field

First equilibrate the proposed stress. For $B_s=G^TC$, minimize the Euclidean distance to the raw strain-coordinate stress subject to $B_s p=0$. The [repair theorem](../Equilibration/README.md) supplies existence and uniqueness even with dependent rows. In this particular full-row-rank example,

```math
p=\left[I-B_s^T(B_sB_s^T)^{-1}B_s\right]p_{\mathrm{raw}}.
```

The displacement prediction $u$ need not be harmonic. With the current trace imposed by construction, compute

```math
\begin{gathered}Nv=Nx+r(p)-f,\quad g=Gu+Tx-p,\\[0.7em] V=Q_N(v),\quad J=Q_C(g),\quad U=V+J.\end{gathered}
```

Let $e=x-z$, $a=Gu+Tx-Lz$ and $d=p-Lz$. Both stresses are equilibrated. Subtract the two balance equations to obtain $N(v-e)=r(d)$. Virtual work therefore gives $a^TCd=e^TN(v-e)$. Expand $Q_C(a-d)$ and $Q_N(e+(v-e))$. The two cross terms cancel, giving the exact identity

```math
\boxed{U=\underbrace{Q_N(e)+Q_C(a)}_{W}
             +Q_N(v-e)+Q_C(d).}
```

By harmonicity, $G(u-Hx)$ is orthogonal to $Le$ in the material form. Consequently

```math
\begin{gathered} E=Q_{N+D}(e),\\[7pt] W=E+Q_C(G(u-Hx)),\\[7pt] E\le W\le U. \end{gathered}
```

$W$ measures the full displacement error squared in the discrete energy with the exterior recovered exactly. **Stopping at $U\le\varepsilon^2$ controls both errors.** Evaluation uses $N$, the right solve, finite element strain and work operations, a stress repair and the proposed fields. It does not require the exact left response at the candidate trace. A bound on pointwise stress, a continuum error estimate or a generalization result for a neural operator would require additional analysis.

## Acceptance test for a predicted reaction

Assume a certified comparison $Q_D(y)\le\kappa Q_N(y)$ for every trace $y$. The vector $t=N^{-1}(r(p)-Dx)$ is a **proof variable**. It is unavailable during selection. Harmonicity, symmetry and the work identity give

```math
\begin{gathered} (Lt)^TCg=-Q_N(t),\\[7pt]
Q_N(t)^2\le Q_D(t)J\le\kappa Q_N(t)J. \end{gathered}
```

Handle $Q_N(t)=0$ directly. Otherwise cancel it. This proves $Q_N(t)\le\kappa J$. Choose parameters satisfying

```math
\begin{gathered} \kappa,\tau\ge0,\quad 0\le\eta<1,\\[7pt] \kappa\tau\le\eta^2,\\[7pt]
\omega>0,\\[7pt] \omega(1+\kappa)=1-\eta^2. \end{gathered}
```

1. Impose the trace, repair the proposed stress and form $J$ and $V$.
2. Retain the fields if $J\le\tau V$. Otherwise evaluate the exact left response $(Hx,Lx)$ and recompute the indicators. The exact pair satisfies the test with $J=0$.
3. Stop on the selected pair when $U\le\varepsilon^2$. Otherwise take $x^+=x-\omega v$ or use the screened trial below.

For either selected pair, $Q_N(t)\le\eta^2 V$ and $N(v-t)=(N+D)e$. The [matched step theorem](../../DDM/MatrixEnergy.lean) then gives $E^+\le(1-\omega)E$. To see why a *computable* test eventually succeeds, use Cauchy–Schwarz twice,

```math
\begin{aligned} (1-\eta)V&\le v^T(N+D)e\\[7pt]
&\le\sqrt{Q_{N+D}(v)E}\\[7pt] &\le\sqrt{(1+\kappa)VE}. \end{aligned}
```

If $V=0$, the selected gap vanishes. For $V>0$, square and divide by $V$. In both cases

```math
\begin{gathered} E\le W\le U\le K E,\\[7pt] K=\frac{(1+\tau)(1+\kappa)}{(1-\eta)^2}. \end{gathered}
```

Thus $U_n\le K(1-\omega)^nE_0$. For every $\varepsilon>0$ there exists a **first** successful index $n$. Every earlier selected certificate exceeds $\varepsilon^2$, and at $n$ both the field and trace meet the bound. `FieldStop.closed_loop` proves this for the recursive selector and arbitrary predictions as functions of step and trace. No smoothness, accuracy or independence of a network is assumed.

## Testing an accelerated trace

At a selected point with certificate $U$, let any method propose $y$. Obtain a displacement and an equilibrated stress at $y$, then form $U_y$ **without forcing an exact left solve**. Accept the trial only if

```math
K U_y\le(1-\omega)U.
```

Indeed, $K E(y)\le K U_y\le(1-\omega)U$ and $(1-\omega)U\le(1-\omega)K E(x)$. Since $K>0$, division proves the same contraction. If the test fails, take the ordinary guarded step. At the next stored trace select the pair anew. `TrialGuard.arbitrary_history` proves the convergence and least-stop guarantees for any such trajectory. It covers predictions from a changing reference point or a history of secants. It assumes that the stated checks are performed.

The IQN-ILS variant uses $\tilde x_i=x_i-v_i$ and $r_i=\tilde x_i-x_i$. The matrices $V_s$ and $W_s$ contain up to six successive differences of $r$ and $\tilde x$, respectively. The least-squares coefficients $c$ determine the trial $y$ through

```math
\begin{gathered} \|V_s c+r_i\|_2=\min_b\|V_s b+r_i\|_2,\\[7pt] y=\tilde x_i+W_s c. \end{gathered}
```

The implementation uses a relative singular-value cutoff of $10^{-10}$ and a minimum-norm solution on the retained subspace. The initial trial is $y=\tilde x_0$. The rate estimate holds for any trial that passes the acceptance test. It gives no guarantee of superlinear convergence.

## An elasticity experiment with two independent assemblies

The domain is $[0,4]\times[0,2]$ with both vertical ends clamped, free top and bottom, and a matching interface at $X=2$. Split each unit square along its southwest to northeast diagonal. There are 16 affine triangles and 18 free displacement components. Use plane strain with engineering shear, $\lambda=\mu=1$ on the left and $\lambda=\mu=2$ on the right. The applied interface nodal load is $(1,0,2,1,1,0)^T$, bottom to top, with horizontal then vertical components. The solution has no time dependence.

The subdomain assembly uses affine basis coefficients and exact static condensation. An independent global assembly uses coordinate differences, global node indices and a direct solve. Its solution is computed **after** all the iteration histories. The audit checks the assembled equilibrium, energy identities, selected and rejected candidates, contraction of each guarded update and the first successful test with rational arithmetic. It also checks positive pivots and exact LDL factorizations, including $2N-D\succ0$. An attempted comparison with $\kappa=1.5$ failed the positivity test. The reported runs use $\kappa=2$, $\eta=1/3$, $\tau=1/18$, $\omega=8/27$, $K=57/8$ and $\varepsilon=10^{-6}$.

## Training data and fitted model

The input consists of the six trace displacements. The output contains six interior displacement components and three physical stress components on each of the eight left triangles. For each seed the script generates 1,024 independent uniform traces on $[-1,1]^6$ for training and another 512 for testing. Targets come from static left FE responses. Nine blocks use independent frozen Gaussian input weights with standard deviation 0.24, 64 tanh features per block and least-squares readouts. One block predicts displacements and eight predict stresses. The model is a fixed-mesh supervised regression with no physics penalty. The earlier [seven-output reaction model](../../Experiments/trace_operator.py) and the PI-DeepONet in the cited paper have different targets.

The test metric is the Frobenius norm of the batch error divided by the norm of the corresponding FE batch. The stress column is measured before repair and the assembled reaction after repair.

| Seed | Interior displacement | Element stress | Weak reaction |
|---:|---:|---:|---:|
| 17 | 0.641% | 0.600% | 0.529% |
| 37 | 0.507% | 0.522% | 0.410% |
| 97 | 0.616% | 0.667% | 0.527% |

The initial reference is the zero state. With a moving reference, each exact fallback stores the current trace and both exact fields. Further proposals add the difference of the two network outputs to these fields, converting the stress increment to strain coordinates and projecting it to equilibrium. The fixed-reference control always uses zero. The readouts and secant solve run in floating point. Proposed field differences and noninitial secant traces are rounded to multiples of $2^{-36}$ **before** checking. All ensuing tests on those values are exact. Different linear algebra libraries can produce different proposals.

## Errors at the first stopping step

<p align="center"><a href="stopping.svg"><picture><source media="(max-width: 680px)" srcset="stopping-mobile.svg"><img src="stopping.svg" width="1080" alt="Step indicator, displacement error and certificate against iteration number on a shared vertical scale"></picture></a></p>

**Fig. 2.** The left panel stops on $\sqrt V$, the norm of the unrelaxed correction, and records the unused bound for comparison. The right panel accepts only screened trials, then stops on $\sqrt U$. Triangles along the top mark the indices of exact left responses. The green region starts at the same absolute tolerance in both panels. Horizontal ranges differ. Seed 17. $k$ counts completed updates.

| Method, seed 17 | Updates | Exact left responses | Accepted trials | Full error $\sqrt W$ | Bound $\sqrt U$ |
|---|---:|---:|---:|---:|---:|
| FE on both halves | 32 | 33 | — | 9.219e−7 | 9.805e−7 |
| Fitted fields, step only | 32 | 0 | — | 4.394e−3 | 6.659e−3 |
| Guard, fixed reference | 32 | 25 | — | 9.164e−7 | 9.745e−7 |
| Guard, refreshed reference | 33 | 3 | — | 6.338e−7 | 6.716e−7 |
| Refreshed guard with IQN-ILS | 9 | 3 | 7/9 | 5.871e−8 | 7.804e−8 |

At the unchecked stop $\sqrt V=9.751\times10^{-7}$ while the field error exceeds the requested tolerance by a factor of about 4,394. For seed 17 the accelerated run uses exact left responses at indices 4, 6 and 9, including the final check.

| Seed | Refreshed updates / exact calls | IQN-ILS updates / exact calls | Trials accepted | IQN-ILS field error | IQN-ILS bound |
|---:|---:|---:|---:|---:|---:|
| 17 | 33 / 3 | 9 / 3 | 7/9 | 5.871e−8 | 7.804e−8 |
| 37 | 33 / 4 | 10 / 3 | 6/10 | 1.067e−7 | 1.624e−7 |
| 97 | 33 / 4 | 10 / 3 | 7/10 | 3.947e−7 | 5.550e−7 |

**Cost convention.** Exact calls count evaluations of the precomputed left response, including the final selected state. The accelerated run also evaluates one extra proposed field pair and exterior correction per attempted step. Setup includes training labels, dense projection, construction of the comparison bound and subdomain factorizations. On this tiny linear problem a stored Schur matrix is a natural direct alternative. Iteration and call counts provide no evidence of wall-clock speedup, mesh independence or scalability.

## Sources and scope

| Source and locator | Role in this chapter |
|---|---|
| [Prager and Synge, 1947, Quarterly of Applied Mathematics 5, 241–269](https://doi.org/10.1090/qam/25902) | Historical origin of the energy geometry of compatible and equilibrated fields. The identity above is derived directly for a discrete interface and an exact exterior. |
| [Mathew, 2008, Domain Decomposition Methods for the Numerical Solution of Partial Differential Equations](https://link.springer.com/book/10.1007/978-3-540-77209-5), §1.3, Algorithm 1.3.1, p. 21 | Dirichlet–Neumann exchange and relaxation. Here $N$ labels the substructure receiving the opposite reaction. |
| [Degroote, Bathe and Vierendeels, 2009](https://doi.org/10.1016/j.compstruc.2008.11.013), [author PDF, pp. 795–796, equations 11–17 and algorithm](https://web.mit.edu/kjb/www/Principal_Publications/Performance_of_a_New_Partitioned_Procedure_versus_a_Monolithic_Procedure_in_Fluid_Structure_Interaction.pdf#page=3) | Secant construction for interface quasi-Newton proposals. Here the fields can be inexact, the history has a six-column limit and the trial is tested independently. |
| [Rey, Rey and Gosselet, preprint 2013, Theorem 1, equation 17](https://arxiv.org/pdf/1312.4505#page=10) | Separating solver and discretization errors in nonoverlapping domain decomposition. Our reference stays discrete. The reported certificate alone does not control mesh error. |
| [Bleyer, Computing consistent reaction forces](https://comet-fenics.readthedocs.io/en/latest/demo/tips_and_tricks/computing_reactions.html), cantilever example and virtual work calculation | Motivates checking a stress-based boundary integral against the FE work functional. The alternating trace argument and the two-square experiment above are separate calculations. |
| [Guo and Haghighat, 2020, revised 2022, §3, Definition 3.1 and Proposition 3.3](https://arxiv.org/pdf/2010.09088#page=3) | Prior energy bounds for PINN solutions of elasticity use kinematically and statically admissible fields. The discrete stress repair here enforces equilibrium only against interior FE tests. It does not establish continuum stress admissibility. |
| [Wang, Gupta, Ruan and Goswami, 2026, v1, §2.3, pp. 8–9, equations 26–27 and Algorithm 1](https://arxiv.org/pdf/2606.08796v1#page=8), [journal record](https://doi.org/10.1016/j.cma.2026.119365) | Boundary displacement input, field prediction, stress relaxation and traction transfer motivate the question. The model, relaxation, geometry and stopping test here differ. The negative control concerns only the specified edge assembly. |

## Scope of the proofs

The comparison, matched step and projection arguments build on the repository's [matrix energy proof](../../DDM/MatrixEnergy.lean), [substructure algebra](../Schur/README.md) and [equilibration chapter](../Equilibration/README.md). The separate [multisecant analysis](../../DDM/Multisecant.lean) studies residuals of extrapolated updates. Here we evaluate a bound on the resulting trace directly. The proofs below combine them with a field-based decision and a trial acceptance test. The path obstruction follows from an elementary incidence cancellation. The source review gives context and identifies related work. The comparison concerns the mathematical hypotheses and conclusions.

| Module | Named theorems | Named declarations | Kernel declarations | Direct project edges | Main conclusions |
|---|---:|---:|---:|---:|---|
| `WeakReaction` | 17 | 24 | 33 | 125 | Condensation, virtual work, field identity and reaction defect |
| `ReactionGuard` | 9 | 17 | 25 | 122 | Transfer equivalence, reliability, selection, contraction and efficiency |
| `FieldStop` | 2 | 3 | 9 | 39 | Geometric decay, unique trace and first certified stop |
| `TrialGuard` | 4 | 5 | 6 | 35 | Trial acceptance and a bound for arbitrary histories |
| `FaceObstruction` | 9 | 12 | 13 | 40 | Path cancellation, energy floor and failure of convergence |
| **Added here** | **41** | **61** | **86** | **361** | |

The Lean statements apply to finite real matrices under the displayed hypotheses. Lean checks the implications. The mesh, stress integration, training and numerical checks run in Python. SymPy validates the matrix identities and inequalities for this mesh with rational arithmetic. The finite element implementation and learning code have no formal refinement proof.

A next step is to replace the global stress repair by local equilibrated patch solves with verified residual bounds. A second is to characterize which richer edge traction spaces recover the complete trace work. Nonmatching meshes, inexact right solves, body forces on the learned half and nonlinear continuation require further hypotheses.

## Proof dependencies

Each arrow points from a theorem to a declaration used in its proof body. These are selected paths. The replay exports the complete type and body references, including calls between modules.

### WeakReaction graph

<p id="chapter-route-37" align="center"><a href="../../Visualization/routes/chapter-route-37.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-37-mobile.svg"><img src="../../Visualization/routes/chapter-route-37.svg" width="1080" alt="Reaction errors and virtual work"></picture></a></p><p><strong>Fig. A1.</strong> Reaction errors and virtual work.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    field_identity --> work_error --> weak_work --> interior_work
    work_error --> static_sub --> lift_static
    defect_bound --> defect_work --> weak_work
    defect_bound --> lift_energy --> gram
    positive --> gram
    extension_harmonic --> extension
    schur_eq --> condensed
```</pre></details>

### ReactionGuard graph

<p id="chapter-route-38" align="center"><a href="../../Visualization/routes/chapter-route-38.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-38-mobile.svg"><img src="../../Visualization/routes/chapter-route-38.svg" width="1080" alt="Testing a reaction correction"></picture></a></p><p><strong>Fig. A2.</strong> Testing a reaction correction.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    guarded_step --> work_lower --> compare_energy
    guarded_step --> update_eq
    reliable --> update_eq
    selected --> exact_good
    selected --> equilibrate
```</pre></details>

### FieldStop graph

<p id="chapter-route-39" align="center"><a href="../../Visualization/routes/chapter-route-39.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-39-mobile.svg"><img src="../../Visualization/routes/chapter-route-39.svg" width="1080" alt="Stopping with a reconstructed field"></picture></a></p><p><strong>Fig. A3.</strong> Stopping with a reconstructed field.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    closed_loop --> geometric_stop
    closed_loop --> iterate
```</pre></details>

### TrialGuard graph

<p id="chapter-route-40" align="center"><a href="../../Visualization/routes/chapter-route-40.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-40-mobile.svg"><img src="../../Visualization/routes/chapter-route-40.svg" width="1080" alt="An accelerated trial and its fallback"></picture></a></p><p><strong>Fig. A4.</strong> An accelerated trial and its fallback.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    arbitrary_history --> accelerated_step --> trial_bound
    accelerated_step --> factor_pos
    accelerated_step --> advance
```</pre></details>

### FaceObstruction graph

<p id="chapter-route-41" align="center"><a href="../../Visualization/routes/chapter-route-41.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-41-mobile.svg"><img src="../../Visualization/routes/chapter-route-41.svg" width="1080" alt="A missing face contribution"></picture></a></p><p><strong>Fig. A5.</strong> A missing face contribution.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    cannot_converge --> inherited --> one_step --> missing_work --> invisible
    manufactured --> invisible
    equilibrium_floor --> energy_lower
    equilibrium_floor --> missing_work
```</pre></details>

The replay checks additional links across modules. For example, `closed_loop` invokes `guarded_step`, which calls both `defect_bound` and the classical `MatrixEnergy.matched_step`. The independent reliability argument uses `field_identity` and `split_error`.

### Follow the proof into the library

These paths are returned by `proofmap.py`. Each arrow in the text below points to the declaration used by the proof on its left.

```text
TrialGuard.arbitrary_history → TrialGuard.accelerated_step
    → ReactionGuard.guarded_step → MatrixEnergy.matched_step

TrialGuard.arbitrary_history → ReactionGuard.reliable
    → WeakReaction.split_error → WeakReaction.interior_work → Substructure.scatter

FaceObstruction.cannot_converge → FaceObstruction.energy_lower → Equilibration.q_cauchy
```

The replay includes 17 Markdown modules across six chapters. It checks 403 named theorems among 557 named declarations. With generated declarations, this gives 795 kernel records and 3,733 direct project references. The count uses the union of type and body references for each pair, including generated self-references. The five new modules account for 361 of those references, including one generated self-reference.

The optional merge resolves all 19 external project targets against the 1,051 declarations in the [core audit](../../Verification/kernel.json). It covers that snapshot and the 17 modules only. The combined dependency graph contains **1,846 declarations and 6,674 distinct nonrecursive dependency pairs**. Of those pairs, 6,274 occur in bodies and 2,999 in types, with 2,599 in both. There are 390 distinct links from core prerequisites into the supplement modules. The merge stores 16 generated self-references separately and checks a topological ordering. No count here measures historical citations, conjectures or mathematical novelty.

To follow [the repository convention](../../docs/GRAPH_SPEC.md), the combined JSON points **from a prerequisite to its user**. It keeps separate `formal_type` and `formal_proof` edges. The GraphML view combines their flags and includes the recursive self-links. The query prints prerequisites by traversing proof edges backwards. This export leaves the core snapshot and existing website unchanged.

## Reproduce the results

Use the pinned Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The core [verification guide](../../Verification/README.md) describes first-time setup. These chapter modules live in the Markdown code blocks below. They require a separate replay after building the library.

Save the first two Python blocks below as `check25_full.py` and `proofmap.py` at the repository root. Alternatively, extract them directly from this chapter with Python 3.13.

```python
from pathlib import Path
import re
s = Path("Supplements/Reactions/README.md").read_text(encoding="utf8")
for name in ("check25_full.py", "proofmap.py"):
    delim = chr(96)*3
    part, = re.findall("^"+delim+"python "+re.escape(name)+"\\n(.*?)^"+delim+"$",s,re.S|re.M)
    Path(name).write_bytes(part.encode())
```

Run the following from the repository root, with assertions enabled. Use an environment that provides NumPy 2.3.5, SymPy 1.14.0 and Matplotlib 3.10.6 for the experiment. The recorded run used Python 3.13.9. The Lean replay uses only the Python standard library.

```sh
lake build DDM.Assembly
lake env python check25_full.py
```

Replace `ARTIFACTS` with the directory printed by the replay. From the same repository root, run

```sh
python proofmap.py "ARTIFACTS"
python proofmap.py "ARTIFACTS" DDM.FaceObstruction.cannot_converge
python proofmap.py "ARTIFACTS" DDM.TrialGuard.arbitrary_history DDM.MatrixEnergy.matched_step
cd "ARTIFACTS"
python elasticity.py
python panels.py
```

The replay extracts one unambiguous source block per module into a fresh directory. It checks SHA-256 hashes for sources and edge lists, compiles with `-DautoImplicit=false -DwarningAsError=true`, runs `leanchecker -v` on each module and invokes [the Lean environment audit](../../Verification/Scripts/Audit.lean). The audit checks axiom closures of all declarations, including generated helpers. The replay also prints axioms for each named declaration. The observed union is `propext`, `Classical.choice` and `Quot.sound`. No admitted proofs or additional axioms were required. Both the proof paths in this chapter and the displayed dependency arrows are checked against body constants.

The proof replay writes `dependency_graph.json`, per-module JSON records, exact edge lists and all Lean files. The optional merge adds `combined.json` and `combined.graphml`. An incomplete query name searches by substring. The experiment writes `results.json` and the figure script emits SVG and 600 dpi PNG files. The scripts prefer Times New Roman and fall back to Liberation Serif or DejaVu Serif.

### Verification record

The independent run reproduced the 17 modules from their Markdown blocks. The core audit matched the checked-in JSON byte for byte. On Windows a single check of the full DDM namespace exited abnormally. Replaying each of the 51 mathematical core modules separately, as in [the core replay script](../../Verification/Scripts/replay.py), succeeded for every module. The extracted replay and graph commands ran in separate temporary directories. An independent numerical replay reproduced the results, SVG files and high-resolution PNG files byte for byte on the recorded environment. Each numerical run checks active hypotheses with exact rational comparisons on the example. Results refer to this fixed snapshot. The core workflow and chapter replay are distinct checks.

<details>
<summary>Replay and extract the seventeen proof graphs</summary>

```python check25_full.py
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
parent = (root/"Supplements/Schur/README.md").read_text(encoding="utf8")
out = Path(tempfile.mkdtemp(prefix="ddm-reactions-replay-"))
print("Artifacts", out, flush=True)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)]+paths)
os.chdir(out)
template = (root/"Verification/Scripts/Audit.lean").read_text(encoding="utf8").split("#print axioms")[0]
def run(*args):
    subprocess.run(args,check=True)
graph = {}
def audit(module,ns,diagram,sha,counts,edge_sha):
    parts = re.findall(r"^```lean4 "+module+r"\n(.*?)^```$",parent if module=="Substructures" else chapter if module=="Equilibration" else extra if module in ("Directions","Outputs","Patches") else addition if module in ("InexactPatch","GuardedSchwarz","KrylovCheck") else current if module in ("DefectChain","SharedLine","LoadBudget","ConjugateCertificate") else new,re.S|re.M)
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
            ("TrialGuard.accelerated_step","ReactionGuard.reliable")]:
    assert "DDM."+v in graph["DDM."+u]["bodyRefs"],(u,v)
report = {"declarations":list(graph.values()),"edges":edges,
          "external":sorted(set(b for a,b in edges if b not in graph))}
Path("dependency_graph.json").write_text(json.dumps(report,ensure_ascii=False),encoding="utf8")
print(len(graph),"declarations,",len(edges),"project edges,",len(report["external"]),"external targets")
for fname in ["elasticity.py","panels.py"]:
    blocks = re.findall(r"^```python "+re.escape(fname)+r"\n(.*?)^```$",new,re.S|re.M)
    assert len(blocks)==1
    Path(fname).write_bytes(blocks[0].encode())
print("Replay complete. Run python elasticity.py and python panels.py in the artifacts directory.")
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
for a,b in [("DDM.TrialGuard.arbitrary_history","DDM.MatrixEnergy.matched_step"),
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
<summary>WeakReaction.lean</summary>

```lean4 WeakReaction
module
public import Equilibration

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
namespace DDM.WeakReaction

variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {G : Matrix S I ℝ} {T : Matrix S J ℝ} {C : Matrix S S ℝ}
variable {H : Matrix I J ℝ} {N : Matrix J J ℝ}
variable {p : S → ℝ} {u : I → ℝ} {x z v f : J → ℝ}


def strain (G : Matrix S I ℝ) (T : Matrix S J ℝ) (u : I → ℝ) (x : J → ℝ) :=
  G *ᵥ u + T *ᵥ x

def liftOp (G : Matrix S I ℝ) (T : Matrix S J ℝ) (H : Matrix I J ℝ) :=
  G * H + T

def reaction (T : Matrix S J ℝ) (C : Matrix S S ℝ) (p : S → ℝ) :=
  Tᴴ *ᵥ (C *ᵥ p)

def condensed (G : Matrix S I ℝ) (T : Matrix S J ℝ) (C : Matrix S S ℝ)
    (H : Matrix I J ℝ) := Tᴴ * C * liftOp G T H

def Static (G : Matrix S I ℝ) (C : Matrix S S ℝ) (p : S → ℝ) : Prop :=
  (Gᴴ * C) *ᵥ p = 0

def Harmonic (G : Matrix S I ℝ) (T : Matrix S J ℝ) (C : Matrix S S ℝ)
    (H : Matrix I J ℝ) : Prop := Gᴴ * C * liftOp G T H = 0

def extension [DecidableEq I] (G : Matrix S I ℝ) (T : Matrix S J ℝ) (C : Matrix S S ℝ) :=
  -((Gᴴ * C * G)⁻¹ * (Gᴴ * C * T))

omit [Fintype J] in
theorem extension_harmonic [DecidableEq I] (ha : (Gᴴ * C * G).PosDef) (T : Matrix S J ℝ) :
    Harmonic G T C (extension G T C) := by
  unfold Harmonic liftOp extension
  rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_neg, ← Matrix.mul_assoc,
    mul_nonsing_inv _ ((Gᴴ * C * G).isUnit_iff_isUnit_det.mp ha.isUnit), Matrix.one_mul, neg_add_cancel]

omit [Fintype J] in
theorem schur_eq [DecidableEq I] (hc : C.PosSemidef) (G : Matrix S I ℝ) (T : Matrix S J ℝ) :
    condensed G T C (extension G T C) =
      DDM.Schur.S (Gᴴ * C * G) (Gᴴ * C * T) (Tᴴ * C * T) := by
  unfold condensed liftOp extension DDM.Schur.S
  rw [Matrix.mul_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hc.isHermitian.eq, ← Matrix.mul_assoc, Matrix.mul_neg, add_comm, sub_eq_add_neg]
  simp only [Matrix.mul_assoc]

omit [Fintype J] in
theorem gram (hh : Harmonic G T C H) :
    condensed G T C H = (liftOp G T H)ᴴ * C * liftOp G T H := by
  have he : (liftOp G T H)ᴴ = Hᴴ * Gᴴ + Tᴴ := by
    rw [liftOp, conjTranspose_add, conjTranspose_mul]
  rw [he, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc Hᴴ, Matrix.mul_assoc Hᴴ,
    show Gᴴ * C * liftOp G T H = 0 from hh, Matrix.mul_zero, zero_add]
  rfl

omit [Fintype J] in
theorem positive (hc : C.PosSemidef) (hh : Harmonic G T C H) :
    (condensed G T C H).PosSemidef := by
  rw [gram hh]
  exact hc.conjTranspose_mul_mul_same _

omit [Fintype S] in
theorem lift_apply (G : Matrix S I ℝ) (T : Matrix S J ℝ) (H : Matrix I J ℝ) (x : J → ℝ) :
    liftOp G T H *ᵥ x = strain G T (H *ᵥ x) x := by
  rw [liftOp, add_mulVec, ← mulVec_mulVec, strain]

theorem lift_static (hh : Harmonic G T C H) (x : J → ℝ) :
    Static G C (liftOp G T H *ᵥ x) := by
  rw [Static, mulVec_mulVec, show Gᴴ * C * liftOp G T H = 0 from hh, zero_mulVec]

theorem lift_force (G : Matrix S I ℝ) (T : Matrix S J ℝ) (C : Matrix S S ℝ)
    (H : Matrix I J ℝ) (x : J → ℝ) :
    reaction T C (liftOp G T H *ᵥ x) = condensed G T C H *ᵥ x := by
  rw [reaction, condensed, ← mulVec_mulVec, ← mulVec_mulVec]

theorem lift_energy (hh : Harmonic G T C H) (x : J → ℝ) :
    Q (condensed G T C H) x = Q C (liftOp G T H *ᵥ x) := by
  rw [gram hh, Q, ← mulVec_mulVec, ← mulVec_mulVec, scatter, Q]

theorem interior_work (hp : Static G C p) (u : I → ℝ) :
    (G *ᵥ u) ⬝ᵥ (C *ᵥ p) = 0 := by
  rw [← scatter, mulVec_mulVec, show (Gᴴ * C) *ᵥ p = 0 from hp, dotProduct_zero]

theorem weak_work (hp : Static G C p) (T : Matrix S J ℝ) (u : I → ℝ) (x : J → ℝ) :
    strain G T u x ⬝ᵥ (C *ᵥ p) = x ⬝ᵥ reaction T C p := by
  rw [strain, add_dotProduct, interior_work hp, zero_add, reaction, scatter]

theorem repair_static (G : Matrix S I ℝ) (C : Matrix S S ℝ) (raw : S → ℝ) :
    ∃ p, Repair (Gᴴ * C) 0 raw p ∧ Static G C p := by
  obtain ⟨w,hw⟩ := repair_exists (B := Gᴴ * C) ⟨0, mulVec_zero _⟩ raw
  exact ⟨w,hw,hw.1⟩

theorem static_sub (hp : Static G C p) (hh : Harmonic G T C H) (z : J → ℝ) :
    Static G C (p - liftOp G T H *ᵥ z) := by
  rw [Static, mulVec_sub, show (Gᴴ * C) *ᵥ p = 0 from hp,
    show (Gᴴ * C) *ᵥ (liftOp G T H *ᵥ z) = 0 from lift_static hh z, sub_zero]

theorem split_error (hc : C.PosSemidef) (hh : Harmonic G T C H)
    (u : I → ℝ) (x z : J → ℝ) (N : Matrix J J ℝ) :
    Q N (x-z) + Q C (strain G T u x - liftOp G T H *ᵥ z) =
    Q (N + condensed G T C H) (x-z) + Q C (G *ᵥ (u-H *ᵥ x)) := by
  have he : strain G T u x - liftOp G T H *ᵥ z =
      G *ᵥ (u-H *ᵥ x) + liftOp G T H *ᵥ (x-z) := by
    rw [mulVec_sub, mulVec_sub, lift_apply, lift_apply, strain, strain, strain]
    abel
  have hadd : Q (N + condensed G T C H) (x-z) =
      Q N (x-z) + Q (condensed G T C H) (x-z) := by
    rw [Q, add_mulVec, dotProduct_add, Q, Q]
  rw [he, q_add hc, interior_work (lift_static hh _), hadd, lift_energy hh]
  ring

theorem work_error (hp : Static G C p) (hh : Harmonic G T C H)
    (h : N *ᵥ v = N *ᵥ x + reaction T C p - f)
    (hz : (N + condensed G T C H) *ᵥ z = f) (u : I → ℝ) :
    (strain G T u x - liftOp G T H *ᵥ z) ⬝ᵥ (C *ᵥ (p - liftOp G T H *ᵥ z)) =
    (x-z) ⬝ᵥ (N *ᵥ (v-(x-z))) := by
  have he : N *ᵥ (v-(x-z)) = reaction T C (p - liftOp G T H *ᵥ z) := by
    rw [mulVec_sub, mulVec_sub, h, ← hz, add_mulVec, ← lift_force, reaction, reaction,
      reaction, mulVec_sub, mulVec_sub]
    abel
  have hs := static_sub hp hh z
  have hw := weak_work hs T (H *ᵥ z) z
  rw [← lift_apply] at hw
  rw [he, sub_dotProduct, weak_work hs, hw, sub_dotProduct]

theorem field_identity (hn : N.PosDef) (hc : C.PosSemidef) (hp : Static G C p)
    (hh : Harmonic G T C H) (h : N *ᵥ v = N *ᵥ x + reaction T C p - f)
    (hz : (N + condensed G T C H) *ᵥ z = f) (u : I → ℝ) :
    Q N v + Q C (strain G T u x - p) =
      Q N (x-z) + Q C (strain G T u x - liftOp G T H *ᵥ z) +
      Q N (v-(x-z)) + Q C (p-liftOp G T H *ᵥ z) := by
  have hwork := work_error hp hh h hz u
  let a := strain G T u x - liftOp G T H *ᵥ z
  let d := p - liftOp G T H *ᵥ z
  have hg : strain G T u x - p = a - d := by unfold a d; abel
  have hv := q_add hn.posSemidef (x-z) (v-(x-z))
  rw [show x-z+(v-(x-z)) = v by abel] at hv
  rw [hg, q_sub hc, hv, ← hwork]
  unfold a d
  ring

theorem defect_work (hc : C.PosSemidef) (hh : Harmonic G T C H) (hp : Static G C p)
    (ht : N *ᵥ v = reaction T C p - condensed G T C H *ᵥ x) (u : I → ℝ) :
    (liftOp G T H *ᵥ v) ⬝ᵥ (C *ᵥ (strain G T u x - p)) = -Q N v := by
  have ha := weak_work (lift_static hh v) T u x
  rw [lift_force, symmetric_work (positive hc hh)] at ha
  have hb := weak_work hp T (H *ᵥ v) v
  rw [← lift_apply] at hb
  rw [mulVec_sub, dotProduct_sub, symmetric_work hc _ (strain G T u x), ha, hb,
    Q, ht, dotProduct_sub]
  ring

theorem defect_bound (hn : N.PosDef) (hc : C.PosSemidef) (hh : Harmonic G T C H)
    (hp : Static G C p) (ht : N *ᵥ v = reaction T C p - condensed G T C H *ᵥ x)
    {κ : ℝ} (hk : 0 ≤ κ) (upper : ∀ y, Q (condensed G T C H) y ≤ κ * Q N y) (u : I → ℝ) :
    Q N v ≤ κ * Q C (strain G T u x - p) := by
  have hj := MatrixEnergy.nonneg hc (strain G T u x - p)
  have hv := MatrixEnergy.nonneg hn.posSemidef v
  have hq := q_cauchy hc (liftOp G T H *ᵥ v) (strain G T u x - p)
  rw [defect_work hc hh hp ht, neg_sq, ← lift_energy hh] at hq
  rcases eq_or_lt_of_le hv with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hk hj
  · apply le_of_mul_le_mul_left _ hpos
    nlinarith only [hq, mul_le_mul_of_nonneg_right (upper v) hj]

end DDM.WeakReaction
```

</details>

<details>
<summary>ReactionGuard.lean</summary>

```lean4 ReactionGuard
module
public import WeakReaction

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.WeakReaction Filter
namespace DDM.ReactionGuard

variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S] [DecidableEq J]
variable {G : Matrix S I ℝ} {T : Matrix S J ℝ} {C : Matrix S S ℝ}
variable {H : Matrix I J ℝ} {N : Matrix J J ℝ}
variable {p : S → ℝ} {u : I → ℝ} {x z v f : J → ℝ}

variable {κ τ η ω : ℝ}


def update (N : Matrix J J ℝ) (T : Matrix S J ℝ) (C : Matrix S S ℝ)
    (f x : J → ℝ) (p : S → ℝ) :=
  N⁻¹ *ᵥ (N *ᵥ x + reaction T C p - f)

def gap (G : Matrix S I ℝ) (T : Matrix S J ℝ) (C : Matrix S S ℝ)
    (x : J → ℝ) (u : I → ℝ) (p : S → ℝ) :=
  Q C (strain G T u x - p)

def certificate (G : Matrix S I ℝ) (T : Matrix S J ℝ) (C : Matrix S S ℝ)
    (N : Matrix J J ℝ) (f x : J → ℝ) (u : I → ℝ) (p : S → ℝ) :=
  Q N (update N T C f x p) + gap G T C x u p

def fieldError (G : Matrix S I ℝ) (T : Matrix S J ℝ) (C : Matrix S S ℝ)
    (N : Matrix J J ℝ) (H : Matrix I J ℝ) (z x : J → ℝ) (u : I → ℝ) :=
  Q N (x-z) + Q C (strain G T u x - liftOp G T H *ᵥ z)

theorem update_eq (hn : N.PosDef) (T : Matrix S J ℝ) (C : Matrix S S ℝ)
    (f x : J → ℝ) (p : S → ℝ) :
    N *ᵥ update N T C f x p = N *ᵥ x + reaction T C p - f := by
  rw [update, mulVec_mulVec, mul_nonsing_inv _ (N.isUnit_iff_isUnit_det.mp hn.isUnit), one_mulVec]

theorem reliable (hn : N.PosDef) (hc : C.PosSemidef) (hh : Harmonic G T C H)
    (hz : (N + condensed G T C H) *ᵥ z = f) (hp : Static G C p) (u : I → ℝ) (x : J → ℝ) :
    Q (N + condensed G T C H) (x-z) ≤ fieldError G T C N H z x u ∧
    fieldError G T C N H z x u ≤ certificate G T C N f x u p := by
  unfold certificate gap fieldError
  constructor
  · rw [split_error hc hh]
    exact le_add_of_nonneg_right (MatrixEnergy.nonneg hc _)
  · rw [field_identity hn hc hp hh (update_eq hn T C f x p) hz u]
    exact le_trans (le_add_of_nonneg_right (MatrixEnergy.nonneg hn.posSemidef _))
      (le_add_of_nonneg_right (MatrixEnergy.nonneg hc _))

theorem transfer_iff (hn : N.PosDef) (hc : C.PosSemidef) (hh : Harmonic G T C H)
    (hz : (N + condensed G T C H) *ᵥ z = f)
    (hface : N *ᵥ x + v = f) :
    x = z ↔ v = reaction T C (liftOp G T H *ᵥ x) := by
  rw [lift_force]
  constructor
  · rintro rfl
    rw [add_mulVec] at hz
    exact add_left_cancel (hface.trans hz.symm)
  · intro h
    have ha := hn.add_posSemidef (positive hc hh)
    have he : (N + condensed G T C H) *ᵥ x = (N + condensed G T C H) *ᵥ z := by
      rw [hz, add_mulVec, ← h, hface]
    have he' := congrArg (fun y => (N + condensed G T C H)⁻¹ *ᵥ y) he
    rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _
      ((N + condensed G T C H).isUnit_iff_isUnit_det.mp ha.isUnit), one_mulVec, one_mulVec] at he'
    exact he'

def Good (G : Matrix S I ℝ) (T : Matrix S J ℝ) (C : Matrix S S ℝ)
    (N : Matrix J J ℝ) (f : J → ℝ) (τ : ℝ) (x : J → ℝ) (u : I → ℝ) (p : S → ℝ) : Prop :=
  Static G C p ∧ gap G T C x u p ≤ τ * Q N (update N T C f x p)

theorem exact_good (hn : N.PosDef) (hh : Harmonic G T C H) (hτ : 0 ≤ τ) (x f : J → ℝ) :
    Good G T C N f τ x (H *ᵥ x) (liftOp G T H *ᵥ x) := by
  refine ⟨lift_static hh x,?_⟩
  rw [gap, lift_apply, sub_self, Q, zero_dotProduct]
  exact mul_nonneg hτ (MatrixEnergy.nonneg hn.posSemidef _)

omit [DecidableEq J] in
theorem compare_energy {D : Matrix J J ℝ} (hu : ∀ y, Q D y ≤ κ * Q N y) (y : J → ℝ) :
    Q (N+D) y ≤ (1+κ) * Q N y := by
  have he : Q (N+D) y = Q N y + Q D y := by rw [Q, add_mulVec, dotProduct_add, Q, Q]
  rw [he, add_mul, one_mul]
  exact add_le_add_right (hu y) _

omit [DecidableEq J] in
theorem work_lower {D : Matrix J J ℝ} {t e : J → ℝ} (hn : N.PosDef) (hd : D.PosSemidef)
    (hu : ∀ y, Q D y ≤ κ * Q N y) (hk : 0 ≤ κ) (he : 0 ≤ η) (hl : η < 1)
    (hcheck : Q N t ≤ η^2 * Q N v) (hlink : N *ᵥ (v-t) = (N+D) *ᵥ e) :
    (1-η)^2 * Q N v ≤ (1+κ) * Q (N+D) e := by
  have hp := (hn.add_posSemidef hd).posSemidef
  have hv := MatrixEnergy.nonneg hn.posSemidef v
  have hq := MatrixEnergy.nonneg hp e
  have ha : (1-η) * Q N v ≤ v ⬝ᵥ ((N+D) *ᵥ e) := by
    rw [← hlink, mulVec_sub, dotProduct_sub, sub_mul, one_mul]
    exact sub_le_sub_left (le_trans (le_abs_self _) (relative hn he hcheck)) _
  have hb := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1-η) hv) ha 2
  have hw := (hb.trans (q_cauchy hp v e)).trans (mul_le_mul_of_nonneg_right (compare_energy hu v) hq)
  rcases eq_or_lt_of_le hv with h0 | hpos
  · rw [← h0, mul_zero]
    exact mul_nonneg (by linarith) hq
  · apply le_of_mul_le_mul_left _ hpos
    nlinarith only [hw]

def factor (κ τ η : ℝ) := (1+τ) * (1+κ) / (1-η)^2

theorem guarded_step (hn : N.PosDef) (hc : C.PosSemidef) (hh : Harmonic G T C H)
    (hz : (N + condensed G T C H) *ᵥ z = f)
    (hu : ∀ y, Q (condensed G T C H) y ≤ κ * Q N y)
    (hk : 0 ≤ κ) (hτ : 0 ≤ τ) (hbudget : κ*τ ≤ η^2)
    (he : 0 ≤ η) (hl : η < 1) (hw : 0 < ω) (hm : ω*(1+κ) = 1-η^2)
    (hg : Good G T C N f τ x u p) :
    Q (N + condensed G T C H) (x - ω • update N T C f x p - z) ≤
      (1-ω) * Q (N + condensed G T C H) (x-z) ∧
    certificate G T C N f x u p ≤ factor κ τ η * Q (N + condensed G T C H) (x-z) := by
  let D := condensed G T C H
  let t := N⁻¹ *ᵥ (reaction T C p - D *ᵥ x)
  let v := update N T C f x p
  have ht : N *ᵥ t = reaction T C p - D *ᵥ x := by
    unfold t
    rw [mulVec_mulVec, mul_nonsing_inv _ (N.isUnit_iff_isUnit_det.mp hn.isUnit),
      one_mulVec]
  have link : N *ᵥ (v-t) = (N+D) *ᵥ (x-z) := by
    unfold v
    rw [mulVec_sub, ht, update_eq hn, mulVec_sub, hz, add_mulVec]
    abel
  have hcheck : Q N t ≤ η^2 * Q N v := by
    calc
      Q N t ≤ κ * gap G T C x u p := defect_bound hn hc hh hg.1 ht hk hu u
      _ ≤ κ * (τ * Q N v) := mul_le_mul_of_nonneg_left hg.2 hk
      _ ≤ η^2 * Q N v := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hbudget (MatrixEnergy.nonneg hn.posSemidef _)
  have hd := positive hc hh
  constructor
  · rw [sub_right_comm]
    exact matched_step hn hd (compare_energy hu) hw hm hcheck link
  · have hlow := work_lower hn hd hu hk he hl hcheck link
    calc
      certificate G T C N f x u p ≤ (1+τ)*Q N v := by
        rw [certificate, add_mul, one_mul]
        exact add_le_add_right hg.2 _
      _ ≤ factor κ τ η * Q (N+D) (x-z) := by
        rw [factor, div_mul_eq_mul_div]
        apply (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1-η))).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ 1+τ)]

def equilibrate (G : Matrix S I ℝ) (C : Matrix S S ℝ) (raw : S → ℝ) :=
  Classical.choose (repair_static G C raw)

theorem equilibrate_unique (G : Matrix S I ℝ) (C : Matrix S S ℝ) (raw p : S → ℝ)
    (hp : Repair (Gᴴ * C) 0 raw p) :
    equilibrate G C raw = p :=
  repair_unique (Classical.choose_spec (repair_static G C raw)).1 hp

def select (G : Matrix S I ℝ) (T : Matrix S J ℝ) (C : Matrix S S ℝ) (N : Matrix J J ℝ)
    (H : Matrix I J ℝ) (f : J → ℝ) (τ : ℝ) (x : J → ℝ) (raw : (I → ℝ) × (S → ℝ)) :=
  let p := equilibrate G C raw.2
  if gap G T C x raw.1 p ≤ τ * Q N (update N T C f x p)
  then (raw.1,p) else (H *ᵥ x,liftOp G T H *ᵥ x)

theorem selected (hn : N.PosDef) (hh : Harmonic G T C H) (hτ : 0 ≤ τ)
    (x f : J → ℝ) (raw : (I → ℝ) × (S → ℝ)) :
    let a := select G T C N H f τ x raw
    Good G T C N f τ x a.1 a.2 := by
  simp only [select]
  split
  · exact ⟨(Classical.choose_spec (repair_static G C raw.2)).2, by assumption⟩
  · exact exact_good hn hh hτ x f

end DDM.ReactionGuard
```

</details>

<details>
<summary>FieldStop.lean</summary>

```lean4 FieldStop
module
public import ReactionGuard

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.WeakReaction Filter
open DDM.ReactionGuard
namespace DDM.FieldStop

variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S] [DecidableEq J]
variable {G : Matrix S I ℝ} {T : Matrix S J ℝ} {C : Matrix S S ℝ}
variable {H : Matrix I J ℝ} {N : Matrix J J ℝ}
variable {p : S → ℝ} {u : I → ℝ} {x z v f : J → ℝ}

variable {κ τ η ω : ℝ}


def iterate (G : Matrix S I ℝ) (T : Matrix S J ℝ) (C : Matrix S S ℝ) (N : Matrix J J ℝ)
    (H : Matrix I J ℝ) (f : J → ℝ) (τ ω : ℝ)
    (predict : ℕ → (J → ℝ) → (I → ℝ) × (S → ℝ)) (start : J → ℝ) : ℕ → J → ℝ
  | 0 => start
  | n+1 =>
    let x := iterate G T C N H f τ ω predict start n
    let a := ReactionGuard.select G T C N H f τ x (predict n x)
    x - ω • update N T C f x a.2

theorem geometric_stop {E U W : ℕ → ℝ} {ρ K ε : ℝ}
    (hρ : 0 ≤ ρ) (hr : ρ < 1) (he : ∀ n, 0 ≤ E n)
    (hb : ∀ n, E n ≤ W n ∧ W n ≤ U n)
    (hs : ∀ n, E (n+1) ≤ ρ * E n ∧ U n ≤ K * E n) (hε : 0 < ε) :
    Tendsto E atTop (nhds 0) ∧ Tendsto U atTop (nhds 0) ∧
    (∀ n, E n ≤ ρ^n * E 0) ∧
    ∃ n, (∀ j < n, ε^2 < U j) ∧ U n ≤ ε^2 ∧ W n ≤ ε^2 ∧ E n ≤ ε^2 := by
  have hl := Error.exact_limit hρ hr he (fun n => (hs n).1)
  have hk : Tendsto (fun n => K * E n) atTop (nhds 0) := by
    simpa using hl.const_mul K
  have hu : Tendsto U atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl hk
      (fun n => (hb n).1.trans (hb n).2) (fun n => (hs n).2)
  refine ⟨hl, hu, ?_, ?_⟩
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (hs n).1.trans (mul_le_mul_of_nonneg_left ih hρ)
  · have hex : ∃ n, U n ≤ ε^2 := by
      obtain ⟨i,hi⟩ := (hu.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
      exact ⟨i,le_of_lt hi⟩
    let n := Nat.find hex
    have hn : U n ≤ ε^2 := Nat.find_spec hex
    have hw := (hb n).2.trans hn
    exact ⟨n, fun _ hj => lt_of_not_ge (Nat.find_min hex hj), hn, hw, (hb n).1.trans hw⟩

theorem closed_loop (hn : N.PosDef) (hc : C.PosSemidef) (hh : Harmonic G T C H)
    (hu : ∀ y, Q (condensed G T C H) y ≤ κ * Q N y)
    (hk : 0 ≤ κ) (hτ : 0 ≤ τ) (hbudget : κ*τ ≤ η^2)
    (he : 0 ≤ η) (hl : η < 1) (hw : 0 < ω) (hm : ω*(1+κ) = 1-η^2)
    (f start : J → ℝ) (predict : ℕ → (J → ℝ) → (I → ℝ) × (S → ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    let x := iterate G T C N H f τ ω predict start
    let a := fun n => ReactionGuard.select G T C N H f τ (x n) (predict n (x n))
    let U := fun n => certificate G T C N f (x n) (a n).1 (a n).2
    ∃! z, (N + condensed G T C H) *ᵥ z = f ∧
      Tendsto (fun n => Q (N + condensed G T C H) (x n-z)) atTop (nhds 0) ∧
      Tendsto U atTop (nhds 0) ∧
      (∀ n, Q (N + condensed G T C H) (x n-z) ≤
        (1-ω)^n * Q (N + condensed G T C H) (x 0-z)) ∧
      ∃ n, (∀ j < n, ε^2 < U j) ∧ U n ≤ ε^2 ∧
        fieldError G T C N H z (x n) (a n).1 ≤ ε^2 ∧
        Q (N + condensed G T C H) (x n-z) ≤ ε^2 := by
  intro x a U
  have hd := positive hc hh
  obtain ⟨z,hz,huq⟩ := Interface.wellposed hn hd f 0
  rw [Interface.balance_iff,add_zero] at hz
  refine ⟨z, ⟨hz,?_⟩, fun y hy => huq y ?_⟩
  · have hg : ∀ n, Good G T C N f τ (x n) (a n).1 (a n).2 :=
      fun n => selected hn hh hτ (x n) f (predict n (x n))
    have hr : 0 ≤ 1-ω := by nlinarith [mul_nonneg hw.le hk, sq_nonneg η]
    refine geometric_stop (K := factor κ τ η) hr (by linarith)
      (fun _ => MatrixEnergy.nonneg (hn.add_posSemidef hd).posSemidef _)
      (fun n => reliable hn hc hh hz (hg n).1 (a n).1 (x n)) ?_ hε
    intro n
    have hnext : x (n+1) = x n - ω • update N T C f (x n) (a n).2 := by
      change iterate G T C N H f τ ω predict start (n+1) = _
      rw [iterate]
    rw [hnext]
    exact guarded_step hn hc hh hz hu hk hτ hbudget he hl hw hm (hg n)
  · exact (Interface.balance_iff N _ f 0 y).mpr (by rw [add_zero]; exact hy.1)

end DDM.FieldStop
```

</details>

<details>
<summary>TrialGuard.lean</summary>

```lean4 TrialGuard
module
public import FieldStop

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open DDM.WeakReaction Filter
open DDM.ReactionGuard
namespace DDM.TrialGuard

variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S] [DecidableEq J]
variable {G : Matrix S I ℝ} {T : Matrix S J ℝ} {C : Matrix S S ℝ}
variable {H : Matrix I J ℝ} {N : Matrix J J ℝ}
variable {p : S → ℝ} {u : I → ℝ} {x z v f : J → ℝ}

variable {κ τ η ω : ℝ}


theorem factor_pos (hk : 0 ≤ κ) (ht : 0 ≤ τ) (hl : η < 1) :
    0 < factor κ τ η := by
  unfold factor
  exact div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos (by linarith))

theorem trial_bound {K U E Y A : ℝ} (hk : 0 < K) (hr : 0 ≤ 1-ω)
    (hold : U ≤ K * E) (hnew : Y ≤ A) (htest : K * A ≤ (1-ω) * U) :
    Y ≤ (1-ω) * E := by
  apply le_of_mul_le_mul_left _ hk
  calc
    K * Y ≤ K * A := mul_le_mul_of_nonneg_left hnew hk.le
    _ ≤ (1-ω) * U := htest
    _ ≤ (1-ω) * (K * E) := mul_le_mul_of_nonneg_left hold hr
    _ = K * ((1-ω) * E) := by ring

def advance (G : Matrix S I ℝ) (T : Matrix S J ℝ) (C : Matrix S S ℝ)
    (N : Matrix J J ℝ) (f : J → ℝ) (κ τ η ω : ℝ)
    (x : J → ℝ) (u : I → ℝ) (p : S → ℝ) (y : J → ℝ) (w : I → ℝ) (r : S → ℝ) :=
  if factor κ τ η * certificate G T C N f y w r ≤
      (1-ω) * certificate G T C N f x u p
  then y else x - ω • update N T C f x p

theorem accelerated_step (hn : N.PosDef) (hc : C.PosSemidef) (hh : Harmonic G T C H)
    (hz : (N + condensed G T C H) *ᵥ z = f)
    (hu : ∀ y, Q (condensed G T C H) y ≤ κ * Q N y)
    (hk : 0 ≤ κ) (hτ : 0 ≤ τ) (hbudget : κ*τ ≤ η^2)
    (he : 0 ≤ η) (hl : η < 1) (hw : 0 < ω) (hm : ω*(1+κ) = 1-η^2)
    (hg : Good G T C N f τ x u p) {r : S → ℝ} (hs : Static G C r)
    (y : J → ℝ) (w : I → ℝ) :
    Q (N + condensed G T C H) (advance G T C N f κ τ η ω x u p y w r - z) ≤
      (1-ω) * Q (N + condensed G T C H) (x-z) ∧
    certificate G T C N f x u p ≤ factor κ τ η * Q (N + condensed G T C H) (x-z) := by
  have base := guarded_step hn hc hh hz hu hk hτ hbudget he hl hw hm hg
  refine ⟨?_,base.2⟩
  unfold advance
  split
  · rename_i htrial
    have hnew := reliable hn hc hh hz hs w y
    have hr : 0 ≤ 1-ω := by nlinarith [mul_nonneg hw.le hk, sq_nonneg η]
    exact trial_bound (factor_pos hk hτ hl) hr base.2 (hnew.1.trans hnew.2) htrial
  · exact base.1

theorem arbitrary_history (hn : N.PosDef) (hc : C.PosSemidef) (hh : Harmonic G T C H)
    (hz : (N + condensed G T C H) *ᵥ z = f)
    (hu : ∀ y, Q (condensed G T C H) y ≤ κ * Q N y)
    (hk : 0 ≤ κ) (hτ : 0 ≤ τ) (hbudget : κ*τ ≤ η^2)
    (he : 0 ≤ η) (hl : η < 1) (hw : 0 < ω) (hm : ω*(1+κ) = 1-η^2)
    (X Y : ℕ → J → ℝ) (U W : ℕ → I → ℝ) (P R : ℕ → S → ℝ)
    (hg : ∀ i, Good G T C N f τ (X i) (U i) (P i))
    (hs : ∀ i, Static G C (R i))
    (hrun : ∀ i, X (i+1) =
      advance G T C N f κ τ η ω (X i) (U i) (P i) (Y i) (W i) (R i))
    {ε : ℝ} (hε : 0 < ε) :
    let A := fun i => certificate G T C N f (X i) (U i) (P i)
    let E := fun i => Q (N + condensed G T C H) (X i-z)
    Tendsto E atTop (nhds 0) ∧ Tendsto A atTop (nhds 0) ∧
    (∀ n, E n ≤ (1-ω)^n * E 0) ∧
    ∃ n, (∀ j < n, ε^2 < A j) ∧ A n ≤ ε^2 ∧
      fieldError G T C N H z (X n) (U n) ≤ ε^2 ∧ E n ≤ ε^2 := by
  intro A E
  have hd := positive hc hh
  have hr : 0 ≤ 1-ω := by nlinarith [mul_nonneg hw.le hk, sq_nonneg η]
  refine FieldStop.geometric_stop (K := factor κ τ η) hr (by linarith)
    (fun _ => MatrixEnergy.nonneg (hn.add_posSemidef hd).posSemidef _)
    (fun n => reliable hn hc hh hz (hg n).1 (U n) (X n)) ?_ hε
  intro n
  unfold E
  rw [hrun n]
  exact accelerated_step hn hc hh hz hu hk hτ hbudget he hl hw hm (hg n) (hs n) (Y n) (W n)

end DDM.TrialGuard
```

</details>

<details>
<summary>FaceObstruction.lean</summary>

```lean4 FaceObstruction
module
public import WeakReaction

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration DDM.Substructure
open scoped Classical
open Filter
namespace DDM.FaceObstruction

variable {E J : Type} [Fintype E] [Fintype J] [DecidableEq J]
variable {L R : E → J} {a x z f v : J → ℝ} {w : E → ℝ}
variable {N D : Matrix J J ℝ} {ω : ℝ}


def incidence (L R : E → J) : Matrix J E ℝ :=
  fun j i => (if j = L i then 1 else 0) + (if j = R i then 1 else 0)

def Alternating (L R : E → J) (a : J → ℝ) : Prop :=
  ∀ i, a (L i) + a (R i) = 0

theorem path {n : ℕ} {B : Type} (b : B → ℝ) :
    Alternating (fun i : Fin n × B => (i.1.castSucc,i.2))
      (fun i => (i.1.succ,i.2))
      (fun j => (-1:ℝ)^j.1.val * b j.2) := by
  intro i
  simp [pow_succ]

theorem invisible (ha : Alternating L R a) (w : E → ℝ) :
    a ⬝ᵥ (incidence L R *ᵥ w) = 0 := by
  have hv : a ᵥ* incidence L R = 0 := by
    ext i
    change (∑ j, a j * ((if j = L i then 1 else 0) + (if j = R i then 1 else 0))) = 0
    simpa [mul_add, Finset.sum_add_distrib, mul_ite] using ha i
  rw [dotProduct_mulVec, hv, zero_dotProduct]

def missing (N D : Matrix J J ℝ) (a z x : J → ℝ) :=
  a ⬝ᵥ (N *ᵥ (x-z)) - a ⬝ᵥ (D *ᵥ z)

theorem missing_work (ha : Alternating L R a) (hz : (N+D) *ᵥ z = f)
    (x : J → ℝ) (w : E → ℝ) :
    a ⬝ᵥ (N *ᵥ x + incidence L R *ᵥ w - f) = missing N D a z x := by
  rw [← hz, add_mulVec, dotProduct_sub, dotProduct_add, invisible ha,
    dotProduct_add, missing, mulVec_sub, dotProduct_sub]
  ring

omit [DecidableEq J] in
theorem energy_lower (hn : N.PosDef) (hd : D.PosSemidef) (a z x : J → ℝ) :
    (missing N D a z x + a ⬝ᵥ (D *ᵥ z))^2 ≤ Q N a * Q (N+D) (x-z) := by
  rw [missing,sub_add_cancel]
  apply (q_cauchy hn.posSemidef a (x-z)).trans
  apply mul_le_mul_of_nonneg_left _ (MatrixEnergy.nonneg hn.posSemidef _)
  rw [Q, Q, add_mulVec, dotProduct_add]
  exact le_add_of_nonneg_right (MatrixEnergy.nonneg hd _)

theorem equilibrium_floor (hn : N.PosDef) (hd : D.PosSemidef)
    (ha : Alternating L R a) (hz : (N+D) *ᵥ z = f)
    (hx : N *ᵥ x + incidence L R *ᵥ w = f) :
    (a ⬝ᵥ (D *ᵥ z))^2 ≤ Q N a * Q (N+D) (x-z) := by
  have h := energy_lower hn hd a z x
  rw [← missing_work ha hz x w, hx, sub_self, dotProduct_zero, zero_add] at h
  exact h

theorem manufactured (ha : Alternating L R a) (hp : 0 < Q D a) (N : Matrix J J ℝ)
    (w : E → ℝ) : N *ᵥ a + incidence L R *ᵥ w ≠ (N+D) *ᵥ a := by
  intro h
  rw [add_mulVec] at h
  have hb := invisible ha w
  rw [add_left_cancel h] at hb
  exact hp.ne' hb

theorem one_step (ha : Alternating L R a) (hz : (N+D) *ᵥ z = f)
    (hv : N *ᵥ v = N *ᵥ x + incidence L R *ᵥ w - f) (ω : ℝ) :
    missing N D a z (x-ω • v) = (1-ω)*missing N D a z x := by
  have hw : a ⬝ᵥ (N *ᵥ v) = missing N D a z x := by
    rw [hv, missing_work ha hz]
  rw [missing, sub_right_comm x, mulVec_sub, mulVec_smul, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hw, missing]
  ring

theorem inherited (ha : Alternating L R a) (hz : (N+D) *ᵥ z = f)
    (X V : ℕ → J → ℝ) (W : ℕ → E → ℝ)
    (hs : ∀ n, N *ᵥ V n = N *ᵥ X n + incidence L R *ᵥ W n - f)
    (hr : ∀ n, X (n+1) = X n - ω • V n) (n : ℕ) :
    missing N D a z (X n) = (1-ω)^n * missing N D a z (X 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [hr,one_step ha hz (hs n),ih,pow_succ',mul_assoc]

theorem cannot_converge (hn : N.PosDef) (hd : D.PosSemidef)
    (ha : Alternating L R a) (hz : (N+D) *ᵥ z = f)
    (hwork : a ⬝ᵥ (D *ᵥ z) ≠ 0) (hw : |1-ω| < 1)
    (X V : ℕ → J → ℝ) (W : ℕ → E → ℝ)
    (hs : ∀ n, N *ᵥ V n = N *ᵥ X n + incidence L R *ᵥ W n - f)
    (hr : ∀ n, X (n+1) = X n - ω • V n) :
    ¬ Tendsto (fun n => Q (N+D) (X n-z)) atTop (nhds 0) := by
  intro h
  have hl := tendsto_pow_atTop_nhds_zero_iff.mpr hw
  have hm : Tendsto (fun n => missing N D a z (X n)) atTop (nhds 0) := by
    have eqf : (fun n => missing N D a z (X n)) =
        fun n => (1-ω)^n * missing N D a z (X 0) := funext (inherited ha hz X V W hs hr)
    rw [eqf]
    simpa using hl.mul_const (missing N D a z (X 0))
  have hle := le_of_tendsto_of_tendsto'
    ((hm.add_const (a ⬝ᵥ (D *ᵥ z))).pow 2) (h.const_mul (Q N a))
    (fun n => energy_lower hn hd a z (X n))
  rw [zero_add,mul_zero] at hle
  exact (sq_pos_of_ne_zero hwork).not_ge hle

end DDM.FaceObstruction
```

</details>

## Exact computations and figures

<details>
<summary>elasticity.py · fit a displacement and stress model, solve and audit</summary>

```python elasticity.py
"""Two P1 solids, a fitted displacement/stress map and a rational decision layer."""
from pathlib import Path
import json, os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[key]="1"
import numpy as np
import sympy as sp
from sympy import Matrix as M, Rational as R, zeros, eye

if not __debug__:
    raise RuntimeError("Do not disable assertions")
def dense(m):
    return np.array(m.tolist(),dtype=float)
def vec(m):
    return dense(m).ravel()
def energy(K,x):
    return (x.T*K*x)[0]
def positive(K):
    assert K==K.T
    L,d=K.LDLdecomposition(hermitian=False)
    assert L*d*L.T==K and all(a>0 for a in d.diagonal())
def norm(K,x):
    return float(energy(K,x))**0.5

def half(side,m):
    # Local coordinates increase to the right on both halves.
    coords=[(2*side+i,j) for i in range(3) for j in range(3)]
    cells=[]
    for a in [0,1,3,4]:
        cells.extend([(a,a+3,a+4),(a,a+4,a+1)])
    B=zeros(24,18)
    F=zeros(6,24)
    for k,cell in enumerate(cells):
        P=M([[1,*coords[i]] for i in cell])
        assert P.det()==1
        for j,i in enumerate(cell):
            dx,dy=P.inv()[1:,j]
            B[3*k:3*k+3,2*i:2*i+2]=M([[dx,0],[0,dy],[dy,dx]])
        # Exact line integration of the P1 stress trace with linear shape tests.
        boundary=[coords[i][1] for i in cell if coords[i][0]==2]
        if len(boundary)==2:
            for j in boundary:
                F[2*j,3*k]=F[2*j+1,3*k+2]=(1-2*side)*R(1,2)
    G,T=B[:,6:12],B[:,0:6] if side else B[:,12:18]
    material=sp.diag(*([m*M([[3,1,0],[1,3,0],[0,0,1]])]*8))
    C=material/2
    A=G.T*C*G
    positive(C)
    positive(A)
    H=-A.inv()*G.T*C*T
    L=G*H+T
    D=T.T*C*L
    assert G.T*C*L==zeros(6,6) and D==L.T*C*L
    positive(D)
    return G,T,C,material,H,L,D,F*material

G,T,C,mat,H,L,D,face=half(0,1)
Gr,Tr,Cr,_,Hr,Lr,N,_=half(1,2)
f=M([1,0,2,1,1,0])
Ni=N.inv()
B=G.T*C
right=B.T*(B*B.T).inv()
assert B*right==eye(6)
repair=eye(24)-right*B
assert B*repair==zeros(6,24) and repair*L==L
weak=T.T*C
compliance=mat.inv()
kappa=R(2)
positive(kappa*N-D)
eta=R(1,3)
tau=eta**2/kappa
omega=(1-eta**2)/(1+kappa)
eps=R(1,10**6)
K=(1+tau)*(1+kappa)/(1-eta)**2

def fit(seed):
    # Only the fitting and held-out test routines use these offline labels.
    rng=np.random.default_rng(seed)
    X=rng.uniform(-1,1,(1024,6))
    Xtest=rng.uniform(-1,1,(512,6))
    labels=dense(H.col_join(mat*L))
    blocks=[]
    for part in [labels[:6]]+list(np.split(labels[6:],8)):
        W=rng.normal(0,0.24,(6,64))
        weights=np.linalg.lstsq(np.tanh(X@W),X@part.T,rcond=1e-12)[0]
        blocks.append((W,weights))
    def predict(x):
        return np.concatenate([np.tanh(x@w)@a for w,a in blocks],axis=-1)
    test=Xtest@labels.T
    pred=predict(Xtest)
    def rel(a,b):
        return float(np.linalg.norm(a-b)/np.linalg.norm(b))
    errors=dict(displacement=rel(pred[:,:6],test[:,:6]),
                stress=rel(pred[:,6:],test[:,6:]),
                imbalance=float(np.linalg.norm(pred[:,6:]@dense(B*compliance).T)/np.linalg.norm(Xtest@dense(D).T)),
                reaction=rel(pred[:,6:]@dense(weak*repair*compliance).T,Xtest@dense(D).T))
    return predict,errors

def fixed(a):
    den=2**36
    return M([R(round(float(s)*den),den) for s in a])

def run(predict,exact,policy):
    # This decision path has no exact trace, interior response matrix or true residual.
    x=zeros(6,1)
    anchor=x
    ua,pa=zeros(6,1),zeros(24,1)
    calls=[]
    log,probes,outs,resid=[],[],[],[]
    def fields(y):
        raw=fixed(predict(vec(y))-predict(vec(anchor)))
        return ua+raw[:6,:],pa+repair*compliance*raw[6:,:]
    def proposal(x,u,p):
        g=G*u+T*x-p
        assert B*p==zeros(6,1)
        v=Ni*(N*x+weak*p-f)
        return v,energy(C,g),energy(N,v)
    for n in range(140):
        if policy=="FE":
            u,p=exact(x)
            calls.append(n)
            v,J,V=proposal(x,u,p)
            trial=(u,p,v,J,V)
            action="FE"
        else:
            u,p=fields(x)
            v,J,V=proposal(x,u,p)
            trial=(u,p,v,J,V)
            action="fit"
            if policy!="unchecked" and J>tau*V:
                u,p=exact(x)
                calls.append(n)
                if policy in ("refresh","iqn"):
                    anchor,ua,pa=x,u,p
                v,J,V=proposal(x,u,p)
                action="FE"
        log.append((x,u,p,v,J,V,action,trial))
        if policy=="unchecked":
            if V<=eps**2:
                return log,calls,probes
        elif J+V<=eps**2:
            return log,calls,probes
        default=x-omega*v
        if policy=="iqn":
            # Use the last six secants of the unrelaxed output and its residual.
            outs.append(vec(x-v))
            resid.append(vec(-v))
            if n:
                VR=np.diff(resid[-7:],axis=0).T
                WR=np.diff(outs[-7:],axis=0).T
                coef=np.linalg.lstsq(VR,-resid[-1],rcond=1e-10)[0]
                y=fixed(outs[-1]+WR@coef)
            else:
                y=x-v
            w,r=fields(y)
            vy,Jy,Vy=proposal(y,w,r)
            take=bool(K*(Jy+Vy)<=(1-omega)*(J+V))
            probes.append((y,w,r,vy,Jy,Vy,take))
            x=y if take else default
        else:
            x=default
    raise ArithmeticError("iteration cap reached")

def exact_response(x):
    return H*x,L*x

def monolithic():
    # Assemble by global free node, independently of the two Schur solves.
    A=zeros(18)
    for i in range(4):
        m=1 if i<2 else 2
        constitutive=m*M([[3,1,0],[1,3,0],[0,0,1]])/2
        for j in range(2):
            sw,se,ne,nw=(i,j),(i+1,j),(i+1,j+1),(i,j+1)
            for nodes in [(sw,se,ne),(sw,ne,nw)]:
                b=zeros(3,18)
                for k,(a,c) in enumerate(nodes):
                    if a in (0,4):
                        continue
                    d=6*(a-1)+2*c
                    x1,y1=nodes[(k+1)%3]
                    x2,y2=nodes[(k+2)%3]
                    b[0,d]=b[2,d+1]=y1-y2
                    b[1,d+1]=b[2,d]=x2-x1
                A+=b.T*constitutive*b
    positive(A)
    load=zeros(6,1).col_join(f).col_join(zeros(6,1))
    return A,A.inv()*load

def whole(u,x):
    return u.col_join(x).col_join(Hr*x)

def audit(data,A,ref,policy):
    z=ref[6:12,:]
    logs,calls,probes=data
    compact=[]
    def verify(x,u,p,v,J,V):
        e=x-z
        t=Ni*(weak*p-D*x)
        g=G*u+T*x-p
        assert B*p==zeros(6,1)
        assert N*v==N*x+weak*p-f and N*(v-t)==(N+D)*e
        assert V==energy(N,v) and J==energy(C,g)
        assert energy(N,t)<=kappa*J
        E=energy(N+D,e)
        W=energy(A,whole(u,x)-ref)
        assert W==E+energy(C,G*(u-H*x))
        assert J+V==W+energy(N,v-e)+energy(C,p-L*z)
        assert E<=W<=J+V
        return E,W
    assert calls==[i for i,d in enumerate(logs) if d[6]=="FE"]
    for n,(x,u,p,v,J,V,action,trial) in enumerate(logs):
        E,W=verify(x,u,p,v,J,V)
        if trial[0]!=u or trial[1]!=p:
            verify(x,*trial)
        if policy not in ("FE","unchecked"):
            assert (action=="FE")==bool(trial[3]>tau*trial[4])
        if action=="FE":
            assert (u,p)==exact_response(x) and J==0
        last=n+1==len(logs)
        take=None
        if policy!="unchecked":
            assert J<=tau*V and J+V<=K*E
            assert bool(J+V<=eps**2)==last
            if last:
                assert W<=eps**2
        else:
            assert bool(V<=eps**2)==last
        if not last:
            target=x-omega*v
            if policy=="iqn":
                y,w,r,vy,Jy,Vy,take=probes[n]
                ey,_=verify(y,w,r,vy,Jy,Vy)
                assert take==bool(K*(Jy+Vy)<=(1-omega)*(J+V))
                if take:
                    assert ey<=(1-omega)*E
                    target=y
            assert target==logs[n+1][0]
            if policy!="unchecked":
                assert energy(N+D,target-z)<=(1-omega)*E
        compact.append(dict(n=n,action=action,take=take,trace=float(E)**0.5,
            field=float(W)**0.5,upper=float(J+V)**0.5,step=float(V)**0.5,
            gap=float(J)**0.5,trialGap=float(trial[3])**0.5,
            trialThreshold=float(tau*trial[4])**0.5))
    if policy=="unchecked":
        assert W>eps**2
    return dict(updates=len(logs)-1,calls=calls,accepted=sum(t[-1] for t in probes),
                trials=len(probes),end=vec(whole(u,x)).tolist(),history=compact)

def evaluate():
    policies=["FE","unchecked","fixed","refresh","iqn"]
    trials={}
    for seed in (17,37,97):
        predict,errors=fit(seed)
        trials[seed]=(errors,{s:run(predict,exact_response,s) for s in policies})
    A,ref=monolithic()
    z=ref[6:12,:]
    assert (N+D)*z==f and whole(H*z,z)==ref
    # A perfectly learned one-sided element stress still has a choice of transfer.
    faceD=face*L
    xf=(N+faceD).inv()*f
    wrong=whole(H*xf,xf)
    assert N*xf+faceD*xf==f and weak*L*xf==D*xf
    assert xf!=z and (N+D)*xf!=f
    Vf=energy(N,Ni*((N+D)*xf-f))
    Wf=energy(A,wrong-ref)
    assert 0<Wf<=Vf
    modes=eye(2).col_join(-eye(2)).col_join(eye(2))
    assert modes.T*face==zeros(2,24)
    coeff=(modes.T*N*modes).inv()*modes.T*D*z
    a=modes*coeff
    work=(a.T*D*z)[0]
    assert work==energy(N,a)>0 and (a.T*N*(xf-z))[0]==work
    floor=work**2/energy(N,a)
    assert floor<=energy(N,xf-z)<=Wf
    assert (modes.T*D*modes).det()>0
    assert N*a+faceD*a!=(N+D)*a
    # Track the missing mode for the true one-sided stress on each iterate.
    y=zeros(6,1)
    for n in range(33):
        miss=(a.T*N*(y-z))[0]-work
        assert miss==(1-omega)**n*(-(a.T*f)[0])
        assert (miss+work)**2<=energy(N,a)*energy(N+D,y-z)
        y-=omega*Ni*(N*y+faceD*y-f)
    control=dict(floor=float(floor)**0.5,end=vec(wrong).tolist(),field=float(Wf)**0.5,upper=float(Vf)**0.5,
                 traceRelative=norm(eye(6),xf-z)/norm(eye(6),z),
                 residualRelative=norm(eye(6),(N+D)*xf-f)/norm(eye(6),f),
                 faceRank=faceD.rank(),weakRank=D.rank())
    print("Exact-stress face control", {k:v for k,v in control.items() if k!="end"})
    report=dict(reference=vec(ref).tolist(),face=control,tolerance=float(eps),runs={})
    for seed,(errors,results) in trials.items():
        print(seed,errors)
        report["runs"][seed]={"test":errors}
        for policy in policies:
            item=audit(results[policy],A,ref,policy)
            end=item["history"][-1]
            report["runs"][seed][policy]=item
            print(policy,item["updates"],len(item["calls"]),item["accepted"],item["trials"],
                  "%.8g %.8g %.8g"%(end["field"],end["upper"],end["step"]))
    Path("results.json").write_text(json.dumps(report,indent=2,allow_nan=False)+"\n",encoding="utf8")
    return report

if __name__=="__main__":
    evaluate()
```

</details>

<details>
<summary>panels.py · reproduce both figures</summary>

```python panels.py
"""Render numerical results on the common element mesh and compare stopping rules."""
from pathlib import Path
import json
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.tri import Triangulation
from matplotlib.ticker import LogFormatterMathtext, NullLocator

ink,green,rust,blue="#152f47","#007962","#b54918","#356ead"
mpl.rcParams.update({"font.family":"serif","font.serif":
    ["Times New Roman","Liberation Serif","DejaVu Serif"],"font.size":9,
    "mathtext.fontset":"stix","axes.titlesize":9.5,"axes.linewidth":.65,
    "xtick.labelsize":8.5,"ytick.labelsize":8.5,"svg.hashsalt":"weak-elasticity-25",
    "svg.fonttype":"path","text.color":ink,"axes.edgecolor":ink,
    "axes.labelcolor":ink,"xtick.color":ink,"ytick.color":ink})

def save(fig,name):
    # Black labels and axes. Retain line colors, field values and white overlays.
    for pane in fig.axes:
        pane.tick_params(axis="both", which="both", colors="black")
        for spine in pane.spines.values():
            spine.set_edgecolor("black")
    for text in fig.findobj(mpl.text.Text):
        if mpl.colors.to_hex(text.get_color()) != "#ffffff":
            text.set_color("black")
    fig.savefig(name+".svg",dpi=480,metadata={"Date":None})
    fig.savefig(name+".png",dpi=600)
    plt.close(fig)

def draw(data):
    run=data["runs"]["17"]
    xy=np.array([(i,j) for i in range(5) for j in range(3)])
    tri=np.array([t for i in range(12) if i%3<2 for t in [(i,i+3,i+4),(i,i+4,i+1)]])
    def nodes(v):
        return np.pad(np.reshape(v,(-1,2)),((3,3),(0,0)))
    def sci(a):
        coef,exponent=("%.2e"%a).split("e")
        return r"$\|e\|_A="+coef+r"\times 10^{"+str(int(exponent))+"}$"
    fe=nodes(data["reference"])
    fig=plt.figure(figsize=(7.55,5.72),facecolor="white")
    fields=[("Monolithic FE",fe,"Reference"),
            ("Exact stress, face transfer",nodes(data["face"]["end"]),sci(data["face"]["field"])),
            ("Learned, step test",nodes(run["unchecked"]["end"]),sci(run["unchecked"]["history"][-1]["field"])),
            ("Guarded IQN-ILS",nodes(run["iqn"]["end"]),sci(run["iqn"]["history"][-1]["field"]))]
    cm=mpl.colors.LinearSegmentedColormap.from_list("solid",
        ["#eff6fb","#addcdb","#48b3ae","#297f9d","#303966"],N=256)
    norm=mpl.colors.Normalize(0,.8)
    for i,(title,uv,label) in enumerate(fields):
        ax=fig.add_axes([.032+.51*(i%2),.623-.429*(i//2),.428,.30])
        tx,ty=(xy+.65*uv).T
        tr=Triangulation(tx,ty,tri)
        mag=np.linalg.norm(uv,axis=1)
        assert mag.max()<.8
        # Composite the interpolated scalar first. Keep the actual element
        # edges, interface markers and dashed reference geometry as vectors.
        ax.set_rasterization_zorder(0)
        ax.tricontourf(tr,mag,levels=np.linspace(0,.8,257),cmap=cm,norm=norm,
                       antialiased=False,zorder=-1)
        ax.triplot(tr,color="#16364e",lw=.64,alpha=.86)
        ax.plot([0,4,4,0,0],[0,0,2,2,0],color="#6c727e",lw=.75,ls=(0,(3,2)))
        if i:
            ax.plot(tx[6:9],ty[6:9],color="white",lw=2.2)
            ax.plot(tx[6:9],ty[6:9],color=rust,lw=1.2,marker="o",mec="white",mew=.5,ms=4.1,zorder=4)
        ax.set(aspect="equal",xlim=(-.08,4.08),ylim=(-.04,2.41))
        vertices=xy+.65*uv
        # Highlight the 15 actual vertices, including the clamped end nodes.
        ax.scatter(*vertices.T,s=8,facecolor="white",edgecolor=ink,lw=.6,zorder=3)
        ax.set_axis_off()
        ax.text(0,1.055,"("+chr(97+i)+")",weight="bold",size=11,
                transform=ax.transAxes,ha="left",va="baseline")
        ax.text(.53,1.055,title,fontsize=10.6,
                transform=ax.transAxes,ha="center",va="baseline")
        ax.text(.5,-.065,label,ha="center",va="top",transform=ax.transAxes,fontsize=9.5)
    cb=fig.colorbar(mpl.cm.ScalarMappable(norm=norm,cmap=cm),
        cax=fig.add_axes([.196,.093,.608,.022]),orientation="horizontal",ticks=np.arange(0,.81,.2))
    cb.solids.set_rasterized(True)
    cb.set_label(r"Nodal displacement magnitude",labelpad=2)
    cb.ax.tick_params(length=2.4,width=.55,pad=1.7)
    save(fig,"fields")
    fig=plt.figure(figsize=(7.55,3.64),facecolor="white")
    axes=[fig.add_axes([.091+.49*i,.293,.385,.598]) for i in range(2)]
    for ax,key,title in zip(axes,["unchecked","iqn"],["(a)  Stopping on the step","(b)  Checking the field and the step"]):
        h=run[key]["history"]
        x=np.arange(len(h))
        ax.set_yscale("log")
        ax.set(xlim=(-.025*x[-1],1.03*x[-1]),ylim=(1e-8,8),
               xticks=np.arange(0,len(h),4 if key=="unchecked" else 1),
               yticks=10.**np.arange(-8,1,2),xlabel="Completed updates")
        ax.yaxis.set_major_formatter(LogFormatterMathtext())
        ax.yaxis.set_minor_locator(NullLocator())
        ax.set_axisbelow(True)
        ax.grid(axis="y",lw=.45,color="#bdc9d2",alpha=.63)
        ax.spines[["right","top"]].set_visible(False)
        ax.tick_params(length=2.7,width=.65,pad=3)
        ax.axhspan(1e-8,data["tolerance"],color="#e9f5ee",lw=0)
        ax.axhline(data["tolerance"],color=ink,ls=(0,(3,2)),lw=.85,label="Tolerance")
        for y,label,col,ls,m,ms in [
            ("upper",r"Certificate $\sqrt{U}$",blue,"-","s",5.2),
            ("step",r"Step indicator $\sqrt{V}$",rust,"--","o",3.9),
            ("field",r"Field error $\|e\|_A$",green,"-","D",2.5)]:
            ax.plot(x,[q[y] for q in h],color=col,ls=ls,lw=1.05,marker=m,ms=ms,
                    mfc=green if y=="field" else "white",mew=.84,label=label,
                    markevery=2 if key=="unchecked" else 1)
        if key=="iqn":
            idx=run[key]["calls"]
            ax.scatter(idx,[.947]*len(idx),transform=ax.get_xaxis_transform(),
                       s=23,c=ink,marker="v",zorder=4,
                       label="Exact left response (step index)")
        ax.set_title(title,pad=7)
    handles,labels=axes[1].get_legend_handles_labels()
    order=[1,2,3,0,4]
    fig.legend([handles[i] for i in order],[labels[i] for i in order],loc="lower center",
        ncol=3,frameon=False,columnspacing=1.85,handletextpad=.55,fontsize=8.7,bbox_to_anchor=(.5,.005))
    save(fig,"stopping")

if __name__=="__main__":
    draw(json.loads(Path("results.json").read_bytes()))
```

</details>
