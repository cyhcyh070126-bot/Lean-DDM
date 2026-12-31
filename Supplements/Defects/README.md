# Reliable output bounds with unfinished local corrections

A [conjugate gradient step](../Inexact/README.md#a-two-dimensional-counterexample) can reduce the energy error and widen a residual interval. With an incomplete auxiliary solve, the interval must also account for the remaining correction residual and any error in the applied force.

On the layered elasticity mesh, two initial patch iterations and one residual correction certified both outputs. Sharing search directions preserved the earlier bounds but gave little further improvement. Under the stated spanning conditions, conjugacy in the estimator's quadratic form restored finite recovery.

[Recursive bound](#bounds-with-an-incomplete-correction) · [Step selection](#choice-of-the-two-step-lengths) · [Finite recovery](#conjugate-search-directions) · [Force uncertainty](#allowance-for-errors-in-the-applied-force) · [Experiments](#checks-on-one-elasticity-mesh) · [Proof graph](#proof-dependencies) · [Reproduction](#replay-from-the-markdown)

## Bounds with an incomplete correction

### Discrete problem

Use the [same finite-dimensional model](../Inexact/README.md#a-bound-with-unfinished-patch-solves) with real coordinates. Write $Q_T(x)=x^TTx$ and let $K$ denote a symmetric positive semidefinite stiffness. Assume a solution and feasible fields,

```math
\begin{aligned} Bu&=g,\quad Ku+B^T\lambda=f,\\[7pt] Bw&=g,\quad Ba=0. \end{aligned}
```

The output is $J(u)=\ell^Tu$. The patch synthesis $P$, symmetric positive semidefinite matrix $M$ and $C>0$ satisfy the stable decomposition

```math
\begin{aligned} Bx&=0\ \Longrightarrow\ \exists k,\\[7pt] Pk&=x,\quad Q_M(k)\le C Q_K(x). \end{aligned}
```

Use the corrected value $c=\ell^Tw+a^T(f-Kw)$, the current patch load $p=P^T(f-Kw)$ and the adjoint load $q=P^T(\ell-Ka)$. Testing equilibrium on the feasible error $u-w=Pk$ and on $a$ gives

```math
\begin{gathered} E=Q_K(u-w)=k^Tp,\\[7pt] J(u)-c=k^Tq,\\[7pt] Q_M(k)\le C k^Tp. \end{gathered}
```

A force perturbation later changes the meaning of $p$ explicitly. The target throughout is the **discrete** solution.

### A two-by-two certificate

Represent $G$ by its three independent entries $(A,F,H)$, with $G_{11}=A$, $G_{12}=F$ and $G_{22}=H$. Write $G[s,t]=As^2+2Fst+Ht^2$. The predicate `DefectChain.Valid` requires, for every pair of real coefficients and every patch vector $x$,

```math
2x^T(sp+tq)-Q_M(x)\le G[s,t].
```

This variational test makes the result composable. At $x=0$ it implies $G\succeq0$. Test $(s,t,x)=(C,0,k)$ to obtain $E\le CA$. Testing $(C,Ct,2k)$ and using stability gives

```math
2t\{2(J(u)-c)-CF\}\le C(A+t^2H).
```

The discriminant argument includes $H=0$. It yields the interval checked in `bounds`,

```math
\begin{gathered} J(u)\in[d-r,d+r],\quad d=c+CF/2,\\[7pt] r=C\sqrt{AH}/2. \end{gathered}
```

For a prediction $s_0$, accept if $|s_0-d|+r\le\mathrm{tol}$, reject if $|s_0-d|-r>\mathrm{tol}$, and otherwise leave the decision open. `chain_decision` instantiates this test for any admissible finite list of corrections.

### Passing a remaining defect to the next solve

For a trial pair $i,j$ define the matrix $D_M(p,q;i,j)$ by its three entries

```math
\begin{aligned} \bigl(&2i^Tp-Q_M(i),\\[7pt] &i^Tq+j^Tp-i^TMj,\\[7pt] &2j^Tq-Q_M(j)\bigr). \end{aligned}
```

Pick a symmetric lower metric $0\preceq W\preceq M$ on the same patch space. Pass $p'=p-Mi$ and $q'=q-Mj$ to the next solve. If $G'$ is valid for $(W,p',q')$, set $G=D_M+G'$. To see why this works, define $T_M(p,x)=2x^Tp-Q_M(x)$. Direct expansion gives

```math
\begin{gathered} T_M(p,x)+Q_{M-W}(x-i)\\[7pt] =T_M(p,i)+T_W(p-Mi,x-i). \end{gathered}
```

Replace $p,i$ by $sp+tq,si+tj$ and use $G'$ on the residual term. The comparison term on the left is nonnegative. This proves `lift`. Induction in `sound` applies it at any finite depth. The empty list uses a positive definite terminal metric and its exact solve on both remaining loads. In the example that metric is diagonal. All comparisons are hypotheses to check. Every layer has the same coordinate space, so this construction alone gives no geometric multigrid result.

Useful consistency checks follow.

- `one_layer` reproduces the [earlier residual formula](../Inexact/README.md#signed-interval-and-decisions) with exact correction solves.
- `same_metric` shows that consecutive trial contributions at the same metric telescope to the contribution of their sum.
- `exact_valid` and `least` identify the least certificate when $`Mi_*=p`$ and $`Mj_*=q`$ are solvable. Its entries are $`Q_M(i_*),i_*^TMj_*,Q_M(j_*)`$.
- `nesting` converts matrix domination into interval inclusion. If $G\succeq G'$ and $G'$ is valid, then $|d'-d|+r'\le r$. Indeed $|F'-F|\le\sqrt{(A-A')(H-H')}$, and Cauchy bounds the sum of this term and $\sqrt{A'H'}$ by $\sqrt{AH}$. Every valid interval thus contains the exact patch interval at fixed $c,C$.

**A check on omission.** Let $K=M=4$, $P=C=1$, $W=2$, terminal metric $N=1$, $p=q=4$ and $w=a=0$, with no active jump. Use $i=j=1/2$ and inner trials $h=l=1/4$. Omitting the final residual contribution produces $[0,31/8]$, which misses the true output $4$. Adding the terminal work restores $[0,49/8]$. This scalar calculation is an exact Python regression test.

## Choice of the two step lengths

In this section the comparison solve is exact. Assume $0\prec W\preceq M$. For one primal and one adjoint trial maintain

```math
Wh=p-Mi,\qquad Wl=q-Mj.
```

With $A(i)=2i^Tp-Q_M(i)+Q_W(h)$ and $H(j)$ defined analogously, let $F=i^Tq+j^Tp-i^TMj+h^TWl$. These are the entries of `recorded`. For a common candidate direction $v$ compute

```math
\begin{aligned} Wb&=Mv,\quad \Delta=M-W,\\[7pt]
\gamma&=Q_W(b)-Q_M(v),\\[7pt]
g_p&=v^T\Delta h,\\[7pt] g_q&=v^T\Delta l. \end{aligned}
```

The trial $i+\alpha v$ has correction $h-\alpha b$. Expanding gives

```math
\begin{gathered} A(i+\alpha v)-A(i)=\gamma\alpha^2-2\alpha g_p,\\[7pt]
\gamma=Q_W(b-v)+Q_\Delta(v)\ge0. \end{gathered}
```

When $\gamma=0$, semidefinite Cauchy gives $g_p=g_q=0$. Take zero steps in that case. Otherwise take **two generally different lengths** $\alpha=g_p/\gamma$ and $\beta=g_q/\gamma$. These minimize the respective upper estimates along the line. Since the slope of every linear combination is $sg_p+tg_q$, the same calculation yields the exact decrease

```math
G[s,t]-G'[s,t]=\gamma(s\alpha+t\beta)^2.
```

The matrix difference has rank at most one. Thus `rank_one`, `line_interval` and `path_interval` prove nesting for any list of supplied directions. Both responses see the same direction in each update. For the two outputs in the example we run this process separately with the appropriate adjoint. Repeating a direction that has already been minimized can yield no progress.

### A convergent choice without spectral input at runtime

One sweep uses $v=h$ for both responses, refreshes both, then takes the **new** adjoint correction as the second shared direction. Assume $M\preceq D W$ with $D\ge1$ and pick a comparison parameter $\omega$ such that $\eta=\omega(2-D\omega)>0$. Let $`e_p=A-Q_M(i_*)`$ and $`e_q=H-Q_M(j_*)`$.

The first shared step is at least as good for the primal cost as the earlier [fixed damping rule](../Inexact/README.md#conditions-for-nested-intervals) applied with $\omega$. It cannot increase the adjoint cost. The second step reverses the roles. Hence both excesses are nonnegative and contract by a factor no larger than $1-\eta$ per sweep. Domination of the exact Gram matrix gives

```math
(F-i_*^TMj_*)^2\le e_p e_q .
```

The center and radius therefore tend to the exact patch center and radius (`interval_limit`). These limits still reflect the current outer error. Neither $D$ nor $\omega$ is needed to execute the two line minimizations. This convergence theorem concerns the specified sweep, while the finite experiment below uses a separate list of directions.

## Conjugate search directions

A second strategy preserves earlier line minima. Put $b_v=W^{-1}Mv$ and define the symmetric bilinear form

```math
\begin{aligned} T(r,v)&=r^T\Delta b_v\\[7pt]
&=b_v^TW b_r-r^TMv\\[7pt]
&=r^T(MW^{-1}M-M)v . \end{aligned}
```

Its diagonal equals $\gamma$. The slope on an earlier direction $r$ changes by $-\alpha T(r,v)$ in the primal step. The adjoint calculation uses $\beta$ in place of $\alpha$. If $T(r,v)=0$, both old minima persist.

**Finite recovery.** Assume the ordered list is pairwise conjugate for $T$ and separates vectors, meaning that $v^Tx=0$ for every listed $v$ implies $x=0$. Assume both local equations have solutions. Induction over the list gives zero final slopes on all its entries. Consequently $\Delta h=\Delta l=0$. The [cost identity](../Inexact/README.md#conditions-for-nested-intervals)

```math
Q_\Delta(h)=e_p+Q_M(i+h-i_*)
```

forces $e_p=0$, and likewise $e_q=0$. The cross bound then recovers $F$ exactly. `ConjugateCertificate.exact_pair` proves equality of all three certificate entries. This argument tolerates singular $\Delta$. It does not imply the raw trials solve the local equations in that case. Only the example constructs a basis, with independent exact arithmetic checks for conjugacy and rank.

## Allowance for errors in the applied force

Let $p$ now denote the **available** primal load and $p+e$ the actual projected load. Keep $q$ exact. Suppose $G$ is valid for the available pair and

```math
\begin{gathered} |x^Te|\le\delta\sqrt{Q_M(x)}\\[7pt] \text{for all }x,\\[7pt]
|c-c_0|\le\epsilon,\\[7pt] \delta,\epsilon\ge0. \end{gathered}
```

The two budgets are separate. Uncertainty in the force can also change the adjoint correction $c$. If $Wz=e$ and $0\preceq W\preceq M$, `from_lower_metric` permits $\delta=\sqrt{Q_W(z)}$. In deployment an independent envelope can supply the budget when $e$ is unavailable. A model's point prediction alone supplies no such guarantee.

For stable error coordinates $k$, the variational inequality gives $|k^Tp|\le\sqrt{A Q_M(k)}$. Since $Q_M(k)\le Ck^T(p+e)$, we get

```math
\begin{gathered} \sqrt{Q_M(k)}\le C(\sqrt A+\delta),\\[7pt] E\le C(\sqrt A+\delta)^2 . \end{gathered}
```

In the signed estimate replace the relaxed stability term by $Q_M(k)\le Ck^Tp+C^2\delta(\sqrt A+\delta)$. The constant coefficient in the discriminant argument now contains $A+4\delta(\sqrt A+\delta)=(\sqrt A+2\delta)^2$. Thus `robust_output` gives

```math
\boxed{\begin{gathered} \left|J(u)-\left(c_0+\frac{CF}{2}\right)\right|\\[7pt]
\le\frac C2\sqrt{AH}+C\delta\sqrt H+\epsilon . \end{gathered}}
```

The additional terms are sharp in this class. For $K=M=P=1$, $B=0$, $C=1$, $f=u=\delta$, $\ell=1$, $w=a=0$, take available load zero, $c_0=-\epsilon$, and $(A,F,H)=(0,0,1)$. The exact output is $\delta$, the nominal radius is zero and the added allowance is $\delta+\epsilon$. `unit_data` and `sharp` check the unit example and equalities.

For an outer update require $BP=0$. Given patch increment $v$, the following is sufficient to preserve feasibility and reduce the squared energy error to at most $(1-\theta)E$ for $0<\theta\le1$,

```math
\begin{gathered} 2v^Tp-Q_K(Pv)-2\delta\sqrt{Q_M(v)}\\[7pt]
\ge \theta C(\sqrt A+\delta)^2. \end{gathered}
```

`robust_step` combines a lower bound on the true drop with the upper bound on $E$. Failure of this test leaves the proposed step uncertified. It gives no diagnosis of divergence.

## Checks on one elasticity mesh

The [layered plane strain mesh](../Inexact/README.md#results-on-the-elasticity-mesh) has twelve linear triangles, three material strips, two overlapping patches with 12 free coordinates each, and $C=32$. We freeze the feasible primal and matching adjoint fields at projected interface step four. The two outputs are vertical displacement at $(3,1)$ and $\sigma_{xx}$ on the triangle $(2,0),(3,0),(3,1)$. Each candidate $s_0=\ell^Tw$ has absolute tolerance $0.01$ in its own model units. Its reference error stays fixed during all tests. The figures show **upper bounds on the absolute error** of this candidate, including the distance from the interval center.

### Three choices of directions

<p align="center"><a href="directions.svg"><picture><source media="(max-width: 680px)" srcset="directions-mobile.svg"><img src="directions.svg" width="1080" alt="Bounds for the same two outputs under independent PCG, shared line minimization and conjugate directions"></picture></a></p><p><strong>Fig. 1.</strong> Independent patch solves, a shared line search and conjugate directions give different bounds for the same two outputs.</p>

Let $N=\mathrm{diag}(M)/256$, where the diagonal operation retains only diagonal entries. The script checks $0\prec N\prec M$ and uses $W=N$ for this comparison. Each PCG round takes one independent Jacobi-preconditioned CG step for each patch and each load. The two shared methods process **two** proposed directions per round, the current primal and adjoint PCG increments stacked across the two patches. Each nonzero direction is rescaled to maximum absolute entry $2^{16}$ and rounded to integers by $\lfloor x+1/2\rfloor$. This rounding changes the proposals only. All reactions, line coefficients and decisions use exact rationals. [Figure scripts](../../docs/FIGURES.md#supplementary-plots)

The first shared variant takes the proposals directly. The second orthogonalizes them against the full history in $T=MN^{-1}M-M$ before performing the same two line minimizations. For both outputs the script checks a positive definite $T$ and 24 nonzero, mutually conjugate directions, which guarantee spanning in 24 dimensions. It also checks every matrix decrement, interval inclusion, and exact equality of the final matrix to the reference.

| At fixed outer step 4 | Tip displacement | Element stress |
|---|---:|---:|
| Independent PCG at round 3 | 0.00725651 | 0.00467070 |
| Shared directions at round 3 | 0.0457257 | 0.0238857 |
| Conjugate directions at round 3 | 0.00668271 | 0.00427309 |
| Shared directions at round 12 | 0.0272730 | 0.0161129 |
| Conjugate directions at round 12 | 0.00578286 | 0.00347786 |
| Exact patch interval bound | 0.00578286 | 0.00347786 |

PCG loses inclusion at rounds 7 and 10 for displacement and 7, 8 and 10 for stress. Both shared variants preserve inclusion at every individual update. Only the conjugate variant of these two certifies the outputs by round 12. Both independent PCG and conjugate updates first pass at round 3. Conjugation adds work and storage, and these proposals were generated by PCG itself. This comparison cannot establish a speed advantage.

### Two different sources of uncertainty

<p align="center"><a href="budgets.svg"><picture><source media="(max-width: 680px)" srcset="budgets-mobile.svg"><img src="budgets.svg" width="1080" alt="Effects of inner correction iterations and five prescribed force perturbations on the bounds"></picture></a></p>

**Fig. 2. Panel (a).** Stop the initial $M$ solves after two PCG steps. Pass their remaining loads to $W=(M+N)/2$. Take zero to twelve PCG steps on $W$ and close the remaining defect with the diagonal $N$. The script verifies both matrix comparisons. Each resulting interval contains the interval with an exact $W$ solve, which contains the one from exact $M$ solves. Here the finite chain is tested independently at each inner count. No monotonicity across these PCG counts is assumed. Panel (a) counts inner correction iterations. The abscissa in (b) is the magnitude of the omitted tip force.

| Correction work | Tip bound | Stress bound |
|---|---:|---:|
| Zero inner steps and diagonal closure | 0.0235132 | 0.0128792 |
| One inner step and diagonal closure | 0.00990914 | 0.00543213 |
| Two inner steps and diagonal closure | 0.00832861 | 0.00467989 |
| Exact intermediate solve | 0.00584043 | 0.00351767 |

The exact intermediate solve is a reference. The first two rows already exhibit the decision change. A separate prediction offset by $+0.05$ is rejected at both rows for each output.

**Panel (b).** Hold the true problem and candidate fixed. Remove a prescribed vertical force $\rho t$ from the load supplied to the estimator, with $t$ the vertical tip coordinate vector. This is a controlled external nodal perturbation. Its projected component has the same algebraic role as an error in a supplied patch load. It is not a measured interface reaction from a neural operator. Run three PCG steps on the available primal load and the exact adjoint load with diagonal closure. Take

```math
\begin{aligned} e&=\rho P^Tt,\\[7pt] \delta^2&=e^TN^{-1}e,\\[7pt]
c_0&=c-\rho a^Tt,\\[7pt] \epsilon&=|\rho a^Tt|. \end{aligned}
```

| Omitted force | Tip bound | Tip verdict | Stress bound | Stress verdict |
|---:|---:|---|---:|---|
| 0 | 0.007257 | Accept | 0.004671 | Accept |
| 0.00001 | 0.007333 | Accept | 0.004696 | Accept |
| 0.0001 | 0.008269 | Accept | 0.004920 | Accept |
| 0.001 | 0.017706 | Open | 0.007230 | Accept |
| 0.01 | 0.121183 | Open | 0.038861 | Open |

The horizontal positions in panel (b) represent the five test cases. An open verdict means insufficient evidence for acceptance. It does not imply that the actual candidate exceeds tolerance. With $x,y\ge0$, the code compares $z$ with $\sqrt x+\sqrt y$ using the signs of $z$, $z^2-x-y$ and $(z^2-x-y)^2-4xy$. Floating-point numbers are used only for reporting and plotting.

## Proof dependencies

These excerpts show direct references from a result to a declaration used in its proof. The replay checks every arrow against Lean's environment. It also verifies selected references between modules.

### DefectChain graph

<p id="chapter-route-05" align="center"><a href="../../Visualization/routes/chapter-route-05.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-05-mobile.svg"><img src="../../Visualization/routes/chapter-route-05.svg" width="1080" alt="A chain of local error bounds"></picture></a></p><p><strong>Fig. A1.</strong> A chain of local error bounds.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    chain_decision --> sound --> lift --> split
    chain_decision --> bounds --> signed --> nonneg_pair
    bounds --> work_upper
    sound --> exact_valid --> attained
    encloses_exact --> nesting
    encloses_exact --> least --> pair_value
```</pre></details>

### SharedLine graph

<p id="chapter-route-06" align="center"><a href="../../Visualization/routes/chapter-route-06.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-06-mobile.svg"><img src="../../Visualization/routes/chapter-route-06.svg" width="1080" alt="One correction along a common line"></picture></a></p><p><strong>Fig. A2.</strong> One correction along a common line.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    line_interval --> decrease --> rank_one --> gain --> optimal
    optimal --> expansion
    optimal --> step_eq --> flat
    interval_limit --> sweep_limit --> cross_excess
    sweep_limit --> sweep_contract --> self_contract --> minimal --> optimal
    sweep_contract --> no_increase --> minimal
```</pre></details>

### ConjugateCertificate graph

<p id="chapter-route-07" align="center"><a href="../../Visualization/routes/chapter-route-07.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-07-mobile.svg"><img src="../../Visualization/routes/chapter-route-07.svg" width="1080" alt="Conjugate directions and error certificates"></picture></a></p><p><strong>Fig. A3.</strong> Conjugate directions and error certificates.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    exact_pair --> exact_diagonal --> vanish --> all_zero --> keep --> preserve
    exact_diagonal --> ran
    path_interval --> path_decrease --> solve_reply
    symmetric --> formula --> solve_reply
```</pre></details>

### LoadBudget graph

<p id="chapter-route-08" align="center"><a href="../../Visualization/routes/chapter-route-08.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-08-mobile.svg"><img src="../../Visualization/routes/chapter-route-08.svg" width="1080" alt="Corrections with an uncertain load"></picture></a></p><p><strong>Fig. A4.</strong> Corrections with an uncertain load.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    robust_output --> signed_budget --> pay --> dual_bound
    pay --> root_bound
    robust_step --> robust_energy --> pay
    robust_step --> true_drop
    unit_data --> from_lower_metric
    sharp --> padding
```</pre></details>

## Sources and scope

These references motivate different steps. The proofs in the four modules use the hypotheses stated here. The reference list is separate from the dependency graph.

| Source and locator | Role in the argument |
|---|---|
| Hestenes and Stiefel (1952), [Methods of Conjugate Gradients for Solving Linear Systems, §4, Theorems 4:1 and 4:2](https://nvlpubs.nist.gov/nistpubs/jres/049/jresv49n6p409_a1b.pdf) | Conjugate directions and finite recovery. Here conjugacy is imposed on the matrix of the certificate, possibly semidefinite. The recovered object is a two-by-two matrix of output estimates. |
| Xu (1992), [Iterative Methods by Space Decomposition and Subspace Correction, §4.1](https://doi.org/10.1137/1034116) | Background for the stable decomposition and comparison with a damped subspace step. The matrix comparison on this mesh is checked independently. |
| Valdman (2009), [Minimization of Functional Majorant in a Posteriori Error Analysis Based on H(div) Multigrid-Preconditioned CG Method, Algorithm 2.2](https://doi.org/10.1155/2009/164519) | Precedent for minimizing an upper estimate. The estimator and variables differ from the patch responses here. |
| Rey, Gosselet and Rey (2015), [Strict bounding of quantities of interest in computations based on domain decomposition, Property 2, (21)](https://arxiv.org/pdf/1502.02887#page=10) | Corrected goal estimates from a forward and an adjoint problem. Our signed interval is derived from a finite-dimensional variational test. |
| Dolejší and Tichý (2020 preprint), [On efficient numerical solution of linear algebraic systems arising in goal-oriented error estimates, (32)](https://arxiv.org/pdf/2001.01929#page=9) | Separates algebraic and discretization error. We keep the discrete reference fixed. |
| Vacek, Papež and Strakoš (2025), [A posteriori error estimates based on multilevel decompositions with an iterative solver on the coarsest level, §5.4 and (5.11)](https://www.karlin.mff.cuni.cz/~strakos/download/VacPapStr25.pdf#page=17) | Motivation for controlling the cost and accuracy of an auxiliary solve. Our finite sequence works on one coordinate space and does not derive their multilevel estimate. |

**Status.** The signed two-load recursion, shared line formulas, finite certificate recovery and uncertain-load bounds are verified derivations for this model. No priority claim is made. Each statement can be read in full in its source block below. The Python calculations test the hypotheses and conclusions on concrete inputs. The Lean results do not certify the Python implementation, floating-point arithmetic, or the finite element discretization error.

**Next questions.** An interface solver would need an independently justified discrepancy bound for its scaled reactions and the offset. A second uncertain adjoint load needs a separate derivation. Other open implementation questions include inexact line responses $Wb=Mv$, loss of conjugacy in finite precision and work comparisons that charge for generating and storing the directions. This chapter uses no learned model.

## Replay from the Markdown

Use the pinned Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repository root save the following block as `check21_full.py`. Run Python with assertions enabled.

```sh
lake build DDM.Assembly
lake env python check21_full.py
```

The replay creates an empty temporary directory, extracts the supplemental sources from five chapters and compiles them with `-DautoImplicit=false -DwarningAsError=true`. It runs `leanchecker -v`, the adapted [project audit](../../Verification/Scripts/Audit.lean) and `#print axioms` on each named declaration. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. A default library build alone does not check these supplemental modules.

| Module group | Named theorems | Named declarations | With generated declarations | Direct project edges |
|---|---:|---:|---:|---:|
| [Eight earlier modules](../Inexact/README.md#replay-from-the-markdown) | 295 | 395 | 565 | 2,678 |
| DefectChain | 19 | 31 | 51 | 214 |
| SharedLine | 24 | 36 | 44 | 235 |
| ConjugateCertificate | 13 | 18 | 27 | 131 |
| LoadBudget | 11 | 16 | 22 | 114 |
| **This replay** | **362** | **496** | **709** | **3,372** |

The four modules add **67 named theorems and 694 direct project edges**. These numbers belong to this replay. They overlap earlier chapters. A direct edge records a reference from a type or body to a project declaration. The export `dependency_graph.json` lists external project targets separately. Standard library and Mathlib references do not contribute to these edge counts. The replay checks source and sorted edge SHA-256 digests, every arrow in the diagrams, and representative references across modules.

Run `python plots.py` in the printed artifacts directory to check the examples and regenerate both SVG figures and their 600 dpi PNG counterparts. The script calls `study.py` and reuses `examples.py`, `goals.py` and `inexact.py` from previous chapters. The verdict pair reports the original candidate first and the deliberately shifted one second. `A` means accepted, `R` rejected and `?` left open. The recorded environment used Python 3.13.9, SymPy 1.14.0, NumPy 2.3.5 and Matplotlib 3.10.6. Exact block iterations can take several minutes. Plot bytes may change on systems with different fonts and rendering libraries.

<details>
<summary>Replay and extract the twelve proof graphs</summary>

```python check21_full.py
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
parent = (root/"Supplements/Schur/README.md").read_text(encoding="utf8")
out = Path(tempfile.mkdtemp(prefix="ddm-defects-replay-"))
print("Artifacts", out, flush=True)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)]+paths)
os.chdir(out)
template = (root/"Verification/Scripts/Audit.lean").read_text(encoding="utf8").split("#print axioms")[0]
def run(*args):
    subprocess.run(args,check=True)
graph = {}
def audit(module,ns,diagram,sha,counts,edge_sha):
    parts = re.findall(r"^```lean4 "+module+r"\n(.*?)^```$",parent if module=="Substructures" else chapter if module=="Equilibration" else extra if module in ("Directions","Outputs","Patches") else addition if module in ("InexactPatch","GuardedSchwarz","KrylovCheck") else current,re.S|re.M)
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
            ("ConjugateCertificate.exact_pair","SharedLine.cross_excess")]:
    assert "DDM."+v in graph["DDM."+u]["bodyRefs"],(u,v)
report = {"declarations":list(graph.values()),"edges":edges,
          "external":sorted(set(b for a,b in edges if b not in graph))}
Path("dependency_graph.json").write_text(json.dumps(report,ensure_ascii=False),encoding="utf8")
print(len(graph),"declarations,",len(edges),"project edges,",len(report["external"]),"external targets")
for fname in ["examples.py","goals.py","inexact.py","study.py","plots.py"]:
    parts = re.findall(r"^```python "+re.escape(fname)+r"\n(.*?)^```$",
                       chapter if fname=="examples.py" else extra if fname=="goals.py" else addition if fname=="inexact.py" else current,re.S|re.M)
    assert len(parts)==1
    Path(fname).write_bytes(parts[0].encode())
print("Replay complete. Run python plots.py in the artifacts directory.")
```

</details>

## Lean sources

<details>
<summary>DefectChain.lean</summary>

```lean4 DefectChain
module
public import GuardedSchwarz

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration
open DDM.Output
open scoped Classical
open DDM.Patches
open DDM.InexactPatch
namespace DDM.DefectChain

variable {V J R : Type} [Fintype V] [Fintype J] [Fintype R]
variable {B : Matrix J V ℝ} {K : Matrix V V ℝ} {Z : Matrix V R ℝ}
variable {u v w x z y f : V → ℝ} {g μ ν d : J → ℝ}

variable {a b L r t : V → ℝ} {C : ℝ}

variable {I : Type} [Fintype I]
variable {P : Matrix V I ℝ} {M : Matrix I I ℝ} {i j k : I → ℝ}

variable {W : Matrix I I ℝ} {p q h l v' : I → ℝ}

variable {G H : ℝ × ℝ × ℝ}


def value (G : ℝ × ℝ × ℝ) (s t : ℝ) :=
  s^2*G.1 + 2*s*t*G.2.1 + t^2*G.2.2

def blend (s t : ℝ) (p q : I → ℝ) := s • p + t • q

def test (M : Matrix I I ℝ) (p x : I → ℝ) := 2*(x ⬝ᵥ p)-Q M x

def Valid (M : Matrix I I ℝ) (p q : I → ℝ) (G : ℝ × ℝ × ℝ) : Prop :=
  ∀ (s t : ℝ) (x : I → ℝ), test M (blend s t p q) x ≤ value G s t

def Dominates (G H : ℝ × ℝ × ℝ) : Prop :=
  ∀ s t, value H s t ≤ value G s t

def pair (M : Matrix I I ℝ) (p q i j : I → ℝ) :=
  (test M p i, i ⬝ᵥ q + j ⬝ᵥ p - i ⬝ᵥ (M *ᵥ j), test M q j)

theorem blend_sub (M : Matrix I I ℝ) (p q i j : I → ℝ) (s t : ℝ) :
    blend s t (p-M *ᵥ i) (q-M *ᵥ j) = blend s t p q - M *ᵥ blend s t i j := by
  simp only [blend,smul_sub,mulVec_add,mulVec_smul]
  abel

theorem pair_value (hm : M.PosSemidef) (p q i j : I → ℝ) (s t : ℝ) :
    value (pair M p q i j) s t = test M (blend s t p q) (blend s t i j) := by
  simp only [value,pair,test,blend,q_add hm,q_smul,mulVec_smul,
    add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul]
  unfold Q
  ring

theorem value_add (G H : ℝ × ℝ × ℝ) (s t : ℝ) :
    value (G+H) s t = value G s t + value H s t := by
  simp only [value,Prod.fst_add,Prod.snd_add]
  ring

theorem split (hm : M.PosSemidef) (W : Matrix I I ℝ) (p i k : I → ℝ) :
    test M p k + Q (M-W) (k-i) =
      test M p i + test W (p-M *ᵥ i) (k-i) := by
  rw [difference,q_sub hm]
  simp only [test,dotProduct_sub,sub_dotProduct]
  unfold Q
  ring

theorem lift (hm : M.PosSemidef) (hlo : (M-W).PosSemidef)
    (child : Valid W (p-M *ᵥ i) (q-M *ᵥ j) H) :
    Valid M p q (pair M p q i j + H) := by
  intro s t k
  have h := child s t (k-blend s t i j)
  rw [blend_sub] at h
  rw [value_add,pair_value hm]
  refine le_trans (le_add_of_nonneg_right (nonneg hlo (k-blend s t i j))) ?_
  rw [split hm]
  exact add_le_add_right h _

theorem attained (hm : M.PosSemidef) (hi : M *ᵥ i = p) (k : I → ℝ) :
    test M p k + Q M (k-i) = test M p i := by
  rw [q_sub hm,← hi]
  unfold test Q
  ring

theorem exact_valid (hm : M.PosSemidef) (hi : M *ᵥ i = p) (hj : M *ᵥ j = q) :
    Valid M p q (pair M p q i j) := by
  intro s t k
  have h : M *ᵥ blend s t i j = blend s t p q := by
    rw [blend,blend,mulVec_add,mulVec_smul,mulVec_smul,hi,hj]
  rw [pair_value hm,← attained hm h k]
  exact le_add_of_nonneg_right (nonneg hm _)

theorem least (hm : M.PosSemidef) (hv : Valid M p q G) (i j : I → ℝ) :
    Dominates G (pair M p q i j) := by
  intro s t
  rw [pair_value hm]
  exact hv s t _

abbrev Stage (I : Type) := Matrix I I ℝ × (I → ℝ) × (I → ℝ)

def ordered (M : Matrix I I ℝ) : List (Stage I) → Prop
  | [] => M.PosDef
  | (W,_,_)::rest => M.PosSemidef ∧ (M-W).PosSemidef ∧ ordered W rest

def evaluate (M : Matrix I I ℝ) (p q : I → ℝ) : List (Stage I) → ℝ × ℝ × ℝ
  | [] => pair M p q (M⁻¹ *ᵥ p) (M⁻¹ *ᵥ q)
  | (W,i,j)::rest => pair M p q i j + evaluate W (p-M *ᵥ i) (q-M *ᵥ j) rest

theorem sound {xs : List (Stage I)} (h : ordered M xs) (p q : I → ℝ) :
    Valid M p q (evaluate M p q xs) := by
  induction xs generalizing M p q with
  | nil =>
    rw [ordered] at h
    rw [evaluate]
    exact exact_valid h.posSemidef (DDM.GuardedSchwarz.reference_solve h p)
      (DDM.GuardedSchwarz.reference_solve h q)
  | cons d rest ih =>
    obtain ⟨W,i,j⟩ := d
    rw [ordered] at h
    rw [evaluate]
    exact lift h.1 h.2.1 (ih h.2.2 _ _)

theorem nonneg_pair (hv : Valid M p q G) : 0 ≤ G.1 ∧ 0 ≤ G.2.2 := by
  constructor
  · simpa [value,test,Q] using hv 1 0 0
  · simpa [value,test,Q] using hv 0 1 0

theorem signed (hv : Valid M p q G) (hc : 0 < C) (hy : Q M k ≤ C*(k ⬝ᵥ p)) :
    |2*(k ⬝ᵥ q) - C*G.2.1| ≤ C*√(G.1*G.2.2) := by
  obtain ⟨ha,hb⟩ := nonneg_pair hv
  apply abs_le_of_sq_le_sq _ (mul_nonneg hc.le (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (mul_nonneg ha hb),
    show C^2*(G.1*G.2.2) = C*G.1*(C*G.2.2) by ring]
  apply scalar_bound (mul_nonneg hc.le ha) (mul_nonneg hc.le hb)
  intro t
  have h := hv C (C*t) ((2:ℝ) • k)
  rw [test,q_smul,smul_dotProduct,smul_eq_mul,blend,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,value] at h
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [hy,h]

theorem work_upper (hv : Valid M p q G) (hc : 0 < C) (hy : Q M k ≤ C*(k ⬝ᵥ p)) :
    k ⬝ᵥ p ≤ C*G.1 := by
  have h := hv C 0 k
  simp only [test,blend,zero_smul,add_zero,dotProduct_smul,smul_eq_mul,value] at h
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [hy,h]

def mid (c C : ℝ) (G : ℝ × ℝ × ℝ) := c + C*G.2.1/2

def radius (C : ℝ) (G : ℝ × ℝ × ℝ) := C*√(G.1*G.2.2)/2

theorem nesting (hv : Valid M p q H) (hd : Dominates G H) (hc : 0 ≤ C) (c : ℝ) :
    |mid c C H - mid c C G| + radius C H ≤ radius C G := by
  have ha : H.1 ≤ G.1 := by simpa [value] using hd 1 0
  have hb : H.2.2 ≤ G.2.2 := by simpa [value] using hd 0 1
  obtain ⟨h1,h2⟩ := nonneg_pair hv
  have he := nested_scalar h1 h2 (F := G.2.1) (f := H.2.1) ha hb
    (fun t => by simpa [value] using hd 1 t)
  rw [mid,mid,add_sub_add_left_eq_sub,← sub_div,← mul_sub,abs_div,abs_mul,
    abs_of_nonneg hc,abs_of_pos (by norm_num : (0:ℝ)<2),radius,radius]
  linarith only [mul_le_mul_of_nonneg_left he hc]

theorem encloses_exact (hm : M.PosSemidef) (hv : Valid M p q G)
    (hi : M *ᵥ i = p) (hj : M *ᵥ j = q) (hc : 0 ≤ C) (c : ℝ) :
    |mid c C (pair M p q i j) - mid c C G| + radius C (pair M p q i j) ≤ radius C G :=
  nesting (exact_valid hm hi hj) (least hm hv i j) hc c

theorem bounds (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hb : B *ᵥ w = g) (ha : B *ᵥ a = 0) (hs : Stable K B P M C) (hc : 0 < C)
    (hp : Pᴴ *ᵥ (f-K *ᵥ w) = p) (hq : Pᴴ *ᵥ (L-K *ᵥ a) = q)
    (hv : Valid M p q G) :
    Q K (u-w) ≤ C*G.1 ∧ |L ⬝ᵥ u - mid (corrected K f L w a) C G| ≤ radius C G := by
  obtain ⟨k,he,hy⟩ := hs (u-w) (by rw [mulVec_sub,hu.1,hb,sub_self])
  rw [← stability_work hu hb he,hp] at hy ⊢
  have hpair : k ⬝ᵥ q = L ⬝ᵥ u - corrected K f L w a := by
    rw [← hq,DDM.Substructure.scatter,he,correction_identity hk hu ha]
  have ht := signed hv hc hy
  rw [hpair,abs_le] at ht
  refine ⟨work_upper hv hc hy,?_⟩
  rw [mid,radius,abs_le]
  constructor <;> linarith only [ht.1,ht.2]

theorem chain_decision (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hb : B *ᵥ w = g) (ha : B *ᵥ a = 0) (hs : Stable K B P M C) (hc : 0 < C)
    (hp : Pᴴ *ᵥ (f-K *ᵥ w) = p) (hq : Pᴴ *ᵥ (L-K *ᵥ a) = q)
    {xs : List (Stage I)} (hx : ordered M xs) (s ε : ℝ) :
    let T := evaluate M p q xs
    let d := |s-mid (corrected K f L w a) C T|
    let b := radius C T
    (d+b ≤ ε → |s-L ⬝ᵥ u| ≤ ε) ∧ (ε < d-b → ε < |s-L ⬝ᵥ u|) := by
  have ht := (bounds hk hu hb ha hs hc hp hq (sound hx p q)).2
  exact ⟨accept ht,reject ht⟩

def recorded (M W : Matrix I I ℝ) (p q i j h l : I → ℝ) :=
  (cost M W p i h, mixed M W p q i j h l, cost M W q j l)

theorem one_layer (hw : W.PosSemidef) (hi : Residual M W p i h)
    (hj : Residual M W q j l) :
    pair M p q i j + pair W (p-M *ᵥ i) (q-M *ᵥ j) h l = recorded M W p q i j h l := by
  rw [← residual_iff.mp hi,← residual_iff.mp hj]
  apply Prod.ext
  · simp only [pair,test,recorded,cost,Q,Prod.fst_add]
    ring
  · apply Prod.ext
    · simp only [pair,recorded,mixed,Prod.fst_add,Prod.snd_add,symmetric_work hw l h]
      ring
    · simp only [pair,test,recorded,cost,Q,Prod.snd_add]
      ring

theorem recorded_valid (hm : M.PosSemidef) (hw : W.PosSemidef)
    (hlo : (M-W).PosSemidef) (hi : Residual M W p i h) (hj : Residual M W q j l) :
    Valid M p q (recorded M W p q i j h l) := by
  rw [← one_layer hw hi hj]
  exact lift hm hlo (exact_valid hw (residual_iff.mp hi) (residual_iff.mp hj))

theorem same_metric (hm : M.PosSemidef) (p q i j h l : I → ℝ) :
    pair M p q i j + pair M (p-M *ᵥ i) (q-M *ᵥ j) h l =
    pair M p q (i+h) (j+l) := by
  simp only [pair,test,q_add hm,Prod.mk_add_mk,mulVec_add,
    dotProduct_sub,add_dotProduct,dotProduct_add,symmetric_work hm h i,
    symmetric_work hm l j,symmetric_work hm l i]
  unfold Q
  congr 1
  · ring
  · congr 1 <;> ring

end DDM.DefectChain
```

</details>

<details>
<summary>SharedLine.lean</summary>

```lean4 SharedLine
module
public import DefectChain

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration
open DDM.Output
open scoped Classical
open DDM.Patches
open DDM.InexactPatch
open DDM.DefectChain
namespace DDM.SharedLine

variable {V J R : Type} [Fintype V] [Fintype J] [Fintype R]
variable {B : Matrix J V ℝ} {K : Matrix V V ℝ} {Z : Matrix V R ℝ}
variable {u v w x z y f : V → ℝ} {g μ ν d : J → ℝ}

variable {a b L r t : V → ℝ} {C : ℝ}

variable {I : Type} [Fintype I]
variable {P : Matrix V I ℝ} {M : Matrix I I ℝ} {i j k : I → ℝ}

variable {W : Matrix I I ℝ} {p q h l v' : I → ℝ}

variable {G H : ℝ × ℝ × ℝ}

variable {d b' v₁ v₂ z₁ z₂ : I → ℝ} {α D : ℝ}


def curvature (M W : Matrix I I ℝ) (d b : I → ℝ) := Q W b - Q M d

def slope (M W : Matrix I I ℝ) (d h : I → ℝ) := d ⬝ᵥ ((M-W) *ᵥ h)

def step (M W : Matrix I I ℝ) (d b h : I → ℝ) :=
  slope M W d h / curvature M W d b

theorem update (hi : Residual M W p i h) (he : W *ᵥ b' = M *ᵥ d) (α : ℝ) :
    Residual M W p (i+α • d) (h-α • b') := by
  unfold Residual at *
  rw [mulVec_add,mulVec_smul,mulVec_sub,mulVec_smul,he,← hi]
  abel

theorem curvature_split (hw : W.PosSemidef) (he : W *ᵥ b' = M *ᵥ d) :
    curvature M W d b' = Q W (b'-d)+Q (M-W) d := by
  rw [curvature,q_sub hw,symmetric_work hw,he,difference]
  unfold Q
  ring

theorem expansion (hm : M.PosSemidef) (hw : W.PosSemidef)
    (hi : Residual M W p i h) (he : W *ᵥ b' = M *ᵥ d) (α : ℝ) :
    cost M W p (i+α • d) (h-α • b') =
      cost M W p i h + curvature M W d b'*α^2-2*α*slope M W d h := by
  rw [cost,q_add hm,q_sub hw,q_smul,q_smul,mulVec_smul,mulVec_smul,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,he,
    symmetric_work hm i d,symmetric_work hm h d,cost,slope,sub_mulVec,dotProduct_sub,
    add_dotProduct,smul_dotProduct,smul_eq_mul,curvature,
    ← show M *ᵥ i+W *ᵥ h=p from hi,dotProduct_add d]
  ring

theorem flat (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (he : W *ᵥ b' = M *ᵥ d) (hz : curvature M W d b' = 0) (h : I → ℝ) :
    slope M W d h = 0 := by
  have hd : Q (M-W) d = 0 := by
    rw [curvature_split hw he] at hz
    linarith only [nonneg hw (b'-d),nonneg hlo d,hz]
  have ht := q_cauchy hlo d h
  rw [hd,zero_mul] at ht
  unfold slope
  nlinarith only [ht,sq_nonneg (d ⬝ᵥ ((M-W) *ᵥ h))]

theorem step_eq (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (he : W *ᵥ b' = M *ᵥ d) (h : I → ℝ) :
    curvature M W d b' * step M W d b' h = slope M W d h := by
  by_cases hz : curvature M W d b' = 0
  · rw [hz,zero_mul,flat hw hlo he hz]
  rw [step,mul_div_cancel₀ _ hz]

theorem optimal (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hi : Residual M W p i h) (he : W *ᵥ b' = M *ᵥ d) (α : ℝ) :
    let β := step M W d b' h
    cost M W p (i+α • d) (h-α • b') - cost M W p (i+β • d) (h-β • b') =
      curvature M W d b'*(α-β)^2 := by
  intro β
  rw [expansion hm hw hi he,expansion hm hw hi he,
    ← show curvature M W d b' * β = slope M W d h from step_eq hw hlo he h]
  ring

theorem minimal (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hi : Residual M W p i h) (he : W *ᵥ b' = M *ᵥ d) (α : ℝ) :
    let β := step M W d b' h
    cost M W p (i+β • d) (h-β • b') ≤ cost M W p (i+α • d) (h-α • b') := by
  intro β
  rw [← sub_nonneg,optimal hm hw hlo hi he,curvature_split hw he]
  exact mul_nonneg (add_nonneg (nonneg hw _) (nonneg hlo _)) (sq_nonneg _)

theorem gain (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hi : Residual M W p i h) (he : W *ᵥ b' = M *ᵥ d) :
    let β := step M W d b' h
    cost M W p i h - cost M W p (i+β • d) (h-β • b') = curvature M W d b'*β^2 := by
  simpa only [zero_smul,add_zero,sub_zero,zero_sub,neg_sq] using
    optimal hm hw hlo hi he 0

theorem stationary (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (he : W *ᵥ b' = M *ᵥ d) (h : I → ℝ) :
    slope M W d (h-step M W d b' h • b') = 0 := by
  have hb : slope M W d b' = curvature M W d b' := by
    unfold slope curvature Q
    rw [sub_mulVec,dotProduct_sub,he,symmetric_work hm d b']
  have hi := step_eq hw hlo he h
  unfold slope at *
  rw [mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,hb,mul_comm,hi,sub_self]

theorem blend_residual (hi : Residual M W p i h) (hj : Residual M W q j l) (s t : ℝ) :
    Residual M W (blend s t p q) (blend s t i j) (blend s t h l) := by
  rw [residual_iff,← blend_sub,blend,blend,mulVec_add,mulVec_smul,mulVec_smul,
    residual_iff.mp hi,residual_iff.mp hj]

theorem step_blend (M W : Matrix I I ℝ) (d b h l : I → ℝ) (s t : ℝ) :
    step M W d b (blend s t h l) = s*step M W d b h + t*step M W d b l := by
  simp only [step,slope,blend,mulVec_add,mulVec_smul,dotProduct_add,
    dotProduct_smul,smul_eq_mul]
  ring

theorem recorded_value (hm : M.PosSemidef) (hw : W.PosSemidef)
    (hi : Residual M W p i h) (hj : Residual M W q j l) (s t : ℝ) :
    value (recorded M W p q i j h l) s t =
      cost M W (blend s t p q) (blend s t i j) (blend s t h l) := by
  rw [← one_layer hw hi hj,value_add,pair_value hm,pair_value hw,blend_sub,
    ← residual_iff.mp (blend_residual hi hj s t)]
  unfold test cost Q
  ring

def nextPair (M W : Matrix I I ℝ) (p q i j h l d b : I → ℝ) :=
  let α := step M W d b h
  let β := step M W d b l
  recorded M W p q (i+α • d) (j+β • d) (h-α • b) (l-β • b)

theorem rank_one (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hi : Residual M W p i h) (hj : Residual M W q j l) (he : W *ᵥ b' = M *ᵥ d)
    (s t : ℝ) :
    value (recorded M W p q i j h l) s t - value (nextPair M W p q i j h l d b') s t =
      curvature M W d b'*(s*step M W d b' h+t*step M W d b' l)^2 := by
  let α := step M W d b' h
  let β := step M W d b' l
  have hf : blend s t (i+α • d) (j+β • d) = blend s t i j + (s*α+t*β) • d := by
    simp only [blend,smul_add,add_smul,smul_smul]
    abel
  have hr : blend s t (h-α • b') (l-β • b') = blend s t h l - (s*α+t*β) • b' := by
    simp only [blend,smul_sub,add_smul,smul_smul]
    abel
  rw [nextPair,recorded_value hm hw hi hj,
    recorded_value hm hw (update hi he α) (update hj he β),hf,hr]
  have ht := gain hm hw hlo (blend_residual hi hj s t) he
  dsimp only at ht
  rw [step_blend] at ht
  exact ht

theorem decrease (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hi : Residual M W p i h) (hj : Residual M W q j l) (he : W *ᵥ b' = M *ᵥ d) :
    Dominates (recorded M W p q i j h l) (nextPair M W p q i j h l d b') := by
  intro s t
  rw [← sub_nonneg,rank_one hm hw hlo hi hj he,curvature_split hw he]
  exact mul_nonneg (add_nonneg (nonneg hw _) (nonneg hlo _)) (sq_nonneg _)

theorem line_interval (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hi : Residual M W p i h) (hj : Residual M W q j l) (he : W *ᵥ b' = M *ᵥ d)
    (hc : 0 ≤ C) (c : ℝ) :
    let G := recorded M W p q i j h l
    let H := nextPair M W p q i j h l d b'
    |mid c C H - mid c C G| + radius C H ≤ radius C G := by
  refine nesting (M := M) (p := p) (q := q) ?_ (decrease hm hw hlo hi hj he) hc c
  exact recorded_valid hm hw hlo (update hi he _) (update hj he _)

abbrev LocalState (I : Type) := (I → ℝ) × (I → ℝ)

def live (M W : Matrix I I ℝ) (p : I → ℝ) (X : LocalState I) :=
  Residual M W p X.1 X.2

def excess (M W : Matrix I I ℝ) (p k : I → ℝ) (X : LocalState I) :=
  cost M W p X.1 X.2 - Q M k

def move (M W : Matrix I I ℝ) (d b : I → ℝ) (X : LocalState I) : LocalState I :=
  let α := step M W d b X.2
  (X.1+α • d,X.2-α • b)

def reply (M W : Matrix I I ℝ) (d : I → ℝ) := W⁻¹ *ᵥ (M *ᵥ d)

def advance (M W : Matrix I I ℝ) (d : I → ℝ) (X : LocalState I) :=
  move M W d (reply M W d) X

def sweep (M W : Matrix I I ℝ) (Z : LocalState I × LocalState I) :=
  let X := advance M W Z.1.2 Z.1
  let Y := advance M W Z.1.2 Z.2
  (advance M W Y.2 X,advance M W Y.2 Y)

variable {X Y : LocalState I} {Z' : LocalState I × LocalState I}

theorem move_live (hw : W.PosDef) (hi : live M W p X) (d : I → ℝ) :
    live M W p (advance M W d X) :=
  update hi (DDM.GuardedSchwarz.reference_solve hw (M *ᵥ d)) _

theorem no_increase (hm : M.PosSemidef) (hw : W.PosDef) (hlo : (M-W).PosSemidef)
    (hi : live M W p X) (d k : I → ℝ) :
    excess M W p k (advance M W d X) ≤ excess M W p k X := by
  unfold excess
  refine sub_le_sub ?_ le_rfl
  have ht := minimal hm hw.posSemidef hlo hi
    (DDM.GuardedSchwarz.reference_solve hw (M *ᵥ d)) 0
  simp only [zero_smul,add_zero,sub_zero] at ht
  exact ht

theorem self_contract (hm : M.PosSemidef) (hw : W.PosDef) (hlo : (M-W).PosSemidef)
    (hi : live M W p X) (hx : M *ᵥ k = p)
    (hd : 1 ≤ D) (hup : ∀ d, Q M d ≤ D*Q W d) (ha : 0 ≤ α*(2-D*α)) :
    excess M W p k (advance M W X.2 X) ≤ (1-α*(2-D*α))*excess M W p k X := by
  have he := DDM.GuardedSchwarz.reference_solve hw (M *ᵥ X.2)
  have ht := minimal hm hw.posSemidef hlo hi he α
  exact (sub_le_sub ht (le_refl (Q M k))).trans
    (excess_contract hm hw.posSemidef hlo hd hup ha hi (update hi he α) hx)

theorem sweep_live (hw : W.PosDef)
    (hi : live M W p Z'.1) (hj : live M W q Z'.2) :
    live M W p (sweep M W Z').1 ∧ live M W q (sweep M W Z').2 :=
  ⟨move_live hw (move_live hw hi _) _,move_live hw (move_live hw hj _) _⟩

theorem sweep_contract (hm : M.PosSemidef) (hw : W.PosDef) (hlo : (M-W).PosSemidef)
    (hi : live M W p Z'.1) (hj : live M W q Z'.2)
    (hx : M *ᵥ v₁ = p) (hy : M *ᵥ v₂ = q)
    (hd : 1 ≤ D) (hup : ∀ d, Q M d ≤ D*Q W d) (ha : 0 ≤ α*(2-D*α)) :
    excess M W p v₁ (sweep M W Z').1 ≤ (1-α*(2-D*α))*excess M W p v₁ Z'.1 ∧
    excess M W q v₂ (sweep M W Z').2 ≤ (1-α*(2-D*α))*excess M W q v₂ Z'.2 := by
  let Y := advance M W Z'.1.2 Z'.2
  have hr : 0 ≤ 1-α*(2-D*α) := by
    nlinarith only [sq_nonneg (1-α),mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg α)]
  constructor
  · exact (no_increase hm hw hlo (move_live hw hi Z'.1.2) Y.2 v₁).trans
      (self_contract hm hw hlo hi hx hd hup ha)
  · exact (self_contract hm hw hlo (move_live hw hj Z'.1.2) hy hd hup ha).trans
      (mul_le_mul_of_nonneg_left (no_increase hm hw hlo hj Z'.1.2 v₂) hr)

theorem cross_excess (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hi : Residual M W p i h) (hj : Residual M W q j l)
    (hx : M *ᵥ v₁ = p) (hy : M *ᵥ v₂ = q) :
    (mixed M W p q i j h l - v₁ ⬝ᵥ (M *ᵥ v₂))^2 ≤
    (cost M W p i h - Q M v₁)*(cost M W q j l-Q M v₂) := by
  apply scalar_bound (sub_nonneg.mpr (exact_lower hm hw hlo hi hx))
    (sub_nonneg.mpr (exact_lower hm hw hlo hj hy))
  intro s
  have he : M *ᵥ (v₁+(-s) • v₂) = p+(-s) • q := by
    rw [mulVec_add,mulVec_smul,hx,hy]
  have ht := exact_lower hm hw hlo (combine hi hj (-s)) he
  rw [polarization hm hw,q_add hm,q_smul,mulVec_smul,dotProduct_smul,smul_eq_mul] at ht
  linarith only [ht]

open Filter Topology

def history (M W : Matrix I I ℝ) (Z : LocalState I × LocalState I) :
    ℕ → LocalState I × LocalState I := Nat.rec Z (fun _ => sweep M W)

theorem history_live (hw : W.PosDef)
    (hi : live M W p Z'.1) (hj : live M W q Z'.2) (n : ℕ) :
    live M W p (history M W Z' n).1 ∧ live M W q (history M W Z' n).2 := by
  induction n with
  | zero => exact ⟨hi,hj⟩
  | succ n ih => exact sweep_live hw ih.1 ih.2

theorem sweep_limit (hm : M.PosSemidef) (hw : W.PosDef) (hlo : (M-W).PosSemidef)
    (hi : live M W p Z'.1) (hj : live M W q Z'.2)
    (hx : M *ᵥ v₁ = p) (hy : M *ᵥ v₂ = q)
    (hd : 1 ≤ D) (hup : ∀ d, Q M d ≤ D*Q W d) (ha : 0 < α*(2-D*α)) :
    let T := history M W Z'
    Tendsto (fun n => excess M W p v₁ (T n).1) atTop (𝓝 0) ∧
    Tendsto (fun n => excess M W q v₂ (T n).2) atTop (𝓝 0) ∧
    Tendsto (fun n => mixed M W p q (T n).1.1 (T n).2.1 (T n).1.2 (T n).2.2)
      atTop (𝓝 (v₁ ⬝ᵥ (M *ᵥ v₂))) := by
  intro T
  let a := fun n => excess M W p v₁ (T n).1
  let b := fun n => excess M W q v₂ (T n).2
  let c := fun n => mixed M W p q (T n).1.1 (T n).2.1 (T n).1.2 (T n).2.2
  let m := v₁ ⬝ᵥ (M *ᵥ v₂)
  have hh := history_live hw hi hj
  have recu (n : ℕ) := sweep_contract hm hw hlo (hh n).1 (hh n).2 hx hy hd hup ha.le
  have hr : 0 ≤ 1-α*(2-D*α) := by
    nlinarith only [sq_nonneg (1-α),mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg α)]
  have ht := sub_lt_self (1:ℝ) ha
  have ta : Tendsto a atTop (𝓝 0) := DDM.Error.exact_limit hr ht
    (fun n => sub_nonneg.mpr (exact_lower hm hw.posSemidef hlo (hh n).1 hx))
    (fun n => (recu n).1)
  have tb : Tendsto b atTop (𝓝 0) := DDM.Error.exact_limit hr ht
    (fun n => sub_nonneg.mpr (exact_lower hm hw.posSemidef hlo (hh n).2 hy))
    (fun n => (recu n).2)
  refine ⟨ta,tb,?_⟩
  have tz : Tendsto (fun n => √(a n*b n)) atTop (𝓝 0) := by
    simpa using (ta.mul tb).sqrt
  have hq (n : ℕ) : (c n-m)^2 ≤ a n*b n :=
    cross_excess hm hw.posSemidef hlo (hh n).1 (hh n).2 hx hy
  have hs : Tendsto (fun n => |c n-m|) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => abs_nonneg _) _ tz
    intro n
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (hq n)
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using hs)

theorem interval_limit (hm : M.PosSemidef) (hw : W.PosDef) (hlo : (M-W).PosSemidef)
    (hi : live M W p Z'.1) (hj : live M W q Z'.2)
    (hx : M *ᵥ v₁ = p) (hy : M *ᵥ v₂ = q)
    (hd : 1 ≤ D) (hup : ∀ d, Q M d ≤ D*Q W d) (ha : 0 < α*(2-D*α))
    (c C : ℝ) :
    let T := history M W Z'
    let G := fun n => recorded M W p q (T n).1.1 (T n).2.1 (T n).1.2 (T n).2.2
    Tendsto (fun n => mid c C (G n)) atTop (𝓝 (c+C*(v₁ ⬝ᵥ (M *ᵥ v₂))/2)) ∧
    Tendsto (fun n => radius C (G n)) atTop (𝓝 (C*√(Q M v₁*Q M v₂)/2)) := by
  intro T G
  obtain ⟨ta,tb,tf⟩ := sweep_limit hm hw hlo hi hj hx hy hd hup ha
  have xa : Tendsto (fun n => (G n).1) atTop (𝓝 (Q M v₁)) := by
    have hh := ta.add_const (Q M v₁)
    simp only [excess,sub_add_cancel,zero_add] at hh
    exact hh
  have xb : Tendsto (fun n => (G n).2.2) atTop (𝓝 (Q M v₂)) := by
    have hh := tb.add_const (Q M v₂)
    simp only [excess,sub_add_cancel,zero_add] at hh
    exact hh
  exact ⟨tendsto_const_nhds.add ((tf.const_mul C).div_const 2),
    (((xa.mul xb).sqrt).const_mul C).div_const 2⟩

end DDM.SharedLine
```

</details>

<details>
<summary>ConjugateCertificate.lean</summary>

```lean4 ConjugateCertificate
module
public import SharedLine

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration
open DDM.Output
open scoped Classical
open DDM.Patches
open DDM.InexactPatch
open DDM.DefectChain
open DDM.SharedLine
namespace DDM.ConjugateCertificate

variable {V J R : Type} [Fintype V] [Fintype J] [Fintype R]
variable {B : Matrix J V ℝ} {K : Matrix V V ℝ} {Z : Matrix V R ℝ}
variable {u v w x z y f : V → ℝ} {g μ ν d : J → ℝ}

variable {a b L r t : V → ℝ} {C : ℝ}

variable {I : Type} [Fintype I]
variable {P : Matrix V I ℝ} {M : Matrix I I ℝ} {i j k : I → ℝ}

variable {W : Matrix I I ℝ} {p q h l v' : I → ℝ}

variable {G H : ℝ × ℝ × ℝ}

variable {d b' v₁ v₂ z₁ z₂ : I → ℝ} {α D : ℝ}

variable {X Y : LocalState I} {ds : List (I → ℝ)}


def cross (M W : Matrix I I ℝ) (r d : I → ℝ) :=
  slope M W r (reply M W d)

def conjugate (M W : Matrix I I ℝ) (r d : I → ℝ) : Prop :=
  cross M W r d = 0

def separates (ds : List (I → ℝ)) : Prop :=
  ∀ x : I → ℝ, (∀ d ∈ ds, d ⬝ᵥ x = 0) → x = 0

def run (M W : Matrix I I ℝ) : List (I → ℝ) → LocalState I → LocalState I
  | [], X => X
  | d::ds, X => run M W ds (advance M W d X)

theorem solve_reply (hw : W.PosDef) (M : Matrix I I ℝ) (d : I → ℝ) :
    W *ᵥ reply M W d = M *ᵥ d :=
  DDM.GuardedSchwarz.reference_solve hw _

theorem formula (hm : M.PosSemidef) (hw : W.PosDef) (r d : I → ℝ) :
    cross M W r d = reply M W d ⬝ᵥ (W *ᵥ reply M W r) - r ⬝ᵥ (M *ᵥ d) := by
  rw [cross,slope,sub_mulVec,dotProduct_sub,solve_reply hw,solve_reply hw,symmetric_work hm r]

theorem symmetric (hm : M.PosSemidef) (hw : W.PosDef) (r d : I → ℝ) :
    cross M W r d = cross M W d r := by
  rw [formula hm hw,formula hm hw,symmetric_work hw.posSemidef (reply M W d),
    symmetric_work hm r d]

theorem diagonal (hm : M.PosSemidef) (hw : W.PosDef) (d : I → ℝ) :
    cross M W d d = curvature M W d (reply M W d) := by
  rw [formula hm hw]
  rfl

theorem preserve (M W : Matrix I I ℝ) (X : LocalState I)
    (r d : I → ℝ) (ho : conjugate M W r d) :
    slope M W r (advance M W d X).2 = slope M W r X.2 := by
  unfold conjugate cross slope at ho
  simp only [advance,move,slope,mulVec_sub,mulVec_smul,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,ho,mul_zero,sub_zero]

theorem keep (M W : Matrix I I ℝ) (X : LocalState I) (r : I → ℝ)
    (h : ∀ d ∈ ds, conjugate M W r d) :
    slope M W r (run M W ds X).2 = slope M W r X.2 := by
  induction ds generalizing X with
  | nil => rfl
  | cons d ds ih =>
    rw [run,ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      preserve M W X r d (h d (by simp))]

theorem all_zero (hm : M.PosSemidef) (hw : W.PosDef) (hlo : (M-W).PosSemidef)
    (ho : ds.Pairwise (conjugate M W)) (X : LocalState I) :
    ∀ d ∈ ds, slope M W d (run M W ds X).2 = 0 := by
  induction ds generalizing X with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨h,hh⟩ := List.pairwise_cons.mp ho
    intro r hr
    rw [run]
    rcases List.mem_cons.mp hr with hrd | hr
    · subst r
      rw [keep _ _ _ d h]
      exact stationary hm hw.posSemidef hlo (solve_reply hw M d) X.2
    · exact ih hh (advance M W d X) r hr

theorem ran (hw : W.PosDef) (hi : live M W p X) (ds : List (I → ℝ)) :
    live M W p (run M W ds X) := by
  induction ds generalizing X with
  | nil => exact hi
  | cons d ds ih => exact ih (move_live hw hi d)

theorem vanish (hm : M.PosSemidef) (hw : W.PosDef) (hlo : (M-W).PosSemidef)
    (ho : ds.Pairwise (conjugate M W)) (hs : separates ds) (X : LocalState I) :
    (M-W) *ᵥ (run M W ds X).2 = 0 :=
  hs _ (all_zero hm hw hlo ho X)

theorem exact_diagonal (hm : M.PosSemidef) (hw : W.PosDef) (hlo : (M-W).PosSemidef)
    (ho : ds.Pairwise (conjugate M W)) (hs : separates ds)
    (hi : live M W p X) (hx : M *ᵥ k = p) :
    let A := run M W ds X
    cost M W p A.1 A.2 = Q M k := by
  intro A
  have hh := ran hw hi ds
  have hd := excess_split hm hh hx
  have hz : Q (M-W) A.2 = 0 := by
    rw [Q,show (M-W) *ᵥ A.2 = 0 from vanish hm hw hlo ho hs X,dotProduct_zero]
  apply le_antisymm _ (exact_lower hm hw.posSemidef hlo hh hx)
  linarith only [hd,hz,nonneg hm (A.1+A.2-k)]

theorem exact_pair (hm : M.PosSemidef) (hw : W.PosDef) (hlo : (M-W).PosSemidef)
    (ho : ds.Pairwise (conjugate M W)) (hs : separates ds)
    (hi : live M W p X) (hj : live M W q Y) (hx : M *ᵥ v₁ = p) (hy : M *ᵥ v₂ = q) :
    let A := run M W ds X
    let B := run M W ds Y
    recorded M W p q A.1 B.1 A.2 B.2 =
      (Q M v₁, v₁ ⬝ᵥ (M *ᵥ v₂), Q M v₂) := by
  intro A B
  have ha : cost M W p A.1 A.2 = Q M v₁ := exact_diagonal hm hw hlo ho hs hi hx
  have hb : cost M W q B.1 B.2 = Q M v₂ := exact_diagonal hm hw hlo ho hs hj hy
  have hc := cross_excess hm hw.posSemidef hlo (ran hw hi ds) (ran hw hj ds) hx hy
  dsimp only [A,B] at ha hb
  rw [ha,sub_self,zero_mul] at hc
  have hf := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _)))
  dsimp only [A,B,recorded]
  rw [ha,hb,hf]

def entry (M W : Matrix I I ℝ) (p q : I → ℝ) (X Y : LocalState I) :=
  recorded M W p q X.1 Y.1 X.2 Y.2

theorem path_decrease (hm : M.PosSemidef) (hw : W.PosDef) (hlo : (M-W).PosSemidef)
    (hi : live M W p X) (hj : live M W q Y) (ds : List (I → ℝ)) :
    Dominates (entry M W p q X Y) (entry M W p q (run M W ds X) (run M W ds Y)) := by
  induction ds generalizing X Y with
  | nil => exact fun _ _ => le_rfl
  | cons d ds ih =>
    intro s t
    exact (ih (move_live hw hi d) (move_live hw hj d) s t).trans
      (decrease hm hw.posSemidef hlo hi hj (solve_reply hw M d) s t)

theorem path_interval (hm : M.PosSemidef) (hw : W.PosDef) (hlo : (M-W).PosSemidef)
    (hi : live M W p X) (hj : live M W q Y) (ds : List (I → ℝ)) (hc : 0 ≤ C) (c : ℝ) :
    let G := entry M W p q X Y
    let H := entry M W p q (run M W ds X) (run M W ds Y)
    |mid c C H - mid c C G|+radius C H ≤ radius C G :=
  nesting (recorded_valid hm hw.posSemidef hlo (ran hw hi ds) (ran hw hj ds))
    (path_decrease hm hw hlo hi hj ds) hc c

end DDM.ConjugateCertificate
```

</details>

<details>
<summary>LoadBudget.lean</summary>

```lean4 LoadBudget
module
public import DefectChain

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration
open DDM.Output
open scoped Classical
open DDM.Patches
open DDM.InexactPatch
open DDM.DefectChain
open DDM.GuardedSchwarz
namespace DDM.LoadBudget

variable {V J R : Type} [Fintype V] [Fintype J] [Fintype R]
variable {B : Matrix J V ℝ} {K : Matrix V V ℝ} {Z : Matrix V R ℝ}
variable {u v w x z y f : V → ℝ} {g μ ν d : J → ℝ}

variable {a b L r t : V → ℝ} {C : ℝ}

variable {I : Type} [Fintype I]
variable {P : Matrix V I ℝ} {M : Matrix I I ℝ} {i j k : I → ℝ}

variable {W : Matrix I I ℝ} {p q h l v' : I → ℝ}

variable {G H : ℝ × ℝ × ℝ}

variable {e d : I → ℝ} {δ ε θ c₀ : ℝ}


def Budget (M : Matrix I I ℝ) (e : I → ℝ) (δ : ℝ) : Prop :=
  ∀ k, |k ⬝ᵥ e| ≤ δ*√(Q M k)

def energyCap (C δ : ℝ) (G : ℝ × ℝ × ℝ) := C*(√G.1 + δ)^2

def padding (C δ ε : ℝ) (G : ℝ × ℝ × ℝ) := C*δ*√G.2.2+ε

theorem dual_bound (hm : M.PosSemidef) (hv : Valid M p q G) :
    Budget M p (√G.1) := by
  intro x
  have ha := (nonneg_pair hv).1
  have hx := nonneg hm x
  apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hx,mul_comm G.1]
  apply scalar_bound hx ha
  intro s
  have hh := hv s 0 x
  simp only [test,blend,zero_smul,add_zero,dotProduct_smul,smul_eq_mul,value] at hh
  linarith only [hh]

theorem from_lower_metric (hm : M.PosSemidef) (hw : W.PosSemidef)
    (hlo : (M-W).PosSemidef) (he : W *ᵥ d = e) :
    Budget M e (√(Q W d)) := by
  intro x
  have hq : Q W x ≤ Q M x := by
    have hh := nonneg hlo x
    rw [difference] at hh
    exact sub_nonneg.mp hh
  apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [← he,mul_pow,Real.sq_sqrt (nonneg hw d),Real.sq_sqrt (nonneg hm x),mul_comm (Q W d)]
  exact (q_cauchy hw x d).trans (mul_le_mul_of_nonneg_right hq (nonneg hw d))

theorem root_bound {x a y : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hc : 0 < C) (hl : x ≤ C*y) (hu : y ≤ a*√x) :
    √x ≤ C*a ∧ y ≤ C*a^2 := by
  have hs : √x ≤ C*a := by
    rcases hx.eq_or_lt with h|h
    · rw [← h,Real.sqrt_zero]
      exact mul_nonneg hc.le ha
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr h)).mp
    rw [← sq,Real.sq_sqrt hx,mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_left hu hc.le)
  refine ⟨hs,hu.trans ?_⟩
  calc
    _ ≤ a*(C*a) := mul_le_mul_of_nonneg_left hs ha
    _ = _ := by ring

theorem pay (hm : M.PosSemidef) (hv : Valid M p q G)
    (hc : 0 < C) (hd : 0 ≤ δ) (he : Budget M e δ)
    (hy : Q M k ≤ C*(k ⬝ᵥ (p+e))) :
    k ⬝ᵥ (p+e) ≤ energyCap C δ G ∧
    Q M k ≤ C*(k ⬝ᵥ p)+C^2*δ*(√G.1+δ) := by
  have ha := add_nonneg (Real.sqrt_nonneg G.1) hd
  have hp := (le_abs_self _).trans (dual_bound hm hv k)
  have hδ := (le_abs_self _).trans (he k)
  have hu : k ⬝ᵥ (p+e) ≤ (√G.1+δ)*√(Q M k) := by
    rw [dotProduct_add,add_mul]
    exact add_le_add hp hδ
  obtain ⟨hr,hb⟩ := root_bound (nonneg hm k) ha hc hy hu
  refine ⟨hb,?_⟩
  rw [dotProduct_add,mul_add] at hy
  refine hy.trans (add_le_add_right ?_ _)
  have hs := mul_le_mul_of_nonneg_left (hδ.trans (mul_le_mul_of_nonneg_left hr hd)) hc.le
  linarith only [hs]

theorem signed_budget (hm : M.PosSemidef) (hv : Valid M p q G)
    (hc : 0 < C) (hd : 0 ≤ δ) (he : Budget M e δ)
    (hy : Q M k ≤ C*(k ⬝ᵥ (p+e))) :
    |2*(k ⬝ᵥ q) - C*G.2.1| ≤ C*(√G.1+2*δ)*√G.2.2 := by
  have hs := (pay hm hv hc hd he hy).2
  obtain ⟨ha,hb⟩ := nonneg_pair hv
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hb,
    show (C*(√G.1+2*δ))^2*G.2.2 = C*(√G.1+2*δ)^2*(C*G.2.2) by ring]
  apply scalar_bound (by positivity) (by positivity)
  intro t
  have h := hv C (C*t) ((2:ℝ) • k)
  rw [test,q_smul,smul_dotProduct,smul_eq_mul,blend,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,value] at h
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [add_sq (√G.1),Real.sq_sqrt ha]
  linarith only [hs,h]

theorem robust_output (hm : M.PosSemidef) (hv : Valid M p q G)
    (hc : 0 < C) (hd : 0 ≤ δ) (he : Budget M e δ)
    (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hb : B *ᵥ w = g) (ha : B *ᵥ a = 0) (hs : Stable K B P M C)
    (hp : Pᴴ *ᵥ (f-K *ᵥ w) = p+e) (hq : Pᴴ *ᵥ (L-K *ᵥ a) = q)
    (hoff : |corrected K f L w a - c₀| ≤ ε) :
    |L ⬝ᵥ u - mid c₀ C G| ≤ radius C G + padding C δ ε G := by
  obtain ⟨k,hh,hy⟩ := hs (u-w) (by rw [mulVec_sub,hu.1,hb,sub_self])
  rw [← stability_work hu hb hh,hp] at hy
  have hpair : k ⬝ᵥ q = L ⬝ᵥ u - corrected K f L w a := by
    rw [← hq,DDM.Substructure.scatter,hh,correction_identity hk hu ha]
  have ht := signed_budget hm hv hc hd he hy
  rw [hpair,abs_le] at ht
  unfold mid DDM.DefectChain.radius padding
  rw [Real.sqrt_mul (nonneg_pair hv).1,abs_le]
  obtain ⟨hl,hr⟩ := abs_le.mp hoff
  constructor <;> linarith only [hl,hr,ht.1,ht.2]

theorem robust_energy (hm : M.PosSemidef) (hv : Valid M p q G)
    (hc : 0 < C) (hd : 0 ≤ δ) (he : Budget M e δ)
    (hu : Solution K B f g u) (hb : B *ᵥ w = g) (hs : Stable K B P M C)
    (hp : Pᴴ *ᵥ (f-K *ᵥ w) = p+e) :
    Q K (u-w) ≤ energyCap C δ G := by
  obtain ⟨k,hh,hy⟩ := hs (u-w) (by rw [mulVec_sub,hu.1,hb,sub_self])
  rw [← stability_work hu hb hh,hp] at hy ⊢
  exact (pay hm hv hc hd he hy).1

def conservativeDrop (K : Matrix V V ℝ) (P : Matrix V I ℝ)
    (M : Matrix I I ℝ) (p v : I → ℝ) (δ : ℝ) :=
  drop K P p v - 2*δ*√(Q M v)

theorem true_drop (he : Budget M e δ) (K : Matrix V V ℝ)
    (P : Matrix V I ℝ) (p v : I → ℝ) :
    conservativeDrop K P M p v δ ≤ drop K P (p+e) v := by
  rw [conservativeDrop,drop,drop,dotProduct_add]
  linarith only [(abs_le.mp (he v)).1]

theorem robust_step (hm : M.PosSemidef) (hv : Valid M p q G)
    (hc : 0 < C) (hd : 0 ≤ δ) (he : Budget M e δ)
    (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hb : B *ᵥ w = g) (hs : Stable K B P M C) (hP : B*P=0)
    (hp : Pᴴ *ᵥ (f-K *ᵥ w) = p+e) (ht : 0 ≤ θ)
    (ok : θ*energyCap C δ G ≤ conservativeDrop K P M p v' δ) :
    B *ᵥ (w+P *ᵥ v') = g ∧ Q K (u-(w+P *ᵥ v')) ≤ (1-θ)*Q K (u-w) :=
  ⟨feasible hb hP _,certified_step hk hu hP hp
    (robust_energy hm hv hc hd he hu hb hs hp) ht (ok.trans (true_drop he _ _ _ _))⟩

def singleton (d : ℝ) : Fin 1 → ℝ := fun _ => d

theorem unit_data (δ : ℝ) (hd : 0 ≤ δ) :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let u := singleton δ
    let L := singleton 1
    M.PosDef ∧ Solution M B u 0 u ∧ Stable M B 1 M 1 ∧
    Valid M 0 L (0,0,1) ∧ Budget M u δ := by
  intro M B u L
  have hm : M.PosDef := PosDef.one
  refine ⟨hm,⟨by simp [B],0,by simp [Balance,M]⟩,
    fun x _ => ⟨x,one_mulVec _,by simp⟩,?_,?_⟩
  · have hh := exact_valid hm.posSemidef (one_mulVec (0 : Fin 1 → ℝ)) (one_mulVec L)
    norm_num [M,pair,test,L,singleton,Q,dotProduct] at hh
    exact hh
  · have he := from_lower_metric hm.posSemidef hm.posSemidef
      (show (M-M).PosSemidef by rw [sub_self]; exact PosSemidef.zero)
      (one_mulVec u)
    simpa [M,u,singleton,Q,dotProduct,← sq,Real.sqrt_sq hd] using he

theorem sharp (δ ε : ℝ) (hd : 0 ≤ δ) (he : 0 ≤ ε) :
    let u := singleton δ
    let L := singleton 1
    let G : ℝ × ℝ × ℝ := (0,0,1)
    |L ⬝ᵥ u - mid (-ε) 1 G| = radius 1 G + padding 1 δ ε G ∧
    Q (1 : Matrix (Fin 1) (Fin 1) ℝ) u = energyCap 1 δ G := by
  simp [singleton,mid,DDM.DefectChain.radius,padding,Q,dotProduct,energyCap,
    sq,abs_of_nonneg (add_nonneg hd he)]

end DDM.LoadBudget
```

</details>

## Exact computations and figures

<details>
<summary>study.py · rational checks on patch responses and uncertain forces</summary>

```python study.py
"""Exact tests for residual hierarchies and shared certificate line searches."""
from math import sqrt
import sympy as s
from examples import inv
from goals import system,positive,decision
from inexact import pcg,setup

if not __debug__:
    raise SystemExit("Run without -O")


def contribution(M,p,r,i,j):
    return s.Matrix([[2*i.dot(p)-i.dot(M*i),i.dot(r)+j.dot(p)-i.dot(M*j)],
                     [i.dot(r)+j.dot(p)-i.dot(M*j),2*j.dot(r)-j.dot(M*j)]])


def hierarchy(M,p,r,layers,terminal):
    total = s.zeros(2)
    for W,i,j in layers:
        total += contribution(M,p,r,i,j)
        p,r = p-M*i,r-M*j
        M = W
    h,l = terminal*p,terminal*r
    assert M*h==p and M*l==r
    return total+contribution(M,p,r,h,l)


def psd(T):
    return T==T.T and T[0,0]>=0 and T[1,1]>=0 and T.det()>=0


def inside(old,new):
    d = (new[0,1]-old[0,1])**2
    t = new[0,0]*new[1,1]
    v = old[0,0]*old[1,1]-t-d
    return bool(v>=0 and v*v>=4*d*t)


def decisions(T,best,c,cap,s0,truth,tol,energy):
    assert psd(T) and psd(T-best) and inside(T,best)
    x,y,z = T[0,0],T[1,1],T[0,1]
    m,r2 = c+cap*z/2,cap**2*x*y/4
    assert energy<=cap*x
    flags = "".join(decision(s1,truth,m,r2,tol) for s1 in (s0,s0+s.Rational(1,20)))
    return flags,float(abs(s0-m))+sqrt(float(r2))


def block_steps(A,B,r):
    yield from (u.col_join(v) for u,v in zip(
        pcg(A[:12,:12],r[:12,:],B[:12,:12]),pcg(A[12:,12:],r[12:,:],B[12:,12:])))


def shared(M,W,G,p,r,i,j,d):
    h,l = G*(p-M*i),G*(r-M*j)
    b = G*M*d
    assert W*b==M*d and W*h==p-M*i and W*l==r-M*j
    gamma = b.dot(W*b)-d.dot(M*d)
    assert gamma==d.dot((M-W)*d)+(b-d).dot(W*(b-d))>=0
    slopes = s.Matrix([d.dot((M-W)*z) for z in [h,l]])
    if gamma==0:
        assert slopes==s.zeros(2,1)
        return i,j,s.zeros(2)
    a,t = slopes/gamma
    for z,k in [(h,a),(l,t)]:
        assert d.dot((M-W)*(z-k*b))==0
    return i+a*d,j+t*d,slopes*slopes.T/gamma


def scalar_control():
    M,W,N = s.diag(4),s.diag(2),s.diag(1)
    p = s.Matrix([4])
    i,h = s.Matrix([s.Rational(1,2)]),s.Matrix([s.Rational(1,4)])
    raw = (contribution(M,p,p,i,i)+contribution(W,p-M*i,p-M*i,h,h))[0,0]
    T = hierarchy(M,p,p,[(W,i,i),(N,h,h)],N)
    truth = p.dot(inv(M)*p)
    assert raw==s.Rational(31,8) and raw<truth==4<T[0,0]==s.Rational(49,8)
    print("omission",raw,"truth",truth,"with terminal work",T[0,0])


def quantize(v,bits):
    # Only a proposed direction is rounded. All loads and work remain exact.
    m = max(abs(x) for x in v)
    if not m:
        return v
    return v.applyfunc(lambda x: s.floor(x*2**bits/m+s.Rational(1,2)))


def main():
    scalar_control()
    K,B,R,f,A,b,tip,stress = system()
    u = R*inv(A)*b  # Reference only
    Z = s.Matrix.hstack(*K.nullspace())
    C = B*Z
    left = inv(C.T*C)*C.T
    N = inv(K+Z*Z.T)
    H = R*inv(R.T*R)*R.T
    assert H==s.eye(K.rows)-B.T*inv(B*B.T)*B
    def q(v):
        return v.dot(K*v)
    def states(load):
        mu = left.T*(Z.T*load)
        z = N*(load-B.T*mu)
        history = []
        for k in range(7):
            polished = z-Z*left*(B*z)
            w = H*polished
            assert (B*w).is_zero_matrix and K*polished+B.T*mu==load
            yield w,polished,mu
            d = B*polished
            if d.is_zero_matrix:
                continue
            p,y = d,N*B.T*d
            raw = y
            for pj,yj in history:
                coef = yj.dot(K*raw)/q(yj)
                p,y = p-coef*pj,y-coef*yj
            assert p.dot(B*z)==d.dot(d) and K*y==B.T*p
            alpha = d.dot(d)/q(y)
            z,mu = z-alpha*y,mu+alpha*p
            history.append((p,y))
    tol = s.Rational(1,100)
    P,M,W,G,cap,D,split = setup(A,K,B,R)
    Ni = G
    low = W
    M1 = (M+low)/2
    assert positive(M-M1) and positive(M1-low)
    bestInv,midInv = inv(M),inv(M1)
    zero = s.zeros(24,1)
    w = list(states(f))[4][0]
    p = P.T*(f-K*w)
    info = {}
    for name,L in (("tip",tip),("stress",stress)):
        a = list(states(L))[4][0]
        r = P.T*(L-K*a)
        s0,truth = L.dot(w),L.dot(u)
        c = s0+a.dot(f-K*w)
        best = hierarchy(M,p,r,[],bestInv)
        def assess(T):
            return decisions(T,best,c,cap,s0,truth,tol,q(u-w))
        def solve(A,p):
            return list(block_steps(A,Ni,p))
        ips,jqs = solve(M,p),solve(M,r)
        assert ips[-1]==bestInv*p and jqs[-1]==bestInv*r
        i,j = ips[2],jqs[2]
        exactW = hierarchy(M,p,r,[(M1,i,j)],midInv)
        midp,midr = p-M*i,r-M*j
        print(name,"exact M and exact W after two M steps",assess(best),assess(exactW))
        curve,tests = [],[]
        for k,(z,t) in enumerate(zip(solve(M1,midp),solve(M1,midr))):
            T = hierarchy(M,p,r,[(M1,i,j),(low,z,t)],Ni)
            assert psd(T-exactW) and inside(T,exactW)
            flags,v = assess(T)
            curve.append(v)
            tests.append(flags)
        assert T==exactW and tests[:2]==['?R','AR']
        print(name,"two levels",*tests,*(f"{v:.6g}" for v in curve[:5]))
        info[name] = {"child":curve,"exactW":assess(exactW)[1],"best":assess(best)[1]}
        raw,ordered = [],[]
        i,j = zero,zero
        def current():
            return hierarchy(M,p,r,[(low,i,j)],Ni)
        last = current()
        assert shared(M,low,Ni,p,r,i,j,zero)==(i,j,s.zeros(2))
        decisions1 = []
        failures = []
        for k,(ip,jq) in enumerate(zip(ips,jqs)):
            naive = hierarchy(M,p,r,[(low,ip,jq)],Ni)
            raw.append(assess(naive)[1])
            if k:
                if not inside(prev,naive):
                    failures.append(k)
                for ray in (ip-ips[k-1],jq-jqs[k-1]):
                    d = quantize(ray,16)
                    i,j,gain = shared(M,low,Ni,p,r,i,j,d)
                    T = current()
                    assert last-T==gain and psd(gain) and gain.det()==0
                    assert inside(last,T)
                    assess(T)
                    last = T
            prev = naive
            flag,val = assess(last)
            ordered.append(val)
            decisions1.append(flag)
        print(name,"raw PCG failures",failures,"shared",*decisions1)
        print(name,"line bounds",*(f"{v:.6g}" for v in ordered))
        info[name].update(raw=raw,line=ordered)
        # Conjugate the same two rounded proposals per round in the cost metric.
        Tmetric = (M-low)*Ni*M
        assert positive(Tmetric)
        basis = []
        def conjugate(d):
            v = d
            for z,tz,gamma in basis:
                v = v-z*(tz.dot(d)/gamma)
            if v.is_zero_matrix:
                return v
            Tv = Tmetric*v
            assert all(z.dot(Tv)==0 for z,_,_ in basis)
            assert v.dot(Tv)>0
            basis.append((v,Tv,v.dot(Tv)))
            return v
        i,j = zero,zero
        last = current()
        revised = [assess(last)[1]]
        flags = [assess(last)[0]]
        for k in range(1,13):
            for ray in [ips[k]-ips[k-1],jqs[k]-jqs[k-1]]:
                d = conjugate(quantize(ray,16))
                i,j,gain = shared(M,low,Ni,p,r,i,j,d)
                T = current()
                assert last-T==gain and psd(gain) and gain.det()==0
                assert inside(last,T)
                assess(T)
                last = T
            fl,value = assess(last)
            revised.append(value)
            flags.append(fl)
        print(name,"conjugate",len(basis),*flags)
        print(name,"conjugate bounds",*(f"{v:.7g}" for v in revised))
        assert len(basis)==24 and last==best
        assert flags==['??','??','?R']+['AR']*10
        assert all(x[0]=='?' for x in decisions1)
        info[name]["conjugate"] = revised
        # A synthetic missing tip force on the nonduplicated node (3,1).
        unit = P.T*tip
        assert unit==s.eye(24)[:,21]
        def wider_than(t,x,y):
            # t > sqrt(x) + sqrt(y) for x,y nonnegative.
            z = t*t-x-y
            return t>0 and z>0 and z*z>4*x*y
        def can_accept(t,x,y):
            z = t*t-x-y
            return t>=0 and z>=0 and z*z>=4*x*y
        sensitivity = []
        for amp in [s.Rational(n,100000) for n in (0,1,10,100,1000)]:
            e = amp*unit
            phat = p-e
            ihat = next(v for t,v in enumerate(block_steps(M,Ni,phat)) if t==3)
            U = hierarchy(M,phat,r,[(low,ihat,jqs[3])],Ni)
            assert psd(U-hierarchy(M,phat,r,[],bestInv))
            delta2 = e.dot(Ni*e)
            eps = abs(amp*tip.dot(a))
            c0 = s0+a.dot(f-amp*tip-K*w)
            assert abs(c-c0)==eps
            center = c0+cap*U[0,1]/2
            r2 = cap**2*U[0,0]*U[1,1]/4
            z2 = cap**2*delta2*U[1,1]
            assert not wider_than(abs(truth-center)-eps,r2,z2)
            allowed = can_accept(tol-abs(s0-center)-eps,r2,z2)
            if allowed:
                assert abs(truth-s0)<=tol
            v = float(abs(s0-center)+eps)+sqrt(float(r2))+sqrt(float(z2))
            sensitivity.append((float(amp),v,bool(allowed)))
        print(name,"noise",*(f"{amp:g}/{v:.6g}/{int(ok)}" for amp,v,ok in sensitivity))
        assert [ok for _,_,ok in sensitivity]==[True,True,True,name=='stress',False]
        info[name]["force"] = sensitivity
    return info


if __name__=="__main__":
    main()
```

</details>

<details>
<summary>plots.py · reproduce both figures</summary>

```python plots.py
"""Draw only precomputed values. Decisions use the exact data in study.py."""
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import LogFormatterMathtext, NullLocator
from study import main

ink,green,rust,slate = "#142f48","#007b70","#b44d19","#497ca8"


def axes_pair():
    fig = plt.figure(figsize=(7.55,3.24),facecolor="white")
    axes = [fig.add_axes([.09+.496*k,.278,.38,.59]) for k in range(2)]
    for ax in axes:
        ax.set_yscale("log")
        ax.yaxis.set_major_formatter(LogFormatterMathtext())
        ax.yaxis.set_minor_locator(NullLocator())
        ax.set_axisbelow(True)
        ax.grid(axis="y",lw=.45,color="#a8b5c0",alpha=.50)
        ax.spines[["right","top"]].set_visible(False)
        ax.tick_params(length=2.7,width=.65,pad=3)
    return fig,axes


def finish(fig,name):
    # Black labels and axes. Retain line colors, field values and white overlays.
    for pane in fig.axes:
        pane.tick_params(axis="both", which="both", colors="black")
        for spine in pane.spines.values():
            spine.set_edgecolor("black")
    for text in fig.findobj(mpl.text.Text):
        if mpl.colors.to_hex(text.get_color()) != "#ffffff":
            text.set_color("black")
    fig.savefig(name+".svg",metadata={"Date":None})
    fig.savefig(name+".png",dpi=600)
    plt.close(fig)


def draw(plot):
    mpl.rcParams.update({"font.family":"serif","font.serif":
        ["Times New Roman","Liberation Serif","DejaVu Serif"],"font.size":9,
        "mathtext.fontset":"stix","axes.titlesize":9.5,"axes.linewidth":.65,
        "xtick.labelsize":8.5,"ytick.labelsize":8.5,"svg.hashsalt":"defect-checks-21",
        "svg.fonttype":"path","text.color":ink,"axes.edgecolor":"#223d55",
        "axes.labelcolor":ink,"xtick.color":ink,"ytick.color":ink})
    fig,axes = axes_pair()
    for ax,key,title in zip(axes,["tip","stress"],["(a)  Vertical tip displacement",
                                              r"(b)  Element stress $\sigma_{xx}$"]):
        ax.set(xlim=(-.25,12.25),ylim=(.002,4.),xticks=range(0,13,2),
               yticks=[.003,.01,.1,1],xlabel="Round")
        ax.set_yticklabels(["0.003","0.01","0.1","1"])
        ax.axhspan(.002,.01,color="#e6f3ee",lw=0)
        ax.axhline(.01,color=ink,ls=(0,(3,2)),lw=.85,label="Tolerance")
        for y,label,col,ls,m,ms in [("line","Shared directions",rust,"--","s",3.9),
                  ("raw","PCG",slate,":","o",5.7),
                  ("conjugate","Conjugate directions",green,"-","D",2.9)]:
            v = np.array(plot[key][y])
            assert len(v)==13 and np.all(v>0)
            ax.plot(v,color=col,ls=ls,lw=1.1,marker=m,ms=ms,
                    mfc=green if y=="conjugate" else "white",mew=.85,label=label)
        ax.set_title(title,loc="left",pad=8)
    axes[0].set_ylabel("Upper bound on absolute error")
    handles,labels = axes[0].get_legend_handles_labels()
    fig.legend(handles[1:]+handles[:1],labels[1:]+labels[:1],ncol=4,loc="lower center",bbox_to_anchor=(.5,.018),
               columnspacing=1.25,handlelength=2.8,handletextpad=.55,frameon=False)
    finish(fig,"directions")
    fig,(ax,bx) = axes_pair()
    ax.set(xlim=(-.25,12.25),ylim=(.0026,.031),xticks=range(0,13,2),
           yticks=[.003,.005,.01,.02],xlabel="Inner correction iterations",
           ylabel="Upper bound on absolute error")
    ax.set_yticklabels(["0.003","0.005","0.01","0.02"])
    bx.set(xlim=(-.15,4.15),ylim=(.0026,.2),xticks=range(5),
           yticks=[.003,.01,.03,.1],xlabel="Magnitude of omitted tip force")
    bx.set_yticklabels(["0.003","0.01","0.03","0.1"])
    bx.set_xticklabels(["0",r"$10^{-5}$",r"$10^{-4}$",r"$10^{-3}$",r"$10^{-2}$"])
    ax.set_title("(a)  Unfinished residual correction",loc="left",pad=8)
    bx.set_title("(b)  Sensitivity to force uncertainty",loc="left",pad=8)
    for key,col,label,m,ls in [("tip",slate,"Tip displacement","s","-"),
                               ("stress",rust,"Element stress","o","--")]:
        ax.plot(plot[key]["child"],ls=ls,color=col,lw=1.15,marker=m,ms=3.9,
                mfc="white",mew=.9,label=label)
        bx.plot([t[1] for t in plot[key]["force"]],ls=ls,color=col,lw=1.15,marker=m,
                mfc="white",ms=4.3,mew=1,label=label)
    for a in (ax,bx):
        a.axhspan(.0026,.01,color="#e6f3ee",lw=0)
        a.axhline(.01,color=ink,ls=(0,(3,2)),lw=.85,label="Tolerance")
    handles,labels = ax.get_legend_handles_labels()
    fig.legend(handles,labels,ncol=3,loc="lower center",bbox_to_anchor=(.5,.018),
               columnspacing=2.1,handlelength=2.8,handletextpad=.55,frameon=False)
    finish(fig,"budgets")

if __name__=="__main__":
    draw(main())
```

</details>
