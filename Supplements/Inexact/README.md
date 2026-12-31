# Conjugate gradient steps and nonmonotone output bounds

On a family of two-dimensional systems with varying condition number, the first conjugate gradient step reduces the squared energy error to less than a third of its initial value. The width of the residual interval considered here can grow by an arbitrarily large factor in that same step.

In a separate elasticity example, three local PCG steps certify two outputs at a fixed outer iterate. We intersect the valid intervals for each fixed target and check the actual energy decrease before accepting an outer displacement update. Lean proofs cover both procedures.

[Discrete outputs](#a-bound-with-unfinished-patch-solves) · [Local iteration](#conditions-for-nested-intervals) · [Counterexample](#a-two-dimensional-counterexample) · [Outer iteration](#choice-of-the-outer-step) · [Experiments](#results-on-the-elasticity-mesh) · [Sources](#sources-and-scope) · [Reproduction](#replay-from-the-markdown)

## A bound with unfinished patch solves

### Model and data

All spaces here are finite real coordinate spaces. Write $Q_T(v)=v^T T v$. The broken stiffness $K$ is symmetric positive semidefinite and may have rigid modes. The jump matrix $B$ may have redundant rows. Assume a reference solution exists with

```math
Bu=g,\qquad Ku+B^T\lambda=f.
```

Fix a feasible field $Bw=g$, an adjoint trial $Ba=0$ and a linear output $J(u)=\ell^Tu$. The patch synthesis matrix $P$ can have a kernel. Assume a stable decomposition with $C>0$ and symmetric matrices $0\preceq W\preceq M$,

```math
\begin{gathered} Bx=0\\[7pt] \Longrightarrow\quad \exists y,\\[7pt]
Py=x,\quad Q_M(y)\le C Q_K(x). \end{gathered}
```

This is [the earlier patch hypothesis](../Acceleration/README.md#iteration-induced-by-the-patch-solves). The output proof only needs a stable representation of the error. The outer update below also requires $BP=0$.

Define the corrected output and the two **current** patch loads

```math
\begin{aligned} c&=\ell^Tw+a^T(f-Kw),\\[7pt] p&=P^T(f-Kw),\quad q=P^T(\ell-Ka). \end{aligned}
```

Choose arbitrary approximate patch responses $i,j$. Obtain residual corrections $h,l$ satisfying

```math
Wh=p-Mi,\qquad Wl=q-Mj.
```

A positive definite $W$ guarantees existence. A singular $W$ requires these compatibility equations. A diagonal $W$ makes the extra solves cheap, provided the lower comparison with $M$ has been verified. A stale load or an approximate correction with unchecked residual does not meet these hypotheses.

### Signed interval and decisions

Compute three scalars

```math
\begin{aligned}
A &=2i^Tp-Q_M(i)+Q_W(h),\\[0.7em]
H &=2j^Tq-Q_M(j)+Q_W(l),\\[0.7em]
F &=i^Tq+j^Tp-i^TMj+h^TWl.
\end{aligned}
```

Then `energy_bound`, `output_bound` and `output_decision` give

```math
\begin{gathered} Q_K(u-w)\le CA,\\[7pt] |J(u)-d|\le r,\\[7pt]
d=c+\frac{CF}{2},\\[7pt] r=\frac{C}{2}\sqrt{AH}. \end{gathered}
```

For a proposed scalar $s$ and tolerance $\varepsilon\ge0$, accept if $|s-d|+r\le\varepsilon$. Reject if $|s-d|-r>\varepsilon$. Otherwise the test is inconclusive. Equality at the rejection boundary is inconclusive unless the acceptance test succeeds. A reaction or displacement prediction is usable here only after specifying the linear functional and matching its units.

**Proof.** For $e=u-w$, take stable coordinates $Py=e$. Testing equilibrium against $e$ and $a$ cancels the constraint force and gives $y^Tp=Q_K(e)$ and $J(u)-c=y^Tq$. Expansion of the first residual equation gives the exact identity

```math
\begin{aligned} &C^2 A-4C y^Tp+4Q_M(y)\\[7pt]
&\quad=Q_{M-W}(2y-Ci)\\[7pt] &\qquad+Q_W(2y-Ci-Ch). \end{aligned}
```

The right side is nonnegative for every $y$, including $y=0$. The identity with $y$ replaced by $y/2$ gives $C^2 A\ge 2C y^Tp-Q_M(y)\ge C Q_K(e)$. Apply the original identity to the combined load $p+tq$ with response $i+tj$ and correction $h+tl$. The new cost is $A+2tF+t^2H$. Stability cancels the constant work term, so for every real $t$,

```math
2t\big(2(J(u)-c)-CF\big)\le C(A+t^2H).
```

A nonnegative quadratic has nonpositive discriminant. If $H=0$, the linear coefficient must vanish. This proves the stated bound including the degenerate case. The signed cross term moves the midpoint. Setting $Mi=p$, $Mj=q$ and both corrections to zero recovers the earlier interval exactly by `exact_recovery`.

## Conditions for nested intervals

Hold the outer fields and both loads fixed. Assume $M\preceq D W$, $D\ge1$. Refine both trials with **the same** damping $\alpha$ and refresh both corrections. Set $\eta=\alpha(2-D\alpha)\ge0$.

```math
\begin{gathered} i'=i+\alpha h,\\[7pt] j'=j+\alpha l,\\[7pt]
A'\le A-\eta Q_{M-W}(h). \end{gathered}
```

For the one-load proof write $\Delta=M-W$ and $z=h'-(1-\alpha)h$. The correction equations give $Wz=-\alpha\Delta h$. Semidefinite Cauchy and $\Delta\preceq(D-1)W$ imply $Q_W(z)\le\alpha^2(D-1)Q_\Delta(h)$, including $Q_W(z)=0$. Substitution gives `cost_decline`. If $`Mi_*=p`$, then

```math
Q_\Delta(h)=A-Q_M(i_*)+Q_M(i+h-i_*).
```

The surplus identity at $`C=2,y=i_*`$ gives $`A\ge Q_M(i_*)`$. For constant $\eta>0$, the excess over the exact local cost decays by at least the factor $1-\eta$ at each step and tends to zero (`excess_limit`).

For the signed interval apply the decrease to **all** combined loads. This is where common damping enters. Comparing quadratic coefficients by the discriminant test gives $(F'-F)^2\le (A-A')(H-H')$. The two-component Cauchy inequality then gives

```math
\begin{gathered} |F'-F|+\sqrt{A'H'}\le\sqrt{AH},\\[7pt]
|d'-d|+r'\le r. \end{gathered}
```

Thus the full interval nests. `decision_monotone` proves that a certified acceptance or rejection persists for the same candidate. The conclusion need not hold for independent Krylov steps.

## A two-dimensional counterexample

Exact line minimization alone need not give nested intervals. Consider one patch with no active jump constraint. For $m\ge2$ put

```math
\begin{gathered}K=M=\mathrm{diag}(2,m^2),\quad W=P=I,\\[0.7em]
B=0,\quad g=0,\quad C=1,\\[0.7em]
p=q=f=\ell=(m,1)^T,\quad w=a=0.\end{gathered}
```

This is the identity stable decomposition. Both $M$ and $M-I$ are positive definite. The exact solution is $`x_*=(m/2,1/m^2)^T`$. Both local trials are $`tp`$ and the corrections are $`p-tMp`$. Consequently $`A=H=F`$. The general output theorem applies, and `signed_endpoints` identifies the interval as $`[0,A(t)]`$ containing $`p^Tx_*`$.

Let $`E(t)=Q_M(x_*-tp)`$. With identity preconditioning, the first CG step from zero is

```math
\begin{aligned} t_*&=\frac{p^Tp}{p^TMp}=\frac{m^2+1}{3m^2},\\[7pt]
E(t)-E(t_*)&=3m^2(t-t_*)^2. \end{aligned}
```

In particular $`t_*`$ minimizes the error over the whole line. The residual correction gives

```math
\begin{aligned} A(t)&=2t(m^2+1)-3m^2t^2\\[7pt] &\quad+m^2(1-2t)^2+(1-m^2t)^2. \end{aligned}
```

Direct substitution in `price_ratio` and `energy_ratio` yields

```math
\begin{gathered} \frac{E(t_*)}{E(0)}=\frac{(m^2-2)^2}{3(m^4+2)}<\frac13,\\[7pt]
\frac{A(t_*)}{A(0)}=\frac{m^4-m^2+7}{9m^2}. \end{gathered}
```

**Quantifiers matter.** For every real $R\ge1$, `separation` supplies $m\ge2$ for which the first ratio is below $1/3$ and the second exceeds $R$. One sufficient choice is $m=72R$. For $m=64$ the width grows by approximately $455$ times. The growing condition number $m^2/2$ is essential to this construction. This is a counterexample to monotonicity of this particular certificate. It supplies no such claim for a fixed condition number, all CG estimators, or general Schwarz convergence.

### A safeguard for arbitrary inner histories

Maintain the intersection of all certified intervals for **the same scalar truth** $x$. Start with the first endpoints, then update

```math
\begin{gathered} L_{n+1}=\max(L_n,d_{n+1}-r_{n+1}),\\[7pt]
U_{n+1}=\min(U_n,d_{n+1}+r_{n+1}). \end{gathered}
```

By induction, membership equals membership in every interval so far (`running_iff`). Each update can only tighten the endpoints (`running_tightens`). If every interval contains $x$, their intersection contains $x$. For any fixed prediction $s$, accept when $[L_n,U_n]\subseteq[s-\varepsilon,s+\varepsilon]$, reject when the closed intervals are disjoint, and otherwise continue (`running_decision`). There is no assumption of monotone raw bounds. Reset the intersection when the target changes. An empty intersection signals a failed premise or numerical error.

## Choice of the outer step

Assume $BP=0$, $Bw=g$, and $P^TKP\preceq L W$. Use $p=P^T(f-Kw)$ at the current outer state and let $v$ be **any** proposed patch increment. With $E(w)=Q_K(u-w)$, expansion and equilibrium give

```math
\begin{aligned} \delta(v)&=2v^Tp-Q_K(Pv),\\[7pt]
E(w+Pv)&=E(w)-\delta(v). \end{aligned}
```

All terms in the measured drop are computable without $u$. Let $Wy=p$. For $0<\theta\le1$ choose $\beta$ with $\theta C\le\beta(2-L\beta)$. A zero local trial gives $E(w)\le C Q_W(y)$, hence

```math
\delta(\beta y)\ge\beta(2-L\beta)Q_W(y)\ge\theta E(w).
```

**Threshold rule.** If $\delta(v)\ge\theta CA$, take $v$. Otherwise take $\beta y$. Both branches preserve feasibility and contract $E$ by a factor at most $1-\theta$. The fallback can be smaller than the acceptance threshold and still have the guaranteed decrease. `guarded_limit` applies to every history satisfying the load, correction, backup and step equations.

**Line comparison.** For positive definite $W$ set $y=W^{-1}p$. Compare the proposal with the best multiple of $y$ and keep the larger measured drop, resolving ties in favor of the proposal. For $Q_K(Py)>0$ the reference multiple is $(y^Tp)/Q_K(Py)$. For zero curvature the work must vanish, since the drop on the whole line is bounded by $E(w)$. The code then returns the zero update via Lean's total division. In either case the selected drop dominates $\delta(\beta y)$. The implementation needs no $C,L,\theta$ or local trial $i$. The comparison assumptions enter the lower bound on the drop.

The explicit recursion `trajectory` accepts any proposal function of the step index and current state. By induction and geometric decay, `comparison_limit` gives

```math
\begin{gathered} Bw_n=g,\\[7pt] E(w_n)\le(1-\theta)^n E(w_0),\\[7pt] E(w_n)\longrightarrow0. \end{gathered}
```

These are squared energy estimates. Recovering displacement convergence requires control of the kernel on the feasible error space. Both policies require fresh true work and stiffness products. A learned proposer could supply $v$ after a feasible lift. The example uses deterministic proposals and makes no inference about training, runtime savings, or the accuracy of a neural operator.

## Results on the elasticity mesh

We reuse the [plane strain assembly](../Equilibration/README.md) and [projected interface states](../Acceleration/README.md#layered-mesh-results). The strip $[0,3]\times[0,2]$ has a left clamp, right traction $(1,1/3)$ and twelve linear triangles. Across the three unit strips the Lamé pairs have $\lambda=\mu$ equal to $1,50,2$. There are 18 free assembled coordinates and 30 broken coordinates. The monitored outputs are vertical displacement at $(3,1)$ and the constant $\sigma_{xx}$ on the triangle with vertices $(2,0),(3,0),(3,1)$. Each uses a separate absolute tolerance of $0.01$ in its own model units.

### Constants checked on this mesh

Let $R$ copy shared coordinates and $K_g=R^TKR$. The columns of $U,V$ select global node columns $(1,2)$ and $(2,3)$. Use $P=R[U,V]$ and $M=\mathrm{diag}(U^TK_gU,V^TK_gV)$. The split $S$ assigns the common column to the first patch. The script verifies $PS=R$, $BP=0$, spanning by rank, and the following bounds by exact matrix identities and rational LDL factorizations.

```math
\begin{gathered}S^TMS\preceq 32K_g,\\[6pt] W=\frac{\mathrm{diag}(M)}{256},
\\[0.95em] W\preceq M\preceq 1024W,\\[6pt] P^TKP\preceq2M\preceq2048W.\end{gathered}
```

Here $\mathrm{diag}(M)$ retains only the diagonal. Flipping the second block's sign transforms $P^TKP$ into $2M-P^TKP$. The element strain formula with positive moduli gives $K\succeq0$. The chosen constants are sufficient. This small dense verification uses a global comparison and makes no assertion about affordable bounds on other meshes.

### At fixed outer step four

Run the forward and matching adjoint projected conjugate direction solves to step four. Freeze their feasible fields. Start the two 12-coordinate patch solves for each load from zero. Compare Jacobi-preconditioned CG run independently on the blocks with the simultaneous update $\alpha=1/1024$. The candidate is $\ell^Tw$. Both local methods use the same corrected interval. For an exactly solved patch the correction vanishes.

<p align="center"><a href="stopping.svg"><picture><source media="(max-width: 680px)" srcset="stopping-mobile.svg"><img src="stopping.svg" width="1080" alt="Local PCG and common damping against the tolerance for both outputs"></picture></a></p><p><strong>Fig. 1.</strong> Track each output against its tolerance as the number of local iterations and the common damping change. <a href="../../docs/FIGURES.md#supplementary-plots">Figure scripts</a></p>

| Quantity at outer step 4 | Vertical displacement | Element stress |
|---|---:|---:|
| Observed absolute error against global FE | 0.000396751 | 0.0000995998 |
| Upper bound at local step 0 | 2.14147 | 2.08657 |
| Upper bound at PCG step 2 | 0.0235132 | 0.0128792 |
| Upper bound at PCG step 3 | 0.0072565 | 0.0046707 |
| Upper bound with exact patch solves | 0.00578286 | 0.00347786 |
| First PCG acceptance | 3 | 3 |
| First common damping acceptance | 11 | 7 |
| First PCG rejection after adding 0.05 to the prediction | 2 | 2 |

Each step counts local iterations **per patch and per load**. With the outer fields fixed, the observed output error stays the same. Only the evidence used to certify it changes. The end-of-run reference at step 12 follows from exact arithmetic in this example. Iteration counts do not measure elapsed time.

Across outer steps 0 through 6, two outputs and 13 local states give 182 PCG intervals. Each contains the global FE result. Of the 168 consecutive comparisons at fixed outer state, **23 fail inclusion**. For example, the displacement error bound at outer step four rises from about $0.005886$ to $0.005925$ between local steps six and seven. For both outputs at outer step four the script checks all 24 successive common-damping inclusions and the cost contraction against the exact local cost.

To avoid rounding in these checks, write $d_F=(F-F')^2$ and $z=AH-A'H'-d_F$. Inclusion is equivalent to $z\ge0$ and $z^2\ge4d_FA'H'$ for fixed $c$ and fixed positive $C$. The scalar decisions use exact squared comparisons too. Floating-point values are for tables and plotting.

**Negative control.** With $w=a=i=j=0$, substituting unfinished trials into the formula for exact solves gives the spurious interval $[0,0]$. It would accept the zero displacement prediction. The assembled reference is about $1.738298$. Keeping the residual corrections gives an inconclusive verdict. No containment theorem is applied to the invalid formula.

### Deliberately poor outer updates

<p align="center"><a href="comparison.svg"><picture><source media="(max-width: 680px)" srcset="comparison-mobile.svg"><img src="comparison.svg" width="1080" alt="Two-dimensional CG ratios and relative squared energy errors for two guarded histories"></picture></a></p>

**Fig. 2.** The left panel varies $m$ in the analytic family. The right panel starts at zero on the mesh, with $L=2048$, $\beta=1/L$ and $\theta=1/(32L)$. The threshold rule uses two local PCG steps to estimate $A$. The comparison rule uses the exact line minimizer. For the adverse proposals we reverse the line step, supply zero or triple the line step. The other proposals target feasible fields from projected interface steps 2, 3 and 5 via $S(R^TR)^{-1}R^T$. The loads and line steps are recomputed for each history. The energy error in (b) is squared and relative to the initial squared error.

| Update | Proposed move | Threshold choice | Relative energy | Line comparison choice | Relative energy |
|---:|---|---|---:|---|---:|
| 1 | Reverse | Backup | 0.969918 | Backup | 0.820237 |
| 2 | Target state 2 | Proposal | 0.00393003 | Proposal | 0.00393003 |
| 3 | Zero | Backup | 0.00174270 | Backup | 0.000921969 |
| 4 | Target state 3 | Proposal | 0.000379102 | Backup | 0.000308207 |
| 5 | Triple | Backup | 0.000158415 | Backup | 0.000134297 |
| 6 | Target state 5 | Proposal | 0.00000112489 | Proposal | 0.00000112489 |

The relative quantity is $Q_K(u-w_n)/Q_K(u-w_0)$. At update four the threshold policy accepts a useful target, while the line policy obtains more decrease from its own backup. Their incoming states differ. The two policies finish at the same supplied target. The global solution only validates the decisions and energy identities. No network is trained or queried here.

## Proof dependencies

These are excerpts. Each arrow runs from a result to a declaration used directly in its Lean proof body. The replay also checks references between modules. Historical connections are recorded separately below.

### Inexact graph

<p id="chapter-route-10" align="center"><a href="../../Visualization/routes/chapter-route-10.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-10-mobile.svg"><img src="../../Visualization/routes/chapter-route-10.svg" width="1080" alt="Error estimates for inexact output solves"></picture></a></p><p><strong>Fig. A1.</strong> Error estimates for inexact output solves. In the narrow layout, identical labels across panels refer to the same node.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    output_decision --> output_bound --> majorant_goal --> majorize --> surplus
    majorant_goal --> polarization
    majorant_goal --> scalar_bound
    energy_bound --> stable_upper --> majorize
    nested_interval --> nested_pair --> nested_scalar --> scalar_bound
    nested_pair --> monotone_cost --> cost_decline --> remainder_bound
    excess_limit --> excess_contract --> cost_decline
```</pre></details>

### Guarded graph

<p id="chapter-route-11" align="center"><a href="../../Visualization/routes/chapter-route-11.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-11-mobile.svg"><img src="../../Visualization/routes/chapter-route-11.svg" width="1080" alt="Acceptance and fallback corrections"></picture></a></p><p><strong>Fig. A2.</strong> Acceptance and fallback corrections.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    guarded_limit --> guarded_step --> safe_trial --> certified_step
    guarded_step --> safe_backup --> certified_step --> measured_drop --> work
    comparison_limit --> safe_backup --> backup_progress
    comparison_limit --> preferred
    comparison_limit --> best_line --> drop_minorant --> measured_drop
```</pre></details>

### Krylov graph

<p id="chapter-route-12" align="center"><a href="../../Visualization/routes/chapter-route-12.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-12-mobile.svg"><img src="../../Visualization/routes/chapter-route-12.svg" width="1080" alt="Krylov improvement and its cost"></picture></a></p><p><strong>Fig. A3.</strong> Krylov improvement and its cost. In the narrow layout, identical labels across panels refer to the same node.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    separation --> unbounded --> growth --> price_formula
    unbounded --> first_cg
    separation --> energy_ratio --> cg_improvement --> model
    price_ratio --> price_formula
    signed_endpoints --> model
    running_decision --> running_iff
```</pre></details>

## Sources and scope

| Publication and locator | Connection to this chapter |
|---|---|
| Hestenes and Stiefel (1952), [Methods of Conjugate Gradients for Solving Linear Systems, §3, discussion after (3:5)](https://nvlpubs.nist.gov/nistpubs/jres/049/jresv49n6p409_a1b.pdf) | The original paper distinguishes the decreasing energy error from possible growth of the squared residual. The family proved here concerns the full width of one corrected output interval. |
| Xu (1992), [Iterative Methods by Space Decomposition and Subspace Correction](https://doi.org/10.1137/1034116), [§4.1 and project source notes](../../docs/LiteratureSurvey.md) | Subspace correction and stability of the decomposition motivate the patch assumptions. We use the particular finite split in `Patches.Stable`. |
| Rey, Gosselet and Rey (2015), [Strict bounding of quantities of interest in computations based on domain decomposition, Property 2, (21)](https://arxiv.org/pdf/1502.02887#page=10) | A forward and adjoint pair with a corrected output motivates the signed estimate. The finite matrix surplus argument here has its own hypotheses. |
| Meurant (2019, online), [On prescribing the convergence behavior of the conjugate gradient algorithm, abstract and §1](https://doi.org/10.1007/s11075-019-00851-2) | Prescribed convergence histories put the CG example in context. Our two-coordinate proof uses direct substitution. |
| Dolejší and Tichý (2020 preprint), [On efficient numerical solution of linear algebraic systems arising in goal-oriented error estimates, (32)](https://arxiv.org/pdf/2001.01929#page=9) | Their split separates discretization and algebraic output errors. This chapter bounds only error against the fixed finite element solution. |
| Meurant and Tichý (2022 preprint), [The behaviour of the Gauss–Radau upper bound of the error norm in CG](https://arxiv.org/abs/2209.14601) | A separate class of upper estimates with spectral input. The counterexample here tests the particular residual correction $Q_W(h)$ and makes no assertion about Gauss–Radau. |

The surplus identity, signed interval, common-damping proof, two-dimensional family and guarded recursions are derivations in this repository. Literature links give context and antecedents. No priority claim is made. In particular, rising CG residuals are classical. The diagrams track formal dependencies only.

**Limits and next questions.** The proofs use exact real arithmetic. The rational tests validate a finite example and do not formalize the mesh generator. For production decisions one would need certified tolerances on the residual correction equations, roundoff enclosures for the work, and scalable ways to estimate comparison constants. A next test is to bound the effect of approximate $W$ solves and inexact interface reactions before using predictions in a hybrid solver.

## Replay from the Markdown

From the repository root, save the following block as `check18_full.py`. Use the pinned Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run Python without optimization.

```sh
lake build DDM.Assembly
lake env python check18_full.py
```

The script extracts sources from four chapters into a fresh temporary directory, preserving code as UTF-8 with LF endings. This is an explicit supplemental check. The standard library build alone leaves these Markdown modules unchecked. For each module the replay compiles with `-DautoImplicit=false -DwarningAsError=true`, runs `leanchecker -v`, adapts [the project audit](../../Verification/Scripts/Audit.lean) and runs `#print axioms` on every named declaration. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. The source and sorted edge SHA-256 digests below fix the checked versions.

| Module | Named theorems | Named declarations | With generated declarations | Direct project edges |
|---|---:|---:|---:|---:|
| [Substructures](../Schur/README.md#substructures-source) | 74 | 115 | 210 | 1,065 |
| [Equilibration](../Equilibration/README.md#lean-source) | 82 | 102 | 118 | 407 |
| [Directions](../Acceleration/README.md#directions-graph) | 40 | 53 | 79 | 507 |
| [Outputs](../Acceleration/README.md#outputs-graph) | 18 | 22 | 26 | 111 |
| [Patches](../Acceleration/README.md#patches-graph) | 16 | 20 | 25 | 108 |
| InexactPatch | 32 | 37 | 46 | 203 |
| GuardedSchwarz | 15 | 20 | 23 | 113 |
| KrylovCheck | 18 | 26 | 38 | 164 |
| **This replay** | **295** | **395** | **565** | **2,678** |

The last three modules add 65 named theorems and 480 direct project edges. `dependency_graph.json` in the printed artifacts directory includes 14 targets outside these eight modules. Direct edges are deduplicated references from declaration types or values to project declarations, including compiler-generated declarations. Mathlib references are excluded from that count. Each arrow in the diagrams is separately checked against the proof body. These totals belong to this replay and overlap earlier chapters.

In the printed artifacts directory, run `python figures.py`. The script calls `inexact.py`, which imports the earlier `goals.py` and `examples.py`. Each pair of verdicts gives the original prediction followed by the $+0.05$ control. `A` means accepted, `R` rejected and `?` inconclusive. The tested environment used Python 3.13.9, SymPy 1.14.0, NumPy 2.3.5 and Matplotlib 3.10.6. Both SVG files and 600 dpi PNG versions were reproduced byte for byte on that environment. Fonts and rendering libraries can affect the figure bytes elsewhere.

<details>
<summary>Replay and extract the eight proof graphs</summary>

```python check18_full.py
from pathlib import Path
import hashlib, json, os, re, subprocess, tempfile

if not __debug__:
    raise SystemExit("Use Python without -O")
root = Path.cwd()
main = (root/"docs/Proofs.md").read_text(encoding="utf8")
chapter = (root/"Supplements/Equilibration/README.md").read_text(encoding="utf8")
extra = (root/"Supplements/Acceleration/README.md").read_text(encoding="utf8")
addition = (root/"Supplements/Inexact/README.md").read_text(encoding="utf8")
parent = (root/"Supplements/Schur/README.md").read_text(encoding="utf8")
out = Path(tempfile.mkdtemp(prefix="ddm-patches-"))
print("Artifacts", out, flush=True)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)]+paths)
os.chdir(out)
template = (root/"Verification/Scripts/Audit.lean").read_text(encoding="utf8").split("#print axioms")[0]
def run(*args):
    subprocess.run(args,check=True)
graph = {}
def audit(module,ns,diagram,sha,counts,edge_sha):
    parts = re.findall(r"^```lean4 "+module+r"\n(.*?)^```$",parent if module=="Substructures" else chapter if module=="Equilibration" else extra if module in ("Directions","Outputs","Patches") else addition,re.S|re.M)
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
edges = sorted((n,a) for n,r in graph.items() for a in set(r["typeRefs"]+r["bodyRefs"])
               if a in graph or a.startswith(("DDM.","FEMNO.")))
for u,v in [("Directions.solve_from_guess","Equilibration.rebalance"),
            ("Output.goal_circle","Equilibration.center_sphere"),
            ("Patches.patch_decision","Output.accept"),
            ("InexactPatch.output_decision","Output.reject"),
            ("GuardedSchwarz.safe_trial","InexactPatch.energy_bound"),
            ("KrylovCheck.signed_endpoints","InexactPatch.output_bound")]:
    assert "DDM."+v in graph["DDM."+u]["bodyRefs"],(u,v)
report = {"declarations":list(graph.values()),"edges":edges,
          "external":sorted(set(b for a,b in edges if b not in graph))}
Path("dependency_graph.json").write_text(json.dumps(report,ensure_ascii=False),encoding="utf8")
print(len(graph),"declarations,",len(edges),"project edges,",len(report["external"]),"external targets")
for fname in ["examples.py","goals.py","inexact.py","figures.py"]:
    parts = re.findall(r"^```python "+re.escape(fname)+r"\n(.*?)^```$",
                       chapter if fname=="examples.py" else extra if fname=="goals.py" else addition,re.S|re.M)
    assert len(parts)==1
    Path(fname).write_bytes(parts[0].encode())
print("Replay complete. Run python figures.py in the artifacts directory.")
```

</details>

## Lean sources

<details>
<summary>InexactPatch.lean</summary>

```lean4 InexactPatch
module
public import Patches

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Substructure DDM.Equilibration
open DDM.Output
open scoped Classical
open DDM.Patches
namespace DDM.InexactPatch

variable {V J R : Type} [Fintype V] [Fintype J] [Fintype R]
variable {B : Matrix J V ℝ} {K : Matrix V V ℝ} {Z : Matrix V R ℝ}
variable {u v w x z y f : V → ℝ} {g μ ν d : J → ℝ}

variable {a b L r t : V → ℝ} {C : ℝ}

variable {I : Type} [Fintype I]
variable {P : Matrix V I ℝ} {M : Matrix I I ℝ} {i j k : I → ℝ}

variable {W : Matrix I I ℝ} {p q h l v' : I → ℝ}


def Residual (M W : Matrix I I ℝ) (p i h : I → ℝ) : Prop :=
  M *ᵥ i + W *ᵥ h = p

def cost (M W : Matrix I I ℝ) (p i h : I → ℝ) : ℝ :=
  2*(i ⬝ᵥ p) - Q M i + Q W h

def mixed (M W : Matrix I I ℝ) (p q i j h l : I → ℝ) : ℝ :=
  i ⬝ᵥ q + j ⬝ᵥ p - i ⬝ᵥ (M *ᵥ j) + h ⬝ᵥ (W *ᵥ l)

theorem residual_iff :
    Residual M W p i h ↔ W *ᵥ h = p - M *ᵥ i := by
  rw [Residual,add_comm,eq_sub_iff_add_eq]

theorem difference (M W : Matrix I I ℝ) (x : I → ℝ) :
    Q (M-W) x = Q M x - Q W x := by rw [Q,sub_mulVec,dotProduct_sub]; rfl

theorem surplus (hm : M.PosSemidef) (hw : W.PosSemidef)
    (hi : Residual M W p i h) (k : I → ℝ) (C : ℝ) :
    C^2 * cost M W p i h - 4*C*(k ⬝ᵥ p) + 4*Q M k =
    Q (M-W) ((2:ℝ) • k-C • i) + Q W ((2:ℝ) • k-C • i-C • h) := by
  rw [difference,q_sub hw _ (C • h)]
  unfold Residual at hi
  rw [q_sub hm,q_smul (x := k),q_smul (x := i),q_smul (x := h), cost,← hi]
  simp only [sub_dotProduct,smul_dotProduct,dotProduct_add,mulVec_smul,
    dotProduct_smul,smul_eq_mul]
  unfold Q
  ring

theorem majorize (hm : M.PosSemidef) (hw : W.PosSemidef)
    (hlo : (M-W).PosSemidef) (hi : Residual M W p i h) (k : I → ℝ) (C : ℝ) :
    4*C*(k ⬝ᵥ p) ≤ C^2 * cost M W p i h + 4*Q M k := by
  have hh := surplus hm hw hi k C
  have he := add_nonneg (nonneg hlo ((2:ℝ) • k-C • i))
    (nonneg hw ((2:ℝ) • k-C • i-C • h))
  linarith only [hh,he]

theorem cost_nonneg (hm : M.PosSemidef) (hw : W.PosSemidef)
    (hlo : (M-W).PosSemidef) (hi : Residual M W p i h) :
    0 ≤ cost M W p i h := by
  have ht := majorize hm hw hlo hi 0 1
  simpa [Q] using ht

theorem exact_cost (hi : M *ᵥ i = p) (W : Matrix I I ℝ) :
    cost M W p i 0 = Q M i := by
  rw [cost,← hi,Q,Q,zero_dotProduct]
  ring

theorem correction_exists (hw : W.PosDef) (M : Matrix I I ℝ) (p i : I → ℝ) :
    ∃ h, Residual M W p i h := by
  refine ⟨W⁻¹ *ᵥ (p-M *ᵥ i),?_⟩
  rw [residual_iff,mulVec_mulVec,W.mul_nonsing_inv (W.isUnit_iff_isUnit_det.mp hw.isUnit),
    one_mulVec]

theorem combine (hi : Residual M W p i h) (hj : Residual M W q j l) (s : ℝ) :
    Residual M W (p+s • q) (i+s • j) (h+s • l) := by
  unfold Residual at *
  rw [← hi,← hj,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,smul_add]
  abel

theorem polarization (hm : M.PosSemidef) (hw : W.PosSemidef)
    (p q i j h l : I → ℝ) (s : ℝ) :
    cost M W (p+s • q) (i+s • j) (h+s • l) =
      cost M W p i h + 2*s*mixed M W p q i j h l + s^2*cost M W q j l := by
  simp only [cost,mixed,q_add hm,q_add hw,q_smul,mulVec_smul,add_dotProduct,
    dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem scalar_bound {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : ∀ s : ℝ, 2*s*x ≤ a+s^2*b) : x^2 ≤ a*b := by
  rcases hb.eq_or_lt with he|he
  · by_cases hx : x = 0
    · rw [hx]
      simpa using mul_nonneg ha hb
    have h := ht ((a+1)/(2*x))
    rw [← he,mul_zero,add_zero] at h
    have h1 : 2*((a+1)/(2*x))*x = a+1 := by field_simp
    linarith only [h,h1]
  · have h := ht (x/b)
    field_simp at h
    linarith only [h]

theorem majorant_goal (hm : M.PosSemidef) (hw : W.PosSemidef)
    (hlo : (M-W).PosSemidef) (hi : Residual M W p i h) (hj : Residual M W q j l)
    (hc : 0 < C) (hy : Q M k ≤ C*(k ⬝ᵥ p)) :
    |2*(k ⬝ᵥ q) - C*mixed M W p q i j h l| ≤
      C*√(cost M W p i h * cost M W q j l) := by
  have hp := cost_nonneg hm hw hlo hi
  have hq := cost_nonneg hm hw hlo hj
  apply abs_le_of_sq_le_sq _ (mul_nonneg hc.le (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hp hq),sq C,
    show C*C*(cost M W p i h * cost M W q j l) =
      C*cost M W p i h * (C*cost M W q j l) by ring]
  apply scalar_bound (mul_nonneg hc.le hp) (mul_nonneg hc.le hq)
  intro s
  have hz := majorize hm hw hlo (combine hi hj s) k C
  rw [polarization hm hw,dotProduct_add,dotProduct_smul,smul_eq_mul] at hz
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [hz,hy]

theorem stable_upper (hm : M.PosSemidef) (hw : W.PosSemidef)
    (hlo : (M-W).PosSemidef) (hi : Residual M W p i h)
    (hc : 0 < C) (hy : Q M k ≤ C*(k ⬝ᵥ p)) :
    k ⬝ᵥ p ≤ C*cost M W p i h := by
  have hx := majorize hm hw hlo hi k (2*C)
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [hx,hy]

theorem stability_work (hu : Solution K B f g u) (hw : B *ᵥ w = g)
    (he : P *ᵥ k = u-w) :
    k ⬝ᵥ (Pᴴ *ᵥ (f-K *ᵥ w)) = Q K (u-w) := by
  obtain ⟨hb,μ,hm⟩ := hu
  rw [scatter,he,Q,mulVec_sub,dotProduct_sub,dotProduct_sub,tested hm,
    mulVec_sub,hb,hw,sub_self,zero_dotProduct,sub_zero]

theorem energy_bound (hm : M.PosSemidef) (hw : W.PosSemidef)
    (hlo : (M-W).PosSemidef) (hu : Solution K B f g u) (hb : B *ᵥ w = g)
    (hs : Stable K B P M C) (hc : 0 < C)
    (hi : Residual M W (Pᴴ *ᵥ (f-K *ᵥ w)) i h) :
    Q K (u-w) ≤ C*cost M W (Pᴴ *ᵥ (f-K *ᵥ w)) i h := by
  obtain ⟨k,he,hk⟩ := hs (u-w) (by rw [mulVec_sub,hu.1,hb,sub_self])
  rw [← stability_work hu hb he] at hk ⊢
  exact stable_upper hm hw hlo hi hc hk

def center (K : Matrix V V ℝ) (f L w a : V → ℝ) (M W : Matrix I I ℝ)
    (p q i j h l : I → ℝ) (C : ℝ) :=
  corrected K f L w a + C*mixed M W p q i j h l/2

def halfWidth (M W : Matrix I I ℝ) (p q i j h l : I → ℝ) (C : ℝ) :=
  C*√(cost M W p i h * cost M W q j l)/2

theorem output_bound (hk : K.PosSemidef) (hm : M.PosSemidef) (hw : W.PosSemidef)
    (hlo : (M-W).PosSemidef) (hu : Solution K B f g u) (hb : B *ᵥ w = g) (ha : B *ᵥ a = 0)
    (hs : Stable K B P M C) (hc : 0 < C)
    (hp : Pᴴ *ᵥ (f-K *ᵥ w) = p) (hq : Pᴴ *ᵥ (L-K *ᵥ a) = q)
    (hi : Residual M W p i h) (hj : Residual M W q j l) :
    |L ⬝ᵥ u - center K f L w a M W p q i j h l C| ≤ halfWidth M W p q i j h l C := by
  obtain ⟨k,he,hy⟩ := hs (u-w) (by rw [mulVec_sub,hu.1,hb,sub_self])
  rw [← stability_work hu hb he,hp] at hy
  have hpair : k ⬝ᵥ q = L ⬝ᵥ u - corrected K f L w a := by
    rw [← hq,scatter,he,correction_identity hk hu ha]
  have ht := majorant_goal hm hw hlo hi hj hc hy
  rw [hpair,abs_le] at ht
  rw [center,halfWidth,abs_le]
  constructor <;> linarith only [ht.1,ht.2]

theorem output_decision (hk : K.PosSemidef) (hm : M.PosSemidef) (hw : W.PosSemidef)
    (hlo : (M-W).PosSemidef) (hu : Solution K B f g u) (hb : B *ᵥ w = g) (ha : B *ᵥ a = 0)
    (hs : Stable K B P M C) (hc : 0 < C)
    (hp : Pᴴ *ᵥ (f-K *ᵥ w) = p) (hq : Pᴴ *ᵥ (L-K *ᵥ a) = q)
    (hi : Residual M W p i h) (hj : Residual M W q j l) (s tol : ℝ) :
    let d := |s-center K f L w a M W p q i j h l C|
    let r := halfWidth M W p q i j h l C
    (d+r ≤ tol → |s-L ⬝ᵥ u| ≤ tol) ∧ (tol < d-r → tol < |s-L ⬝ᵥ u|) := by
  have ht := output_bound hk hm hw hlo hu hb ha hs hc hp hq hi hj
  exact ⟨accept ht,reject ht⟩

variable {r' s' t' : I → ℝ} {D α : ℝ}

theorem residual_remainder (hi : Residual M W p i h)
    (hi' : Residual M W p (i+α • h) r') :
    W *ᵥ (r'-(1-α) • h) = (-α) • ((M-W) *ᵥ h) := by
  have he := (residual_iff.mp hi')
  rw [← show M *ᵥ i+W *ᵥ h=p from hi,mulVec_add,mulVec_smul] at he
  rw [mulVec_sub,mulVec_smul,he,sub_mulVec,smul_sub,sub_smul,one_smul,neg_smul,neg_smul]
  abel

theorem remainder_bound (hm : (M-W).PosSemidef) (hw : W.PosSemidef)
    (hd : 1 ≤ D) (hup : ∀ v, Q M v ≤ D*Q W v) (he : W *ᵥ r' = (-α) • ((M-W) *ᵥ h)) :
    Q W r' ≤ α^2*(D-1)*Q (M-W) h := by
  have ht : Q (M-W) r' ≤ (D-1)*Q W r' := by
    rw [difference]
    linarith only [hup r']
  have hu := (q_cauchy hm r' h).trans (mul_le_mul_of_nonneg_right ht (nonneg hm h))
  have hx : Q W r' = (-α)*(r' ⬝ᵥ ((M-W) *ᵥ h)) := by
    rw [Q,he,dotProduct_smul,smul_eq_mul]
  have hs : (Q W r')^2 ≤ α^2*((D-1)*Q W r'*Q (M-W) h) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (sq_nonneg α))
    rw [hx,mul_pow,neg_sq]
  rcases (nonneg hw r').eq_or_lt with h0|hp
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hd)) (nonneg hm h)
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hs]

theorem cost_update (hm : M.PosSemidef) (hw : W.PosSemidef)
    (hi : Residual M W p i h) (hi' : Residual M W p (i+α • h) r') :
    cost M W p (i+α • h) r' =
      cost M W p i h - α*(2-α)*Q (M-W) h + Q W (r'-(1-α) • h) := by
  have ht : h ⬝ᵥ (W *ᵥ r') = Q W h - α*Q M h := by
    have he := residual_iff.mp hi'
    rw [← show M *ᵥ i+W *ᵥ h=p from hi,mulVec_add,mulVec_smul] at he
    rw [he,dotProduct_sub,dotProduct_add,dotProduct_add,dotProduct_smul,smul_eq_mul]
    unfold Q
    ring
  rw [cost,cost,difference,q_add hm,q_smul,q_sub hw,q_smul,
    mulVec_smul,mulVec_smul,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    symmetric_work hw r' h,ht,add_dotProduct,smul_dotProduct,smul_eq_mul,
    ← show M *ᵥ i+W *ᵥ h=p from hi,dotProduct_add h,symmetric_work hm h i]
  unfold Q
  ring

theorem cost_decline (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hd : 1 ≤ D) (hup : ∀ v, Q M v ≤ D*Q W v)
    (hi : Residual M W p i h) (hi' : Residual M W p (i+α • h) r') :
    cost M W p (i+α • h) r' ≤ cost M W p i h - α*(2-D*α)*Q (M-W) h := by
  rw [cost_update hm hw hi hi']
  linarith only [remainder_bound hlo hw hd hup (residual_remainder hi hi')]

theorem exact_lower (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hi : Residual M W p i h) (hx : M *ᵥ k = p) : Q M k ≤ cost M W p i h := by
  have hd := majorize hm hw hlo hi k 2
  rw [show k ⬝ᵥ p = Q M k by rw [Q,hx]] at hd
  linarith only [hd]

theorem excess_split (hm : M.PosSemidef) (hi : Residual M W p i h) (hx : M *ᵥ k = p) :
    Q (M-W) h = cost M W p i h - Q M k + Q M (i+h-k) := by
  rw [difference,cost,q_sub hm,q_add hm,hx,add_dotProduct,
    ← show M *ᵥ i + W *ᵥ h = p from hi,dotProduct_add h,symmetric_work hm h i]
  unfold Q
  ring

theorem excess_contract (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hd : 1 ≤ D) (hup : ∀ v, Q M v ≤ D*Q W v) (ha : 0 ≤ α*(2-D*α))
    (hi : Residual M W p i h) (hi' : Residual M W p (i+α • h) r') (hx : M *ᵥ k = p) :
    cost M W p (i+α • h) r' - Q M k ≤ (1-α*(2-D*α))*(cost M W p i h-Q M k) := by
  have ht := cost_decline hm hw hlo hd hup hi hi'
  rw [excess_split hm hi hx] at ht
  linarith only [ht,mul_nonneg ha (nonneg hm (i+h-k))]

open Filter Topology

theorem excess_limit (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hd : 1 ≤ D) (hup : ∀ v, Q M v ≤ D*Q W v) (ha : 0 < α*(2-D*α))
    (hx : M *ᵥ k = p) (X H : ℕ → I → ℝ)
    (hi : ∀ n, Residual M W p (X n) (H n)) (step : ∀ n, X (n+1) = X n+α • H n) :
    let E := fun n => cost M W p (X n) (H n) - Q M k
    (∀ n, E n ≤ (1-α*(2-D*α))^n * E 0) ∧ Tendsto E atTop (𝓝 0) := by
  let E := fun n => cost M W p (X n) (H n) - Q M k
  have hq : 0 ≤ 1-α*(2-D*α) := by
    linarith only [sq_nonneg (1-α),mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg α)]
  have hlt := sub_lt_self (1:ℝ) ha
  have he (n : ℕ) : 0 ≤ E n := sub_nonneg.mpr (exact_lower hm hw hlo (hi n) hx)
  have hr (n : ℕ) : E (n+1) ≤ (1-α*(2-D*α))*E n := by
    have ht := hi (n+1)
    rw [step] at ht
    dsimp [E]
    rw [step]
    exact excess_contract hm hw hlo hd hup ha.le (hi n) ht hx
  refine ⟨?_,DDM.Error.exact_limit hq hlt he hr⟩
  intro n
  have h := DDM.Error.tube hq hlt (e := E) (ε := 0) (by simpa using hr) n
  simpa only [zero_div,zero_mul,add_zero] using h

theorem root_sum {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √(a*b) + √(c*d) ≤ √((a+c)*(b+d)) := by
  have h0 := mul_nonneg (add_nonneg ha hc) (add_nonneg hb hd)
  have h1 : (√a*√d)^2 = a*d := by rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hd]
  have h2 : (√c*√b)^2 = c*b := by rw [mul_pow,Real.sq_sqrt hc,Real.sq_sqrt hb]
  have hm : √(a*b)*√(c*d) = √a*√d*(√c*√b) := by rw [Real.sqrt_mul ha,Real.sqrt_mul hc]; ring
  apply le_trans (le_abs_self _)
  apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [add_sq,Real.sq_sqrt (mul_nonneg ha hb),Real.sq_sqrt (mul_nonneg hc hd),
    Real.sq_sqrt h0,mul_assoc,hm]
  have ht := sq_nonneg (√a*√d-√c*√b)
  rw [sub_sq,h1,h2] at ht
  linarith only [ht]

theorem nested_scalar {A H F a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a ≤ A) (hB : b ≤ H)
    (ht : ∀ s : ℝ, a + 2*s*f+s^2*b ≤ A+2*s*F+s^2*H) :
    |f-F| + √(a*b) ≤ √(A*H) := by
  have h1 := sub_nonneg.mpr hA
  have h2 := sub_nonneg.mpr hB
  have hs : (f-F)^2 ≤ (A-a)*(H-b) := by
    apply scalar_bound h1 h2
    intro s
    linarith only [ht s]
  have hh := abs_le_of_sq_le_sq
    (hs.trans_eq (Real.sq_sqrt (mul_nonneg h1 h2)).symm) (Real.sqrt_nonneg _)
  have hu := root_sum h1 h2 ha hb
  rw [sub_add_cancel,sub_add_cancel] at hu
  exact (add_le_add_left hh _).trans hu

theorem monotone_cost (hm : M.PosSemidef) (hw : W.PosSemidef)
    (hlo : (M-W).PosSemidef) (hd : 1 ≤ D) (hup : ∀ v, Q M v ≤ D*Q W v)
    (ha : 0 ≤ α*(2-D*α)) (hi : Residual M W p i h)
    (hi' : Residual M W p (i+α • h) r') :
    cost M W p (i+α • h) r' ≤ cost M W p i h :=
  (cost_decline hm hw hlo hd hup hi hi').trans
    (sub_le_self _ (mul_nonneg ha (nonneg hlo h)))

theorem nested_pair (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hd : 1 ≤ D) (hup : ∀ v, Q M v ≤ D*Q W v) (ha : 0 ≤ α*(2-D*α))
    (hi : Residual M W p i h) (hj : Residual M W q j l)
    (hi' : Residual M W p (i+α • h) r') (hj' : Residual M W q (j+α • l) s') :
    |mixed M W p q (i+α • h) (j+α • l) r' s' - mixed M W p q i j h l| +
      √(cost M W p (i+α • h) r' * cost M W q (j+α • l) s') ≤
      √(cost M W p i h * cost M W q j l) := by
  apply nested_scalar (cost_nonneg hm hw hlo hi') (cost_nonneg hm hw hlo hj')
    (monotone_cost hm hw hlo hd hup ha hi hi') (monotone_cost hm hw hlo hd hup ha hj hj')
  intro t
  rw [← polarization hm hw,← polarization hm hw]
  have he : i+α • h+t • (j+α • l) = i+t • j+α • (h+t • l) := by
    rw [smul_add,smul_add,smul_comm t α l]
    abel
  have hz := combine hi' hj' t
  rw [he] at hz ⊢
  exact monotone_cost hm hw hlo hd hup ha (combine hi hj t) hz

theorem nested_interval (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hd : 1 ≤ D) (hup : ∀ v, Q M v ≤ D*Q W v) (ha : 0 ≤ α*(2-D*α)) (hc : 0 ≤ C)
    (hi : Residual M W p i h) (hj : Residual M W q j l)
    (hi' : Residual M W p (i+α • h) r') (hj' : Residual M W q (j+α • l) s')
    (K : Matrix V V ℝ) (f L w a : V → ℝ) :
    |center K f L w a M W p q (i+α • h) (j+α • l) r' s' C -
      center K f L w a M W p q i j h l C| +
      halfWidth M W p q (i+α • h) (j+α • l) r' s' C ≤ halfWidth M W p q i j h l C := by
  have he := mul_le_mul_of_nonneg_left (nested_pair hm hw hlo hd hup ha hi hj hi' hj') hc
  rw [center,center,add_sub_add_left_eq_sub,← sub_div,← mul_sub,abs_div,abs_mul,
    abs_of_nonneg hc,abs_of_pos (by norm_num : (0:ℝ)<2),halfWidth,halfWidth]
  linarith only [he]

theorem decision_monotone {a b h k : ℝ} (hsub : |b-a|+k ≤ h) (s : ℝ) :
    |s-b|+k ≤ |s-a|+h ∧ |s-a|-h ≤ |s-b|-k := by
  have he := abs_le.mp (le_refl |b-a|)
  have ha := abs_le.mp (le_refl |s-a|)
  have hb := abs_le.mp (le_refl |s-b|)
  constructor
  · rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith only [he.1,he.2,ha.1,ha.2,hsub]
  · rw [sub_le_iff_le_add,abs_le]
    constructor <;> linarith only [he.1,he.2,hb.1,hb.2,hsub]

theorem exact_mixed (hm : M.PosSemidef) (hx : M *ᵥ i = p) (hy : M *ᵥ j = q)
    (W : Matrix I I ℝ) :
    mixed M W p q i j 0 0 = i ⬝ᵥ (M *ᵥ j) := by
  rw [mixed,← hx,← hy,symmetric_work hm j i,zero_dotProduct]
  ring

theorem exact_recovery (hm : M.PosSemidef) (hx : M *ᵥ i = p) (hy : M *ᵥ j = q)
    (K : Matrix V V ℝ) (f L w a : V → ℝ) (W : Matrix I I ℝ) (C : ℝ) :
    center K f L w a M W p q i j 0 0 C = shifted K f L w a M i j C ∧
    halfWidth M W p q i j 0 0 C = width M i j C := by
  rw [center,halfWidth,exact_mixed hm hx hy,exact_cost hx,exact_cost hy]
  exact ⟨rfl,rfl⟩

end DDM.InexactPatch
```

</details>

<details>
<summary>GuardedSchwarz.lean</summary>

```lean4 GuardedSchwarz
module
public import InexactPatch

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration
open DDM.Output
open scoped Classical
open DDM.Patches
open DDM.InexactPatch
namespace DDM.GuardedSchwarz

variable {V J R : Type} [Fintype V] [Fintype J] [Fintype R]
variable {B : Matrix J V ℝ} {K : Matrix V V ℝ} {Z : Matrix V R ℝ}
variable {u v w x z y f : V → ℝ} {g μ ν d : J → ℝ}

variable {a b L r t : V → ℝ} {C : ℝ}

variable {I : Type} [Fintype I]
variable {P : Matrix V I ℝ} {M : Matrix I I ℝ} {i j k : I → ℝ}

variable {W : Matrix I I ℝ} {p q h l v' : I → ℝ}

variable {α θ D : ℝ}


def drop (K : Matrix V V ℝ) (P : Matrix V I ℝ) (p i : I → ℝ) :=
  2*(i ⬝ᵥ p)-Q K (P *ᵥ i)

omit [Fintype J] in
theorem feasible (hb : B *ᵥ w = g) (hp : B*P = 0) (i : I → ℝ) :
    B *ᵥ (w+P *ᵥ i) = g := by
  rw [mulVec_add,mulVec_mulVec,hp,zero_mulVec,add_zero,hb]

theorem work (hk : K.PosSemidef) (hu : Solution K B f g u) (hp : B*P=0)
    (w : V → ℝ) (i : I → ℝ) :
    (u-w) ⬝ᵥ (K *ᵥ (P *ᵥ i)) = i ⬝ᵥ (Pᴴ *ᵥ (f-K *ᵥ w)) := by
  obtain ⟨_,μ,hμ⟩ := hu
  rw [symmetric_work hk,mulVec_sub,dotProduct_sub,tested hμ,mulVec_mulVec i B P,
    hp,zero_mulVec,zero_dotProduct,sub_zero,DDM.Substructure.scatter,dotProduct_sub]

theorem measured_drop (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hp : B*P=0) (he : Pᴴ *ᵥ (f-K *ᵥ w) = p) (i : I → ℝ) :
    Q K (u-(w+P *ᵥ i)) = Q K (u-w) - drop K P p i := by
  rw [← sub_sub,q_sub hk,work hk hu hp,he,drop]
  ring

theorem drop_minorant (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hp : B*P=0) (he : Pᴴ *ᵥ (f-K *ᵥ w) = p) (i : I → ℝ) :
    drop K P p i ≤ Q K (u-w) := by
  rw [← sub_nonneg,← measured_drop hk hu hp he i]
  exact nonneg hk _

theorem backup_bound (hm : M.PosSemidef) (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hu : Solution K B f g u) (hb : B *ᵥ w = g) (hs : Stable K B P M C)
    (hc : 0 < C) (he : Pᴴ *ᵥ (f-K *ᵥ w) = p) (hq : W *ᵥ q = p) :
    Q K (u-w) ≤ C*Q W q := by
  have hi : Residual M W (Pᴴ *ᵥ (f-K *ᵥ w)) 0 q := by
    rw [Residual,mulVec_zero,zero_add,hq,he]
  have ht := energy_bound hm hw hlo hu hb hs hc hi
  simpa only [cost,Q,zero_dotProduct,mul_zero,sub_zero,zero_add] using ht

theorem backup_progress (hq : W *ᵥ q = p) (hD : (D • W-Pᴴ*K*P).PosSemidef)
    (α : ℝ) : α*(2-D*α)*Q W q ≤ drop K P p (α • q) := by
  rw [drop,← hq,smul_dotProduct,smul_eq_mul,mulVec_smul,q_smul]
  have ht := mul_le_mul_of_nonneg_left (patch_upper hD q) (sq_nonneg α)
  unfold Q at *
  linarith only [ht]

theorem certified_step (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hp : B*P=0) (he : Pᴴ *ᵥ (f-K *ᵥ w) = p)
    {A : ℝ} (hb : Q K (u-w) ≤ A) (ht : 0 ≤ θ) (ok : θ*A ≤ drop K P p i) :
    Q K (u-(w+P *ᵥ i)) ≤ (1-θ)*Q K (u-w) := by
  rw [measured_drop hk hu hp he]
  linarith only [ok,mul_le_mul_of_nonneg_left hb ht]

def chooseStep (K : Matrix V V ℝ) (P : Matrix V I ℝ) (M W : Matrix I I ℝ)
    (C θ α : ℝ) (p i h v q : I → ℝ) :=
  if θ*(C*cost M W p i h) ≤ drop K P p v then v else α • q

theorem safe_backup (hk : K.PosSemidef) (hm : M.PosSemidef)
    (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hu : Solution K B f g u) (hb : B *ᵥ w = g) (hp : B*P = 0)
    (hs : Stable K B P M C) (hc : 0 < C)
    (hD : (D • W-Pᴴ*K*P).PosSemidef) (ht : 0 ≤ θ) (ha : θ*C ≤ α*(2-D*α))
    (he : Pᴴ *ᵥ (f-K *ᵥ w) = p) (hq : W *ᵥ q = p) :
    Q K (u-(w+P *ᵥ (α • q))) ≤ (1-θ)*Q K (u-w) := by
  apply certified_step hk hu hp he (backup_bound hm hw hlo hu hb hs hc he hq) ht
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ha (nonneg hw q)).trans (backup_progress hq hD α)

theorem safe_trial (hk : K.PosSemidef) (hm : M.PosSemidef)
    (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hu : Solution K B f g u) (hb : B *ᵥ w = g) (hp : B*P = 0)
    (hs : Stable K B P M C) (hc : 0 < C) (ht : 0 ≤ θ)
    (he : Pᴴ *ᵥ (f-K *ᵥ w) = p) (hi : Residual M W p i h)
    (ok : θ*(C*cost M W p i h) ≤ drop K P p v') :
    Q K (u-(w+P *ᵥ v')) ≤ (1-θ)*Q K (u-w) := by
  have hh := energy_bound hm hw hlo hu hb hs hc (he.symm ▸ hi)
  rw [he] at hh
  exact certified_step hk hu hp he hh ht ok

theorem guarded_step (hk : K.PosSemidef) (hm : M.PosSemidef)
    (hw : W.PosSemidef) (hlo : (M-W).PosSemidef)
    (hu : Solution K B f g u) (hb : B *ᵥ w = g) (hp : B*P = 0)
    (hs : Stable K B P M C) (hc : 0 < C)
    (hD : (D • W-Pᴴ*K*P).PosSemidef) (ht : 0 ≤ θ) (ha : θ*C ≤ α*(2-D*α))
    (he : Pᴴ *ᵥ (f-K *ᵥ w) = p) (hi : Residual M W p i h)
    (hq : W *ᵥ q = p) (v : I → ℝ) :
    let r := chooseStep K P M W C θ α p i h v q
    B *ᵥ (w+P *ᵥ r) = g ∧ Q K (u-(w+P *ᵥ r)) ≤ (1-θ)*Q K (u-w) := by
  refine ⟨feasible hb hp _,?_⟩
  unfold chooseStep
  split
  · exact safe_trial hk hm hw hlo hu hb hp hs hc ht he hi (by assumption)
  · exact safe_backup hk hm hw hlo hu hb hp hs hc hD ht ha he hq

open Filter Topology

theorem guarded_limit (hk : K.PosSemidef) (hm : M.PosSemidef)
    (hw : W.PosSemidef) (hlo : (M-W).PosSemidef) (hu : Solution K B f g u)
    (hp : B*P = 0) (hs : Stable K B P M C) (hc : 0 < C)
    (hD : (D • W-Pᴴ*K*P).PosSemidef) (ht : 0 < θ) (ht1 : θ ≤ 1)
    (ha : θ*C ≤ α*(2-D*α))
    (U : ℕ → V → ℝ) (F X H Y T : ℕ → I → ℝ)
    (hb : B *ᵥ U 0 = g)
    (he : ∀ n, Pᴴ *ᵥ (f-K *ᵥ U n) = F n)
    (hi : ∀ n, Residual M W (F n) (X n) (H n)) (hy : ∀ n, W *ᵥ Y n = F n)
    (it : ∀ n, U (n+1) = U n+P *ᵥ chooseStep K P M W C θ α (F n) (X n) (H n) (T n) (Y n)) :
    (∀ n, B *ᵥ U n = g) ∧ (∀ n, Q K (u-U n) ≤ (1-θ)^n * Q K (u-U 0)) ∧
    Tendsto (fun n => Q K (u-U n)) atTop (𝓝 0) := by
  let E := fun n => Q K (u-U n)
  have hf (n : ℕ) : B *ᵥ U n = g := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      rw [it]
      exact feasible ih hp _
  have hr (n : ℕ) : E (n+1) ≤ (1-θ)*E n := by
    dsimp [E]
    rw [it]
    exact (guarded_step hk hm hw hlo hu (hf n) hp hs hc hD ht.le ha
      (he n) (hi n) (hy n) (T n)).2
  have hq := sub_nonneg.mpr ht1
  have hlt := sub_lt_self (1:ℝ) ht
  refine ⟨hf,?_,DDM.Error.exact_limit hq hlt (fun n => nonneg hk _) hr⟩
  intro n
  have h := DDM.Error.tube hq hlt (e := E) (ε := 0) (by simpa using hr) n
  simpa only [zero_div,zero_mul,add_zero] using h

def lineStep (K : Matrix V V ℝ) (P : Matrix V I ℝ) (p q : I → ℝ) :=
  ((q ⬝ᵥ p)/Q K (P *ᵥ q)) • q

theorem best_line (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hp : B*P=0) (he : Pᴴ *ᵥ (f-K *ᵥ w) = p) (q : I → ℝ) (α : ℝ) :
    drop K P p (α • q) ≤ drop K P p (lineStep K P p q) := by
  have h (t : ℝ) : drop K P p (t • q) =
      2*(t*(q ⬝ᵥ p))-t^2*Q K (P *ᵥ q) := by
    rw [drop,smul_dotProduct,smul_eq_mul,mulVec_smul,q_smul]
  unfold lineStep
  rw [h,h]
  rcases (nonneg hk (P *ᵥ q)).eq_or_lt with hz | hz
  · have hpq : q ⬝ᵥ p = 0 := by
      by_contra hx
      have hb := drop_minorant hk hu hp he (((Q K (u-w)+1)/(q ⬝ᵥ p)) • q)
      rw [h,← hz,mul_zero,sub_zero,div_mul_cancel₀ _ hx] at hb
      linarith only [hb,nonneg hk (u-w)]
    simp [hpq,← hz]
  · field_simp
    nlinarith only [sq_nonneg (q ⬝ᵥ p-α*Q K (P *ᵥ q))]

def compete (K : Matrix V V ℝ) (P : Matrix V I ℝ) (p v q : I → ℝ) :=
  let r := lineStep K P p q
  if drop K P p r ≤ drop K P p v then v else r

theorem preferred (K : Matrix V V ℝ) (P : Matrix V I ℝ) (p v q : I → ℝ) :
    drop K P p (compete K P p v q) = max (drop K P p v) (drop K P p (lineStep K P p q)) := by
  simp only [compete]
  split
  · exact (max_eq_left (by assumption)).symm
  · exact (max_eq_right (le_of_not_ge (by assumption))).symm

theorem reference_solve (hw : W.PosDef) (p : I → ℝ) : W *ᵥ (W⁻¹ *ᵥ p) = p := by
  rw [mulVec_mulVec,mul_nonsing_inv W ((isUnit_iff_isUnit_det W).mp hw.isUnit),one_mulVec]

def trajectory (K : Matrix V V ℝ) (P : Matrix V I ℝ) (W : Matrix I I ℝ)
    (f w : V → ℝ) (propose : ℕ → (V → ℝ) → I → ℝ) : ℕ → V → ℝ :=
  Nat.rec w fun n x =>
    let p := Pᴴ *ᵥ (f-K *ᵥ x)
    x + P *ᵥ compete K P p (propose n x) (W⁻¹ *ᵥ p)

theorem comparison_limit (hk : K.PosSemidef) (hm : M.PosSemidef)
    (hw : W.PosDef) (hlo : (M-W).PosSemidef) (hu : Solution K B f g u)
    (hp : B*P=0) (hs : Stable K B P M C) (hc : 0 < C)
    (hD : (D • W-Pᴴ*K*P).PosSemidef) (ht : 0 < θ) (ht1 : θ ≤ 1)
    (ha : θ*C ≤ α*(2-D*α)) (hb : B *ᵥ w = g)
    (propose : ℕ → (V → ℝ) → I → ℝ) :
    let U := trajectory K P W f w propose
    (∀ n, B *ᵥ U n = g) ∧ (∀ n, Q K (u-U n) ≤ (1-θ)^n * Q K (u-w)) ∧
    Tendsto (fun n => Q K (u-U n)) atTop (𝓝 0) := by
  intro U
  let p (n : ℕ) := Pᴴ *ᵥ (f-K *ᵥ U n)
  let q (n : ℕ) := W⁻¹ *ᵥ p n
  let E (n : ℕ) := Q K (u-U n)
  have step (n : ℕ) : U (n+1) =
      U n+P *ᵥ compete K P (p n) (propose n (U n)) (q n) := rfl
  have hf (n : ℕ) : B *ᵥ U n = g := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      rw [step]
      exact feasible ih hp _
  have hr (n : ℕ) : E (n+1) ≤ (1-θ)*E n := by
    dsimp only [E]
    rw [step,measured_drop hk hu hp (show Pᴴ *ᵥ (f-K *ᵥ U n) = p n from rfl),preferred]
    have hh : drop K P (p n) (α • q n) ≤ drop K P (p n) (lineStep K P (p n) (q n)) :=
      best_line hk hu hp (w := U n) rfl (q n) α
    refine (sub_le_sub_left (hh.trans (le_max_right _ _)) _).trans ?_
    rw [← measured_drop hk hu hp (show Pᴴ *ᵥ (f-K *ᵥ U n) = p n from rfl)]
    exact safe_backup hk hm hw.posSemidef hlo hu (hf n) hp hs hc hD ht.le ha rfl
      (reference_solve hw (p n))
  have hq := sub_nonneg.mpr ht1
  have hlt := sub_lt_self (1:ℝ) ht
  refine ⟨hf,?_,DDM.Error.exact_limit hq hlt (fun n => nonneg hk _) hr⟩
  intro n
  have h := DDM.Error.tube hq hlt (e := E) (ε := 0) (by simpa using hr) n
  rw [zero_div,zero_mul,add_zero] at h
  exact h

end DDM.GuardedSchwarz
```

</details>

<details>
<summary>KrylovCheck.lean</summary>

```lean4 KrylovCheck
module
public import InexactPatch

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Equilibration
open DDM.Output
open scoped Classical
open DDM.Patches
open DDM.InexactPatch
namespace DDM.KrylovCheck

variable {m : ℝ}

def mat (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2,m^2]

def load (m : ℝ) : Fin 2 → ℝ := ![m,1]

def sol (m : ℝ) : Fin 2 → ℝ := ![m/2,1/m^2]

def first (m : ℝ) := (m^2+1)/(3*m^2)

def res (m t : ℝ) := load m - mat m *ᵥ (t • load m)

def price (m t : ℝ) := cost (mat m) 1 (load m) (t • load m) (res m t)

def err (m t : ℝ) := Q (mat m) (sol m - t • load m)

theorem metric (hm : 2 ≤ m) : (mat m).PosDef ∧ (mat m - 1).PosDef := by
  have he : mat m - 1 = diagonal ![1,m^2-1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [mat,Matrix.diagonal,Matrix.one_apply]
  rw [he]
  constructor <;> apply Matrix.PosDef.diagonal <;> rw [Fin.forall_fin_two] <;>
    norm_num <;> nlinarith [le_abs_self m]

theorem model (hm : 2 ≤ m) :
    Solution (mat m) (0 : Matrix (Fin 2) (Fin 2) ℝ) (load m) 0 (sol m) ∧
    Stable (mat m) (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 (mat m) 1 := by
  have hn : 0 < m := by linarith
  refine ⟨⟨by simp,0,?_⟩,fun x _ => ⟨x,one_mulVec _,by simp⟩⟩
  simp only [Balance,mulVec_zero,add_zero]
  ext a
  fin_cases a <;>
    norm_num [mat,load,sol,mulVec,dotProduct,Fin.sum_univ_two,Matrix.diagonal] <;>
    field_simp

theorem fresh (m t : ℝ) : Residual (mat m) 1 (load m) (t • load m) (res m t) := by
  rw [residual_iff,one_mulVec,res]

theorem first_cg (m : ℝ) : first m = (load m ⬝ᵥ load m)/Q (mat m) (load m) := by
  norm_num [first,load,Q,mat,mulVec,dotProduct,Fin.sum_univ_two,Matrix.diagonal]
  ring

theorem price_formula (m t : ℝ) :
    price m t = 2*t*(m^2+1)-3*m^2*t^2+((1-2*t)*m)^2+(1-m^2*t)^2 := by
  have he : mat m *ᵥ (t • load m) = ![2*(t*m),m^2*t] := by
    ext a
    fin_cases a <;> norm_num [mat,load,mulVec,dotProduct,Fin.sum_univ_two,Matrix.diagonal]
  rw [price,cost,Q,Q,one_mulVec,res,he]
  norm_num [load,dotProduct,Fin.sum_univ_two]
  ring

theorem cg_improvement (hm : 2 ≤ m) (t : ℝ) :
    err m t - err m (first m) = 3*m^2*(t-first m)^2 := by
  have hn : 0 < m := by linarith
  have he : mat m *ᵥ sol m = load m := by
    obtain ⟨_,μ,hμ⟩ := (model hm).1
    simpa [Balance] using hμ
  have hx (s : ℝ) : err m s = Q (mat m) (sol m)-2*(s*(m^2+1))+s^2*(3*m^2) := by
    have hk := (metric hm).1.posSemidef
    rw [err,q_sub hk,symmetric_work hk,he,smul_dotProduct,smul_eq_mul,q_smul]
    have hq : Q (mat m) (load m) = 3*m^2 := by
      norm_num [Q,mat,load,mulVec,dotProduct,Fin.sum_univ_two,Matrix.diagonal]
      ring
    have hd : load m ⬝ᵥ load m = m^2+1 := by
      simp [load,dotProduct,Fin.sum_univ_two,pow_two]
    rw [hq,hd]
  rw [hx,hx,first]
  field_simp
  ring

theorem strict_improvement (hm : 2 ≤ m) : err m (first m) < err m 0 := by
  have hn : 0 < m := by linarith
  rw [← sub_pos,cg_improvement hm,zero_sub,neg_sq,first]
  positivity

theorem initial (m : ℝ) : price m 0 = m^2+1 := by
  rw [price_formula]
  ring

theorem growth (hm : 2 ≤ m) : m^2/72 * price m 0 ≤ price m (first m) := by
  have hn : 0 < m := by linarith
  have hm2 : 4 ≤ m^2 := by nlinarith
  have hid : m^2*first m = (m^2+1)/3 := by
    rw [first]
    field_simp
  have ht : 0 < first m := by unfold first; positivity
  have ha : m^2/72*(m^2+1) ≤ (m^2/6)^2 := by
    nlinarith only [mul_nonneg (sq_nonneg m) (show 0 ≤ m^2-1 by linarith)]
  have hb : (m^2/6)^2 ≤ (1-m^2*first m)^2 := by
    rw [← neg_sq (1-m^2*first m)]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hid,hm2]) 2
  rw [initial,price_formula]
  refine (ha.trans hb).trans ?_
  have hmul := congrArg (fun x : ℝ => x * first m) hid
  nlinarith only [hmul,sq_nonneg ((1-2*first m)*m),
    mul_nonneg ht.le (show 0 ≤ m^2+1 by positivity)]

theorem signed_endpoints (hm : 2 ≤ m) (t : ℝ) :
    let i := t • load m
    let h := res m t
    let d := center (mat m) (load m) (load m) 0 0 (mat m) 1 (load m) (load m) i i h h 1
    let r := halfWidth (mat m) 1 (load m) (load m) i i h h 1
    d-r = 0 ∧ d+r = price m t ∧
      |load m ⬝ᵥ sol m - d| ≤ r := by
  intro i h d r
  obtain ⟨hk,hlo⟩ := metric hm
  have hw : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := PosDef.one.posSemidef
  have ht : 0 ≤ cost (mat m) 1 (load m) i h :=
    cost_nonneg hk.posSemidef hw hlo.posSemidef (fresh m t)
  have hr : r = price m t / 2 := by
    dsimp only [r,halfWidth]
    rw [← sq,Real.sqrt_sq ht,one_mul]
    rfl
  have hd : d = price m t / 2 := by
    dsimp only [d,center,corrected,price,mixed,cost,i,h,Q]
    rw [dotProduct_zero,zero_dotProduct]
    ring
  refine ⟨by rw [hd,hr,sub_self],by rw [hd,hr]; ring,?_⟩
  exact output_bound hk.posSemidef hk.posSemidef hw hlo.posSemidef (model hm).1
    (by simp) (by simp) (model hm).2 (by norm_num) (by simp) (by simp) (fresh m t) (fresh m t)

theorem unbounded (R : ℝ) (hR : 1 ≤ R) :
    ∃ m : ℝ, 2 ≤ m ∧ first m = (load m ⬝ᵥ load m)/Q (mat m) (load m) ∧
      (∀ t, err m (first m) ≤ err m t) ∧ err m (first m) < err m 0 ∧
      0 < price m 0 ∧ R * price m 0 < price m (first m) := by
  let m := 72*R
  have hm : 2 ≤ m := by unfold m; linarith
  have hp : 0 < price m 0 := by rw [initial]; positivity
  refine ⟨m,hm,first_cg m,?_,strict_improvement hm,hp,?_⟩
  · intro t
    rw [← sub_nonneg,cg_improvement hm]
    positivity
  · have hr : R < m^2/72 := by unfold m; nlinarith
    exact (mul_lt_mul_of_pos_right hr hp).trans_le (growth hm)

theorem price_ratio (hm : 2 ≤ m) :
    price m (first m) / price m 0 = (m^4-m^2+7)/(9*m^2) := by
  have hn : 0 < m := by linarith
  rw [initial,price_formula,first]
  field_simp
  ring

theorem start_energy (hm : 2 ≤ m) : err m 0 = m^2/2+1/m^2 := by
  have he : mat m *ᵥ sol m = load m := by
    obtain ⟨_,μ,hμ⟩ := (model hm).1
    simpa [Balance] using hμ
  rw [err,zero_smul,sub_zero,Q,he]
  norm_num [sol,load,dotProduct,Fin.sum_univ_two]
  ring

theorem energy_ratio (hm : 2 ≤ m) :
    err m (first m) / err m 0 = (m^2-2)^2/(3*(m^4+2)) := by
  have hn : 0 < m := by linarith
  have he : err m (first m) = err m 0 - 3*m^2*(0-first m)^2 := by
    linarith only [cg_improvement hm 0]
  rw [he,start_energy hm,first]
  field_simp
  ring

theorem separation (R : ℝ) (hR : 1 ≤ R) :
    ∃ m : ℝ, 2 ≤ m ∧ first m = (load m ⬝ᵥ load m)/Q (mat m) (load m) ∧
      err m (first m) / err m 0 < 1/3 ∧ R < price m (first m) / price m 0 := by
  obtain ⟨m,hm,hf,_,_,hp,hr⟩ := unbounded R hR
  refine ⟨m,hm,hf,?_,(lt_div_iff₀ hp).mpr hr⟩
  rw [energy_ratio hm]
  field_simp
  nlinarith

def running (a b : ℕ → ℝ) : ℕ → ℝ × ℝ :=
  Nat.rec (a 0, b 0) fun n z => (max z.1 (a (n+1)), min z.2 (b (n+1)))

theorem running_iff (a b : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    ((running a b n).1 ≤ x ∧ x ≤ (running a b n).2) ↔
    ∀ k ≤ n, a k ≤ x ∧ x ≤ b k := by
  induction n with
  | zero =>
    simp [running]
  | succ n ih =>
    have hs : running a b (n+1) =
        (max (running a b n).1 (a (n+1)),min (running a b n).2 (b (n+1))) := rfl
    rw [hs]
    simp only [max_le_iff,le_min_iff]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc,hd⟩ k hk
      rcases hk.eq_or_lt with rfl | hl
      · exact ⟨hb,hd⟩
      · exact ih.mp ⟨ha,hc⟩ k (Nat.lt_succ_iff.mp hl)
    · intro h
      obtain ⟨hl,hu⟩ := ih.mpr (fun k hk => h k (Nat.le_succ_of_le hk))
      obtain ⟨ha,hb⟩ := h (n+1) le_rfl
      exact ⟨⟨hl,ha⟩,hu,hb⟩

theorem running_tightens (a b : ℕ → ℝ) (n : ℕ) :
    (running a b n).1 ≤ (running a b (n+1)).1 ∧
    (running a b (n+1)).2 ≤ (running a b n).2 :=
  ⟨le_max_left _ (a (n+1)),min_le_left _ (b (n+1))⟩

theorem running_decision (d r : ℕ → ℝ) {x : ℝ} (h : ∀ n, |x-d n| ≤ r n)
    (n : ℕ) (s ε : ℝ) :
    let z := running (fun j => d j-r j) (fun j => d j+r j) n
    (z.1 ≤ x ∧ x ≤ z.2) ∧
      (s-ε ≤ z.1 → z.2 ≤ s+ε → |s-x| ≤ ε) ∧
      (s+ε < z.1 ∨ z.2 < s-ε → ε < |s-x|) := by
  intro z
  have ht : z.1 ≤ x ∧ x ≤ z.2 := by
    apply (running_iff _ _ x n).mpr
    intro j _
    obtain ⟨ha,hb⟩ := abs_le.mp (h j)
    constructor <;> linarith only [ha,hb]
  obtain ⟨hl,hu⟩ := ht
  refine ⟨⟨hl,hu⟩,?_,?_⟩
  · intro ha hb
    rw [abs_le]
    constructor <;> linarith
  · rintro (ha|hb)
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs (s-x))
    · exact lt_of_lt_of_le (by linarith) (le_abs_self (s-x))

end DDM.KrylovCheck
```

</details>

## Exact computations and figures

<details>
<summary>inexact.py · rational checks on the mesh and the two-dimensional family</summary>

```python inexact.py
"""Inexact patch solves and guarded predictions. Rational checks, no trained model."""
from math import sqrt
import sympy as s
from examples import inv
from goals import positive, system, decision

if not __debug__:
    raise SystemExit("Use Python without -O")


def pcg(A, b, invdiag):
    """Return iterates 0,...,n, repeating the solution after early termination."""
    x = s.zeros(b.rows,1)
    r = b
    z = invdiag*r
    d = z
    yield x
    for _ in range(A.rows):
        if not r.is_zero_matrix:
            t = r.dot(z)
            Ad = A*d
            step = t/d.dot(Ad)
            x, r = x+step*d, r-step*Ad
            z = invdiag*r
            d = z+(r.dot(z)/t)*d
        yield x
    assert A*x==b


def setup(A,K,B,R):
    U,V = s.eye(18)[:,:12],s.eye(18)[:,6:]
    P = R*U.row_join(V)
    M = s.diag(U.T*A*U,V.T*A*V)
    T = s.diag(*([1]*12+[0]*6))
    split = (U.T*T).col_join(V.T*(s.eye(18)-T))
    cap = s.Integer(32)
    assert positive(A) and positive(M) and P*split==R and (B*P).is_zero_matrix
    assert positive(cap*A-split.T*M*split)
    S = s.diag(*([1]*12+[-1]*12))
    assert 2*M-P.T*K*P==S.T*(P.T*K*P)*S
    diag = s.diag(*M.diagonal())
    tau = s.Integer(1)
    while tau<2**16 and not positive(M-diag/tau):
        tau *= 2
    W = diag/tau
    G = s.diag(*(1/x for x in W.diagonal()))
    D = s.Integer(1)
    while D<2**24 and not positive(D*W-M):
        D *= 2
    assert positive(M-W) and positive(D*W-M) and W*G==s.eye(24)
    print("C, tau, D_inner, D_outer",cap,tau,D,2*D)
    return P,M,W,G,cap,D,split


def main():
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
    def local(p):
        a = pcg(M[:12,:12],p[:12,:],G[:12,:12])
        b = pcg(M[12:,12:],p[12:,:],G[12:,12:])
        for x,y in zip(a,b):
            yield x.col_join(y)

    def cost(p,i,h):
        assert M*i+W*h==p
        return 2*i.dot(p)-i.dot(M*i)+h.dot(W*h)

    def bound(p,r,i,j):
        h,l = G*(p-M*i),G*(r-M*j)
        X,Y = cost(p,i,h),cost(r,j,l)
        F = i.dot(r)+j.dot(p)-i.dot(M*j)+h.dot(W*l)
        assert X>=0 and Y>=0 and X*Y>=F**2
        return X,Y,F

    def nested(old,new):
        X,Y,F = old
        x,y,z = new
        d = (F-z)**2
        v = X*Y-x*y-d
        return bool(v>=0 and v*v>=4*d*x*y)

    zero = s.zeros(24,1)
    p0,r0 = P.T*f,P.T*tip
    X,Y,F = bound(p0,r0,zero,zero)
    assert abs(tip.dot(u))>tol and decision(0,tip.dot(u),cap*F/2,cap**2*X*Y/4,tol)=="?"
    print("zero-trial unsafe interval [0,0], true tip",float(tip.dot(u)),
          "corrected decision ?")
    forward = list(states(f))
    curves,plot = {},{}
    failures = []
    for name,L in (("tip",tip),("stress",stress)):
        truth = L.dot(u)
        for k,((w,_,_),(a,_,_)) in enumerate(zip(forward,states(L))):
            p,r = P.T*(f-K*w),P.T*(L-K*a)
            pred = L.dot(w)
            c = pred+a.dot(f-K*w)
            old,tests,points = None,[],[]
            for t,(i,j) in enumerate(zip(local(p),local(r))):
                new = X,Y,F = bound(p,r,i,j)
                assert q(u-w)<=cap*X
                m,z = c+cap*F/2,cap**2*X*Y/4
                flags = [decision(s0,truth,m,z,tol) for s0 in (pred,pred+s.Rational(1,20))]
                if old and not nested(old,new):
                    failures.append((name,k,t))
                # Floating point only for display after exact tests.
                points.append(float(abs(pred-m))+sqrt(float(z)))
                tests.append("".join(flags))
                old = new
            assert M*i==p and M*j==r and F==i.dot(M*j)
            assert X==i.dot(M*i) and Y==j.dot(M*j)
            curves[name,k] = points
            print(name,k,*(f"{float(v):.6g}" for v in (abs(pred-truth),
                  points[0],points[-1])),*tests)
            if k==4:
                assert tests==["??","??","?R"]+["AR"]*10
                damped = [points[0]]
                damping_flags = [tests[0]]
                bi,bj = zero,zero
                prev = bound(p,r,bi,bj)
                for _ in range(12):
                    bi,bj = bi+G*(p-M*bi)/D,bj+G*(r-M*bj)/D
                    new = bound(p,r,bi,bj)
                    assert nested(prev,new)
                    for cost0,cost1,exact in zip(prev[:2],new[:2],(X,Y)):
                        assert 0<=cost1-exact<=(1-1/D)*(cost0-exact)
                    mm,zz = c+cap*new[2]/2,cap**2*new[0]*new[1]/4
                    damping_flags.append("".join(decision(x,truth,mm,zz,tol)
                                         for x in (pred,pred+s.Rational(1,20))))
                    damped.append(float(abs(pred-mm))+sqrt(float(zz)))
                    prev = new
                plot[name] = [points,damped]
                print("damped",name,*damping_flags,f"{damped[-1]:.6g}")
                print("common damping radius ratio",name,sqrt(float(new[0]*new[1]/
                      (bound(p,r,zero,zero)[0]*bound(p,r,zero,zero)[1]))))
    assert len(failures)==23 and len(curves)==14
    print("non-nested PCG",len(failures),"of",len(curves)*12,failures)
    plot["ratios"] = []
    for m in (2,4,8,16,32,64):
        H2 = s.diag(2,m*m)
        b2 = s.Matrix([m,1])
        x2 = inv(H2)*b2
        i = list(pcg(H2,b2,s.eye(2)))[1]
        assert i==s.Rational(m*m+1,3*m*m)*b2
        h = b2-H2*i
        a1 = 2*i.dot(b2)-i.dot(H2*i)+h.dot(h)
        e0,e1 = x2.dot(b2),(x2-i).dot(H2*(x2-i))
        ratio = a1/b2.dot(b2)
        assert e1<e0<=a1 and ratio>=s.Rational(m*m,72)
        assert ratio==s.Rational(m**4-m*m+7,9*m*m)
        assert e1/e0==s.Rational((m*m-2)**2,3*(m**4+2))<s.Rational(1,3)
        plot["ratios"].append([m,float(e1/e0),float(ratio)])
        print("2D",m,e1/e0,ratio)
    Lout = 2*D
    alpha,theta = 1/Lout,1/(cap*Lout)
    lift = split*inv(R.T*R)*R.T
    for rule in ("threshold","comparison"):
        plot[rule] = [1.]
        w = s.zeros(K.rows,1)
        print(rule)
        for k,source in enumerate(("reverse","state2","zero","state3","large","state5")):
            p = P.T*(f-K*w)
            y = G*p
            def drop(v):
                return 2*v.dot(p)-q(P*v)
            assert q(P*y)>0
            line = y.dot(p)/q(P*y)*y
            baseline = alpha*y
            assert drop(line)>=drop(baseline)>=theta*cap*y.dot(W*y)
            if source.startswith("state"):
                v = lift*(forward[int(source[-1])][0]-w)
                assert w+P*v==forward[int(source[-1])][0]
            else:
                v = {"reverse":-line,"zero":zero,"large":3*line}[source]
            if rule=="threshold":
                i = next(x for step,x in enumerate(local(p)) if step==2)
                upper = cap*cost(p,i,G*(p-M*i))
                take = drop(v)>=theta*upper
                back = baseline
                assert q(u-w)<=upper
            else:
                take = drop(v)>=drop(line)
                back = line
            v0 = v if take else back
            w1 = w+P*v0
            assert (B*w1).is_zero_matrix and q(u-w1)==q(u-w)-drop(v0)
            assert q(u-w1)<=(1-theta)*q(u-w)
            if not source.startswith("state"):
                assert not take
            print(k,source,"take" if take else "backup",f"{float(q(u-w1)/q(u)):.8g}")
            plot[rule].append(float(q(u-w1)/q(u)))
            w = w1
    return plot


if __name__=="__main__":
    main()
```

</details>

<details>
<summary>figures.py · reproduce both figures</summary>

```python figures.py
"""Draw only precomputed values. Decisions use the exact data in inexact.py."""
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import LogFormatterMathtext, NullLocator
from inexact import main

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
        "xtick.labelsize":8.5,"ytick.labelsize":8.5,"svg.hashsalt":"local-checks-18",
        "svg.fonttype":"path","text.color":ink,"axes.edgecolor":"#223d55",
        "axes.labelcolor":ink,"xtick.color":ink,"ytick.color":ink})
    fig,axes = axes_pair()
    for ax,key,title in zip(axes,["tip","stress"],["(a)  Vertical tip displacement",
                                              r"(b)  Element stress $\sigma_{xx}$"]):
        pcg,damped = np.array(plot[key])
        assert np.all(pcg>0) and np.all(damped>0)
        ax.set(xlim=(-.25,12.25),ylim=(.002,4.),xticks=range(0,13,2),
               yticks=[.003,.01,.1,1],xlabel="Local iterations per patch")
        ax.set_yticklabels(["0.003","0.01","0.1","1"])
        ax.axhspan(.002,.01,color="#e6f3ee",lw=0)
        ax.plot(damped,ls="--",color=rust,marker="s",mfc="white",ms=3.9,mew=.9,
                label="Common damping",lw=1.15)
        ax.plot(pcg,ls="-",color=green,marker="o",mfc="white",ms=3.9,mew=1,
                label="Local PCG",lw=1.2)
        ax.axhline(.01,color=ink,ls=(0,(3,2)),lw=.95,label="Tolerance")
        ax.annotate("First pass",xy=(3,pcg[3]),xytext=(.3,.00365),fontsize=8.2,
                    arrowprops={"arrowstyle":"->","color":ink,"lw":.7,"shrinkB":3.5})
        ax.set_title(title,loc="left",pad=8)
    axes[0].set_ylabel("Upper bound on absolute error")
    handles,labels = axes[0].get_legend_handles_labels()
    fig.legend(handles,labels,ncol=3,loc="lower center",bbox_to_anchor=(.5,.018),
               columnspacing=2.1,handlelength=2.8,handletextpad=.55,frameon=False)
    finish(fig,"stopping")
    fig,(ax,bx) = axes_pair()
    m,e,a = np.array(plot["ratios"]).T
    ax.set_xscale("log",base=2)
    ax.set(xticks=m,xlim=(1.75,73),ylim=(.04,1200),yticks=[.1,1,10,100,1000],
           xlabel="Diagonal parameter",ylabel="Ratio to the initial value")
    ax.set_xticklabels([str(int(v)) for v in m])
    ax.axhline(1,color=ink,lw=.65)
    ax.plot(m,a,marker="s",ms=4,color=rust,mfc="white",lw=1.15,label="Interval width")
    ax.plot(m,e,marker="o",ms=4,color=green,ls="--",mfc="white",lw=1.15,
            label="Squared energy error")
    ax.set_title("(a)  First CG step in two dimensions",loc="left",pad=8)
    bx.set(xlim=(-.2,6.2),ylim=(4e-7,2.3),xticks=range(7),yticks=[1e-6,1e-4,.01,1],
           xlabel="Outer updates",ylabel="Relative squared energy error")
    bx.plot(plot["threshold"],color=slate,marker="s",ms=5,mfc="white",lw=1.25,
            label="Threshold")
    bx.plot(plot["comparison"],color=ink,marker="o",ms=3.2,mfc="white",ls="--",
            lw=1.1,label="Line comparison")
    bx.set_title("(b)  Guarded updates on the mesh",loc="left",pad=8)
    for a in (ax,bx):
        a.legend(ncol=2,loc="lower center",bbox_to_anchor=(.5,-.38),frameon=False,
                 borderaxespad=0,fontsize=8.5,handlelength=2.2,handletextpad=.45,
                 columnspacing=1.25)
    finish(fig,"comparison")

if __name__=="__main__":
    draw(main())
```

</details>
