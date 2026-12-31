# Recovering an interface operator from measured reactions

[Project](../../README.md) · [Literature review](Sources.md) · [Numerical experiment](../../Experiments/ReactionBounds/README.md) · [Proof paths](Paths.md) · [Lean statements](claims.csv) · [Dependencies](edges.csv)

A single reaction evaluation can serve two purposes. For a prescribed displacement it constrains the error of that trial. When the displacement is free, its choice determines the uncertainty left after the measurement.

* **Check a proposal.** If the current estimate is $x$, measure its reaction. Two endpoint solves give sharp bounds on possible squared energy errors. A single lower-stiffness solve suffices for a uniform pass test. See [`stop_iff`](StoppingBand.lean#L37).
* **Choose a probe.** If the prior bounds are proportional, $B\preceq A\preceq q^2B$, query along $B^{-1}f$. In dimension at least three this direction minimizes the largest remaining compliance width over all deterministic one-column queries. For nonzero load it is the only optimal direction up to nonzero scaling. See [`One.one_query`](OneQuery.lean#L81) and [`One.optimal_iff`](OneQuery.lean#L92).
* **Return a displacement.** With general endpoints $L,U$, combine the solutions of the two endpoint problems using the spectral weight below. This is the unique minimax trace for the full positive definite interval with the exact spectral endpoint. See [`full_minimax`](FullSchur.lean#L53) and [`Sharp.unique`](EnergyMinimax.lean#L18).

The results concern a linear self-adjoint equilibrium with fixed condensed load. A neural prediction may supply the proposed displacement. The measured response that updates the guarantee must be the true action of the same linear operator at every step.

**Several measurements.** The [adaptive results](Adaptive.md) give the exact worst compliance width and squared energy guarantee after any fixed number of full reaction queries under proportional bounds and the stated dimension conditions. The lower bounds allow the next displacement to depend on every prior reaction.

The [fixed reference method](Momentum.md) attains the same minimax energy guarantee with the classical heavy-ball coefficients and a symmetric start. It avoids the two changing endpoint solves.

## Model and conventions

Let $V$ be the real trace space, $f$ a linear functional on $V$, and $A$ a symmetric stiffness. We use $A[v]=A(v,v)$ and $(Av)(w)=A(v,w)$. Order means nonnegative quadratic difference. A positive definite stiffness is assumed for inverse operations. Several forward results allow semidefinite forms. With $Ay=f$, define the loss and the compliance by

```math
E_A(x)=A[x-y],\qquad C_A=f(y).
```

The loss is a **squared** energy norm. It is twice the potential excess. All statements are deterministic. The probe returns the whole dual vector $Av$, with any known load offset removed. A measured work $A[v]$ alone does not supply this vector. In a nonoverlapping FE problem the known subdomains can be assembled into both endpoints, with the same known term added to the measured response.

For a posterior interval $[L,U]$ let $a=L^{-1}f$, $b=U^{-1}f$ and $\Delta=f(a-b)$. This is the width of all possible compliances by inverse order. The prior and posterior use the same notation when no confusion arises.

## Exact conditioning

Given $y=Av$, put $p=y-Lv$, $s=Uv-y$ and define the update for a functional $p$ by

```math
\begin{gathered} R_v(p)(x,g)=\frac{p(x)p(g)}{p(v)},\\[7pt]
L'=L+R_v(p),\\[7pt] U'=U-R_v(s). \end{gathered}
```

The zero functional contributes zero. A negative pivot or a zero pivot with a nonzero column is infeasible. Both pivots must pass and $U'-L'$ must be positive semidefinite. These conditions are also sufficient. For a true column, the Cauchy–Schwarz inequality for $A-L$ gives $R_v(p)\preceq A-L$. The upper gap gives the other inequality. Conversely both updated endpoints have the measured column. Every intermediate form must have that column because a positive form with zero energy in one direction annihilates that direction.

[`legal_iff`](ReactionData.lean#L81) and [`posterior`](ReactionData.lean#L65) prove this equivalence. Recursion over the measurements proves [`condition_exact`](ReactionData.lean#L101) and [`condition_reject`](ReactionData.lean#L122), including dependent and repeated probes. The test has no rounding tolerance. A zero pivot cannot be silently replaced by a small positive number. See [S01–S09](Sources.md#shorting-and-reaction-data).

### Work at a new trace

Let $D=U-L$. For a virtual displacement $g$, the interval of possible mixed works has center $m$ and radius $\rho$.

```math
m=\tfrac12(L+U)(x,g),\qquad
\rho=\tfrac12\sqrt{D[x]D[g]}.
```

The upper and lower ends are both attained. Cauchy–Schwarz bounds the contributions from the two positive gaps. To attain the upper end, add a rank-one correction built from a sum of the two normalized directions in the gap metric. The proof treats zero energies and opposite directions separately through the zero-column rule. Reflect the completion about the midpoint for the lower end. See [`work_extremes`](WorkRadius.lean#L89). The exact worst absolute error of a forecast $p$ after any consistent history is $|m-p|+\rho$ by [`forecast_after`](ProbeGain.lean#L122).

### When adapting the directions cannot help

For a positive form $D$ define its short along $v$ by $D_{/v}=D-R_v(Dv)$. It is the greatest positive form below $D$ that kills $v$. If $P=A-L$, $Q=U-A$, $\alpha=P[v]$, $\beta=Q[v]$, the measured width matrix is the sum of the shorts of $P$ and $Q$. The difference from the worst possible width in direction $w$ is

```math
\begin{gathered} D_{/v}[w]-(U'-L')[w]\\[7pt]
=\frac{(\beta P(v,w)-\alpha Q(v,w))^2}{\alpha\beta(\alpha+\beta)}. \end{gathered}
```

For a zero pivot the difference is zero. The midpoint column realizes the worst remaining gap in every direction. Shorting preserves order, so subsequent fixed probes preserve this domination. Follow a successful adaptive policy down the midpoint branch and freeze that sequence of probes. It meets the same simultaneous tolerances for all prescribed mixed works. See [`short_greatest`](ReactionForms.lean#L114), [`Fits.observed_gain`](ProbeGain.lean#L109) and [`no_adaptive_gain`](ProbePolicy.lean#L120).

The policy may choose any direction satisfying a fixed admissibility predicate. It receives one complete column at each step. The final forecast can use the actual data. The proof fixes the query directions only. This result does not apply to nonlinear objectives such as compliance or to randomized expected performance.

## The minimax displacement

Suppose $U\preceq q^2L$ with $q>1$. Set

```math
t=\frac{q-1}{q+1},\qquad
c=\frac{a+qb}{1+q},\qquad
B_0=t\Delta .
```

Then $E_A(c)\le B_0$ for every compatible operator. With the smallest possible $q$ and nonzero gap, for **each** trial $x$ there exists an admissible $A$ with

```math
E_A(c)=B_0,\qquad E_A(x)\ge B_0+L[x-c].
```

In particular $c$ is the unique minimax solution. The witness may depend on $x$. When $U=L$, the loss at the known solution is zero. When the load is zero, both endpoint solutions vanish. The more general form theorem [`minimax_energy`](EnergyMinimax.lean#L29) requires endpoint equilibria and a saturating direction. [`attained`](MatrixMinimax.lean#L12), [`matrix_energy`](MatrixMinimax.lean#L31) and [`schur_minimax`](MatrixMinimax.lean#L76) supply the finite-dimensional matrix version, including coincident endpoints. A loose $q$ provides an upper bound without the sharpness conclusion.

### Upper bound by a sum of squares

Define $K=(1+t)^2L-(1-t)^2U$, $y_0=((1+t)a+(1-t)b)/2$, $z=y-y_0$ and

```math
\begin{gathered} p=2ta+(1+t)z,\\[7pt] s=2tb+(t-1)z. \end{gathered}
```

Expanding the three forms and using $La=Ub=Ay=f$ gives [`energy_identity`](EnergyBalance.lean#L72).

```math
\begin{gathered} 4t\big(B_0-E_A(c)\big)\\[7pt] =K[z]+(A-L)[p]+(U-A)[s]. \end{gathered}
```

Each term is nonnegative because $K=(1-t)^2(q^2L-U)$. The proof uses no commutation assumption.

### A completion that attains the bound

Let $h$ be a top generalized direction with $Kh=0$ and $D[h]>0$. Take $z=\lambda h$. The equation $D(p,s)=0$ is a concave quadratic in $\lambda$ with leading coefficient $-(1-t^2)D[h]$ and constant $4t^2D(a,b)\ge0$. Indeed $D(a,b)=\Delta=L[a-b]+D[b]$. The two roots straddle zero. Pick one with $D(z,x-c)\le0$.

Let $A=L+R_s(Ds)$. Then $(A-L)p=0$ and $(U-A)s=0$. The two equalities give $A(y_0+z)=f$ and $4t(Ac-f)=-(1-t^2)Dz$. All three squares vanish. Expanding $E_A(x)$ around $c$ leaves a nonnegative cross term by the chosen sign and $A[x-c]\ge L[x-c]$. The construction is in [`oriented_root`](EnergyWitness.lean#L11), [`extremizer`](EnergyWitness.lean#L46), [`witness_loads`](EnergyWitness.lean#L62) and [`energy_adversary`](EnergyWitness.lean#L95). When measurements have already been made, [`conditional_energy`](EnergyMinimax.lean#L52) places the witness inside the original feasible set.

### Why two endpoint tests fail

With $L=I$, $U=\mathrm{diag}(3,9)$ and $f=e_1$, the center is $c=(1/2,0)$. The endpoint losses are $1/4$ and $1/12$. An admissible coupled stiffness and its equilibrium are

```math
\begin{aligned} A&=\begin{pmatrix}2&-2\\-2&5\end{pmatrix},\\[7pt]
y&=\begin{pmatrix}5/6\\1/3\end{pmatrix},\\[7pt]
E_A(c)&=1/3. \end{aligned}
```

A squared tolerance of $1/4$ passes at both endpoints and fails at $A$. The true worst case is $1/3$. Measuring the **unloaded** second coordinate at this $A$ collapses the whole interval. These fractions are checked by [`Pair.optimal`](CoupledExample.lean#L70), [`Pair.endpoint_trap`](CoupledExample.lean#L90) and [`Pair.one_column`](CoupledExample.lean#L99).

## What survives static condensation

Write $T$ for the trace map. A full stiffness $N$ condenses to $L$ if for each trace $x$ there is a lift $u$ with $Tu=x$ and $Nu=T^\top Lx$. This is the zero-interior-force equation. For fixed $T$ in finite dimensions, suppose the positive definite forms $N\preceq M$ condense to $L,U$ respectively. Then

```math
\{S_T(K):N\preceq K\preceq M\}=[L,U].
```

One inclusion follows from minimizing the full quadratic energy at a fixed trace. For the reverse, express condensation by $L^{-1}=T N^{-1}T^\top$. Inversion reverses order. It remains to show that compressing a full interval fills the interval between its compressed bounds.

Let $D$ be the gap to be compressed by $E$, $B=E^\top DE$, and $0\preceq F\preceq B$. Solve $BR=E^\top D$. The range condition holds since $Bv=0$ implies $DEv=0$. The nonnegative energy of $z-ERz$ gives $R^\top BR\preceq D$. Also $RE-I$ takes values in the kernel of $B$, which is in the kernel of $F$. Thus $G=R^\top FR$ is between zero and $D$ and $E^\top GE=F$. Apply this to the inverse interval and invert back. See [`project`](Compression.lean#L29), [`compress_interval`](Compression.lean#L93), [`inverse_order`](InverseForms.lean#L64), [`trace_interval`](TraceInterval.lean#L66) and [`sampled_lift`](TraceInterval.lean#L101).

[`block_trace`](FullSchur.lean#L23) derives the hypothesis from the existing block equations. [`full_minimax`](FullSchur.lean#L53) gives sharpness over the unrestricted interval **before** condensation. A dense admissible completion can violate element sparsity or a material parametrization. For restricted material families the upper bound remains useful, while the same worst case may be unattainable. A changing condensed load requires separate control.

## Testing a proposed displacement

An iterate from a Schwarz sweep, a quasi-Newton update or a neural operator will usually differ from the minimax trace. Fix that iterate $x$ before deciding whether to accept it.

### Before measuring the reaction

For any equilibrium $Ay=f$ and any test $v$, expand the difference of the two energies.

```math
\begin{gathered} A(x+v,x-v)-2f(x-v)\\[7pt] =E_A(x)-E_A(v). \end{gathered}
```

The right side has maximum $E_A(x)$, attained at $v=y$. Thus to certify $E_A(x)\le \varepsilon$ for **all** compatible operators, it is necessary and sufficient to have

```math
\begin{aligned} &m(x+v,x-v)+\rho(x+v,x-v)\\[7pt] &\quad-2f(x-v)\le\varepsilon\quad\text{for every }v. \end{aligned}
```

Here $m,\rho$ use the mixed work formula above. The maximizing completion can depend on the test. The quantifiers commute because both are universal. Existence of equilibria is needed for the converse. See [`potential_gap`](TrialEnergy.lean#L17), [`trial_iff`](TrialEnergy.lean#L41) and [`finite_trial`](LocalAssembly.lean#L16).

For a finite family with independent local bounds, assemble $A=\sum_i R_i^\top A_i R_i$. Replace $m+\rho$ by the sum of the local values on $R_i(x+v),R_i(x-v)$. Separate extremizers at the same $v$ attain this sum. [`network_trial`](LocalAssembly.lean#L69) allows rectangular maps and singular local lower bounds, with positive definiteness of the assembled lower form on a finite-dimensional trace space. A common uncertain material parameter can prevent independent choices. Then the summed test remains sufficient. It need not be necessary.

### One auxiliary solve

Testing every $v$ can be difficult. For $r^2<1$, put $K=L-r^2U$, $H=U-r^2L$. Suppose $K\succeq0$ and solve $Kz=(1-r^2)f-rDx$. Define

```math
P_r(x)=\frac{H[x]+K[z]}{1-r^2}-2f(x).
```

The following identity gives a sufficient bound, including singular $K$ when the equation is consistent.

```math
\begin{aligned} &(1-r^2)(P_r(x)-E_A(x))\\[7pt] &\quad=K[z-y]+(A-L)[y-rx]\\[7pt] &\qquad+(U-A)[x-ry]. \end{aligned}
```

If $D(z-rx,x-rz)=0$, splitting the gap by a rank-one form makes the last two terms vanish at $y=z$. The auxiliary equation implies equilibrium for this completion. See [`certificate_identity`](TrialBound.lean#L38), [`certified_trial`](TrialBound.lean#L49) and [`matched_trial`](TrialBound.lean#L69). The matching condition is a hypothesis. Existence of a matching pair for every trial is left open here.

### After measuring the reaction

Measure $Ax$ and update both bounds. Reuse $L,U$ for the new endpoints. Now $Lx=Ux=Ax$, so only the compliance term in $E_A(x)=A[x]-2f(x)+C_A$ varies. By inverse order,

```math
\begin{gathered} E_U(x)\le E_A(x)\le E_L(x),\\[7pt] E_L(x)-E_U(x)=\Delta . \end{gathered}
```

Both bounds are attained. **Accept** if $E_L(x)\le\varepsilon$. **Reject** if $E_U(x)>\varepsilon$. Otherwise, admissible completions give opposite decisions. Checking the upper error needs only the lower stiffness solve. See [`stopped_band`](StoppingBand.lean#L23) and [`stop_iff`](StoppingBand.lean#L37). The [nonmatching FE experiment](../../Experiments/ReactionBounds/README.md) tests a frozen neural trace and a corrected trace separately. Only the frozen trace has been queried.

## What a sequence of center queries buys

Take any nested positive definite forms $L\preceq G\preceq H\preceq U\preceq q^2L$ in finite dimension with $q>1$. Suppose $Gc=Hc$ at the current center. The next endpoints after an exact center query satisfy this condition. Write $d=(G^{-1}-H^{-1})[f]$ for their compliance width. Then [`center_step`](Contraction.lean#L47) proves

```math
d\le t^2\Delta,\qquad t=\frac{q-1}{q+1}.
```

To see the source of the square, let $r=f-Gc=f-Hc$, $g=G^{-1}[r]$, $h=H^{-1}[r]$. Expanding at $c$ gives $d=g-h$. The positive inverse differences $J_1=L^{-1}-G^{-1}$ and $J_2=H^{-1}-U^{-1}$ remove width $s=J_1[f]+J_2[f]=\Delta-d$. The formula for $c$ implies $g+qh=-J_1(f,r)+qJ_2(f,r)$. Cauchy–Schwarz on the direct sum followed by $L^{-1}\preceq q^2 U^{-1}$ gives

```math
\begin{aligned} (g+qh)^2&\le s(J_1[r]+q^2J_2[r])\\[7pt] &\le s(q^2h-g). \end{aligned}
```

The difference between $(q-1)^2(g+qh)^2$ and $4q(q^2h-g)(g-h)$ equals $(q+1)^2(g-qh)^2$. For $d>0$ this yields $4qd\le (q-1)^2s$, as required. The case $d=0$ is immediate. No common eigenbasis is needed.

The original cap still holds after each update. Iterating gives [`center_run`](CenterRun.lean#L37), with $c_n$ formed **after** the first $n$ measurements.

```math
\Delta_n\le t^{2n}\Delta_0,\qquad E_A(c_n)\le t^{2n+1}\Delta_0 .
```

These are bounds on uncertainty after obtaining exact columns. They include neither the cost of the endpoint solves nor a convergence rate for neural iteration. Compare the [polynomial and quadrature results](Sources.md#conjugate-gradients-and-inverse-quadratic-forms).

### A sharp family for one step

For $L=I$, $U=q^2I$, $f=e_1$, put $z=\sqrt{q/2}$ and $d_0=(q-1)z$. At $c=e_1/q$ the following two matrices return the same reaction.

```math
\begin{aligned} G_2&=\begin{pmatrix}q&d_0\\d_0&1+q(q-1)/2\end{pmatrix},\\[7pt]
H_2&=\begin{pmatrix}q&d_0\\d_0&q^2-(q-1)/2\end{pmatrix}. \end{aligned}
```

The changes from the outer endpoints are rank one. The remaining gap is diagonal with second entry $(q^2-1)/2$. Solving the two systems gives exactly $t^2(1-q^{-2})$. See [`Pair.cuts`](RateExample.lean#L75) and [`Pair.sharp_rate`](RateExample.lean#L136). This proves one-step sharpness for every $q>1$. A [separate adversarial construction](Adaptive.md#separation-in-compliance) addresses the successive steps.

## Optimal choice of a single query

Fix $B\succ0$, $f=Ba$, $q>1$, and the entire prior $[B,q^2B]$ in real finite dimension at least three. A deterministic query $w$ is chosen before observing the unknown system. Say it resolves tolerance $\delta$ if **every** pair $G,H$ in the prior with $Gw=Hw$ satisfies $C_G-C_H\le\delta$. The two operators need not be ordered. Swapping them gives the absolute difference bound. The objective is the full width, twice the worst absolute error of the midpoint compliance estimate.

[`One.one_query`](OneQuery.lean#L81) gives the exact threshold and [`One.optimal_iff`](OneQuery.lean#L92) identifies all optimizers.

```math
\begin{gathered}
\exists w\ \text{resolving }\delta\\[7pt]
\iff t^2(1-q^{-2})f(a)\le\delta,\\[7pt]
w\ \text{resolves }t^2(1-q^{-2})f(a)\\[7pt]
\iff a\in\mathrm{span}\{w\}.
\end{gathered}
```

For the upper bound, $c=a/q$. Any two systems giving the same response lie between the same updated bounds. Apply the one-step theorem to these bounds. Nonzero rescaling preserves the information. See [`One.resolves_center`](OneQuery.lean#L15) and [`One.on_ray`](OneQuery.lean#L29).

For the lower bound, normalize a nonzero $w$ to $d$ in the $B$ metric. Choose a $B$-unit $h$ orthogonal to both $d$ and $a$. This is where dimension three enters. Let $Jx=(B(d,x),B(h,x))$ and $C=B-J^\top J$. The residual form $C$ is positive semidefinite and kills both directions. Lift the planar pair above by setting

```math
G=C+J^\top G_2J,\qquad H=q^2 C+J^\top H_2J .
```

Both lie in the prior and their columns at $w$ coincide. Write $s=f(d)$ and $p=a-sd$. On the plane the load is $(s,0)$. Off the plane the two solutions are $p$ and $q^{-2}p$. Therefore

```math
\begin{aligned} C_G-C_H&=(1-q^{-2})\big(t^2s^2+B[p]\big)\\[7pt]
&=t^2(1-q^{-2})f(a)\\[7pt] &\quad+(1-q^{-2})(1-t^2)B[p]. \end{aligned}
```

A nonzero transverse component makes the guarantee strictly worse. The zero query leaves the whole prior width. If $f=0$, every query is optimal. See [`One.hidden`](ProbePlane.lean#L32), [`One.plane_order`](HiddenPair.lean#L47), [`One.exact_separation`](OneLower.lean#L42), [`One.plane_lower`](OneLower.lean#L55) and [`One.idle`](OneLower.lean#L79). For $q=2$ the optimal fraction of the original width is $1/9$. With $B=I$ and unit load, the lower bound on this fraction rises to $5/9$ for a query making a $45^\circ$ angle with the load.

This argument concerns one query, a fixed load and proportional endpoints. The general one-step inequality permits nonproportional endpoints. [Several adaptive queries](Adaptive.md) admit a proof for proportional bounds. Optimality for nonproportional endpoints, noisy reactions and structured coefficient classes remains separate. [Related work and priority](Sources.md#source-status-and-priority) distinguish records we checked from leads.

## Reproduction

From the repository root with the [pinned toolchain](../../lean-toolchain), run

```sh
python Verification/Scripts/cache.py
lake build
lake env python Verification/Scripts/recheck_atlas.py --probes
lake env python Verification/Scripts/recheck_atlas.py
```

The focused command recompiles the 39 modules against the built core. The last command also replays the earlier supplements and compares their archived exports. [The checker](../../Verification/Scripts/probes.py) compares source hashes, Lean types, axiom sets and direct type and term references. The full run writes joint tables in its printed audit directory. See [counts](counts.json), [sources](sources.csv), [claims](claims.csv), [edges](edges.csv) and [paths](Paths.md). A source location can also refer to generated declarations. Among the 245 source-located theorem declarations in this chapter, 236 are explicit theorems and nine are Lean projections for fields of [Split](GameSpace.lean#L41). Counts are not measures of originality. The [experiment](../../Experiments/ReactionBounds/README.md) has a separate numerical check.
