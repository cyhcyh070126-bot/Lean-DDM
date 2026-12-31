# Restriction of Newton corrections to the interface

[Full and reduced residuals](https://arxiv.org/pdf/2103.16999v1#page=12) · [Preconditioned equation](https://arxiv.org/pdf/1605.04419v1#page=3) · [Earlier comparison](ClaimAudit.md)

## A nonlinear restriction principle

Dolean et al., equation (2.6), apply Newton's method to a residual built from a Schwarz sweep. Chaouqui, Gander, Kumbhar and Vanzan, Theorem 4.2, compare the resulting full and substructured iterations. To distinguish the two residuals, write $F:E\to E$ for the full one and $G:S\to S$ for the reduced one. Let $R:E\to S$ be a bounded linear restriction. It need not have a two-sided inverse.

The structural hypothesis of equation (4.11) is

```math
RF(u)=RF(PRu)=G(Ru).
```

For a bounded linear extension $P$ with $RP=I$ and $G(v)=RF(Pv)$ the first equality is exactly the assertion that the restricted residual depends only on the restricted state. At a full state $u$, let $A=DF(u)$ and $B=DG(Ru)$. Differentiate the identity $RF=G\circ R$ as an identity of functions. The chain rule and uniqueness of the Fréchet derivative give $RA=BR$. Agreement of the values at one state would be insufficient for this step.

Use subtractive corrections $u^+=u-s$ and $v^+=v-t$ starting from $v=Ru$. If $As=F(u)$ and $Bt=G(Ru)$, then $B(Rs-t)=0$. Injectivity of $B$ gives the same restricted next state. Induction yields equality of the iterates as long as the required derivatives and corrections exist and the reduced derivative is injective at each step. The inverse-Jacobian formulas in the paper supply such corrections. This proof also covers a compatible singular full system when a full correction exists.

## If a local response or a linear solve is approximate

For arbitrary linearizations and states with the same initial trace, define the true solve residuals and the two model discrepancies by

```math
\begin{aligned} r_F&=As-F(u),\\[7pt]
r_G&=Bt-G(Ru),\\[0.7em]
d_0&=RF(u)-G(Ru),\\[7pt]
D&=BR-RA. \end{aligned}
```

The mismatch has the exact signed decomposition

```math
B(v^+-Ru^+)=d_0+Ds+Rr_F-r_G.
```

Thus cancellation can preserve agreement even when neither linear solve is exact. If $\beta\lVert w\rVert\le\lVert Bw\rVert$ for all $w$ with $\beta>0$, a sufficient bound is

```math
\begin{gathered} \lVert v^+-Ru^+\rVert\\[7pt]
\le\frac{\begin{gathered}\lVert d_0\rVert+\lVert D\rVert\lVert s\rVert\\[5pt]{}+\lVert R\rVert\lVert r_F\rVert+\lVert r_G\rVert\end{gathered}}{\beta}.
\end{gathered}
```

The identity is local to a common starting trace. A bound valid from different starting traces requires control of the propagation of the prior mismatch. A scalar test isolates the derivative term. At zero let $F(x)=1+x$, $G(x)=1+2x$ and $R=I$. Then both residuals equal one. The exact Newton updates give $-1$ and $-1/2$. Their separation is $1/2$ even with zero solve errors. A lower stability bound on $B$ and a norm bound on $D$ are mathematical inputs. The present calculation does not estimate them from a trained network.

## Different states after the first correction

Let $V_n$ denote the reduced update at step $n$ and let $v_{n+1}=V_n(v_n)$. At the projected state define $t_n=Ru_n-V_n(Ru_n)$. These corrections at the projected states can differ from the corrections at the computed interface states. The preceding local bound applies to $V_n(Ru_n)-Ru_{n+1}$. Call its upper bound $b_n$. If $V_n$ has a nonnegative Lipschitz bound $q_n$ between $v_n$ and $Ru_n$, the triangle inequality gives

```math
e_{n+1}\le q_n e_n+b_n,\qquad
e_n=\lVert v_n-Ru_n\rVert .
```

Start $a_0=e_0$ and set $a_{n+1}=q_n a_n+b_n$. Then $e_n\le a_n$ by induction. An error tolerance $\tau$ is invariant if $e_0\le\tau$ and $q_n\tau+b_n\le\tau$ at every step. This is a sufficient budget for agreement of two trajectories. Even exact agreement does not establish convergence to a zero of the original residual. Estimating the local budget may require an extra evaluation at the projected state.

## Equal linear-solver tolerances can disagree

[Dembo, Eisenstat and Steihaug (1982)](https://epubs.siam.org/doi/10.1137/0719025) study forcing terms for inexact Newton convergence. Here the question is agreement between two solves. Under exact restriction and derivatives, $\lVert r_F\rVert\le\eta\lVert F(u)\rVert$ and $\lVert r_G\rVert\le\eta\lVert G(Ru)\rVert$ with $\eta\ge0$ imply

```math
\beta\lVert v^+-Ru^+\rVert
\le 2\eta\lVert R\rVert\lVert F(u)\rVert .
```

The factor two is attainable even for $0<\eta<1$. Take identity residuals, derivatives and restriction, and start both scalars at one. The subtractive corrections $1+\eta$ and $1-\eta$ both meet the same relative tolerance. The next states are $-\eta$ and $+\eta$. In contrast, matching the restricted signed residual makes the two next states identical, even with a nonzero residual. This is a worst-case comparison of admissible corrections. A particular implementation need not generate both signs.

## Correspondence with Lean

- [Restriction to a fiber](RestrictedNewton.lean#L27) gives the structural condition. [Differentiation](RestrictedNewton.lean#L39) and [inverse commutation](RestrictedNewton.lean#L73) recover [equation (4.14)](https://arxiv.org/pdf/2103.16999v1#page=13). [Exact iterates](RestrictedNewton.lean#L82) implements the implication of Theorem 4.2. It assumes the identity of the residual functions. It does not construct the subdomain solution operators.
- [The signed identity](NewtonDefect.lean#L23), [the bound](NewtonDefect.lean#L40), [matching residuals](NewtonDefect.lean#L54) and [the scalar witness](NewtonDefect.lean#L70) separate model errors from linear solve errors.
- [The relative bound](NewtonBudget.lean#L17) and [its sharpness](NewtonBudget.lean#L40) concern one common starting state. [Trajectory comparison](NewtonBudget.lean#L54) allows any upper recurrence. [The invariant tolerance](NewtonBudget.lean#L69) takes $b_n=2\eta_n\lVert R\rVert\lVert F(u_n)\rVert/\beta_n$ with exact restriction at every step.

The second and third groups are deductions for this comparison. They carry no claim of priority. [Rows R and SR](passages.csv) describe the narrower scope of earlier `DDM.HybridNewton` declarations. These separate [proof references](newton_graph.csv) record the new argument.
