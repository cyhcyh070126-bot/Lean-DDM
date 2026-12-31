# Optimal recovery with one fixed reference stiffness

[Adaptive lower bound](Adaptive.md) · [Solver theorem](MomentumRun.lean#L52) · [Query implementation](MomentumPlan.lean#L49) · [Reproduction](../../Experiments/ReactionBounds/stress.py) · [Literature](Sources.md#conjugate-gradients-and-inverse-quadratic-forms)

The center strategy maintains two updated bounds. For the full proportional prior, a second implementation reaches the same **worst-case squared energy guarantee** with one fixed reference system. It does not compute the data-dependent posterior, and its trace generally differs from the center. The distinction matters if the goal is a stopping certificate for a particular input.

## Algorithm

Assume $B\succ0$, $B\preceq A\preceq q^2B$, $q>1$, $a=B^{-1}f$ and $Ay=f$. Let $t=(q-1)/(q+1)$. Use the following symmetric initialization and constant coefficients.

```math
\begin{gathered} x_{-1}=-a/q,\qquad x_0=a/q,\\[7pt]
\begin{aligned}x_{k+1}&=x_k+t^2(x_k-x_{k-1})\\[6pt]&\quad+\frac{4}{(q+1)^2}B^{-1}(f-Ax_k).\end{aligned} \end{gathered}
```

These are the classical Polyak heavy-ball coefficients in the reference metric, with spectral endpoints $1$ and $q^2$. See [K12–K15](Sources.md#conjugate-gradients-and-inverse-quadratic-forms). The starting pair is part of the guarantee. There is one initial solve for $a$. Every further step uses one full unknown reaction at the current trace, one more solve with the **same** $B$ and vector arithmetic. A fixed factorization may be reused. Obtaining and applying it still has a cost.

[Momentum.solver](MomentumRun.lean#L52) proves the following estimate at every integer $n\ge0$.

```math
A[x_n-y]\le t^{2n+1}(1-q^{-2})f(a).
```

[Momentum.implements](MomentumPlan.lean#L49) constructs the policy and its output function using only a reference solver $S$ satisfying $B(Sg)=g$. [The output identity](MomentumPlan.lean#L31) shows that decoding the observed column list agrees with the recurrence. The upper bound holds in every finite dimension. The [energy lower bound](GameEnergy.lean#L99) proves optimality among deterministic policies when the dimension is at least $2n+2$.

## Proof by a quadratic identity

Put $s=(q^2-1)/2$ and define $Z$ by $A=B(I+s(I+Z))$. In this notation $B$ acts from vectors to dual vectors. The bounds imply $-B[x]\le B(Zx,x)\le B[x]$. Symmetry gives $B(Zx,v)=B(x,Zv)$. Apply the lower inequality to $x-Zx$ and the upper one to $x+Zx$, then add to obtain $B[Zx]\le B[x]$. Also $Z$ is self-adjoint in the $A$ metric. With $w=x+Zx$,

```math
\begin{aligned} &A[x]-A[Zx]\\[7pt] &\quad=B[x]-B[Zx]\\[7pt] &\qquad+s\big(B[w]-B(Zw,w)\big)\\[7pt] &\quad\ge0 . \end{aligned}
```

This is the [contraction argument](MomentumScale.lean#L38). For $e_k=x_k-y$, the solver equation gives $e_{k+1}=-2tZe_k-t^2 e_{k-1}$. Introduce $v_0=sy/q$. Direct substitution gives $e_0=Zv_0+t v_0$ and $v_0-Z^2 v_0+Ze_0=-t e_{-1}$. Whenever the latter relation holds at step $k$, set

```math
\begin{gathered} v_{k+1}=-t(e_k+Zv_k),\\[7pt] e_{k+1}=Zv_{k+1}+t v_k . \end{gathered}
```

The second equation agrees with the error recurrence and the relation propagates. The auxiliary vector is used in the proof only. Define $\mathcal E(e,v)=A[e]+A[v]-A[Zv]$. The contraction gives $\mathcal E(e,v)\ge A[e]$. Expanding the two updates and using self-adjointness cancels the cross terms.

```math
\begin{gathered} \mathcal E(e_{k+1},v_{k+1})=t^2\mathcal E(e_k,v_k),\\[7pt]
\mathcal E(e_0,v_0)=t(1-q^{-2})f(a). \end{gathered}
```

The [identity](MomentumIdentity.lean#L18), [propagation](MomentumIdentity.lean#L31) and [initial value](MomentumRun.lean#L14) prove the estimate by induction. No eigendecomposition is required.

## Testing the initialization

Take $B=1$, $A=4$, $f=1$ and $q=2$. With the prescribed start the first iterate is $1/6$, giving squared loss $1/36$. If both initial iterates are $1/2$, the same coefficients give $x_1=1/18$, with squared loss $49/324$. Thus using identical starting iterates can break the sharp guarantee.

[The rational tests](../../Experiments/ReactionBounds/stress.py) check three ratios and three systems per ratio for ten steps. A nonorthogonal shear gives a nondiagonal reference. Both proportional endpoint choices attain the bound at every step. The third system has an interior eigenvalue. These tests cover exact linear arithmetic. An approximate solve, a learned reaction, floating-point propagation or a nonlinear material calls for a separate analysis. No wall-clock advantage has been established.
