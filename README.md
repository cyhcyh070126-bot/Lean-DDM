# Convergence and stopping criteria for domain decomposition in Lean 4

How small must an interface update be before we can trust a Schwarz iterate? We formalize two classical transmission problems in Lean 4 and Mathlib. For overlapping rectangles, we prove when a shrinking overlap still allows uniform convergence. For two adjoining materials, we derive the exact range of relaxation weights from flux balance.

<p align="center">
  <img src="Website/atlas.svg" width="780" alt="Proof atlas of Lean-DDM, with branches for imports and leaves for mathematical declarations">
</p>

The atlas follows module imports. Each leaf belongs to a named Lean declaration. The layout adapts [MIT LAMM's visualization](ThirdParty/LAMM/NOTICE). The [proof graph](dependency_graph.json) records the actual type and proof references between declarations.

[Proof index](References/ClassicIndex.md) · [Historical sources](References/Classical.md) · [Proof outlines](Blueprint/README.md) · [Verification](Verification/README.md) · [Research log](PROGRESS.md)

Download [the self-contained explorer](Website/index.html) and open it in a browser. Select **Stopping test** to vary overlap and iteration count. GitHub's file preview does not execute the controls.

## A small update can hide an error close to one

Consider the Laplace equation on $[0,2]\times[0,\pi]$ with zero boundary data. Solve first on the left rectangle up to $a=1+d$, then on the right rectangle starting at $b=1-d$. The overlap has width $2d$. Start with the trace $\sin y$ at $x=a$. Let $n=0$ denote the first pair of solves.

The true solution is zero. Separation of variables gives the following exact trajectory, with $r=\sinh(1-d)/\sinh(1+d)$.

```math
U_n(x,y)=r^{2n}\frac{\sinh x}{\sinh(1+d)}\sin y,\qquad
V_n(x,y)=r^{2n+1}\frac{\sinh(2-x)}{\sinh(1+d)}\sin y.
```

With $d=10^{-5}$ and $n=5$, a stopping tolerance of $10^{-4}$ gives two very different answers.

| Quantity | Value |
|---|---:|
| Largest change along the entire incoming interface | 0.000052506 |
| Largest error over the two rectangles | 0.999737 |

[The formal counterexample](DDM/Thin.lean#L89) covers every fixed iteration index and every positive tolerance. A sufficiently thin overlap makes the update smaller than that tolerance while the errors at the midpoint in both successive iterates exceed one minus the tolerance. For each fixed positive overlap the iterates still converge. [Reproduce the example](Blueprint/ResearchAudit.md).

## A stopping test with a guarantee

Let $0<b<a<L$ and $H>0$. Prescribe continuous data on the four sides of $[0,L]\times[0,H]$ that agree at the corners, and any continuous initial trace that matches the exterior values at both endpoints. [The rectangle theorem](DDM/Rectangle.lean#L96) constructs the iteration, proves existence and uniqueness of the global solution, and bounds the error on both subdomains.

Write $D_n$ for the maximum change from input $n$ to input $n+1$ on the line $x=a$. Let $E_n$ be the larger of the two uniform field errors. The [a posteriori estimate](DDM/Stopping.lean#L34) gives

```math
q=\frac{b(L-a)}{a(L-b)},\qquad
E_{n+k}\le \frac{q^k}{1-q}D_n,\quad k\ge 0.
```

Thus $D_n\le(1-q)\tau$ certifies $E_n\le\tau$. The factor $q$ comes from linear barriers. The test uses exact subdomain solves and a bound on the **whole** interface. A few samples need an additional interpolation estimate. [Derivation](Blueprint/Rectangle.md).

## How many iterations as the overlap shrinks?

Return to the symmetric rectangles. Let $0<d_j<1$ tend to zero and let $m_j$ be the iteration index on geometry $j$. Normalize the initial trace error to at most one. We prove

```math
\sup_{\text{admissible data}} E_{m_j}(d_j)\longrightarrow 0
\quad\Longleftrightarrow\quad
m_jd_j\longrightarrow+\infty .
```

The [Lean statement](DDM/Budget.lean#L88) uses an eventual bound for every positive tolerance, uniform over the data. The upper bound follows from $q^m\le e^{-md}$. The sine trajectory supplies the necessary lower bound. For example, $m_j=j+2$ does not suffice if $d_j=1/(j+2)$, even though the iteration count diverges.

## Two materials sharing an interface

Now split an interval at $0<c<L$. The left and right coefficients are $k_L,k_R>0$. Prescribe fixed endpoint values, independent continuous normalized sources, and continuity of the field and the physical flux. The left solve takes a Dirichlet value. The right solve takes the corresponding flux. Put weight $\omega$ on the **new** value.

[Existence and uniqueness](DDM/Layers.lean#L65) and [uniform convergence on both intervals](DDM/Layers.lean#L123) give the sharp range for convergence from every initial value.

```math
\mu=\frac{k_L(L-c)}{k_Rc},\qquad
0<\omega<\frac{2}{1+\mu},\qquad
\omega_*=\frac{1}{1+\mu}.
```

With equal lengths and $k_L=3k_R$, a half weight reverses the error without reducing it. A quarter weight recovers the exact trace in one update. Reconstructing both fields requires solving at that trace. [Worked example](Blueprint/Layers.md).

## Other formal results

| Problem | Entry points |
|---|---|
| Sequential and parallel Schwarz for the one-dimensional Poisson equation | [Local solves](DDM/Poisson.lean) · [Sequential](DDM/Schwarz.lean) · [Parallel](DDM/Parallel.lean) |
| Nonoverlapping transmission, signs and weights | [D–N and N–N](DDM/Transmission.lean) · [Dual flux](DDM/Dual.lean) · [Robin](DDM/Robin.lean) · [Conventions](DDM/Conventions.lean) |
| Two closed subspaces of a real Hilbert space | [Alternating projections](DDM/VonNeumann.lean) · [Stable splitting](DDM/Stable.lean) · [Several spaces](Blueprint/Many.md) |
| Condensation, residuals and approximate solves | [Block algebra](Blueprint/Derivation.md) · [Energy bounds](Blueprint/MatrixEnergy.md) · [Cached corrections](Blueprint/Refresh.md) |
| Operator bias, derivatives and acceleration | [Sensitivity](Blueprint/Sensitivity.md) · [Modal bounds](Blueprint/Extensions.md) · [Multisecant steps](DDM/Multisecant.lean) |

The [fixed-grid experiment](Experiments/README.md) studies a learned interface response. It is separate from the exact continuous theorems. The proofs do not certify trained weights, floating-point arithmetic or general nonlinear coupling.

## Formalization and reproduction

The project pins Lean 4.36.0 and [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With elan and Python installed, run the following from the repository root.

```sh
python Scripts/verify.py --cache
```

[Verification instructions](Verification/README.md) cover independent replay, offline checks and optional training. See [CI](https://github.com/cyhcyh070126-bot/Lean-DDM/actions), [build log](Verification/build.txt) and [module replay](Verification/replay.txt).

The [inventory](TheoremInventory.json) contains 345 named theorems and 148 definitions across 39 modules. The [classical track](Verification/formalization.json) maps 190 theorems and 67 definitions into 49 groups. [Graph conventions](GRAPH_SPEC.md) explain auxiliary declarations, edge counts and source coverage.

## Scope and attribution

[Lean-PF](https://github.com/dazhizhao/Lean-PF) inspired the presentation of the mathematical questions alongside their formal statements. [Research notes](Blueprint/ResearchAudit.md) compare the two case studies. The geometric arguments here concern rectangles and intervals. The original disk-and-square construction, general trace spaces, mesh-independent decompositions, FETI and BDDC remain on the [research roadmap](ROADMAP.md). We make no priority claim for the mathematical results.
