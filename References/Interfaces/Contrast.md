# Scalar and matrix weights for two-subdomain BDDC

[Derivation](../../docs/Blueprint/Contrast.md) · [Lean declarations](Proofs.md) · [Prior work](ScalingSources.md) · [Interface figures](scaling.pdf?raw=1) · [Reproduce](#reproduction)

Suppose two subdomains share an interface. A balancing domain decomposition by constraints (BDDC) preconditioner solves for two traces subject to common primal values, then averages them. We ask how the best scalar average depends on the information available about the local Schur forms. The answer changes when their couplings to the primal variables are hidden.

## The spectral problem

Let $A,B$ be real symmetric positive definite forms on the same finite-dimensional space $X$. Write $A[x]=x^\top A x$ and $S=A+B$. Fix a nonzero proper subspace $D$ of admissible jumps. On the partial space of pairs with $x-y\in D$, let $H$ denote the restriction of the block diagonal energy $A[x]+B[y]$. For a real scalar $t$ the averaging operator and the preconditioned action are

```math
\begin{aligned}
E_t(x,y)&=tx+(1-t)y,\\[7pt]
M_t&=E_tH^{-1}E_t^\top S.
\end{aligned}
```

The action is self-adjoint in the $S$ inner product. Its smallest eigenvalue equals one. Throughout this study $\kappa(t)$ means the ratio of its largest and smallest eigenvalues. Define the full parallel energy by minimizing over all trace pairs of a given jump,

```math
\begin{aligned}
J_d&=\min_{x-y=d}\{A[x]+B[y]\},\\[7pt]
x_{\min}&=S^{-1}Bd.
\end{aligned}
```

In the following quotient, only the jump $d$ is restricted. The common primal component is free to move during minimization. The [spectral equivalence](DualPrimal.lean#L2254) and the [attainment argument](DualPrimal.lean#L2249) give

```math
\kappa(t)=\max_{0\ne d\in D}\frac{(1-t)^2 A[d]+t^2 B[d]}{J_d}.
```

The [optimal weight](DualPrimal.lean#L2283) is unique over the real line. There is one jump $`d_*`$ attaining the maximum at this weight whose own quotient is stationary there. Consequently

```math
\begin{aligned}
t_*&=\frac{A[d_*]}{S[d_*]},\\[7pt]
\kappa_*&=\max_{0\ne d\in D}\frac{A[d]B[d]}{S[d]J_d}.
\end{aligned}
```

The proof takes limits of maximizing tests from both sides of a minimizing weight. The active directions lie in the kernel of a positive semidefinite quadratic form. In that subspace the slope takes both signs, or vanishes on one test. An intermediate value argument gives the stationary direction even at a multiple eigenvalue. The [operator orthogonality comparison](ScalingSources.md#one-active-direction) describes the abstract precedent.

The same jump gives a [relative loss bound](DualPrimal.lean#L2123) for every competing real weight $s$,

```math
\frac{\kappa(s)}{\kappa_*}\ge
1+\frac{(s-t_*)^2}{t_*(1-t_*)}.
```

For proportional forms the bound is an equality. For a measured upper bound $U$ at $s$, any nonzero test jump gives $L=A[d]B[d]/(S[d]J_d)$. The [inverse test](DualPrimal.lean#L2304) confines the unknown optimum to the interval determined by $`L(s-t_*)^2\le (U-L)t_*(1-t_*)`$. In particular $`|s-t_*|\le\frac12\sqrt{U/L-1}`$. A floating-point estimate of an upper bound would require an enclosure before it could serve as a certificate.

## Material uncertainty on reflected meshes

Use the [two-square geometry](Mesh.md) with zero displacement on the far vertical edges and natural boundary conditions on the horizontal edges. There are $n\ge2$ intervals per edge. Each cell has two right triangles. On each triangle $K$ take constant positive diffusivities $a_K,b_K$ on the two reflected sides. The Lean model sums squared leg differences with the triangle coefficients, twice the usual scalar affine element energy. A common factor cancels from the preconditioned action. The two corner nodes are primal.

Suppose $0<l\le a_K/b_K\le u$ for every triangle. Hold the complete field $b$ fixed. For a single weight used for all admissible fields $a$, the [sharp ceiling](DualPrimal.lean#L1530) is

```math
\begin{aligned}
\max_a \kappa_a(t)&=\max\{g(l,t),g(u,t)\},\\[7pt]
g(r,t)&=(1+r)\left(\frac{t^2}{r}+(1-t)^2\right).
\end{aligned}
```

The two extremal fields are $a=l b$ and $a=u b$. Coefficient comparison passes through the two independent energy minima. A weighted square then bounds the average of arbitrary trace pairs. Balancing the two endpoints gives the [unique robust weight](DualPrimal.lean#L1542)

```math
t_{\mathrm{rob}}=\frac{\sqrt{lu}}{1+\sqrt{lu}}.
```

<p align="center">
  <a href="envelope.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/envelope-mobile.svg">
      <img src="envelope.svg" width="1080" alt="The two proportional endpoint spectra cross at two thirds. A different weight minimizes the measured condition number for each mixed grid.">
    </picture>
  </a>
</p>

**Fig. 1. The same contrast interval at seven resolutions.** For $l=1/4$ and $u=16$ the robust weight is $2/3$ and the ceiling is $85/36$. The right panel compares that choice with equal averaging and with the optimum for each material pair. The [21 tests](contrast.csv) use $n=2,3,4,8,16,32,64$. At $n=64$ the mixed case gives condition numbers 4.49578, 2.35241 and 1.34500 for equal, robust and individually optimized weights. $t$ is the left weight, $\kappa$ the condition number and $n$ the number of intervals along the edge.

The mixed pattern uses zero-based cell indices $i,j$ measured from the interface and the bottom edge. Let $k=0,1$ distinguish the two triangles in each cell. Set $b=2^{((5i+3j+7k)\bmod 9)-4}$. The ratio is $1/4$ when $(i+2j+5k)\bmod 7<2$ and $16$ otherwise. Refinement changes the material pattern. The plot compares separate problems. The uniform bound follows from pointwise material comparison for all $n$.

## Two active modes on a P1 grid

<p align="center">
  <a href="patches.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/patches-mobile.svg">
      <img src="patches.svg" width="1080" alt="A soft or stiff inclusion touches the interface of two reflected triangular grids. Only the two endpoints are shared.">
    </picture>
  </a>
</p>

**Fig. 2. A single interface cell.** Each square has nine cells. On the right the diffusivity is one. On the left the middle cell adjacent to the interface has diffusivity $1/4$ in a background of $16$ in panel (a). Panel (b) interchanges these values. The white nodes allow independent jumps. The black squares share a common value on both sides. $x$ and $y$ denote the mesh coordinates.

The two reflection modes are $e=(0,1,1,0)$ and $o=(0,1,-1,0)$. In these coordinates the restrictions of $A$, $B$ and the full parallel sum are diagonal. The [rational entries](parity.csv) come from integer leg incidence vectors and exact Schur elimination. For $j=e,o$ let $u_j=A[j]/J_j$ and $v_j=B[j]/J_j$. The crossing solves

```math
\left(\frac{t_*}{1-t_*}\right)^2
=-\frac{u_e-u_o}{v_e-v_o}.
```

The [symbolic calculation](scaling.py) checks that the signs of the two slopes differ there. It forms $`d_*=e+z o`$ with $z^2=-m_e/m_o$ and $`m_j=t_* S[j]-A[j]`$, then verifies the stationary quotient exactly.

<p align="center">
  <a href="saddle.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/saddle-mobile.svg">
      <img src="saddle.svg" width="1080" alt="The even and odd jump quotients cross with opposite slopes. The stationary combination has its minimum at the crossing.">
    </picture>
  </a>
</p>

**Fig. 3. Stationarity at a crossing.** The labels give the minimizing weights. Neither parity mode alone is stationary at the optimum. The dotted curve represents their stationary combination. The vertical scales differ between the two inclusions. The parameter $t$ weights the left trace.

| Inclusion | Optimal weight | Minimum | At the robust weight | From restricted blocks |
|---|---:|---:|---:|---:|
| Soft | 0.88747 | 1.02998 | 2.08696 | 1.03817 |
| Stiff | 0.67067 | 1.85843 | 1.88341 | 1.99542 |

The final column evaluates the true condition number at the weight obtained by balancing the two generalized eigenvalue ratios of the restricted blocks alone. The [full table](patches.csv) includes both predicted weights and the odd amplitude. The [Lean grid theorem](DualPrimal.lean#L2317) covers the existence and characterization of the optimum. The numerical entries and the exact parity calculations are separate Python and SymPy checks.

## One hidden link

Let $D$ consist of $(x,y,0)$. A conductance $w$ in $[0,4]$ changes a coupling to the primal coordinate in

```math
\begin{aligned}
A_w&=\begin{pmatrix}4&0&-w\\[2pt]0&4&0\\[2pt]-w&0&5\end{pmatrix},\\[7pt]
B&=\mathrm{diag}(4,1,1).
\end{aligned}
```

The two restricted forms stay fixed while the [parallel energy](DualPrimal.lean#L2416) changes,

```math
J_d=\frac{4(24-w^2)}{48-w^2}x^2+\frac45 y^2.
```

At $w=0$ the optimum is $2/3$ with condition number $10/9$. At $w=4$ it is $1/2$ with condition number $2$. Hence [no rule using only the two restrictions](DualPrimal.lean#L2482) is optimal for every $w$.

<p align="center">
  <a href="conductance.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/conductance-mobile.svg">
      <img src="conductance.svg" width="1080" alt="The best scalar changes with the hidden conductance. The best common weight has a worst loss of approximately 6.58 percent.">
    </picture>
  </a>
</p>

**Fig. 4. A common weight for 81 conductances.** $w$ is the conductance of the variable link and $t$ the left weight. The right panel shows the ratio to the minimum at each conductance. For every $w$ in the continuous interval, the [sharp worst factor](DualPrimal.lean#L2562) of a common choice $s$ is

```math
\begin{aligned}
R(s)&=\max\{g(1,s),\,0.9\,g(4,s)\},\\[6pt]
g(r,s)&=(1+r)\left(\frac{s^2}{r}+(1-s)^2\right).
\end{aligned}
```

The [unique minimizer](DualPrimal.lean#L2554) is $s=1/(1+\sqrt{7/20})$. Its worst relative loss is approximately 6.58 percent. The sampled curves illustrate the continuous theorem.

## Four visible blocks

Can a scalar rule with access to the entire dual and primal diagonal blocks on **both** sides achieve a uniform approximation factor? Consider a pair of grounded networks. Let $p\ge1$ be a conductance ratio and set $\delta=1/(2(p+1))$. Each branch has a dual variable $x$ and a primal variable $z$. Define

```math
\begin{aligned}
H_0[x,z]&=p x^2+(p+\delta)z^2,\\[5pt]
H_1[x,z]&=p(x-z)^2+\delta z^2,\\[5pt]
L[x,z]&=x^2+\delta z^2.
\end{aligned}
```

Set $A_i=H_i\oplus L$ and $B_i=L\oplus H_{1-i}$ for $i=0,1$. Both primal variables agree across the interface. In the plots we order the two dual coordinates first. A simultaneous permutation recovers the branch ordering in Lean.

<p align="center">
  <a href="blocks.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/blocks-mobile.svg">
      <img src="blocks.svg" width="1080" alt="Two pairs of local matrices have identical diagonal blocks. Only the position of the off-diagonal coupling changes.">
    </picture>
  </a>
</p>

**Fig. 5. Four visible diagonal blocks at $p=4$.** Blank cells are zero. Only the orange entries change. A scalar chosen from the four diagonal blocks must be the same in both panels. This [identity of observations](DualPrimal.lean#L2737) holds for every $p\ge1$.

## The price of a common weight

For $i=1$ the [exact spectral endpoints](DualPrimal.lean#L2796) are one and

```math
\begin{aligned}
\kappa_1(t)&=\max\{u(t),v(t)\},\\[5pt]
u(t)&=(p+1)g(p,t),\\[5pt]
v(t)&=g(p,1-t).
\end{aligned}
```

The second network gives $\kappa_0(t)=\kappa_1(1-t)$. Both [informed optima](DualPrimal.lean#L2926) equal $p+1$, at weights $p/(p+1)$ and $1/(p+1)$ respectively. The [best common weight](DualPrimal.lean#L2880) is $1/2$, and its worst factor is

```math
\min_{t\in\mathbb R}\max_{i\in\{0,1\}}
\frac{\kappa_i(t)}{\min_s\kappa_i(s)}
=\frac{(p+1)^2}{4p}.
```

<p align="center">
  <a href="price.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/price-mobile.svg">
      <img src="price.svg" width="1080" alt="Two networks prefer opposite weights. The cost of a common weight grows with the conductance ratio.">
    </picture>
  </a>
</p>

**Fig. 6. Identical observations and different optima.** Panel (a) divides each condition number by five at $p=4$. The marked minima occur at $0.2$ and $0.8$. The best common weight costs a factor of $1.5625$. Panel (b) superposes the exact factor and [nine independently assembled pairs](penalty.csv). At $p=64$ equal averaging gives $1072.75390625$ against $65$ with the coupling known. $p$ is the conductance contrast and $t$ the left weight.

The [obstruction](DualPrimal.lean#L2934) quantifies over every deterministic rule from these four blocks to one real weight, including nonlinear rules. No finite relative factor works for all conductance ratios in this family. This statement concerns the spectral condition number. It makes no iteration-count claim and places no restriction on algorithms that read the coupling blocks, use matrix-valued weights or change the primal space. The network examples are algebraic. The separate inclusion tests use actual reflected finite element meshes.

## Matrix weights on the same data

A matrix can act differently in different jump directions. Write $A_D,B_D$ for the restrictions of $A,B$ to $D$. For a pair $x,y$ with $d=x-y\in D$, a primal-preserving linear correction returns $x-Wd$, where $W$ maps $D$ into itself. The weight of the first trace on $D$ is $I-W$. A scalar average corresponds to $W=(1-t)I$.

```math
\begin{aligned}
m_W(d)&=A_D[Wd]+B_D[Wd-d],\\[7pt]
W_0&=(A_D+B_D)^{-1}B_D.
\end{aligned}
```

The face formula is the [deluxe choice](ScalingSources.md#matrix-averaging-and-related-optimization-problems). It uses the two dual blocks. The denominator $J_d$ still involves the full trace forms. Completing the square gives the [pointwise identity](DualPrimal.lean#L3128)

```math
\begin{aligned}
m_W(d)-m_{W_0}(d)
&=(A_D+B_D)[e],\\[7pt]
e&=(W-W_0)d.
\end{aligned}
```

The right-hand side is nonnegative for every jump. The complementary projection has precisely the residual energy $m_W$. The projection comparison transfers this inequality to a stability bound for the assembled action. The [largest eigenvalue](DualPrimal.lean#L3154) is attained, and the smallest is one for every such correction. Thus $W_0$ [minimizes the condition number](DualPrimal.lean#L3242). The argument does not assume that the two restrictions commute or that the maximizing eigenspace is simple.

To compare the scalar and matrix choices, assume only $lB_D\le A_D\le uB_D$ with $0<l\le u$. Apply the two-sided averaging inequality on $D$ to the complementary projection of the split $(Wd,Wd-d)$. Its jump is $d$, so for every $W$ the [relative bound](DualPrimal.lean#L3252) is

```math
\begin{aligned}
q_t(d)&\le G(t)m_W(d),\\[7pt]
\kappa(t)&\le G(t)\kappa(W),\\[7pt]
G(t)&=\max\{g(l,t),g(u,t)\}.
\end{aligned}
```

For reciprocal endpoints $1/p,p$, equal averaging gives $G(1/2)=K(p)=(p+1)^2/(4p)$. This is a bound on a **ratio**, even for arbitrarily strong coupling to the primal variables. It gives no separate upper bound on $\kappa(W_0)$.

Fix two dual and two primal coordinates. Let $\mathcal C_p$ contain every pair of SPD forms satisfying the reciprocal comparison on the dual space. Write $O(A,B)$ for the four observed diagonal blocks and $r$ for any deterministic function of those blocks taking one real value. With $\kappa_{\min}$ the best matrix value, the [sharp guarantee](DualPrimal.lean#L3314) is

```math
\min_r\sup_{(A,B)\in\mathcal C_p}
\frac{\kappa(r(O(A,B)))}{\kappa_{\min}}
=K(p).
```

Indeed, equal weights give the upper bound in every finite dimension with nonzero proper jump space. The two networks above force the lower bound even against the best informed scalar on each system. Since scalars are admissible matrix choices, the lower bound survives the larger benchmark. On these networks, $W_0$ is [identical](DualPrimal.lean#L3356) and [attains](DualPrimal.lean#L3341) $p+1$ on each. Thus the restriction to one scalar is material. The same observations suffice for the matrix rule.

<p align="center">
  <a href="deluxe.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/deluxe-mobile.svg">
      <img src="deluxe.svg" width="1080" alt="Common update, alternative correction rules and spectral ratios">
    </picture>
  </a>
</p>

**Fig. 7. Changing the hidden couplings.** Use $p=4$. Between the two endpoints, multiply the left cross term by $\theta$ and the right one by $1-\theta$, keeping the diagonal blocks fixed. These convex combinations remain positive definite. The correction is constant, $W_0=\mathrm{diag}(1/5,4/5)$, in the two jump coordinates. Panels (a) and (b) give the update and its alternatives. Panel (c) recomputes the best scalar at each of [81 shares](corrections.csv). Panel (d) divides every condition number by the deluxe value for the same pair. At either endpoint the best scalar attains the matrix value 5. At the midpoint the values are $425/256$ and $17/16$, respectively. Their ratio is $25/16$. $\theta$ is the left share of the coupling and $t$ the left weight. The cost ratio compares the two condition numbers.

The [experiment](scaling.py) independently eliminates the common primal coordinate of each branch and tests the result against the assembled spectrum. A separate check uses 64 dense noncommuting SPD pairs in dimensions 3, 5, 8 and 13 and compares the face identity with 192 trial matrix corrections. These tests check the implementation. The proof ranges over real forms.

## Independent links

The two optima agree at the ends of the preceding sweep. In the middle, even access to the entire matrix leaves a gap. To separate these effects, vary the two strengths independently. Write $\mathcal H(q)[x,z]=H_0[x,z]-2qxz$ so that $\mathcal H(p)=H_1$. For $p\ge1$ set

```math
\begin{aligned}
A&=\mathcal H(q)\oplus L,\\[7pt]
B&=L\oplus\mathcal H(r),\\[7pt]
0&\le q,r\le p.
\end{aligned}
```

The [four observed blocks](DualPrimal.lean#L3646) do not depend on $q$ or $r$. The first two diagonal entries are $(p,1)$ on the left and $(1,p)$ on the right in dual-first order. The coupling changes the denominator of the jump quotient. At fixed jump $x$, minimizing over the shared primal coordinate and then over the dual split gives the [one-branch energy](DualPrimal.lean#L3610)

```math
\begin{aligned}
k_q&=p-\frac{q^2}{p+2\delta},\\[8pt]
J_q(x)&=\frac{k_q}{1+k_q}\,x^2,\\[8pt]
h_q&=\frac{p(1+k_q)}{(1+p)k_q}.
\end{aligned}
```

The two branches are independent. The maximum over jumps equals the larger coordinate quotient. With $a=h_q$ and $b=h_r$ the [scalar condition number](DualPrimal.lean#L3685) and the [matrix minimum](DualPrimal.lean#L3701) are

```math
\begin{aligned}
\kappa(t)&=\max\{a\,g(p,t),\,b\,g(p,1-t)\},\\[7pt]
\kappa(W_0)&=\max\{a,b\}.
\end{aligned}
```

**The optimal scalar.** Put $U=pa-b$ and $V=pb-a$. Up to a positive factor, the first cost minus the second is $U(1-t)^2-Vt^2$. Test each branch at its own minimum. If its value there dominates the other branch, it already gives a lower bound attained by the maximum. Otherwise $U,V>0$ and the two branches cross strictly between their separate minima. The [unique minimizer over all real weights](DualPrimal.lean#L3866) is

```math
t_{\mathrm{opt}}=
\begin{cases}
\dfrac{p}{p+1} & p^2V\le U,\\[9pt]
\dfrac{1}{p+1} & p^2U\le V,\\[9pt]
\dfrac{\sqrt{U}}{\sqrt{U}+\sqrt{V}} & \text{otherwise}.
\end{cases}
```

Read the tests in order. For $p=1$ the two separate minimizers coincide. The [crossing proof](DualPrimal.lean#L3797) uses the square root only in the third case.

<p align="center">
  <a href="links.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/links-mobile.svg">
      <img src="links.svg" width="1080" alt="Optimal weight and ratio to the matrix optimum for two independent couplings. Equal strengths give the greatest relative loss.">
    </picture>
  </a>
</p>

**Fig. 8. Weight and relative cost at $p=4$.** Each square represents one of [1,681 pairs](links.csv), spaced by 0.1 along either axis. The horizontal coordinate is $q$ and the vertical coordinate is $r$. The dashed line $q+r=4$ reproduces the preceding sweep. The circle marks $q=r=2$. In panel (a), interchanging the two strengths replaces the weight by its complement. In (b), the ratio is unchanged by that exchange. At the circle the [exact values](DualPrimal.lean#L3730) are $425/256$ for the scalar and $17/16$ for the matrix. The ratio is a quotient of condition numbers. $q$ and $r$ give the strengths of the left and right links.

**What remains constant.** For $q=r$ the [best informed scalar](DualPrimal.lean#L3721) is equal weighting, with ratio $K(p)$ to the matrix optimum. All other choices on that system are worse. For $q\ne r$, the optimum can move away from one half. Equal weighting itself still has the same ratio for *every* SPD completion of the crossed dual blocks, including completions that couple the two branches.

To see why, let $S_D=A_D+B_D$. The correction satisfies the [quadratic identity](DualPrimal.lean#L3515)

```math
(p+1)^2W_0(I-W_0)=pI.
```

Consequently the two complementary costs are proportional.

```math
\begin{aligned}
m_{W_0}(d)&=\frac{p}{(p+1)^2}S_D[d],\\[8pt]
q_{1/2}(d)&=\frac14 S_D[d].
\end{aligned}
```

Dividing both residual energies by the same positive $J_d$ preserves proportionality. The [least complementary bound](DualPrimal.lean#L3411) equals the top eigenvalue, including at one. Taking maxima gives the [completion identity](DualPrimal.lean#L3529)

```math
\frac{\kappa(1/2)}{\kappa(W_0)}
=\frac{(p+1)^2}{4p}.
```

The common ratio does not fix either condition number separately. In particular, it does not imply a mesh-independent iteration count.

## Two diagonal weights

A single active jump suffices for the [scalar saddle point](DualPrimal.lean#L2283). Does that conclusion survive a second independent parameter? Fix the following three-coordinate forms, with the last coordinate shared.

```math
\begin{aligned}
B&=\begin{pmatrix}
1/2&1/4&1\\[4pt]
1/4&1/2&1\\[4pt]
1&1&14
\end{pmatrix},\\[9pt]
A&=\mathrm{diag}(1,1,28)-B.
\end{aligned}
```

Both forms are [positive definite](DualPrimal.lean#L3894). Use real jumps $d=(x,y,0)$ and corrections $Wd=(sx,ty,0)$. The pair $w=(s,t)$ ranges over the entire real plane. In the averaged trace the two left weights are $1-s$ and $1-t$. Minimize $A[u]+B[u-d]$ over all three trace coordinates. The [minimizing split](DualPrimal.lean#L3918) has

```math
\begin{aligned}
u_1&=x/2+y/4,\\[5pt]
u_2&=y/2+x/4,\\[5pt]
u_3&=(x+y)/28.
\end{aligned}
```

The [completed squares](DualPrimal.lean#L3912) give the minimum $J$ and the cost $Q$ at $Wd$.

```math
\begin{aligned}
J(d)&=\frac{17(x^2+y^2)-8xy}{112},\\[8pt]
Q(w,d)&=\frac{3}{16}(x^2+y^2)\\[4pt]
&\quad +(sx-u_1)^2+(ty-u_2)^2.
\end{aligned}
```

For $d\ne0$ write $R(w,d)=Q(w,d)/J(d)$. At fixed $w$, maximizing this quotient gives the condition number by the complementary projection argument. The [operator identification](DualPrimal.lean#L5085) holds for all real diagonal entries. The identification with the trace problem uses the coordinate expansion above and the [general face calculation](DualPrimal.lean#L3154). The numerical test also assembles the full operator.

**One choice for all jumps.** At $s=t=5/8$ the [quotient is constant](DualPrimal.lean#L3941) and equals $7/4$. To rule out a better pair, consider the jumps $`d_+=(1,1,0)`$ and $`d_-=(1,-1,0)`$. Set $Q_\pm=Q(w,d_\pm)$ and define $J_\pm$ in the same way. For $\Delta=(s-5/8)^2+(t-5/8)^2$, a [weighted sum](DualPrimal.lean#L3947) eliminates both linear terms.

```math
\begin{aligned}
3Q_++Q_-&=60/32+4\Delta,\\[7pt]
3J_++J_-&=60/56.
\end{aligned}
```

If $Q(w,d)\le cJ(d)$ for all jumps, the sum gives the [lower bound](DualPrimal.lean#L3953)

```math
c\ge\frac74+\frac{56}{15}\Delta.
```

This proves [uniqueness](DualPrimal.lean#L3960) even when the two entries are allowed to differ. The ratio three to one applies to the energy inequalities before division by $J$. For the two normalized quotients the corresponding convex weights are $13/20$ and $7/20$.

**A choice for each jump.** If $xy\ne0$, put $s=u_1/x$ and $t=u_2/y$. Both squares vanish. Since $112J(d)\ge13(x^2+y^2)$, the minimum quotient is at most $21/13$. On a coordinate axis the missing component of $Wd$ must vanish. Choosing the other weight equal to one half gives the larger value $28/17$. The [axis test](DualPrimal.lean#L3993) proves sharpness.

```math
\begin{aligned}
\max_{d\ne0}\min_w R(w,d)&=\frac{28}{17}\\[7pt]
\min_w\max_{d\ne0}R(w,d)&=\frac74.
\end{aligned}
```

The [gap](DualPrimal.lean#L4005) is $7/68$. The smaller value allows the correction to depend on the jump, so it cannot be interpreted as the condition number of a fixed diagonal preconditioner. The fitting weights can grow without bound near a coordinate axis. The formula for the smaller value assumes unrestricted real weights throughout.

<p align="center">
  <a href="gap.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/gap-mobile.svg">
      <img src="gap.svg" width="1080" alt="Equal and opposite jumps give two crossing curves. Fitting weights separately produces isolated values on the coordinate axes.">
    </picture>
  </a>
</p>

**Fig. 9. The coordinate axes.** Panel (a) restricts the two weights to the line $s=t$. The larger curve gives the maximum quotient there. In (b) let $d=(\cos\theta,\sin\theta,0)$. Off the axes the optimized quotient is $21/(17-4\sin(2\theta))$. Its limit at each axis is $21/17$, marked by an open circle. The filled points are the actual values $28/17$. The plot uses degrees and repeats the horizontal direction at 180 degrees. The [table](gap.csv) samples the two panels separately at 181 weights and 181 angles. The [independent assembly](scaling.py) compares 1,681 fixed pairs on the unit square with their jump spectra. See the [operator approximation precedents](ScalingSources.md#more-than-one-test-direction) for the role of multiple directions. $\theta$ measures the jump angle in degrees.

For the same trace matrices with both entries restricted to a closed interval, the [bounded-weight calculation](Bounded.md) determines exactly when these two values separate. Plates 10–13 compare the optimizer, fitting cost and near-axis profile. Plates 14–19 vary the [primal stiffness](Phases.md), compare single jumps with mixtures and measure growth away from the optimal fixed pair. Plate 20 resolves the [sharp curvature at positive tilt](Phases.md#sharp-curvature-at-the-reference-stiffness). Plate 21 compares [real matrix tests](BlockTests.md) as the number of inputs varies. Plates 22–25 compare [probe designs](ProbeDesign.md), plates 26–27 resolve [changes in the active constraints](Corners.md), and plate 28 tests a [linear interface update](LinearStep.md). Plates 29–31 address [positive semidefinite reactions](LinearStep.md#positive-semidefinite-reactions), the trace score at the minimum gain and [nested solves](NestedErrors.md).

## Reproduction

From the repository root, use the [pinned mathematical environment](../../Verification/README.md) and the experiment dependencies. The first command compiles the Lean file, checks its axiom sets, replays the kernel and compares its two exports.

```sh
lake env python References/Interfaces/replay.py
python -m pip install -r Experiments/Figures/requirements.txt sympy==1.14.0 mpmath==1.3.0
python References/Interfaces/scaling.py
python References/Interfaces/check_scaling.py
```

The experiment builds the partially assembled stiffness matrix and compares the eigenvalues of the symmetric Cholesky transform with the smaller jump problem. Its bisection uses a maximizing direction to select a side of the optimum. The 48 steps and the matrix comparisons are floating-point checks. The two inclusion calculations independently use exact rational matrices and radicals. All ratios are dimensionless.

With Times New Roman and PyMuPDF installed, run `python References/Interfaces/draw_scaling.py`, `python Visualization/mobile_figures.py --write` and `python References/Interfaces/check_scaling.py --plates`. The vector check reads back 42,657 curve samples, 64 matrix cells, 36 mesh cells and 3,362 heatmap cells. It compares the rendered paths with formulas and tables without importing the drawing code. The [source notes](ScalingSources.md) describe the optional full-text check.
