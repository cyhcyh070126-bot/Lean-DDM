# Vertex BDDC on two reflected P1 meshes

[Lean proof](DualPrimal.lean#L862) · [Proof dependencies](Proofs.md) · [Matrix assembly](mesh.py) · [Five figures](mesh.pdf?raw=1)

For distinct material patterns on the two sides, see [scalar averaging under material uncertainty](Contrast.md#material-uncertainty-on-reflected-meshes).

Take two unit squares with a common vertical edge. For a matching reflected triangulation, the local Schur forms differ only by their positive scalar coefficients $a$ and $b$. This symmetry determines both eigenvalues of the preconditioned interface operator. For $n\ge 2$, assign weight $t$ to the left trace and $1-t$ to the right trace. The spectral condition number is

```math
\kappa=1+\frac{((a+b)t-a)^2}{ab}.
```

Here $n$ counts intervals along one side. Refinement increases the dimension of the local correction space and leaves the two coarse degrees of freedom fixed. The calculation below identifies the operator through the equations solved on the partially assembled interface. It also exhibits vectors attaining the extremal eigenvalues.

## Assembly of the common edge

Consider scalar diffusion on $[-1,1]\times[0,1]$. Prescribe zero values at the two outer vertical sides and use homogeneous natural conditions at the top and bottom. Each square has $n^2$ cells of width $h=1/n$. Local column numbers increase away from the interface on both sides. In these local coordinates each cell has right angles at its southwest and northeast vertices.

<p align="center">
  <a href="assembly.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/assembly-mobile.svg">
      <img src="assembly.svg" width="1080" alt="Two matching reflected grids and the partial assembly of the five interface nodes">
    </picture>
  </a>
</p>

**Fig. 1.** For $n=4$ the common edge has five nodes. The partially assembled system identifies the two endpoints and keeps three independent interior values per side. There are eight partially assembled unknowns. After averaging, five values describe the continuous trace. $x$ and $y$ locate the mesh vertices.

For two affine functions on a right triangle, let $d_x,d_y$ and $e_x,e_y$ denote the nodal differences along its two legs. For unit diffusivity, the contribution of a triangle $T$ is

```math
\begin{aligned}
a_T(d,e)&=\frac{h^2}{2}\left(\frac{d_x e_x}{h^2}+\frac{d_y e_y}{h^2}\right)\\[9pt]
&=\frac{d_x e_x+d_y e_y}{2}.
\end{aligned}
```

The [grid map](DualPrimal.lean#L425) stores four such differences per square, two per triangle. The [element identity](DualPrimal.lean#L444) and [sum over all legs](DualPrimal.lean#L791) give the discrete bilinear form. Horizontal differences determine every nodal value by following a row to the grounded outer side. Hence the difference map is [injective](DualPrimal.lean#L448). Lean equips its range with the Euclidean product, twice the unit-coefficient stiffness form. This common factor cancels from the constrained solve.

Take the orthogonal complement of the kernel of the trace. Every edge vector has an extension, for instance by copying it into the free columns. The [trace isomorphism](DualPrimal.lean#L523) therefore gives a unique discrete harmonic extension $Hz$ of each trace $z$. Here $H$ denotes the linear extension map. For any field $v$ with trace $z$,

```math
\lVert v\rVert_A^2
=\lVert Hz\rVert_A^2+\lVert v-Hz\rVert_A^2.
```

The [identity](DualPrimal.lean#L830) characterizes elimination of interior unknowns by energy minimization. In nodal coordinates the unit local form is the Schur complement

```math
S=A_{\Gamma\Gamma}-A_{\Gamma I}A_{II}^{-1}A_{I\Gamma}.
```

The [assembled bilinear form](DualPrimal.lean#L814) uses the same local extension on both sides by reflection. In these coordinates it is $S_\Gamma=aS+bS$. In the independent [matrix calculation](mesh.py), a second construction joins the two stiffness matrices before elimination and checks the resulting matrix against the sum of local Schur complements.

## Energy-minimizing vertex functions

On the harmonic space, let $C$ extract the lower and upper endpoint values. The [endpoint map is onto](DualPrimal.lean#L534) because an arbitrary pair extends to an edge vector. The corner-free space and its energy-orthogonal complement therefore satisfy

```math
\begin{aligned}
D &= \ker C, & \dim D &= n-1,\\[6pt]
V_0 &= D^{\perp_S}, & \dim V_0 &= 2.
\end{aligned}
```

The inverse of the [restricted corner map](DualPrimal.lean#L561) applied to $(1,0)$ and $(0,1)$ gives the two basis functions. For either endpoint vector the [energy identity](DualPrimal.lean#L838) splits the energy of any admissible trace into its minimum and the squared distance from the minimizer. The [dimension argument](DualPrimal.lean#L564) uses the trace isomorphism and orthogonality.

<p align="center">
  <a href="coarse.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/coarse-mobile.svg">
      <img src="coarse.svg" width="1080" alt="Lower and upper coarse functions on two twelve by twelve grids with a shared scale">
    </picture>
  </a>
</p>

**Fig. 2.** For these fields $n=12$. The square identifies the prescribed unit value. The opposite corner has value zero. White contours mark 0.10, 0.25, 0.50 and 0.75. The two halves use the same color scale. In the matrix computation, the two columns of $\Phi$ take the prescribed values at the corners and solve $S_{DD}\Phi_D=-S_{DC}$ at the remaining nodes. The assembled coarse matrix is $(a+b)\Phi^{\mathsf T}S\Phi$. The two plots use the same scale for the coarse basis on the mesh with coordinates $x$ and $y$.

## The constrained solve

Write $u=c+d$ with $c\in V_0$ and $d\in D$. The pair $(x,y)$ is admissible when $x-y\in D$, or equivalently when its [endpoint values agree](DualPrimal.lean#L821). Write $E_t(v,w)=tv+(1-t)w$ and use the unit local energy product. Applying the preconditioner to $S_\Gamma u$ determines an admissible pair $(x,y)$ by the following equation for every test pair with $v-w\in D$.

```math
\begin{aligned}
&a\langle x,v\rangle_S+b\langle y,w\rangle_S\\[6pt]
&\quad=(a+b)\langle u,E_t(v,w)\rangle_S.
\end{aligned}
```

Testing with common coarse functions fixes the coarse component at $c$. The two families of independent local variations give

```math
\begin{aligned}
x &= c+\frac{(a+b)t}{a}\,d,\\[9pt]
y &= c+\frac{(a+b)(1-t)}{b}\,d.
\end{aligned}
```

The [Lean substitution](DualPrimal.lean#L593) checks the equation for every admissible test pair. Testing the difference of two solutions against itself gives [uniqueness](DualPrimal.lean#L611). Thus the [averaged solution](DualPrimal.lean#L653) has the action

```math
K_tu=E_t(x,y)=c+\gamma d.
```

The factor multiplying the fine component is

```math
\gamma=(a+b)\left(\frac{t^2}{a}+\frac{(1-t)^2}{b}\right).
```

For example, on a 16-interval edge take $a=1$, $b=16$, $c=\Phi(0.2,0.8)^{\mathsf T}$ and $d_j=0.55\sin(2\pi j/16)$. The [nodal comparison](correction.csv) solves the constrained equations with the load $S_\Gamma u$. The equal average multiplies the fine component by $289/64$. Coefficient weighting returns the reference trace.

<p align="center">
  <a href="correction.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/correction-mobile.svg">
      <img src="correction.svg" width="1080" alt="The reference trace split into two components and its two averaged corrections">
    </picture>
  </a>
</p>

**Fig. 3.** The ordinate in panel (b) is the result of applying $K_t$ once. Both rules preserve the endpoint values. The blue line and green circles coincide at the 17 nodes for coefficient weighting. $y$ measures height along the interface.

## Spectrum and refinement

The operator is [symmetric](DualPrimal.lean#L707) and [positive definite](DualPrimal.lean#L714) in the local energy product. The two invariant spaces span the trace space. Each has positive dimension for $n\ge 2$, so the [two spectral extrema](DualPrimal.lean#L736) are attained. Completing the square gives

```math
\gamma-1=\frac{((a+b)t-a)^2}{ab}\ge 0.
```

The [condition number](DualPrimal.lean#L769) is the ratio of the largest to the smallest eigenvalue in this product. The [refinement theorem](DualPrimal.lean#L868) compares any two admissible resolutions with the same parameters. The [unique minimizing weight](DualPrimal.lean#L644) is $t=a/(a+b)$, at which the [preconditioned operator is the identity](DualPrimal.lean#L668). For equal averaging the ratio is $(a+b)^2/(4ab)$. At $n=1$ the fine space has dimension zero and the only eigenvalue is one.

<p align="center">
  <a href="refinement.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/refinement-mobile.svg">
      <img src="refinement.svg" width="1080" alt="Spectral condition number under refinement and dependence on the left weight">
    </picture>
  </a>
</p>

**Fig. 4.** Panel (a) uses logarithmic axes. The six resolutions have 2, 4, 8, 16, 32 and 64 intervals per side. In panel (b), $n=16$ and $b/a=16$. The line is the formula and the hollow circles are matrix calculations at 41 equally spaced weights. The filled markers identify the two rules. $n$ counts intervals per side, $t$ is the weight on the left trace and $\kappa$ is the spectral condition number.

The table compares $\kappa$ for the two weight choices at each coefficient ratio.

| $b/a$ | $t=1/2$ | $t=a/(a+b)$ |
|---:|---:|---:|
| 1 | 1 | 1 |
| 4 | 1.5625 | 1 |
| 16 | 4.515625 | 1 |
| 64 | 16.50390625 | 1 |
| 256 | 64.5009765625 | 1 |

The [spectral table](refinement.csv) contains 60 comparisons of the two rules and 41 entries in the weight sweep, including repeated parameter choices. The [matrix program](mesh.py) computes affine basis gradients on the physical triangles, eliminates the interior and imposes the corner constraints by index identification. It compares the resulting inverse action with an independent coarse and local block factorization. For $S_\Gamma=LL^{\mathsf T}$ and BDDC inverse action $B$, it computes the symmetric eigenvalues of $L^{\mathsf T}BL$. The maximum absolute discrepancy across all eigenvalues was $3.70\times10^{-13}$ in the recorded run. The CSV displays eight decimal places. The comparison uses unrounded values.

## Weight resolution and nodal error

For $a=1$ and $b=16$, the spectral formula reduces to

```math
\kappa(K_t)-1=\frac{(17t-1)^2}{16}.
```

The [weight sweep](refinement.csv) tests $t=j/40$ for $0\le j\le 40$. The nearest integer to $40/17$ is 2. The best sampled weight is therefore $1/20$, with an excess of $9/6400$ above one. The [exact weight](DualPrimal.lean#L644) is $1/17$.

<p align="center">
  <a href="weight_detail.svg">
    <picture>
      <source media="(max-width: 680px)" type="image/svg+xml" srcset="../../docs/figures/weight-detail-mobile.svg">
      <img src="weight_detail.svg" width="1080" alt="Two samples near the minimum and signed trace errors for the equal and coefficient rules">
    </picture>
  </a>
</p>

**Fig. 5.** $t$ weights the left trace, $\kappa$ is the spectral condition number and $y$ is the height along the interface. Panel (a) shows the two sampled weights inside the plotted interval. Panel (b) returns to the equal and coefficient rules for the same load as in the [constrained solve](#the-constrained-solve). Define the signed error by $e=K_tu-u$. For equal weights the fine component gives

```math
\begin{aligned}
e_j &= \left(\frac{289}{64}-1\right)d_j\\[9pt]
    &= \frac{495}{256}\sin\left(\frac{2\pi j}{16}\right).
\end{aligned}
```

The largest absolute error occurs at $j=4$ and $j=12$. The signed values are $495/256$ and $-495/256$. With coefficient weighting the [identity property](DualPrimal.lean#L668) gives $e=0$. The plot uses the differences between the [computed nodal values](correction.csv) and the reference. These calculations specialize the spectral and correction identities to the two recorded examples.

## Sources and scope

[Long Chen, pp. 13–14](https://www.math.uci.edu/~chenlong/Papers/iFEMpaper.pdf#page=13) derives the local stiffness matrix and its assembly. The Lean development starts with the discrete right-triangle formula. The Python experiment independently evaluates the affine gradients.

[Dohrmann (2003)](https://epubs.siam.org/doi/10.1137/S1064827502412887) introduced constrained energy minimization for substructuring. [Brenner, Section 2, equation (8)](https://ddm.org/DD17/homepage/www.ricam.oeaw.ac.at/dd17/proceedings/pdf/brenner_m05.pdf#page=3) gives a family of coefficient weights. Exponent one gives the weight used here. [Brenner, Theorem 2](https://ddm.org/DD17/homepage/www.ricam.oeaw.ac.at/dd17/proceedings/pdf/brenner_m05.pdf#page=8) gives a polylogarithmic bound for a model problem with its own geometric assumptions. The exact formula above exploits the proportionality of two local forms, a stronger restriction. Anisotropy, floating patches and multiple incident edges change the local problem.

The normalization in the proof uses the [abstract energy formulation](README.md#setting). The two-square calculation has an explicit trace, a prescribed pair of primal values and a variational solve. Its estimate concerns the spectrum of the preconditioned discrete system. The spectral ratio and the condition number in the Euclidean singular-value norm are different notions.

## Reproduction

Use the versions in [the figure requirements](../../Experiments/Figures/requirements.txt), SymPy 1.14.0 and mpmath 1.3.0. Run from the repository root with the pinned Lean toolchain and Mathlib cache available.

```sh
lake env python References/Interfaces/replay.py
python References/Interfaces/mesh.py
python References/Interfaces/draw_mesh.py
```

The solver checks the two CSV files before plotting. The [five-page PDF](mesh.pdf?raw=1) and [file digests](mesh.sha256) accompany the vector figures.
