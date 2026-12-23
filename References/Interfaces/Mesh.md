# Vertex BDDC on two reflected P1 meshes

[Lean proof](DualPrimal.lean#L862) · [Proof dependencies](Proofs.md) · [Matrix assembly](mesh.py) · [Four figures](mesh.pdf?raw=1)

Take two unit squares with a common vertical edge. For a matching reflected triangulation, the local Schur forms differ only by their positive scalar coefficients $a$ and $b$. This symmetry determines both eigenvalues of the preconditioned interface operator. With left weight $t$ and right weight $1-t$, its spectral condition number is

```math
\kappa=1+\frac{((a+b)t-a)^2}{ab},
\qquad n\ge 2.
```

Here $n$ counts intervals along one side. Refinement increases the dimension of the local correction space and leaves the two coarse degrees of freedom fixed. The calculation below identifies the operator through the equations solved on the partially assembled interface. It also exhibits vectors attaining the extremal eigenvalues.

## Assembly of the common edge

Consider scalar diffusion on $[-1,1]\times[0,1]$. Prescribe zero values at the two outer vertical sides and use homogeneous natural conditions at the top and bottom. Each square has $n^2$ cells of width $h=1/n$. Local column numbers increase away from the interface on both sides. In these local coordinates each cell has right angles at its southwest and northeast vertices.

![Two matching reflected grids and the partial assembly of the five interface nodes](assembly.svg)

For $n=4$ the common edge has five nodes. The partially assembled system identifies the two endpoints and keeps three independent interior values per side. There are eight partially assembled unknowns. After averaging, five values describe the continuous trace.

For two affine functions on a right triangle, let $d_x,d_y$ and $e_x,e_y$ denote the nodal differences along its two legs. The contribution for unit diffusivity is

```math
\frac{h^2}{2}
\left(\frac{d_x}{h}\frac{e_x}{h}+\frac{d_y}{h}\frac{e_y}{h}\right)
=\frac{d_xe_x+d_ye_y}{2}.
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

On the harmonic space, let $C$ extract the lower and upper endpoint values. The [endpoint map is onto](DualPrimal.lean#L534) because an arbitrary pair extends to an edge vector. Set

```math
D=\ker C,\qquad V_0=D^{\perp_S},\qquad
\dim V_0=2,\qquad \dim D=n-1.
```

The inverse of the [restricted corner map](DualPrimal.lean#L561) applied to $(1,0)$ and $(0,1)$ gives the two basis functions. For either endpoint vector the [energy identity](DualPrimal.lean#L838) splits the energy of any admissible trace into its minimum and the squared distance from the minimizer. The [dimension argument](DualPrimal.lean#L564) uses the trace isomorphism and orthogonality.

![Lower and upper coarse functions on two twelve by twelve grids with a shared scale](coarse.svg)

For these fields $n=12$. The square identifies the prescribed unit value. The opposite corner has value zero. White contours mark 0.10, 0.25, 0.50 and 0.75. The two halves use the same color scale. In the matrix computation, the two columns of $\Phi$ take the prescribed values at the corners and solve $S_{DD}\Phi_D=-S_{DC}$ at the remaining nodes. The assembled coarse matrix is $(a+b)\Phi^{\mathsf T}S\Phi$.

## The constrained solve

Write $u=c+d$ with $c\in V_0$ and $d\in D$. The pair $(x,y)$ is admissible when $x-y\in D$, or equivalently when its [endpoint values agree](DualPrimal.lean#L821). Write $E_t(v,w)=tv+(1-t)w$ and use the unit local energy product. The application of the preconditioner to $S_\Gamma u$ solves

```math
a\langle x,v\rangle_S+b\langle y,w\rangle_S
=(a+b)\langle u,E_t(v,w)\rangle_S
\qquad (v-w\in D).
```

Testing with common coarse functions fixes the coarse component at $c$. The two families of independent local variations give

```math
x=c+\frac{(a+b)t}{a}d,\qquad
y=c+\frac{(a+b)(1-t)}{b}d.
```

The [Lean substitution](DualPrimal.lean#L593) checks the equation for every admissible test pair. Testing the difference of two solutions against itself gives [uniqueness](DualPrimal.lean#L611). Thus the [averaged solution](DualPrimal.lean#L653) has the action

```math
K_tu=E_t(x,y)=c+\gamma d,\qquad
\gamma=(a+b)\left(\frac{t^2}{a}+\frac{(1-t)^2}{b}\right).
```

For example, on a 16-interval edge take $a=1$, $b=16$, $c=\Phi(0.2,0.8)^{\mathsf T}$ and $d_j=0.55\sin(2\pi j/16)$. The [nodal comparison](correction.csv) solves the constrained equations with the load $S_\Gamma u$. The equal average multiplies the fine component by $289/64$. Coefficient weighting returns the reference trace.

![The reference trace split into two components and its two averaged corrections](correction.svg)

The ordinate in the right panel is the result of applying $K_t$ once. Both rules preserve the endpoint values. The blue line and green circles coincide at the 17 nodes for coefficient weighting.

## Spectrum and refinement

The operator is [symmetric](DualPrimal.lean#L707) and [positive definite](DualPrimal.lean#L714) in the local energy product. The two invariant spaces span the trace space. Each has positive dimension for $n\ge 2$, so the [two spectral extrema](DualPrimal.lean#L736) are attained. Completing the square gives

```math
\gamma-1=\frac{((a+b)t-a)^2}{ab}\ge 0.
```

The [condition number](DualPrimal.lean#L769) is the ratio of the largest to the smallest eigenvalue in this product. The [refinement theorem](DualPrimal.lean#L868) compares any two admissible resolutions with the same parameters. The [unique minimizing weight](DualPrimal.lean#L644) is $t=a/(a+b)$, at which the [preconditioned operator is the identity](DualPrimal.lean#L668). For equal averaging the ratio is $(a+b)^2/(4ab)$. At $n=1$ the fine space has dimension zero and the only eigenvalue is one.

![Spectral condition number under refinement and dependence on the left weight](refinement.svg)

The left panel uses logarithmic axes. The six resolutions have 2, 4, 8, 16, 32 and 64 intervals per side. In the right panel $n=16$ and $b/a=16$. The line is the formula and the hollow circles are matrix calculations at 41 equally spaced weights. The filled markers identify the two rules.

| Coefficient ratio | Equal weights | Coefficient weights |
|---:|---:|---:|
| 1 | 1 | 1 |
| 4 | 1.5625 | 1 |
| 16 | 4.515625 | 1 |
| 64 | 16.50390625 | 1 |
| 256 | 64.5009765625 | 1 |

The [spectral table](refinement.csv) contains 60 comparisons of the two rules and 41 entries in the weight sweep, including repeated parameter choices. The [matrix program](mesh.py) computes affine basis gradients on the physical triangles, eliminates the interior and imposes the corner constraints by index identification. It compares the resulting inverse action with an independent coarse and local block factorization. For $S_\Gamma=LL^{\mathsf T}$ and BDDC inverse action $B$, it computes the symmetric eigenvalues of $L^{\mathsf T}BL$. The maximum absolute discrepancy across all eigenvalues was $3.70\times10^{-13}$ in the recorded run. The CSV displays eight decimal places. The comparison uses unrounded values.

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

The solver checks the two CSV files before plotting. The [four-page PDF](mesh.pdf?raw=1) and [file digests](mesh.sha256) accompany the vector figures.
