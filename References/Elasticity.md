# From shear equilibrium to interface reactions

[Overview](../README.md) · [Block elimination](../DDM/Schur.lean) · [Interface iteration](../DDM/SharpDN.lean)

## Problem and convention

Take an isotropic linear solid in antiplane shear. The displacement has only a third component $w(x_1,x_2)$. Fields are independent of the third coordinate and all forces here are per unit out-of-plane thickness. With small strain, $2\varepsilon_{i3}=\partial_i w$ for $i=1,2$ and the only nonzero stresses are the symmetric shear pairs. The two-vector $\tau=(\sigma_{13},\sigma_{23})$ satisfies

```math
\begin{gathered}
\tau=G\nabla w,\qquad -\nabla\!\cdot\tau=b,\\[7pt]
w=\bar w\ \text{on }\Gamma_D,\qquad
\tau\cdot n=\bar t\ \text{on }\Gamma_N .
\end{gathered}
```

Here $G\gt0$ has stress units, $b$ is a body force per volume and $n$ is the outward unit normal. The virtual displacement $v$ vanishes on $\Gamma_D$. Integration by parts gives

```math
\int_\Omega G\nabla v\cdot\nabla w
=\int_\Omega b v+\int_{\Gamma_N}\bar t\,v .
```

Displacement continuity on a fitted interface identifies the two traces. With no applied interface force, the outward tractions sum to zero. Traction is a density. A discrete reaction is the coefficient of a nodal virtual displacement in the residual work.

## Reduction from three dimensions

Use infinitesimal strain and the isotropic law with no thermal strain. [Bower, Section 3.2.2](https://solidmechanics.org/Text/Chapter3_2/Chapter3_2.htm) gives the modulus tensor in terms of Young's modulus $E$ and Poisson's ratio $\nu$. In the physical range $E\gt0$ and $-1\lt\nu\lt1/2$ set

```math
\begin{gathered}
G=\frac{E}{2(1+\nu)},\quad
\lambda=\frac{2G\nu}{1-2\nu},\\[7pt]
\sigma=2G\varepsilon+
\lambda\mathrm{tr}(\varepsilon)I.
\end{gathered}
```

The displacement gradient has third row $(\partial_1 w,\partial_2 w,0)$ and zero first and second rows. Symmetrization gives zero trace and halves the two derivative entries. Multiplying by $2G$ leaves the shear pair above. A lateral normal $(n_1,n_2,0)$ gives only axial traction. In $\sigma:\varepsilon(v)$ both off-diagonal copies contribute. Their sum is $G\nabla v\cdot\nabla w$. Integrate this identity with the signed boundary work in [Section 2.5.4](https://solidmechanics.org/Text/Chapter2_5/Chapter2_5.htm) at zero acceleration. Here $b$ is per unit volume, so the density multiplying the body force per unit mass in that section is already included.

## Element and assembly

For a right triangle with vertices $(0,0),(a,0),(0,h)$, use affine interpolation. The nodal differences divided by $a,h$ give the two components of the gradient. The area is $ah/2$. Constant nodal displacements produce no internal force. To assemble, let $B$ stack the restricted strain or gradient rows on the free coordinates. Let $C$ include the constitutive coefficients and quadrature weights. The load $f$ includes body forces, prescribed tractions and any correction from lifting nonzero essential data.

```math
\begin{aligned}
v^\top K u&=(Bv)^\top C(Bu),\\[6pt]
K&=B^\top C B .
\end{aligned}
```

Test the equality of internal and external work on all free variations to recover $K u=f$. For positive definite $C$ the free stiffness is positive definite precisely when $B$ has trivial kernel. This hypothesis excludes rigid motions and any extra zero-energy modes. It needs to be checked for the chosen discretization.

## Condensation with a load

Partition the strain columns into interior and trace coordinates. Write $A=K_{II}$, $B_\Gamma=K_{I\Gamma}$, $D=K_{\Gamma\Gamma}$. The matrix called `B` in `DDM.Schur` is $B_\Gamma$. For interior load $f$, trace load $g$ and prescribed trace $v$, set

```math
\begin{aligned}
u_I&=A^{-1}(f-B_\Gamma v),\\[7pt]
S&=D-B_\Gamma^\top A^{-1}B_\Gamma,\\[7pt]
d&=g-B_\Gamma^\top A^{-1} f .
\end{aligned}
```

The residual force at the trace is $r(v)=B_\Gamma^\top u_I+Dv-g=S v-d$. A virtual displacement tests this signed force. To identify the minimizing interior displacement at fixed trace, subtract the potential at the recovered displacement. Equilibrium cancels the linear terms, leaving half the interior energy of the displacement difference.

## Reaction and incremental stiffness

Write $\Pi(u,v)$ for the potential with all loads held fixed. The constraint $u=u_I(v)$ defines the reduced potential $\Phi(v)$. Let $q_M(w)=w^\top M w$ and perturb the trace by $t w$. Both increments have linear term $t w^\top r(v)$. Set $u_0=u_I(v)$ and $v_t=v+tw$. The quadratic terms differ.

```math
\begin{aligned}
\Pi(u_0,v_t)-\Phi(v)
&=t\,w^\top r(v)\\[3pt]
&\quad+\tfrac12t^2 q_D(w),\\[9pt]
\Phi(v_t)-\Phi(v)
&=t\,w^\top r(v)\\[3pt]
&\quad+\tfrac12t^2 q_S(w).
\end{aligned}
```

In the first experiment the interior nodes stay fixed. In the second, their displacement changes by $-t A^{-1}B_\Gamma w$. The minimum principle subtracts exactly the energy stored by suppressing this change. In particular $q_D(w)-q_S(w)$ is nonnegative and vanishes precisely when $B_\Gamma w=0$. Differentiating the second increment at zero recovers the reaction in the direction $w$. This is a finite-dimensional consequence of the harmonic extension identity in [Bastian, Lemma 7.6](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=140).

## Nonmatching displacement traces

Let $P$ map the common trace to the left trace. Use the algebraic work pairing between nodal displacements and assembled forces. Testing all variations $z$ in $(Pz)^\top r_L=z^\top r$ determines $r=P^\top r_L$ uniquely. If the unknowns are traction densities, the corresponding integration or mass matrices must enter before this relation is used. The right trace is the common coordinate. With an additional applied interface force $\ell$, balance becomes

```math
\begin{aligned}
P^\top r_L(Pv)+r_R(v)&=\ell,\\[6pt]
(S_R+P^\top S_L P)v&=d_R+P^\top d_L+\ell.
\end{aligned}
```

The right block supplies the Neumann solve. Positive definiteness on that side and positive semidefiniteness on the transferred side are the hypotheses for the relaxed Dirichlet–Neumann result. The spectral endpoints are those of the combined form relative to $S_R$. Convergence from every starting trace requires a strict upper bound on the step. Overlapping Schwarz exchanges displacement data on distinct artificial boundaries and has a separate error map.

## Sources and correspondence

* F. Dal Corso, S. Shahzad and D. Bigoni, [Section 2, equations (1)–(3)](https://arxiv.org/pdf/1604.06275v1#page=2), [journal version](https://doi.org/10.1016/j.ijsolstr.2016.01.027). The source gives the homogeneous, unloaded antiplane equations. Body loading and the finite dimensional reduction are treated separately here.
* A. F. Bower, *Applied Mechanics of Solids*, [Sections 8.1.1–8.1.4](https://solidmechanics.org/Text/Chapter8_1/Chapter8_1.htm). Virtual work, interpolation and element assembly. We use free variations after imposing displacement constraints.
* M. J. Gander and K. Santugini-Repiquet, [Cross-Points in Domain Decomposition Methods with a Finite Element Discretization](https://arxiv.org/pdf/1404.4698v1#page=6), Section 2.2, equations (8)–(9). Their discrete Neumann data for reaction–diffusion include the volume load. We use the same residual-work convention for elasticity.
* P. Bastian, [Lecture Notes on Parallel Solution of Large Sparse Linear Systems](https://conan.iwr.uni-heidelberg.de/data/scripts/num3.pdf#page=132), 12 July 2015, p. 38 on Dirichlet–Neumann iteration, p. 132 on both condensed terms and pp. 139–140 on harmonic extension. The sign of $r$ above is internal force minus applied force.
* B. Gatzhammer, [Efficient and Flexible Partitioned Simulation of Fluid-Structure Interactions](https://www5.in.tum.de/pub/Gatzhammer2014_preCICE.pdf#page=81), 2014, Chapter 2, equations (2.211)–(2.217). The transpose transfer follows here by duality for integrated forces. Equality of work alone specifies neither an interpolation error nor a continuum convergence rate.

## A continuum identity on a rectangle

[J. R. Barber, *Elasticity*, Chapter 15](https://doi.org/10.1007/978-90-481-3809-8_15), 2010, pp. 227–228, (15.1)–(15.7), gives the strain normalization and retains the axial body force. For a homogeneous solid the scalar balance is $G\Delta w+b=0$. We work with divergence of shear stress, so a nonconstant modulus stays inside the divergence. In a piecewise homogeneous calculation apply balance on each smooth piece and keep its outward boundary term.

On the rectangle $[a_1,b_1]\times[a_2,b_2]$, take fields with pointwise first derivatives on the closed rectangle and continuous derivative components there. Apply the rectangular divergence theorem to $v\tau_1,v\tau_2$. The product rule and the assumed equilibrium give

```math
\begin{aligned}
\nabla\!\cdot(v\tau)
&=\nabla v\cdot\tau+v\nabla\!\cdot\tau\\[6pt]
&=\nabla v\cdot\tau-bv .
\end{aligned}
```

The top and right faces carry positive signs, the bottom and left faces negative signs. On a fixed left face the virtual displacement is zero. A common virtual displacement on a vertical interface cancels opposite outward tractions. The smooth identity and the finite element algebra have different hypotheses. No density argument for general Sobolev spaces or existence theorem for arbitrary Lipschitz domains is required here.

## Context for the iteration

The red and black solves and the sign of the conormal derivative are explicit in S. Kim, [*Numerical Methods for Partial Differential Equations*](https://skim.math.msstate.edu/LectureNotes/NumerPDEs_Lecture.pdf#page=316), 14 November 2026 version, Section 9.4.1, pp. 306–307, (9.27). The finite dimensional spectral interval below comes from [SharpDN](../DDM/SharpDN.lean). The matching case uses a single trace vector. With two different trace spaces, interpolating the test vector fixes the transpose on assembled forces. A physical traction sampled at nodes must first be integrated with the same shape functions as those used for the displacement.

## Triangles and the null space

For scalar affine interpolation see [Cenanovic and Jonsson, *Basic FEM*, Chapter 3, Triangular elements](https://fea.ju.se/DerivingBasisFunctions2D/#triangular-elements) and [Persson, *The Finite Element Method*, Interpolation and Assembly](https://persson.berkeley.edu/math228b/html/fem_notes.html). The nodal interpolation conditions fix the field on the reference triangle. On a translated right triangle with signed legs $a,h\ne 0$, write $u_0,u_1,u_2$ for displacement at the right angle and the two tips. The two rows of the gradient matrix compute

```math
B_e u=\left(\frac{u_1-u_0}{a},\frac{u_2-u_0}{h}\right).
```

Denote the area times shear modulus by $c_e=G_e\lvert ah\rvert/2$. Element work consists of two weighted edge differences with coefficients $c_e/a^2,c_e/h^2$. No term uses the hypotenuse directly. Constant element data have zero gradient. On an assembled mesh the free displacement is extended by zero at the fixed nodes. Along each gradient row a null vector has equal endpoint values. A path along these legs to a restrained node therefore forces the displacement to vanish. Without such a path a floating component can translate. This test concerns the stiffness on variations. Nonzero essential data first enter the load by lifting.

For the planar vector problem, the engineering strain entries of an affine displacement are the two normal derivatives and the **sum** of the cross derivatives. See Y. Liu, [*Introduction to the Finite Element Method*](https://www3.eng.cam.ac.uk/~hemh1/theses/papers/FEM_Lecture_Notes_Liu_UC.pdf#page=94), 21 May 2003, Chapter 3, p. 89, (28)–(30). A zero strain field has the form

```math
u(x,y)=(a-\omega y,b+\omega x).
```

Two such fields that agree at two distinct points have the same three coefficients. Across an edge-connected conforming mesh this propagates one motion from triangle to triangle. A single pinned vertex still permits rotation. Two distinct fully restrained points eliminate it. This identifies the exact kernel in the conforming affine case. The more general norm estimate and the jump conditions of Q. Hong, Y. Lee and J. Xu, [preprint, (2.3)–(2.5)](https://arxiv.org/pdf/2207.02060#page=3), concern piecewise Sobolev fields. A. Klawonn, O. Rheinbach and O. B. Widlund, [TR2007–889, (1.2)](https://cs.nyu.edu/media/publications/TR2007-889.pdf#page=2), place the vector elasticity problem in a substructuring analysis. An algebraic kernel test alone gives no mesh-independent bound on the smallest positive eigenvalue.

## From traction density to nodal force

[Bower, Section 8.1.4](https://solidmechanics.org/Text/Chapter8_1/Chapter8_1.htm) weights each prescribed traction and body load by a variation shape function. On a straight edge of length $l$ with linearly varying traction, exact integration gives

```math
\begin{aligned}
r_0 &= l(2t_0+t_1)/6,\\[5pt]
r_1 &= l(t_0+2t_1)/6 .
\end{aligned}
```

Both components equal $lt/2$ for constant traction $t$. Each node of a triangle with constant body force $b$ receives $b A_e/3$. Integrate the affine variation on the reference triangle and multiply by the absolute affine Jacobian $2 A_e$. These formulas make a useful test for a transfer between meshes. If the inputs are nodal densities, convert them to force coefficients before applying the transpose. With mass matrices on the source and target edges the coefficient identity is $M_t t_t=P^\top M_s t_s$. The normalization uses the Euclidean pairing only for assembled forces.

## A patch test and a two-layer strip

Use signed horizontal and vertical leg lengths on each right triangle. The area entering the work is the absolute product of the lengths divided by two. The two gradient rows each compare two vertices. Identify prescribed degrees of freedom with a single zero vertex **for variations**. A vector in the kernel is constant along each row. It must vanish everywhere exactly when every free vertex has a path to the zero vertex. For the converse take the indicator of the union of all floating components. The lifting of prescribed values enters as an extra strain $a$ with load correction $-B^\top Ca$.

The strip has height $h$, two layer widths $a_1,a_2$ and moduli $G_1,G_2$. Split each rectangle along its descending diagonal. Fix the left edge and retain the two right vertices. Even the four horizontal rows suffice to anchor the mesh. Each rectangular layer contributes a horizontal spring $c_i=G_i h/(2a_i)$ on each horizontal edge and a vertical spring $j_i=G_i a_i/(2h)$ on each side, regardless of aspect ratio. Sum the four element works. In the interior pair and the retained pair the blocks have the form

```math
\begin{aligned}
A&=(c_1+c_2)I+(j_1+j_2)L,\\[5pt]
B_\Gamma&=-c_2 I,\qquad D=c_2 I+j_2 L,\\[5pt]
L&=\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
\end{aligned}
```

The constant and alternating traces diagonalize these three blocks. For either eigenvalue $l$ of $L$ eliminate the interior amplitude. The stiffness on that trace is

```math
\begin{aligned}
d(l)&=c_1+c_2+l(j_1+j_2),\\[6pt]
s(l)&=c_2+l j_2-\frac{c_2^2}{d(l)} .
\end{aligned}
```

Here $l$ is either 0 or 2. For two mirrored strips with independent widths and moduli and matching trace nodes, add their reactions. The two positive iteration eigenvalues **before** relaxation are $1+s_D(l)/s_N(l)$ for the preconditioned residual. After relaxation subtract each eigenvalue times the step from one to obtain the two signed error factors. Convergence for every initial trace requires both factors to have modulus strictly less than one. No assumption about the order of the two mode ratios is needed. This is a worked discretization of the preceding equations.

## The same layers in opposite order

Measure lengths, shear moduli and displacement in fixed reference units. Set both layer widths and the height to one. Moving from the outer clamp towards the common edge, the Neumann strip has moduli $(5,1)$ and the Dirichlet strip has $(1,5)$. The long sides parallel to the strip axes are traction free. A prescribed line force acts on the common edge. Its density drops linearly from 2 at the lower vertex to 0 at the upper vertex.

Testing this density with the two linear edge functions gives the nodal force $(2/3,1/3)$. Its mean and alternating amplitudes are $1/2$ and $1/6$. For $e_0=(1,1)$ and $e_2=(1,-1)$ the entries below are eigenvalues of the two Schur complements and the preconditioned sum.

| Trace | Neumann | Dirichlet | Preconditioned sum |
| --- | ---: | ---: | ---: |
| $e_0$ | $5/12$ | $5/12$ | $2$ |
| $e_2$ | $53/36$ | $245/36$ | $298/53$ |

Both orders give the same response to a constant trace. The order matters when the two vertices move in opposite directions. The exact solution and the two factors at step length $\omega$ are

```math
\begin{gathered}
z=\frac35 e_0+\frac3{149}e_2,\\[6pt]
d_0=1-2\omega,\qquad d_2=1-\frac{298}{53}\omega.
\end{gathered}
```

In each mode the error amplitude at step $k$ is its initial amplitude times $d_i^k$. Prove this by applying the Neumann matrix to the error recurrence, using the two eigenpairs and cancelling that matrix by positive definiteness. Taking absolute values gives convergence from every initial trace precisely for $0\lt\omega\lt53/149$. At the upper endpoint a nonzero alternating mode persists with opposite signs on successive steps. At $\omega=1/2$ the mean error vanishes after one step, but the alternating factor is $-96/53$. The optimal uniform factor in the Neumann energy norm is $48/101$ at $\omega=53/202$. This calculation concerns a fixed conforming discretization. A line force on the interface is an applied load, separate from the pair of outward reactions.

## Choice of the Neumann subdomain

In [Na and Xu, arXiv:2212.12216v1](https://arxiv.org/pdf/2212.12216v1), (2.1) sets a single material coefficient per subdomain. Algorithm 2.1 places the Neumann solve on the second subdomain. The symmetric problem in Theorem 3.2 admits one-step relaxation. The argument for Theorem 3.5, in particular (3.11)–(3.12), compares two Schur forms on the interface. Our subdomains have internal layers and traction-free long sides. We apply the form comparison to the matrices actually assembled on this grid. Mesh and coefficient effects in time-dependent heat transfer are a separate issue. Compare the ratio of grid spacings in [Figure 8 and (50)–(52)](https://doi.org/10.1007/s00466-017-1511-3) with the cell dimensions below.

### An arbitrary pair of positive definite reactions

For a nonempty common discrete trace let $a,b$ be the attained lower and upper bounds on $q_{N+D}(x)/q_N(x)$ for nonzero $x$. Assume both matrices are symmetric positive definite. The lower bound is strictly greater than one. Write $\ell=a-1$ and $u=b-1$. They are the extreme ratios of the two separate energies $q_D/q_N$. Reversing the assignments replaces the extrema by $1/u$ and $1/\ell$. This argument uses only the work forms. The matrices need not commute.

```math
\begin{aligned}
\omega_N^\star &= \frac{2}{2+\ell+u},\\[6pt]
\rho_N^\star &= \frac{u-\ell}{2+\ell+u},\\[9pt]
\omega_D^\star &= \frac{2\ell u}{2\ell u+\ell+u},\\[6pt]
\rho_D^\star &= \frac{u-\ell}{2\ell u+\ell+u}.
\end{aligned}
```

The subscript denotes the side solving the Neumann problem. The factors are optimal uniform bounds in the respective receiving energy norms. With distinct endpoints, switching from $N$ to $D$ improves that factor exactly when $\ell u\gt1$. Equal endpoints give factor zero in both directions. At half relaxation the original direction converges from every start if and only if $u\lt3$, and the reverse direction if and only if $\ell\gt1/3$. Positive semidefiniteness alone does not warrant the switch. Both inverses must exist on the common space.

### A family of reversed layers

Take the same width $a_0$ for each layer and a common height $h$. From clamp to interface use $(\kappa G,G)$ on the first side and $(G,\kappa G)$ on the second, with $\kappa\ge1$ and $G\gt0$. The even response is unchanged. For the odd response set

```math
\begin{aligned}
t&=1+2(a_0/h)^2,\\[5pt]
c&=Gh/(2a_0),\\[5pt]
s_N(2)&=c\left(t-\frac{1}{t(1+\kappa)}\right),\\[6pt]
s_D(2)&=c\kappa\left(t-\frac{\kappa}{t(1+\kappa)}\right).
\end{aligned}
```

Dividing the difference by the first stiffness gives the contrast seen by the nonconstant trace,

```math
\delta=\frac{(t^2-1)(\kappa^2-1)}
{t^2(1+\kappa)-1}.
```

Thus $\ell=1$ and $u=1+\delta$. With $N$ receiving, half relaxation converges from every start precisely for $\delta\lt2$. After the switch, half relaxation always converges. Its sharp factor is $\delta/(2+2\delta)$, strictly below one half for finite parameters. For square cells and contrast five the signed odd factor changes from $-96/53$ to $96/245$. This comparison concerns the exact two-mode calculation with matched traces, positive coefficients and no subdomain error. It does not depend on whether the applied interface force was assigned to the first or second load vector.

## Global check

Clamp both outer ends and apply only a common nodal load $p$. For the four cells on a side let $W(u,z;x,y)$ be the sum of the element works for interior and interface trial values $u,z$ and variations $x,y$. With two copies of the mesh in local coordinates, their common-edge variations are identical. The discrete virtual work equation is

```math
\begin{gathered}
W_N(u,z;x,y)+W_D(v,z;t,y)\\[4pt]
= y^\top p \quad\text{for all }x,t,y.
\end{gathered}
```

Set $y=0$ and vary first $x$, then $t$, to recover the two interior equations. At the recovered fields each local work is the pairing with its Schur reaction. Vary $y$ to recover the common equation. Conversely these three equations imply equality for every variation. With the chosen line force the left interior, common and right interior pairs, ordered from bottom to top, are

```math
\begin{aligned}
u&=(226,221)/2235,\\[4pt]
z&=(462,432)/745,\\[4pt]
v&=(226,221)/447 .
\end{aligned}
```

The [independent calculation](strip_test.py) builds the matrix by interpolating each of the three nodal basis functions on each physical triangle. A rational solve on the six free degrees of freedom gives the [global field](strip_field.csv). At each reported iterate the sum of the two outward forces minus $p$ equals the trace part of the residual of the global linear system. All four interior entries vanish. Iteration starts at zero. The odd component of the initial error is nonzero, so the unstable factor is excited by this particular load.

## Reading the plates

Let $L_0$, $G_0$ and $w_0$ denote the reference length, shear modulus and displacement. The unit of strain is $w_0/L_0$, small enough for the infinitesimal law. The traction unit is $G_0w_0/L_0$. The force per unit thickness is measured in $G_0w_0$. The numbers in the script and on the axes are the corresponding dimensionless values. The interface load is a line force in the reduced problem. Applying it to both subdomains would double the load.

1. [Mesh and displacement](Figures/strip-field.pdf). The four numbers give the cell moduli, in spatial order. Reflections reverse the diagonal on the right strip. The global and recovered displacements share a scale. At step four with $N=S_L$ and $\omega=53/202$ the two modal factors have the same fourth power, so the entire error field is $(48/101)^4$ times the reference field in magnitude. Every nodal difference has the same weak sign. Interpolating its absolute value therefore gives the pointwise absolute error throughout each cell. Its maximum is at the lower interface node.
2. [Relative error and imbalance](Figures/strip-trace.pdf). The four trajectories start at zero, with the same mesh, stiffnesses and load. The receiver solves the Neumann problem on its four unconstrained degrees of freedom. The other side supplies the reaction at the current trace. The [52 states](strip_trace.csv) include the initial values and steps 1 through 12. The file stores squared ratios as fractions. The plots use their square roots,

```math
\begin{aligned}
e_k&=z_k-z,\\[5pt]
E_k&=\sqrt{\frac{e_k^\top S_L e_k}{z^\top S_L z}},\\[8pt]
B_k&=\frac{\lVert (S_L+S_R)e_k\rVert_2}{\lVert p\rVert_2}.
\end{aligned}
```

The left energy matrix is fixed for this comparison, including the right-receiver run. It measures the work of a trace perturbation with the **left** interior equilibrated. It is distinct from the total energy of both strips. The second ratio tests the whole nodal force imbalance. At $\omega=53/149$ on the left the odd error alternates. Its norm can approach a positive constant even while the signed component changes on every step.

3. [Choice of receiver](Figures/strip-order.pdf). Each curve fixes the layer width divided by the strip height. Both panels use $\omega=1/2$. The factors are $\delta/2$ on the left and $\delta/(2+2\delta)$ on the right, with each factor taken in its own receiving norm. The [273 comparisons](strip_contrast.csv) use three aspect ratios and 91 contrasts from 1 to 10. Each point comes from two assembled responses to the even and odd displacements. Direct comparisons with the closed forms use rational arithmetic. Between these points the theorem applies to arbitrary real $\kappa\ge1$.

Run `python References/strip_test.py` from the repository root to compare the exact tables and `python Visualization/strip_figures.py` to draw all three plates with Times New Roman installed. Each mobile layout has a corresponding vector edition for a single column. See the [mechanics index](../docs/Mechanics.md) for the assumptions of each chapter.
