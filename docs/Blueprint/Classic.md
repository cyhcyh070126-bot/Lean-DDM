# Classical Schwarz methods from boundary data to convergence

[Home](../../README.md) · [Primary sources](../../References/Classical.md) · [Statement index](../../References/ClassicIndex.md)

Consider $u''=f$ on $[0,L]$ with $u(0)=g_0$ and $u(L)=g_L$. Assume a continuous source on the real line. Use classical derivatives of extensions at the endpoints and uniqueness restricted to the interval. This includes homogeneous equations and nonzero exterior data.

## A. Local Dirichlet problems

Let $`p(x)=\int_0^x\int_0^s f(t)\,dt\,ds`$. For $l<r$ and data $y,z$, set
```math
\begin{gathered} U_{l,r}(y,z)(x)=p(x)+y-p(l)\\[7pt] {}+(x-l)\frac{z-p(r)-y+p(l)}{r-l}. \end{gathered}
```
The fundamental theorem of calculus gives $p''=f$. Substitution verifies both endpoints. Two solutions of the same equation have a derivative gap with zero derivative. Apply the mean value theorem first to the derivative gap and then to the field gap. The field difference interpolates the two endpoint errors linearly. Equal endpoint data imply uniqueness on the interval. [Poisson](../../DDM/Poisson.lean).

## B. Alternating solves with overlap

Let $0<b<a<L$, $u=U_{0,L}(g_0,g_L)$ and let $t_n$ be the incoming trace at $a$. Solve sequentially,
```math
\begin{gathered} v_n=U_{0,a}(g_0,t_n),\\[7pt] w_n=U_{b,L}(v_n(b),g_L),\\[7pt] t_{n+1}=w_n(a). \end{gathered}
```
With $e_n=t_n-u(a)$, interpolation gives
```math
\begin{aligned} v_n(x)-u(x)&=\frac{x}{a}e_n,\\[7pt] w_n(x)-u(x)&=\frac{L-x}{L-b}\frac ba e_n. \end{aligned}
```
Evaluate at $a$ to get $e_{n+1}=qe_n$ with $q=b(L-a)/(a(L-b))$. Hence $e_n=q^ne_0$. The two maximum errors occur at $a$ and $b$. Since $0<q<1$ both fields converge uniformly. With $a=b$, the factor is one and an incorrect initial trace persists. [Schwarz](../../DDM/Schwarz.lean).

## C. Dirichlet–Neumann without overlap

Cut at $0<c<L$. Prescribe the left value $t$ and pass the derivative at $c$ to the right interval with exterior value $g_L$. Coordinate derivatives agree while outward derivatives have opposite signs. The derivative error is $(t-u(c))/c$. The right field error is $(x-L)(t-u(c))/c$. Weight the new trace by $\omega$. The error factor is $1-\omega L/c$. All inputs converge iff $0<\omega<2c/L$. The choice $c/L$ corrects the trace in one update. At the upper endpoint a nonzero error alternates sign. See [Transmission](../../DDM/Transmission.lean) and [unequal coefficients](Layers.md).

## D. Parallel exchange

Both sides use their neighbors’ previous data. The error components swap and scale by $(L-a)/(L-b)$ and $b/a$. After two parallel rounds both have factor $q$. This accounts for the factor of two when comparing parallel and sequential iterations. [Parallel](../../DDM/Parallel.lean).

## E. Neumann–Neumann corrections

Prescribe the same trace $t$ on both sides. Write $e=t-u(c)$. The coordinate derivative errors are $e/c$ and $-e/(L-c)$, so the outward derivative sum is

$$J=\frac{L}{c(L-c)}e.$$

The homogeneous corrections $xJ$ and $(L-x)J$ vanish at their exterior endpoints and both have outward derivative $J$ at the interface. Their trace sum is $LJ$. The update $t-\theta LJ$ has factor $1-\theta L^2/[c(L-c)]$. The exact weight is $`\theta_*=c(L-c)/L^2`$. The strict interval is $`(0,2\theta_*)`$. Each side has an exterior Dirichlet anchor.

## F. Dual flux iteration

Use the common coordinate derivative $d$ as the unknown and set $e=d-u'(c)$. The mixed solution errors are $xe$ and $(x-L)e$, hence the displacement jump is $J=Le$. Give this jump to two homogeneous Dirichlet correction problems. Their outward derivative sum is $J(1/c+1/(L-c))$. Updating the derivative yields the multiplier from E for a different state variable. [Dual](../../DDM/Dual.lean) follows the continuous interval model in [Gander, pp. 15–16, (13)–(17)](https://www.unige.ch/~gander/Preprints/7Things.pdf#page=15).

## G. Robin transmission

Take $p>0$. Prescribe $u'(c)+pu(c)$ on the left and $-u'(c)+pu(c)$ on the right. For a local incoming error $e$, the respective fields have errors $xe/(1+pc)$ and $(L-x)e/(1+p(L-c))$. Reverse the normal to send the output. A subinterval of length $d$ has reflection factor

$$R(p,d)=\frac{pd-1}{pd+1}.$$

For $d>0$ its magnitude is less than one. A sequential round has factor $R(p,c)R(p,L-c)$. Either factor vanishing removes the next trace error. [Robin](../../DDM/Robin.lean) constructs the inhomogeneous local solves, checks the boundary operators and derives uniqueness using the affine gap.

## H. Rectangular comparison

On $[0,a]\times[0,H]$ and $[b,L]\times[0,H]$, compare both signs of a harmonic error with $Mx/a$ and $Mb(L-x)/(a(L-b))$ in turn. Starting with trace error at most $M$, the next trace is bounded by $Mq$. Induction bounds both fields by $Mq^n$. In two dimensions $q$ is an upper bound. [The rectangular proof](Rectangle.md) also constructs the local solutions.

## I. Starting without a global reference solution

Schwarz’s 1870 construction compares successive local solutions. Let $U_n,V_n$ have fixed exterior data with $V_n(b,y)=U_n(b,y)$ and $U_{n+1}(a,y)=V_n(a,y)$. Consecutive differences satisfy H with zero exterior data. Compactness bounds the first increment by $M$. Summing a geometric tail gives a uniform remainder $Mq^n/(1-q)$. On the overlap the field mismatch vanishes at the left edge, equals a successive increment at the right edge and vanishes on the horizontal sides. Comparison forces agreement of the two limits.

[H2](../../DDM/Alternating.lean) takes an orbit as input. [C1 and C2](../../DDM/Rectangle.lean) construct it from boundary data and prove harmonicity of the limits. Here $M$ bounds an increment. In C2 it bounds the initial error relative to the exact solution. See [the stopping estimate](../../DDM/Stopping.lean).

## J. Parallel Robin data

Lions III, p. 206, (3)–(4) uses old data on both sides. Gander (2008), §4.1, (4.1) displays a sequential exchange. With simultaneous exchange the same product of signed reflections acts on each component after two steps.

## K. Different parameters for the same update

Bourgat, Glowinski, Le Tallec and Vidrascu (1989), p. 5, halve the sum of outward fluxes before applying $\rho$. Gander, p. 13, (9) takes the full jump. By linearity $\theta=\rho/2$, so the half-jump weights double. For D–N, Gander weights the old value by $\theta$. Our new-value weight is $\omega=1-\theta$. At $L=1$ the old optimum $1-c$ corresponds to $c$. [Conventions](../../DDM/Conventions.lean).

## L. Width dependence

For $0<b\le a<L$, $1-q=L(a-b)/(a(L-b))$. On the unit interval set $a=(1+d)/2$, $b=(1-d)/2$ using the **full** width $d$. Then $q=((1-d)/(1+d))^2$. For $0\le d_1<d_2<1$, cross multiplication with positive denominators followed by squaring proves strict decrease.

## M. Alternating projections without a rate

Following [Bauschke, Matoušková and Reich (2004), p. 721, Theorem 3.1, (8)–(11)](https://www.math.toronto.edu/almut/MAT1000/P1P2-2004.pdf#page=7), take closed subspaces $A,B$ of a real Hilbert space and $T=P_BP_A$. For $x,y\in B$, orthogonality gives $\langle Tx,y\rangle=\langle x,Ty\rangle$ and $`\langle Tx,x\rangle=\|P_Ax\|^2\ge\|Tx\|^2`$. Move one factor across the inner product and use induction in steps of two with nonexpansiveness to obtain $`\langle T^jx,x\rangle\ge\|T^jx\|^2`$.

For $x_n=T^nx_0$ and $m\ge n\ge1$,
```math
\|x_m-x_n\|^2\le\|x_n\|^2-\|x_m\|^2.
```
Energy decreases to a finite limit, so the orbit is Cauchy. Its limit is fixed by continuity. Equality of projection energies puts it in the intersection. Pairings with vectors in the intersection are preserved, identifying the orthogonal projection. Continuity of $P_A$ gives the intermediate limit.

For $A=U^\perp,B=W^\perp$, this is multiplicative Schwarz error propagation. The limit is the common orthogonal component. No uniform geometric rate follows from this argument.

## N. From minimization to correction

[Babuška (1958), pp. 330–332, Theorems 1–2 and corollaries](https://dml.cz/bitstream/handle/10338.dmlcz/100308/CzechMathJ_08-1958-3_2.pdf#page=4) describes a per-vector limit and successive minimizations. For $v\in U$,
```math
\|x+v\|^2=\|x-P_U x\|^2+\|P_U x+v\|^2.
```
The unique minimizing update is $x-P_Ux$. Both sequences of alternating minimizers converge to the projection onto $U^\perp\cap W^\perp$. The double-complement rule gives convergence to zero from all initial data iff $\overline{U+W}=H$. Density alone supplies no stable splitting constant. [VonNeumann](../../DDM/VonNeumann.lean).
