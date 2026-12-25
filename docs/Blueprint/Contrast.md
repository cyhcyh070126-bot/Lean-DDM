# Scalar averaging under two-sided energy comparison

The local Schur forms $A,B$ act on the same real trace space. Both are positive definite. Assume

$$
0 < l \le u,\qquad l B[z]\le A[z]\le u B[z]
$$

for every trace $z$, with $B[z]=B(z,z)$. Identify two endpoint values before solving. Let $Jz=(z,z)$ and $E_t(x,y)=t x+(1-t)y$ on this partially assembled space. For the sum $S=A+B$ and the restricted block form $H$, define the auxiliary solution $p$ and the preconditioned operator by

$$
H(p,v)=S(z,E_t v),\qquad M_t z=E_t p.
$$

The starting point is [Mandel and Sousedík, Lemma 4.1](https://arxiv.org/pdf/0708.4031v1#page=6). The proof here keeps the variational solve explicit.

## The comparison constant

For a positive semidefinite real form $D$ and $r>0$, set

$$
g(r,t)=(1+r)\left(\frac{t^2}{r}+(1-t)^2\right).
$$

The difference between $g(r,t)(rD[x]+D[y])$ and $(1+r)D[E_t(x,y)]$ is

$$
\frac{1+r}{r}D[r(1-t)x-ty].
$$

Apply the identity to $A-lB$ at $r=u$ and $uB-A$ at $r=l$. Add the two inequalities and divide by $u-l$. For $u=l$ use the original identity with $D=B$. This proves the averaging estimate with $C=\max\{g(l,t),g(u,t)\}$ without assuming simultaneous diagonalization.

Test the solve with $p$ and $Jz$. Expand $H[p-Jz]$ for the lower bound. For the upper bound use $S[M_tz]\le C H[p]$ and expand $S[Cz-M_tz]$. Self-adjointness in $S$ follows by exchanging the two right-hand sides. A nonzero vector in the kernel of the jump of the auxiliary solution gives the unit mode. This kernel is nontrivial because every jump vanishes at the endpoints.

## Realization and sharpness

On two reflected right-triangle grids the far sides are grounded. Minimize each local weighted energy at fixed trace by solving on the zero-trace kernel. Pointwise coefficient comparison passes through the two independent minima. A common multiplier may vary from triangle to triangle. Constant ratios realize the two endpoint cases. Use a nonzero trace vanishing at the corners and scale its two copies by $(1+r)t/r$ and $(1+r)(1-t)$ to realize the upper eigenvalue.

The minimax weight equates the two endpoint gains. For $s=\sqrt{lu}$ it is $s/(1+s)$. Above this weight the lower endpoint gain increases strictly, and below it the upper endpoint gain increases strictly. The equal-endpoint case follows as well. Optimality is over fixed scalar weights and the full comparison class. Particular Schur pairs can admit a smaller ratio.

## A posteriori test on one material pair

Let $D$ be the jump space, $A,B$ the actual Schur forms, $S=A+B$. Minimize $A[x]+B[y]$ with $x-y=d$. The minimizing pair is $(S^{-1}Bd,S^{-1}Bd-d)$. Write $J_d$ for this minimum. The trial pair $(d/2,-d/2)$ gives $4J_d\le S[d]$. Compare [Pechstein and Dohrmann, report 2016-20, equation (65)](https://ricamwww.ricam.oeaw.ac.at/files/reports/16/rep16-20.pdf#page=35) for the face numerator.

The complementary projection maps any pair of jump $d$ to $((1-t)d,-td)$. Its energy is

$$
q_d(t)=(1-t)^2 A[d]+t^2B[d].
$$

To exchange a projection and its complement, split $v=p+q$ into their ranges. Test the projection bound on $H[q]p+H[p]q$. The two energies cancel unless a component is zero, which can be handled directly. The bound for the preconditioned energy is therefore equivalent, for $c\ge1$, to $q_d(t)\le c J_d$ for every $d\in D$.

For nonzero allowed jumps, each quotient has quadratic coefficient $S[d]/J_d\ge4$. Interpolating two upper bounds therefore subtracts at least $4\theta(1-\theta)(t-s)^2$ from the interpolated bound. On a compact interval this gives a unique minimizer whenever a finite upper bound is available.

Two trial jumps suffice for a lower certificate at a candidate $t$. Require both quotients to exceed or equal $L$, with one slope nonpositive and the other nonnegative. Expand the left or right quadratic according to the sign of $s-t$. Any competing upper bound at $s$ must be at least $L+4(s-t)^2$. The two jumps may coincide. A verified upper bound $U$ at $t$ then confines any equally good or better weight to a radius $\sqrt{U-L}/2$. The comparison concerns the entire trace space, with no simplicity assumption on the largest mode.

## Can one jump attain both extrema?

For a fixed real pair and a nonzero linear space of allowed jumps, minimize the energy ceiling on the unit interval. On the coordinate unit sphere of that space take limits of violating jumps as a trial weight approaches the minimizer from either side. Compactness gives two active directions with opposite derivative signs. At zero or one the available sign contradicts strict positivity.

The difference $cJ_d-q_d(t)$ is a nonnegative quadratic form. Its zero directions form a subspace, as follows from the parallelogram identity. Join the two active directions inside that subspace and apply the intermediate value theorem to the slope. A strict sign change excludes a path passing through zero. The resulting nonzero jump has

$$
t=\frac{A[d]}{A[d]+B[d]},\qquad
c=\frac{A[d]B[d]}{(A[d]+B[d])J_d}.
$$

This identifies the minimax value with the largest directional minimum. The single parameter is essential to the sign argument. Compare the finite-dimensional operator orthogonality criterion of Bhatia and Šemrl. No priority claim follows from the reduction.

## Spectral test and relative loss

For a nonzero proper jump space normalize jumps on a coordinate sphere. At each weight the maximum quotient exists. A maximizing jump gives equality in the complementary projection estimate. Swap the two components with the energy factors above and transfer equality through the auxiliary solve to a primal eigenvector. If the ceiling is one, use the unit eigenvector directly. Thus the maximum quotient is the largest eigenvalue and the smallest is one.

Write $t_*,c_*$ for the saddle weight and ceiling. Along its stationary active jump,

$$
q_d(s)=\left[t_*(1-t_*)+(s-t_*)^2\right] S[d].
$$

Consequently every competing ceiling $r$ obeys

$$
r \ge c_*\left(1+\frac{(s-t_*)^2}{t_*(1-t_*)}\right).
$$

This is stronger than the uniform additive estimate. Equality for proportional forms tests the factor. A kink in the upper envelope can give strict inequality.

## How much information does a scalar rule need?

Take $D=\{(x,y,0)\}$ and a grounded network with

$$
A_w=\begin{pmatrix}4&0&-w\\0&4&0\\-w&0&5\end{pmatrix},
\qquad B=\operatorname{diag}(4,1,1),
\qquad 0\le w\le4 .
$$

Both restrictions to $D$ are independent of $w$. The minimizing split has first coordinate $24x/(48-w^2)$, second coordinate $y/5$ and last coordinate $4wx/(48-w^2)$. Consequently the coefficient of $x^2$ in $J_d$ is $4(24-w^2)/(48-w^2)$ and the coefficient of $y^2$ is $4/5$. The endpoints give $2$ and $1$ for the first coefficient. Test the two coordinate jumps. At zero coupling their quotient curves cross at $2/3$ with opposite slopes. At coupling four the first curve alone is active at its minimum $1/2$. Prove strict optimality in each case, then use equality of the two restrictions to exclude any selector that uses only those two forms. This tests an information restriction, not a published assertion.

A stronger question asks for the least worst relative loss among all rules that cannot see the coupling. For a common weight $s$, the two extremal networks force a factor of at least

$$
\max\{2(s^2+(1-s)^2),\;\tfrac98 s^2+\tfrac92 (1-s)^2\}.
$$

Indeed, divide each coordinate quotient by the optimum of the network that emphasizes it. For intermediate couplings the optimum is bounded below by both $10/9$ and half the first quotient coefficient. This gives the same upper factor for every network. Balance the two terms at $s=\sqrt{20}/(\sqrt{20}+\sqrt7)$ and prove strict increase in one term on each side. The target is the exact competitive ratio, restricted to this family.

## Can the penalty grow without bound?

Keep *both* diagonal blocks of each subdomain fixed, including the primal block. For $p\ge1$ put $\delta=1/(2(p+1))$. On a branch with dual variable $x$ and primal variable $z$ write

$$
H_0=p x^2+(p+\delta)z^2,\qquad
H_1=p(x-z)^2+\delta z^2,\qquad
L=x^2+\delta z^2.
$$

Use $A=H_i\oplus L$ and $B=L\oplus H_{1-i}$, identifying the two primal variables across the interface. Swapping the hidden coupling changes no dual or primal diagonal block. On a jump $(x,0)$ the parallel values for $(H_0,L)$ and $(H_1,L)$ are $p x^2/(p+1)$ and $p x^2/(p+1)^2$. Check them by testing the minimizing split. Define

$$
f_p(t)=\frac{p+1}{p}\big[p(1-t)^2+t^2\big].
$$

On system one the top eigenvalue is the maximum of $(p+1) f_p(t)$ and $f_p(1-t)$. On system zero the top eigenvalue is obtained by reflecting $t$ about $1/2$. Each informed optimum has value $p+1$. For a common weight the worst ratio is $\max\{f_p(t),f_p(1-t)\}$. Symmetry gives the optimum $1/2$ and the exact loss $(p+1)^2/(4p)$. This diverges with contrast even for four real trace variables. Only the class of common scalar rules using diagonal blocks is tested here.
