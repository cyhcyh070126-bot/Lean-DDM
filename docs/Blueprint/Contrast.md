# Scalar averaging under two-sided energy comparison

The local Schur forms $A,B$ act on the same real trace space. Both are positive definite. Assume

```math
0 < l \le u,\qquad l B[z]\le A[z]\le u B[z]
```

for every trace $z$, with $B[z]=B(z,z)$. Identify two endpoint values before solving. Let $Jz=(z,z)$ and $E_t(x,y)=t x+(1-t)y$ on this partially assembled space. For the sum $S=A+B$ and the restricted block form $H$, define the auxiliary solution $p$ and the preconditioned operator by

```math
H(p,v)=S(z,E_t v),\qquad M_t z=E_t p.
```

The starting point is [Mandel and Sousedík, Lemma 4.1](https://arxiv.org/pdf/0708.4031v1#page=6). The proof here keeps the variational solve explicit.

## The comparison constant

For a positive semidefinite real form $D$ and $r>0$, set

```math
g(r,t)=(1+r)\left(\frac{t^2}{r}+(1-t)^2\right).
```

The difference between $g(r,t)(rD[x]+D[y])$ and $(1+r)D[E_t(x,y)]$ is

```math
\frac{1+r}{r}D[r(1-t)x-ty].
```

Apply the identity to $A-lB$ at $r=u$ and $uB-A$ at $r=l$. Add the two inequalities and divide by $u-l$. For $u=l$ use the original identity with $D=B$. This proves the averaging estimate with $`C=\max\{g(l,t),g(u,t)\}`$ without assuming simultaneous diagonalization.

Test the solve with $p$ and $Jz$. Expand $H[p-Jz]$ for the lower bound. For the upper bound use $S[M_tz]\le C H[p]$ and expand $S[Cz-M_tz]$. Self-adjointness in $S$ follows by exchanging the two right-hand sides. A nonzero vector in the kernel of the jump of the auxiliary solution gives the unit mode. This kernel is nontrivial because every jump vanishes at the endpoints.

## Realization and sharpness

On two reflected right-triangle grids the far sides are grounded. Minimize each local weighted energy at fixed trace by solving on the zero-trace kernel. Pointwise coefficient comparison passes through the two independent minima. A common multiplier may vary from triangle to triangle. Constant ratios realize the two endpoint cases. Use a nonzero trace vanishing at the corners and scale its two copies by $(1+r)t/r$ and $(1+r)(1-t)$ to realize the upper eigenvalue.

The minimax weight equates the two endpoint gains. For $s=\sqrt{lu}$ it is $s/(1+s)$. Above this weight the lower endpoint gain increases strictly, and below it the upper endpoint gain increases strictly. The equal-endpoint case follows as well. Optimality is over fixed scalar weights and the full comparison class. Particular Schur pairs can admit a smaller ratio.

## A posteriori test on one material pair

Let $D$ be the jump space, $A,B$ the actual Schur forms, $S=A+B$. Minimize $A[x]+B[y]$ with $x-y=d$. The minimizing pair is $(S^{-1}Bd,S^{-1}Bd-d)$. Write $J_d$ for this minimum. The trial pair $(d/2,-d/2)$ gives $4J_d\le S[d]$. Compare [Pechstein and Dohrmann, report 2016-20, equation (65)](https://ricamwww.ricam.oeaw.ac.at/files/reports/16/rep16-20.pdf#page=35) for the face numerator.

The complementary projection maps any pair of jump $d$ to $((1-t)d,-td)$. Its energy is

```math
q_d(t)=(1-t)^2 A[d]+t^2B[d].
```

To exchange a projection and its complement, split $v=p+q$ into their ranges. Test the projection bound on $H[q]p+H[p]q$. The two energies cancel unless a component is zero, which can be handled directly. The bound for the preconditioned energy is therefore equivalent, for $c\ge1$, to $q_d(t)\le c J_d$ for every $d\in D$.

For nonzero allowed jumps, each quotient has quadratic coefficient $S[d]/J_d\ge4$. Interpolating two upper bounds therefore subtracts at least $4\theta(1-\theta)(t-s)^2$ from the interpolated bound. On a compact interval this gives a unique minimizer whenever a finite upper bound is available.

Two trial jumps suffice for a lower certificate at a candidate $t$. Require both quotients to exceed or equal $L$, with one slope nonpositive and the other nonnegative. Expand the left or right quadratic according to the sign of $s-t$. Any competing upper bound at $s$ must be at least $L+4(s-t)^2$. The two jumps may coincide. A verified upper bound $U$ at $t$ then confines any equally good or better weight to a radius $\sqrt{U-L}/2$. The comparison concerns the entire trace space, with no simplicity assumption on the largest mode.

## Can one jump attain both extrema?

For a fixed real pair and a nonzero linear space of allowed jumps, minimize the energy ceiling on the unit interval. On the coordinate unit sphere of that space take limits of violating jumps as a trial weight approaches the minimizer from either side. Compactness gives two active directions with opposite derivative signs. At zero or one the available sign contradicts strict positivity.

The difference $cJ_d-q_d(t)$ is a nonnegative quadratic form. Its zero directions form a subspace, as follows from the parallelogram identity. Join the two active directions inside that subspace and apply the intermediate value theorem to the slope. A strict sign change excludes a path passing through zero. The resulting nonzero jump has

```math
\begin{aligned}
t&=\frac{A[d]}{A[d]+B[d]},\\[7pt]
c&=\frac{A[d]B[d]}{(A[d]+B[d])J_d}.
\end{aligned}
```

This identifies the minimax value with the largest directional minimum. The single parameter is essential to the sign argument. Compare the finite-dimensional operator orthogonality criterion of Bhatia and Šemrl. No priority claim follows from the reduction.

## Spectral test and relative loss

For a nonzero proper jump space normalize jumps on a coordinate sphere. At each weight the maximum quotient exists. A maximizing jump gives equality in the complementary projection estimate. Swap the two components with the energy factors above and transfer equality through the auxiliary solve to a primal eigenvector. If the ceiling is one, use the unit eigenvector directly. Thus the maximum quotient is the largest eigenvalue and the smallest is one.

Write $`t_*,c_*`$ for the saddle weight and ceiling. Along its stationary active jump,

```math
q_d(s)=\left[t_*(1-t_*)+(s-t_*)^2\right] S[d].
```

Consequently every competing ceiling $r$ obeys

```math
r \ge c_*\left(1+\frac{(s-t_*)^2}{t_*(1-t_*)}\right).
```

This is stronger than the uniform additive estimate. Equality for proportional forms tests the factor. A kink in the upper envelope can give strict inequality.

## How much information does a scalar rule need?

Take $`D=\{(x,y,0)\}`$ and a grounded network with

```math
\begin{aligned}
A_w&=\begin{pmatrix}4&0&-w\\[2pt]0&4&0\\[2pt]-w&0&5\end{pmatrix},\\[7pt]
B&=\mathrm{diag}(4,1,1),\quad 0\le w\le 4.
\end{aligned}
```

Both restrictions to $D$ are independent of $w$. The minimizing split has first coordinate $24x/(48-w^2)$, second coordinate $y/5$ and last coordinate $4wx/(48-w^2)$. Consequently the coefficient of $x^2$ in $J_d$ is $4(24-w^2)/(48-w^2)$ and the coefficient of $y^2$ is $4/5$. The endpoints give $2$ and $1$ for the first coefficient. Test the two coordinate jumps. At zero coupling their quotient curves cross at $2/3$ with opposite slopes. At coupling four the first curve alone is active at its minimum $1/2$. Prove strict optimality in each case, then use equality of the two restrictions to exclude any selector that uses only those two forms. This tests an information restriction, not a published assertion.

A stronger question asks for the least worst relative loss among all rules that cannot see the coupling. For a common weight $s$, the two extremal networks force a factor of at least

```math
\begin{aligned}
R(s)&=\max\{g(1,s),\,0.9\,g(4,s)\},\\[6pt]
g(r,s)&=(1+r)\left(\frac{s^2}{r}+(1-s)^2\right).
\end{aligned}
```

Indeed, divide each coordinate quotient by the optimum of the network that emphasizes it. For intermediate couplings the optimum is bounded below by both $10/9$ and half the first quotient coefficient. This gives the same upper factor for every network. Balance the two terms at $s=\sqrt{20}/(\sqrt{20}+\sqrt7)$ and prove strict increase in one term on each side. The target is the exact competitive ratio, restricted to this family.

## Can the penalty grow without bound?

Keep *both* diagonal blocks of each subdomain fixed, including the primal block. For $p\ge1$ put $\delta=1/(2(p+1))$. On a branch with dual variable $x$ and primal variable $z$ write

```math
\begin{aligned}
H_0&=p x^2+(p+\delta)z^2,\\[7pt]
H_1&=p(x-z)^2+\delta z^2,\\[7pt]
L&=x^2+\delta z^2.
\end{aligned}
```

Use $A=H_i\oplus L$ and $B=L\oplus H_{1-i}$, identifying the two primal variables across the interface. Swapping the hidden coupling changes no dual or primal diagonal block. On a jump $(x,0)$ the parallel values for $(H_0,L)$ and $(H_1,L)$ are $p x^2/(p+1)$ and $p x^2/(p+1)^2$. Check them by testing the minimizing split. Define

```math
f_p(t)=\frac{p+1}{p}\big[p(1-t)^2+t^2\big].
```

On system one the top eigenvalue is the maximum of $(p+1) f_p(t)$ and $f_p(1-t)$. On system zero the top eigenvalue is obtained by reflecting $t$ about $1/2$. Each informed optimum has value $p+1$. For a common weight the worst ratio is $`\max\{f_p(t),f_p(1-t)\}`$. Symmetry gives the optimum $1/2$ and the exact loss $(p+1)^2/(4p)$. This diverges with contrast even for four real trace variables. Only the class of common scalar rules using diagonal blocks is tested here.

## Sharp guarantee over positive definite completions

Suppose $p\ge 1$ and $B[d]\le pA[d]$, $A[d]\le pB[d]$ only for $d\in D$. For a nonzero jump let $a=A[d]$, $b=B[d]$ and $q_s=a(1-s)^2+bs^2$. Factor the two gaps as

```math
\begin{aligned}
(p+1)^2 ab &= p(a+b)^2\\[5pt]
 &\quad +(pa-b)(pb-a),\\[9pt]
(a+b)q_s &= ab+((a+b)s-a)^2.
\end{aligned}
```

Both are nonnegative. Since $q_{1/2}=(a+b)/4$, equal averaging costs at most $(p+1)^2/(4p)$ times the cost of any scalar choice for the same jump. The denominator retains the full coupling and cancels in the comparison. Pass from jump bounds to eigenvalues and then test the two four-coordinate systems above. They attain the guarantee on one common observation. This yields a sharp worst-case factor for every fixed $p$ over all positive definite completions satisfying the comparison. The argument neither bounds the absolute condition number by this factor nor identifies a unique decision rule on other observations.

## Matrix weights on the same data

Fix the primal coordinates. Write $A_D,B_D$ for the restrictions to $D$. For a pair of local traces $x,y$ with $d=x-y\in D$, use a linear correction $W:D\to D$ and return $x-Wd$. The complementary projection has energy

```math
\begin{aligned}
m_W(d)&=A_D[Wd]+B_D[Wd-d],\\[7pt]
W_0&=(A_D+B_D)^{-1}B_D,\\[7pt]
e&=(W-W_0)d,\\[7pt]
m_W(d)&=m_{W_0}(d)+(A_D+B_D)[e].
\end{aligned}
```

This is the face minimizer in Pechstein and Dohrmann, Lemma 6.4, with $W$ the correction on the first side. The last line follows by completing the square before taking a maximum. Apply complementary projection stability to transfer the pointwise comparison to the top eigenvalue. Compactness of a coordinate sphere for the partially assembled space supplies an attaining vector. A common trace gives an energy ratio of one, and a dimension argument supplies the unit eigenvalue.

For $lB_D\le A_D\le uB_D$ use the two-sided averaging bound on the **restricted** space with no primal constraint. Its complementary bound on $(Wd,Wd-d)$ gives

```math
q_t(d)\le \max\{g(l,t),g(u,t)\}\,m_W(d).
```

Thus the scalar guarantee holds even against a matrix benchmark. At $l=1/p$, $u=p$, take $t=1/2$. Scalar maps $W=(1-s)I$ are admissible competitors. The preceding two-system lower bound still applies. This identifies the same sharp factor with the larger comparator class. No commutation of the two restrictions is assumed.

On both four-coordinate systems, the two restricted forms coincide across the hidden alternatives. Thus $W_0$ is the same on both. Equal averaging has condition number $K(p)(p+1)$ on **each** system, with $K(p)=(p+1)^2/(4p)$. The comparison forces the matrix optimum to be at least $p+1$ and a scalar attains that value on each system separately. Consequently this single matrix attains both informed optima.

## An invariant of reciprocal dual modes

Let $W=(A_D+B_D)^{-1}B_D$ be the deluxe correction on the jump space $D$. For $p\ge 1$ suppose

```math
(p+1)^2 W(I-W)=pI.
```

This polynomial condition holds for two reciprocal generalized eigenvalues on the jump space. It involves only the restricted pair. In particular, the blocks $A_D=\mathrm{diag}(p,1)$ and $B_D=\mathrm{diag}(1,p)$ give $W=\mathrm{diag}(1,p)/(p+1)$. Arbitrary changes to the remaining blocks are allowed as long as both forms are positive definite.

For $S_D=A_D+B_D$ the defining solve gives $S_D(Wd,z)=B_D(d,z)$. Hence $W$ is self-adjoint in the $S_D$ product. The face minimum satisfies

```math
\begin{aligned}
m_W(d)&=S_D(W(I-W)d,d),\\[6pt]
(p+1)^2 m_W(d)&=p S_D[d].
\end{aligned}
```

Equal averaging has complementary cost $S_D[d]/4$. The two complementary costs are therefore proportional pointwise. Their denominators are identical for any completion of the dual blocks. To pass from this identity to exact spectral equality, remove the apparent side condition on the projection bound. Every complementary bound is at least one by testing it on a pair with nonzero jump from which the assembled trace has been subtracted. Consequently the least complementary bound equals the top eigenvalue, even when that eigenvalue is one.

This gives an identity for all positive definite completions of the indicated blocks. It explains why the dashed curve in the [matrix comparison](../../References/Interfaces/deluxe.svg) is constant while the scalar optimum moves.

## Independent links and the informed scalar limit

Interpolate the earlier endpoint forms by $\mathcal H(0)=H_0$ and $\mathcal H(p)=H_1$. On a single branch write $\mathcal H(q)[x,z]=p x^2+(p+\delta)z^2-2qxz$ with $0\le q\le p$ and $L[x,z]=x^2+\delta z^2$. As before, $\delta=1/(2(p+1))$. Form $A=\mathcal H(q)\oplus L$ and $B=L\oplus\mathcal H(r)$. The link strengths can vary independently.

Minimizing over the common primal variable gives

```math
\begin{aligned}
k_q&=p-q^2/(p+2\delta),\\[6pt]
J_q(x)&=k_q x^2/(1+k_q),\\[6pt]
h_q&=\frac{p(1+k_q)}{(1+p)k_q}.
\end{aligned}
```

The scalar condition number is the maximum of $h_q g(p,t)$ and $h_r g(p,1-t)$. The equal-weight invariant then gives the matrix optimum $\max(h_q,h_r)$. When the links agree, the reflection identity shows that the scalar minimum occurs at $t=1/2$. Even a fully informed scalar cannot improve the factor $K(p)$ on that system. At $p=4$ and $q=r=2$ the exact matrix and scalar optima are $17/16$ and $425/256$.

## Closed form of the optimal scalar

Put $a=h_q$, $b=h_r$, $U=pa-b$ and $V=pb-a$. The sign of the first cost minus the second is the sign of $U(1-t)^2-Vt^2$. Compare the costs first at the minimizer of each individual channel. If one dominates at its own minimum, that point uniquely minimizes the maximum. Otherwise both $U,V$ are positive and the crossing lies strictly between the two individual minimizers. The increasing and decreasing branches determine a unique minimum. In priority order the choices are

```math
\begin{aligned}
p^2V\le U &: \quad t=p/(p+1),\\[6pt]
p^2U\le V &: \quad t=1/(p+1).
\end{aligned}
```

If neither test holds, use $z=\sqrt{U/V}$ and $t=z/(1+z)$. The formula also covers $p=1$. The two endpoint choices then agree. The proof compares with every real weight.

## Two diagonal weights and two test directions

Let the first two trace coordinates be dual and the third primal. Use the symmetric matrices with $S=A+B=\mathrm{diag}(1,1,28)$ and

```math
B=\begin{pmatrix}
1/2&1/4&1\\[4pt]
1/4&1/2&1\\[4pt]
1&1&14
\end{pmatrix}.
```

Complete the square separately to check definiteness. For jump $d=(x,y,0)$ minimize $A[u]+B[u-d]$ in all three coordinates. The minimizing vector is $S^{-1}Bd$. Write $J$ for its energy. The complementary cost for a correction $W=\mathrm{diag}(s,t)$ on the two dual coordinates is $Q=A[Wd]+B[Wd-d]$. Take $s,t$ in the whole real plane. The problem is to compare choosing a diagonal once for every jump with choosing one after observing a jump.

At $(5/8,5/8)$ the cost equals $7J/4$ identically. Mix the two unnormalized tests $(1,1)$ and $(1,-1)$ with coefficients three and one. In the weighted sum of $Q-7J/4$, the linear terms cancel. The remaining term is four times the sum of the squared deviations of the weights. This yields a unique fixed optimum. On either coordinate axis a separate optimization gives $28/17$. Away from the axes one can fit $Wd$ to the first two coordinates of $Bd$, giving at most $21/13$. The axis case sets the reverse value. Since $28/17<7/4$, no single real direction witnesses the fixed optimum. These are exact statements about the two quadratic forms. The transfer to the preconditioned action uses the earlier complementary projection argument.
