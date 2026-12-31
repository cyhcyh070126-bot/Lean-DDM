# Alternating Schwarz from continuous rectangular data

## Statement

Let $0<b<a<L$ and $H>0$. Give continuous traces on the left, right, bottom and top of $[0,L]\times[0,H]$ agreeing at the four corners. Use any continuous initial trace $t$ on $x=a$ matching the top and bottom values there. [Rectangle.end_to_end](../../DDM/Rectangle.lean#L96) constructs an exact sequential orbit on $[0,a]\times[0,H]$ and $[b,L]\times[0,H]$. It establishes a unique global Dirichlet solution on the closed box and uniform convergence of every admissible orbit. Local solvability, an orbit and a global reference solution are all conclusions.

## Constructing the solutions

1. [Interior](../../DDM/Interior.lean). With $z=x+iy$, the coordinate curvatures of the real part of an entire function cancel because $i^2=-1$. If the real parts are uniformly Cauchy, translate at an interior point and subtract the central values. Borel–Carathéodory bounds the complex difference on a half-radius disk using its real part on the larger disk. The locally uniform limit is holomorphic. This avoids interchanging second derivatives with a uniform limit.
2. [Edge](../../DDM/Edge.lean). Write $\theta=\pi s/h$ on an edge of length $h>0$. For continuous $f$ vanishing at both endpoints set $`D=\max\{\sin\theta,\varepsilon/2-|f|\}>0`$. Replacing $f$ by $`\sin\theta\,f/D`$ costs at most $\varepsilon/2$ because the modification occurs only where $|f|<\varepsilon/2$. Cosine separates points on $[0,\pi]$. Apply Stone–Weierstrass to the algebra of liftable multipliers, which contains cosine by the sine addition formula. Approximate the continuous factor $f/D$ within the remaining tolerance.
3. [Boundary](../../DDM/Boundary.lean). A nonzero mode with $k=n\pi/h$ extends as $\sinh(kd)\sin(ks)/\sinh(kw)$, where $d$ is normal distance and $w\ne0$ the signed distance to the target edge. The zero mode vanishes. Rotation and translation handle all four sides. Subtract a bilinear corner interpolant before lifting the four zero-endpoint traces, then add it back.
4. [Dirichlet](../../DDM/Dirichlet.lean#L85). Transfer the boundary Cauchy estimate to the box by comparison. Step 1 proves harmonicity in the interior. The limit has the required traces. Apply the same comparison to two solutions for uniqueness on the box.
5. [Rectangle](../../DDM/Rectangle.lean). Use the local existence theorem recursively, with classical choice of representatives. Restrict the global solution to both boxes and subtract it. The resulting orbit has homogeneous exterior errors. This is an existence proof for functions in real arithmetic.
6. [Uniform limits](../../DDM/Dirichlet.lean#L102). For an arbitrary uniformly convergent harmonic sequence on the closed rectangle, solve a new problem with the limiting boundary values. Stability identifies that solution with the given limit. This also proves [harmonicity of the glued limits](../../DDM/Rectangle.lean#L124).

## Field error and stopping

Let $u$ be the unique solution and $M=\max_{0\le y\le H}|t(y)-u(a,y)|$. Compare the left error of either sign with $Mx/a$. At $x=b$ this gives $Mb/a$. The corresponding right barrier is $Mb(L-x)/(a(L-b))$. At $x=a$ the next input error is at most $Mq$, where $q=b(L-a)/(a(L-b))$. Induction yields
```math
\begin{gathered} \max\{\|U_n-u\|_{\infty,\mathrm{left}},\|V_n-u\|_{\infty,\mathrm{right}}\}\\[7pt] \le M q^n. \end{gathered}
```
Let $e_n$ be the maximum incoming trace error and $D_n$ the largest change from input $n$ to $n+1$. At a maximizer of the current error, the triangle inequality gives $e_n\le D_n+q e_n$. Restart the field estimate at $n$ to obtain

$$E_{n+k}\le q^kD_n/(1-q),\qquad k\ge0,$$

where $E$ is the larger field error. Thus $D_n\le(1-q)\tau$ certifies the current pair. [Stopping.accept](../../DDM/Stopping.lean#L49) requires the whole line. Sampling alone needs a separate interpolation bound.

## A counterexample and a work criterion

On $[0,2]\times[0,\pi]$ take zero exterior data, $0<d<1$, $a=1+d$, $b=1-d$ and initial trace $\sin y$. Let $S(x)=e^x-e^{-x}$ and $r=S(b)/S(a)$. The [exact orbit](../../DDM/Thin.lean#L45) is
```math
\begin{aligned} U_n(x,y)&=r^{2n}\frac{S(x)}{S(a)}\sin y,\\[7pt] V_n(x,y)&=r^{2n+1}\frac{S(2-x)}{S(a)}\sin y. \end{aligned}
```
Each fixed geometry converges to zero. At fixed $n$, $r\to1$ as $d\to0^+$. Both successive amplitudes approach one while the maximum update vanishes. [Thin.false_stop](../../DDM/Thin.lean#L89) makes this precise for every positive tolerance.

Let $d_j\to0^+$ with $d_j<1$, and take sweep indices $m_j$ with the first pair indexed by zero. Require uniform field convergence over all compatible data with initial trace error at most one. Then [Budget.uniform_iff](../../DDM/Budget.lean#L88) gives the exact condition $m_jd_j\to+\infty$.

For sufficiency use $q=((1-d)/(1+d))^2$ and $q\le1-d\le e^{-d}$. For necessity test the sine orbit. Put $R(d)=[S(1-d)/S(1+d)]^2$. Since $R(0)=1$ and $-\log R$ is differentiable at zero, $-\log R(d)\le Cd$ for small positive $d$ and a constant $C>0$. If $R(d_j)^{m_j}\to0$, its negative logarithm diverges and is bounded above by $Cm_jd_j$. This necessity concerns the whole class. An initial trace equal to the true trace already has zero error.

## Sources

[Chasnov §8.7.1](https://www.math.lamar.edu/faculty/maesumi/Syllabi/differential-equationsJeffreyRChasnov.pdf#page=124) covers separation of variables. [Schwarz (1870), pp. 277–280](https://www.e-rara.ch/download/pdf/29398852.pdf#page=8) uses a disk and a square. The rectangular approximation and complex-analytic construction here provide a different route. See [source correspondence](../../References/ClassicIndex.md).

## Limits and observations

[LocalLimit](../../DDM/LocalLimit.lean) localizes harmonicity to every interior point. This does not pass boundary values to the limit. [Samples](../../DDM/Samples.lean) gives a sufficient correction for finitely many measurements and an exact family invisible on every prescribed regular grid. See the [derivation](ClassicalExtensions.md) for the quantifiers.
