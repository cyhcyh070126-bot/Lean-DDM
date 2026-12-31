# Dirichlet–Neumann coupling between two materials

Let $0<c<L$ and let the two coefficients $k,j$ be positive. Solve $u''=p$ and $v''=s$ on the left and right intervals, with normalized sources admitting continuous extensions to the real line. In physical units, $-(ku')'=F_L$ and $-(jv')'=F_R$ give $p=-F_L/k$ and $s=-F_R/j$. Prescribe $u(0)=g$, $v(L)=h$ and

$$u(c)=v(c),\qquad ku'(c)=jv'(c).$$

Both derivatives point right. The outward normal on the left endpoint of the right interval points left. This accounts for the equality in the flux condition.

## Deriving the response

Impose $u_t(c)=t$ and $v_t'(c)=(k/j)u_t'(c)$. Set $A(t)=v_t(c)$. Two solves with identical loads have an affine difference vanishing at the exterior endpoint. Consequently
```math
\begin{aligned} u_t(x)-u_z(x)&=\frac{x}{c}(t-z),\\[7pt] v_t(x)-v_z(x)&=(x-L)\frac{k}{j}\frac{t-z}{c}. \end{aligned}
```
In particular $A(t)-A(z)=-\mu(t-z)$ with $\mu=k(L-c)/(jc)>0$. The construction enforces flux balance automatically. Trace continuity requires $A(z)=z$, so $z=A(0)/(1+\mu)$. This constructs a solution. Conversely any solution pair has this trace and local uniqueness identifies both fields. See [Layers.solution](../../DDM/Layers.lean#L65).

## Convergence of both fields

Weight the new trace by $\omega$ and write $T(t)=(1-\omega)t+\omega A(t)$. Then
```math
T(t)-z=\bigl[1-\omega(1+\mu)\bigr]\,(t-z).
```
For every initial trace, both fields converge uniformly on their closed intervals iff $0<\omega<2/(1+\mu)$. For sufficiency use both field differences above. For necessity evaluate the left field at $c$. The choice $\omega=1/(1+\mu)$ gives the true trace in one update. A subsequent solve recovers both fields.

## A nonzero source and an exact check

Set $c=1,L=2,k=3,j=1$, $g=h=0,p=2,s=0$. Then
```math
\begin{aligned} u_t(x)&=x^2+(t-1)x,\\[7pt] v_t(x)&=3(1+t)(x-2). \end{aligned}
```
At $x=1$, the derivatives are $1+t$ and $3(1+t)$, so the fluxes agree. The return map is $A(t)=-3(1+t)$ and $z=-3/4$. Starting at zero with half weight gives $0,-3/2,0,\ldots$. Quarter weight gives $-3/4$ for every starting value.

```python
from fractions import Fraction as F
def transfer(t):
    return -3 * (1+t)
def update(t, weight):
    return (1-weight)*t + weight*transfer(t)
z = F(-3,4)
assert z == transfer(z)
t = update(0, F(1,2))
assert (t, update(t, F(1,2))) == (F(-3,2), 0)
assert all(update(t, F(1,4)) == z for t in (0, 1, F(7,3), z))
```

The calculation illustrates [one-step recovery](../../DDM/Layers.lean#L105), [the sharp interval](../../DDM/Layers.lean#L123) and [failure of half relaxation](../../DDM/Layers.lean#L163). The [classical derivation](Classic.md) fixes the sign and weight conventions. Material coefficients here are piecewise constant.
