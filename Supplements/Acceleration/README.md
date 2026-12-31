# Finite termination and error bounds for displacement and stress

[Lean-DDM](../../README.md) · [Finite termination](#finite-termination-of-the-projected-iteration) · [Output bounds](#three-tests-for-one-output) · [Overlap](#iteration-induced-by-the-patch-solves) · [Replay](#replay-from-the-markdown)

A solver can certify one requested output before it has recovered the entire discrete solution. On the layered plane strain mesh below, three tests first certify the same two outputs at steps **3, 4 and 6**. They require different auxiliary solves. The step counts alone do not measure cost.

<p align="center"><a href="checks.svg"><picture><source media="(max-width: 680px)" srcset="checks-mobile.svg"><img src="checks.svg" width="1080" alt="Absolute error and three upper bounds at the first six iterates for vertical tip displacement and one element stress"></picture></a></p>

**Fig. 1.** At each conjugate direction step $k$, each solid, dashed or dash-dotted curve is an upper bound on the absolute error of the same candidate in that panel. The dotted curve uses the independently assembled reference. The shaded region is the absolute tolerance $0.01$. At step 6 all plotted quantities vanish exactly and cannot appear on the logarithmic axis. A point above the shaded region on an upper-bound curve is inconclusive by itself. The outputs are the vertical displacement at the tip and a stress in a single element. [Figure scripts](../../docs/FIGURES.md#supplementary-plots)

## Finite termination of the projected iteration

Use the [saddle system and notation from the elasticity chapter](../Equilibration/README.md#error-bounds-for-the-two-fields). Work in exact finite real arithmetic. The broken stiffness $K$ is symmetric positive semidefinite, $B$ is rectangular and $Z$ spans $\ker K$ exactly. Assume $`g\in\mathrm{im}\,B`$ and $f\perp\ker K\cap\ker B$. The discrete reference satisfies

```math
\begin{aligned} Ku+B^T\lambda&=f,\quad Bu=g,\\[7pt] Q(x)&=x^TKx . \end{aligned}
```

A state contains a multiplier $\mu$, a Neumann representative $z$ with $Kz+B^T\mu=f$ and the full history of pairs $(p_i,y_i)$. For each stored pair require $Ky_i=B^Tp_i$, $Q(y_i)>0$ and $p_i^T(Bz-g)=0$. The responses are mutually $K$-orthogonal. The empty history is allowed. `solve_from_guess` starts from an arbitrary multiplier guess by projecting it onto the coarse balance constraint. The history invariants then follow by induction.

### One direction and its cost

1. Orthogonally project $Bz-g$ onto $\ker((BZ)^T)$ to obtain $d$. If $d=0$, subtract an appropriate rigid combination $Zt$ from $z$ and return the feasible field. The formal trajectory keeps the terminal state fixed.
2. Solve $Kv=B^Td$. Form the new pair by full orthogonalization,

```math
(p,y)=(d,v)-\sum_i\frac{y_i^TKv}{Q(y_i)}(p_i,y_i).
```

3. Take $`\alpha=\|d\|_2^2/Q(y)`$, replace $z$ by $z-\alpha y$ and $\mu$ by $\mu+\alpha p$, then append $(p,y)$.

The response equation survives the linear combination. Old directions do no work on the current jump, so $`p^T(Bz-g)=\|d\|_2^2`$. This is positive at a nonterminal state, forcing $Q(y)>0$. Old jump pairings remain zero by conjugacy. The new one vanishes by the step formula. The energy falls by $`\|d\|_2^4/Q(y)`$ (`new_direction`, `after_step`, `strict_drop`).

For a common starting point, let $E_{\mathrm{SD}}$ and $E_{\mathrm{CD}}$ denote the next squared energy errors from the raw and orthogonalized directions. Orthogonality gives $Q(v)=Q(y)+Q(v-y)$. The checked comparison is

```math
E_{\mathrm{SD}}-E_{\mathrm{CD}}=
\frac{\|d\|_2^4\,Q(v-y)}{Q(y)Q(v)}\ge0.
```

There is a tie exactly when $K(v-y)=0$ (`advantage`, `no_worse`, `tie_iff`). This does not order two independently evolving trajectories. Keeping and applying the entire history costs memory and work. `best_in_history` also shows that corrections within the stored response span modulo $\ker K$ can only add their own energy to the current error.

### Count effective loads

The load vectors $Ky_i$ are linearly independent. Pair a vanishing combination with $y_j$ to isolate the coefficient of the positive number $Q(y_j)$. Every such load belongs to

```math
\mathcal U=\mathrm{im}\,K\cap\mathrm{im}\,B^T
          =B^T\ker((BZ)^T).
```

Restrict $Z^T$ to $`\mathrm{im}\,B^T`$. Its kernel corresponds to $\mathcal U$ and its range is $\mathrm{im}(BZ)^T$. Thus

```math
m=\dim\mathcal U=\mathrm{rank}(B^T)-\mathrm{rank}((BZ)^T).
```

The proof uses rank–nullity without an inverse (`capacity_formula`). Row representations with the same homogeneous kernel give the same $m$ (`capacity_invariant`). Each active step adds one independent direction. At capacity there can be no further active step. `finite_stop` covers every legal trajectory whose initial history already satisfies the invariants. `terminal_field` recovers equilibrium after at most $m$ steps from an empty history, with displacement unique only when $`\ker K\cap\ker B=\{0\}`$. It also covers $m=0$.

### Exact tests with repeated constraints

The [three meshes](../Equilibration/README.md#three-vector-elasticity-tests) use two floating pieces. The program independently extracts the nullspace of the broken matrix, repeats each run with the vertically stacked rows of $B$ and $2B$ and checks exact equality of the entire relative energy history in these particular runs. It verifies the invariants, energy decrement, one-step comparison, rank bound and final rigid adjustment. Those history equalities do not extend automatically to arbitrary changes of the multiplier metric.

| Mesh and moduli | Original / repeated rows | $m$ | Active steps | Relative energy at step 6 | Final energy |
|---|---:|---:|---:|---:|---:|
| 2D · 1, 1, 1 | 12 / 24 | 6 | 6 | 0 | 0 |
| 2D · 1, 50, 2 | 12 / 24 | 6 | 6 | 0 | 0 |
| 3D · 1, 5, 2 | 24 / 48 | 12 | 12 | 5.36381e−8 | 0 |

The zeros are exact rational equalities. Step 6 in 3D is rounded. By comparison, [projected steepest descent](../Equilibration/README.md#three-vector-elasticity-tests) still has relative energy $1.79363\times10^{-6}$ at step 6 in 3D. The theorem covers full reorthogonalization. Finite precision, a short recurrence, restarting, and truncated or learned directions would require additional analysis.

### Independent constant-strain check

The whole and broken assemblies share an element routine. Their agreement alone could miss a shared error. As a separate check, set both Lamé parameters to one. Every affine displacement satisfying the clamp on the entire left face has the form $u(x)=x_1 c$. Its exact constant stress and energy are

```math
\begin{aligned} \sigma&=c_1I+ce_1^T+e_1c^T,\\[7pt] Q(u)&=|\Omega|\left(2c_1^2+c^Tc\right). \end{aligned}
```

Integrate $\sigma n$ independently on **all** boundary faces and remove clamped degrees of freedom. This manufactured load includes side tractions. The check constructs boundary weights from the rectangular grid without consulting the volume element list. Each unit segment contributes $1/2$ at both endpoints. Each boundary square contributes $1/3$ at the diagonal endpoints and $1/6$ at the other corners.

For every coordinate vector $c$ and one mixed rational vector, the assembled $Ku$ matched the boundary load entry by entry, and the energy matched exactly. All three 2D and four 3D cases passed. The original end-load vectors were checked separately. These finite tests probe affine consistency and load integration. They cannot establish correctness for all meshes or all material laws.

After the [replay](#replay-from-the-markdown), save the following optional test as `patch_test.py` beside `examples.py` and run `python patch_test.py` with SymPy 1.14.0.

<details>
<summary>patch_test.py · analytic tractions and affine energy</summary>

```python patch_test.py
"""Independent constant-strain patch test with analytic face tractions."""
from itertools import product
import sympy as s
from examples import mesh,assemble

if not __debug__:
    raise SystemExit("Use Python without -O")

def weights(shape,axis,side):
    # Integrals of boundary hats on a segment or a square cut low-to-high.
    free = [j for j in range(len(shape)) if j!=axis]
    for corner in product(*(range(shape[j]) for j in free)):
        for bits in product((0,1),repeat=len(free)):
            p = [0]*len(shape)
            p[axis] = side*shape[axis]
            for j,a,b in zip(free,corner,bits):
                p[j] = a+b
            if len(free)==1:
                weight = s.Rational(1,2)
            else:
                weight = s.Rational(1,3 if bits[0]==bits[1] else 6)
            yield tuple(p),weight

def test(dim,height):
    shape = [3,height]+([1] if dim==3 else [])
    nodes,cells = mesh(dim,height)
    K,f,indices = assemble(dim,nodes,cells,[1,1,1])
    dof = {x:i for i,x in enumerate(indices)}
    def surface(axis,side,traction):
        v = s.zeros(K.rows,1)
        for p,weight in weights(shape,axis,side):
            if p[0]:
                for j in range(dim):
                    v[dof[p,j]] += weight*traction[j]
        return v
    load = s.Matrix([1,s.Rational(1,3),-s.Rational(1,5)][:dim])
    assert f==surface(0,1,load)
    # All affine vector fields satisfying the left clamp are u(x)=x_1*c.
    for c in [s.eye(dim)[:,j] for j in range(dim)]+[load]:
        ex = s.eye(dim)[:,0]
        stress = c[0]*s.eye(dim)+c*ex.T+ex*c.T
        field = s.Matrix([p[0]*c[j] for p,j in indices])
        exact = s.zeros(K.rows,1)
        for j in range(dim):
            for side in (0,1):
                exact += surface(j,side,(2*side-1)*stress[:,j])
        assert K*field==exact
        assert field.dot(K*field)==s.prod(shape)*(2*c[0]**2+c.dot(c))
    print(dim,"D:",dim+1,"affine cases and the original end load passed")

if __name__=="__main__":
    test(2,2)
    test(3,1)
```

</details>

### Free translation and nonzero prescribed jumps

A separate exact regression uses two unanchored two-node pieces with stiffness blocks $L$ and $3L$, where $L$ has diagonal entries $1$ and off-diagonal entries $-1$. The two rigid translations and their sum form a deliberately dependent generator list. Test the displacement $(3,1,0,1)^T$ with the two endpoint differences as prescribed jumps. Construct the load from this reference and a choice of multiplier. The common translation remains free, so the test compares stiffness images and constraint values, allowing different representatives.

| Constraints | Rank of $B$ | Rank of $BZ$ | Active steps | Squared gap at the test field |
|---|---:|---:|---:|---:|
| Both differences | 2 | 1 | 1 | 28 |
| Both repeated with factor $-3$ | 2 | 1 | 1 | 28 |
| One difference, consistent new load | 1 | 1 | 0 | 19 |

Dropping a constraint need not preserve a previous reference solution. The program checks that the old load fails the reference equilibrium test for the one-row system before constructing the consistent load. Adding a net force along the free translation makes coarse balance impossible in every case. The effective dimension here is at most one, so no previous search direction is required. The following standalone SymPy check runs with `python floating.py`.

<details>
<summary>floating.py · singular and affine cases</summary>

```python floating.py
"""Guard singular and affine edge cases of the discrete theorems."""
import sympy as s
def gram_repair(B,g,v):
    t=(B*B.T).pinv()*(B*v-g)
    w=v-B.T*t
    assert B*w==g
    return w
def check(B,K,Z,u,f):
    assert B.T.row_join(f-K*u).rank()==B.T.rank()
    C=B*Z
    g=B*u
    mu=gram_repair(C.T,Z.T*f,s.zeros(B.rows,1))
    z=K.pinv()*(f-B.T*mu)
    m=B.rank()-C.rank()
    assert K*z+B.T*mu==f
    def q(x):
        return x.dot(K*x)
    v=s.Matrix([1,-2,4,1])
    w=gram_repair(B,g,v)
    pp=gram_repair(B.col_join(-3*B),g.col_join(-3*g),v)
    assert pp==w
    gap=q(w-z)
    assert gap==q(w-u)+q(z-u)
    a=q(2*v-w-z)
    assert (4*q(v-u)-a-gap)**2<=4*a*gap
    for k in range(m+1):
        r=B*z-g
        d=gram_repair(C.T,s.zeros(C.cols,1),r)
        assert d.dot(r)==d.dot(d)
        if d.is_zero_matrix:
            zc=z-Z*C.pinv()*r
            assert K*zc+B.T*mu==f and B*zc==g and (K*(zc-u)).is_zero_matrix
            assert q(z-u)==0 and k<=m
            break
        h=K.pinv()*B.T*d
        assert K*h==B.T*d and q(h)>0
        alpha=d.dot(d)/q(h)
        z,mu=z-alpha*h,mu+alpha*d
    else:
        raise AssertionError
    # Inconsistent loading on a free global translation cannot be balanced.
    bad=f+s.ones(K.rows,1)
    assert C.T.row_join(Z.T*bad).rank()>C.T.rank()
    print("rows",B.rows,"rank",B.rank(),"C rank",C.rank(),"capacity",m,"steps",k,"gap",gap)
L=s.Matrix([[1,-1],[-1,1]])
K=s.diag(L,3*L)
Z=s.Matrix([[1,0,1],[1,0,1],[0,1,1],[0,1,1]])
u=s.Matrix([3,1,0,1])
B=s.Matrix([[1,0,-1,0],[0,1,0,-1]])
f=K*u+B.T*s.Matrix([2,5])
check(B,K,Z,u,f)
check(B.col_join(-3*B),K,Z,u,f)
one=B[:1,:]
assert one.T.row_join(f-K*u).rank()>one.T.rank()
check(one,K,Z,u,K*u+one.T*s.Matrix([2]))
```

</details>

## Three tests for one output

Let $J(u)=\ell^T u$ be a **linear functional of a fixed discrete displacement field**. Take any $w$ with $Bw=g$ and any adjoint trial $a$ with $Ba=0$. Neither field needs to solve its global system. Write $e=u-w$ and form

```math
\begin{aligned} c&=\ell^T w+a^T(f-Kw),\\[7pt]
J(u)-c&=e^T(\ell-Ka). \end{aligned}
```

Test the original equilibrium with $a$ and use symmetry to prove `correction_identity`. All three tests use this identity. The signs matter for force balance and for the center of each interval.

### Balanced fields

Suppose $Kz+B^T\mu=f$ and $Kb+B^T\nu=\ell$. The auxiliary $b$ need not satisfy displacement continuity. Since $Be=0$, testing the second equation by $e$ removes its multiplier. Set

```math
m_b=c+\tfrac12(z-w)^TK(b-a).
```

Now $`\begin{gathered}2(J(u)-m_b)\\=(2u-w-z)^TK(b-a)\end{gathered}`$. The [discrete hypercircle](../Equilibration/README.md#a-discrete-hypercircle) gives $Q(2u-w-z)=Q(w-z)$. By Cauchy–Schwarz,

```math
|J(u)-m_b|\le\tfrac12\sqrt{Q(w-z)Q(a-b)}.
```

This is `signed_remainder` followed by `goal_circle`. The bound needs two verified force equations. No exact global adjoint appears.

### Projected Euclidean residuals

For inexact local forces, use the Euclidean projector $\Pi$ onto $\ker B$. Set $r=\Pi(f-Kw)$ and $t=\Pi(\ell-Ka)$. Assume $C_0\ge0$ and $`\|x\|_2^2\le C_0Q(x)`$ on $\ker B$. One may check this using a spanning injection $R$ and $C_0R^TKR-R^TR\succeq0$ (`reduced_test`). Since $Q(e)=e^Tr$, Cauchy–Schwarz gives

```math
\begin{gathered} Q(e)\le C_0\|r\|_2^2,\\[7pt]
\|e\|_2^2\le C_0^2\|r\|_2^2,\\[7pt]
|J(u)-c|\le C_0\|r\|_2\|t\|_2. \end{gathered}
```

`goal_residual` covers the last inequality. Replacing $r,t$ by the unprojected residuals after subtracting any two multiplier forces is also safe and can increase the radius (`best_residual`, `arbitrary_forces`). A common rigid mode prevents this Euclidean lower stiffness test unless the gauge is fixed.

### Overlapping patch solves

Choose a patch synthesis matrix $P$, a symmetric positive semidefinite local metric $M$ and a constant $C\ge0$. Assume that every $x\in\ker B$ has **at least one** representation $x=Py$ with $y^TMy\le C Q(x)$. Overlap may make the patch coordinates redundant. A sufficient check uses a spanning map $R$ for $\ker B$ and a split $D$ with

```math
PD=R,\qquad C R^TKR-D^TMD\succeq0 .
```

This is `split_test`. Solve the two patch systems

```math
Mi=P^T(f-Kw),\qquad Mj=P^T(\ell-Ka).
```

The theorem requires these two equations. In the example $M$ is block diagonal positive definite and both solves are local. For the stable representative $Py=e$, write $Q_M(y)=y^TMy$. Then $y^TMi=Q(e)$ and $y^TMj=J(u)-c$. Complete the square to obtain

```math
Q_M(2y-Ci)\le C^2 Q_M(i).
```

Test this ball against $j$ (`weighted_test`, `patch_goal`). The resulting center and radius are

```math
\begin{gathered} m_p=c+\frac C2 i^TMj,\\[7pt]
|J(u)-m_p|\le h_p=\frac C2\sqrt{Q_M(i)Q_M(j)}. \end{gathered}
```

The shift has magnitude at most $h_p$. Thus the new interval lies inside the unshifted one centered at $c$ with radius $2h_p$. The narrower interval uses the same two patch solves. `patch_nested` proves that the resulting absolute error upper bound cannot increase for any scalar candidate. This comparison uses the same $M$ and $C$ on both sides. It gives no universal ordering between the three different tests.

**Why the center shift matters.** A scalar arithmetic check exposes a false acceptance. Take no jump rows, $K=M=P=1$, $C=f=\ell=1$ and $w=a=0$. The solution and both patch responses are one. Here $c=0$, $m_p=1/2$, $h_p=1/2$ and $J(u)=1$. For candidate zero and tolerance $3/4$, the shifted interval $[0,1]$ correctly leaves the decision open. Halving the radius while keeping the old center would accept zero despite error one. Substituting an unverified $i=0$ would also falsely accept it. This arithmetic illustration is outside the named Lean theorem counts.

### Decisions on a candidate

For any verified $|J(u)-m|\le h$, any supplied scalar $s$ and a fixed tolerance $\tau$, the triangle inequality gives

```math
\begin{gathered} \max(0,|s-m|-h)\\[7pt] {}\le |s-J(u)|\le |s-m|+h . \end{gathered}
```

* Accept when $|s-m|+h\le\tau$.
* Reject when $|s-m|-h>\tau$.
* Otherwise keep the decision open. Obtain a tighter bound or continue the solve.

These implications are `bracket`, `accept`, `reject`, `certified_output` and `patch_decision`. A neural operator could supply $s$. Certification still requires the actual discrete equations and independent bounds above. The numerical experiment uses finite element fields and a deliberately biased control. It trains no model.

## Iteration induced by the patch solves

Assume in addition $BP=0$, $C>0$ and $Q(Pi)\le LQ_M(i)$ for all patch coordinates. The last inequality follows from $LM-P^TKP\succeq0$ (`patch_upper`). The same stable decomposition gives $Q(e)\le C Q_M(i)$ (`patch_lower`). Update $w'=w+\alpha Pi$ and preserve the jump constraint. Since $e^TKPi=Q_M(i)$,

```math
Q(u-w')\le\left(1-\frac{\alpha(2-L\alpha)}{C}\right)Q(u-w).
```

For $0<\alpha(2-L\alpha)\le C$, `additive_limit` proves the geometric estimate at every step and convergence in energy. These assertions hold for any sequence satisfying the displayed local solves and update. Solvability for arbitrary singular local metrics is not assumed automatically.

## Layered mesh results

Use the 2D case with Lamé coefficients $(1,50,2)$ in strip order, the [same loading and P1 mesh](../Equilibration/README.md#three-vector-elasticity-tests) and absolute tolerance $1/100$. Check two outputs.

* **Vertical displacement** at $(3,1)$ has reference value $1.7382979657$.
* **Element stress** $`\sigma_{xx}=3m\,\partial_x u_x+m\,\partial_y u_y`$ on the triangle with vertices $(2,0),(3,0),(3,1)$ has reference value $1.3611708994$. Here $m=2$. The derivatives are constant on the linear element. This is a specific discrete functional, without a continuum pointwise claim.

At each step use the repaired direct field $w$ for the candidate $s=\ell^Tw$ and advance a separate adjoint trajectory for each output to the same index. The figure shows $|s-m|+h$, **including the center offset**, for each bound. We also test $s+0.05$ as a negative control. All tests compare squared rational quantities after checking the signs required for squaring. The global reference checks the answers and does not enter a decision.

| Test | First acceptance of displacement | First acceptance of stress | First rejection of biased displacement | First rejection of biased stress |
|---|---:|---:|---:|---:|
| Balanced fields | 3 | 3 | 2 | 2 |
| Projected Euclidean residuals | 6 | 6 | 5 | 5 |
| Shifted overlapping patch interval | 4 | 4 | 4 | 3 |

**How the constants were chosen.** The assembled unknowns consist of three free columns at $x=1,2,3$, each with six displacement entries. The two patches use columns $(1,2)$ and $(2,3)$. Let $E_1,E_2$ be these coordinate injections. With $A=R^TKR$, take $P=R[E_1,E_2]$ and $M=\mathrm{diag}(E_1^TAE_1,E_2^TAE_2)$. Assign a fraction of the common column to the first patch and the rest to the second. Each split satisfies $PD=R$. For each comparison start at one and double the bound until an exact positive $LDL^T$ factorization succeeds. This sufficient check is stricter than semidefiniteness.

| Fraction given to patch 1 | 0 | 1/2 | 1 |
|---|---:|---:|---:|
| Verified $C$ | 256 | 64 | 32 |

We use the smallest tested constant, $32$, before evaluating either output. The separate Euclidean test also gives $C_0=32$. No optimization over all possible splits is claimed. For the additive run, flipping the signs of the second block with $S=\mathrm{diag}(I,-I)$ gives $2M-P^TKP=S^TP^TKPS$, proving $L=2$ by `two_patches`. The program checks the identity exactly.

**A separate overlapping solve** starts at zero with $\alpha=1/2$. Its guaranteed per-step energy factor is $63/64$. Measured relative energy at steps $1,4,8,12$ is $0.8241213$, $0.5847086$, $0.3937421$, $0.2790244$. This run checks the additive theorem. The output curves above use the nonoverlapping full-history trajectory with patches applied only for error estimation.

## Mathematical sources and boundaries

| Source and locator | Relationship to the formal statements |
|---|---|
| [Hestenes and Stiefel, 1952](https://math.nist.gov/mcsd/Reports/2002/hestenes-steifel-52.pdf) | Classical conjugate directions and finite-dimensional termination. The load-space argument above explicitly allows singular subdomain stiffnesses. |
| [Gosselet and Rey, Eq. (53) and Algorithm 3.2](https://arxiv.org/pdf/1208.4209#page=21), [Appendix A, Algorithm A.3](https://arxiv.org/pdf/1208.4209#page=58) | FETI projection and full reorthogonalization. The proof stores paired multiplier directions and responses. It certifies the stated recursion only. |
| [Rey, Gosselet and Rey, 2015, Property 2 and Eq. (21)](https://arxiv.org/pdf/1502.02887#page=10) | A goal-oriented estimate using direct and adjoint information. The discrete identity here does not certify the continuum reconstruction terms in that paper. |
| [Xu, 1992, §§3–4](https://doi.org/10.1137/1034116) | Subspace correction and stable splitting. The present matrix tests specify a finite synthesis map, local metric and witness for the splitting. |

The derivations above explain the precise finite problems encoded here. They establish no priority claim. The calculations use exact arithmetic on small meshes. Further work includes roundoff-safe comparisons, estimates for inexact patch solves, cost and memory measurements, and testing learned candidates with independent force data. A small error on either of these two outputs cannot certify every stress component or a whole displacement field.

## Direct proof dependencies

Arrows point from declarations to their direct proof dependencies. The replay checks these edges in the actual proof terms. It also exports a combined graph for all five modules, including edges between modules. External project references retain their qualified names.

### Directions graph

<p id="chapter-route-01" align="center"><a href="../../Visualization/routes/chapter-route-01.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-01-mobile.svg"><img src="../../Visualization/routes/chapter-route-01.svg" width="1080" alt="Finite termination along conjugate directions"></picture></a></p><p><strong>Fig. A1.</strong> Finite termination along conjugate directions. In the narrow layout, identical labels across panels refer to the same node.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    solve_from_guess --> terminal_field --> finite_stop --> at_capacity
    terminal_field --> recover_at_stop
    finite_stop --> stopped_or_growing
    at_capacity --> room --> count_le --> independent
    room --> after_step --> add_history
    at_capacity --> active_or_stop --> new_direction --> orth_conjugate
    new_direction --> orth_work
    no_worse --> advantage --> split_response
```</pre></details>

### Outputs graph

<p id="chapter-route-02" align="center"><a href="../../Visualization/routes/chapter-route-02.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-02-mobile.svg"><img src="../../Visualization/routes/chapter-route-02.svg" width="1080" alt="Error in one output functional"></picture></a></p><p><strong>Fig. A2.</strong> Error in one output functional.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    goal_circle --> signed_remainder --> correction_identity
    certified_output --> accept --> bracket
    certified_output --> reject --> bracket
    certified_output --> goal_residual --> projected_goal
    goal_residual --> residual_displacement --> residual_energy --> projected_primal
    projected_primal --> projection_work
    arbitrary_forces --> best_residual
    arbitrary_forces --> goal_residual
```</pre></details>

### Patches graph

<p id="chapter-route-03" align="center"><a href="../../Visualization/routes/chapter-route-03.svg"><picture><source media="(max-width: 680px)" srcset="../../Visualization/routes/chapter-route-03-mobile.svg"><img src="../../Visualization/routes/chapter-route-03.svg" width="1080" alt="Additive updates on local patches"></picture></a></p><p><strong>Fig. A3.</strong> Additive updates on local patches. In the narrow layout, identical labels across panels refer to the same node.</p><details><summary>Diagram source</summary><pre>```mermaid
flowchart TD
    additive_limit --> additive_step --> patch_lower --> local_energy
    additive_step --> correction_work --> local_pair
    additive_step --> patch_upper
    patch_decision --> patch_goal --> local_energy
    patch_goal --> local_goal
    patch_goal --> weighted_test --> local_ball
    patch_nested --> shift_cost
```</pre></details>

## Replay from the Markdown

From the repository root with the pinned Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, save the following block as `check15_full.py`. Use Python without optimization.

```sh
lake build DDM.Assembly
lake env python check15_full.py
```

The script creates a new temporary directory, extracts the exact sources and checks the following modules in dependency order. Supplemental modules are embedded in the Markdown and require this extra replay. Building the default library alone does not verify them.

| Module | Named theorems | Named declarations | Including generated declarations | Direct project edges |
|---|---:|---:|---:|---:|
| [Substructures](../Schur/README.md#substructures-source) | 74 | 115 | 210 | 1,065 |
| [Equilibration](../Equilibration/README.md#lean-source) | 82 | 102 | 118 | 407 |
| Directions | 40 | 53 | 79 | 507 |
| Outputs | 18 | 22 | 26 | 111 |
| Patches | 16 | 20 | 25 | 108 |

Each module compiles with `-DautoImplicit=false -DwarningAsError=true`, passes `leanchecker` and the adapted [project audit](../../Verification/Scripts/Audit.lean), and prints axiom dependencies for every named declaration. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Source and direct-edge SHA-256 checksums are embedded in the replay. Its `dependency_graph.json` contains **458 declarations and 2,198 direct project edges** from these five modules, with 14 targets outside the five. The edges come from declaration types and proof bodies. The replay checks the diagrams against proof bodies and checks representative cross-module edges.

In the printed artifacts directory run `python directions.py` and `python charts.py`. The second command runs `goals.py` and writes the SVG and a 600 dpi PNG using Matplotlib 3.10.6, NumPy and the original plotting defaults. The tests use SymPy 1.14.0. `goals.py` prints four decision codes for the original candidate followed by four for the biased one. Within each group the tests are balanced, Euclidean, unshifted patches and shifted patches. `A` means accepted, `R` means rejected and `?` means undecided. The numerical programs check representative inputs and remain separate from the Lean proofs.

<details>
<summary>Replay and extract the five proof graphs</summary>

```python check15_full.py
from pathlib import Path
import hashlib, json, os, re, subprocess, tempfile

if not __debug__:
    raise SystemExit("Use Python without -O")
root = Path.cwd()
main = (root/"docs/Proofs.md").read_text(encoding="utf8")
chapter = (root/"Supplements/Equilibration/README.md").read_text(encoding="utf8")
extra = (root/"Supplements/Acceleration/README.md").read_text(encoding="utf8")
parent = (root/"Supplements/Schur/README.md").read_text(encoding="utf8")
out = Path(tempfile.mkdtemp(prefix="ddm-acceleration-"))
print("Artifacts", out, flush=True)
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(out)]+paths)
os.chdir(out)
template = (root/"Verification/Scripts/Audit.lean").read_text(encoding="utf8").split("#print axioms")[0]
def run(*args):
    subprocess.run(args,check=True)
graph = {}
def audit(module,ns,diagram,sha,counts,edge_sha):
    parts = re.findall(r"^```lean4 "+module+r"\n(.*?)^```$",parent if module=="Substructures" else chapter if module=="Equilibration" else extra,re.S|re.M)
    assert len(parts)==1
    src = parts[0].encode()
    assert hashlib.sha256(src).hexdigest()==sha
    assert not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b",src)
    Path(module+".lean").write_bytes(src)
    run("lean","-DautoImplicit=false","-DwarningAsError=true","-o",module+".olean",module+".lean")
    run("leanchecker","-v",module)
    job = template.replace("import DDM\n","import "+module+"\n")
    job = job.replace("mod == `DDM || mod.getRoot == `DDM","mod == `"+module)
    job = job.replace("Verification/kernel.json",module+".json")
    job = job.replace("in DDM modules","in "+module)
    names = [ns+"."+n for n in re.findall(r"^(?:theorem|def|structure|abbrev) ([\w.]+)",parts[0],re.M)]
    job += "".join("#print axioms "+n+"\n" for n in names)
    Path("Inspect"+module+".lean").write_bytes(job.encode())
    run("lean","Inspect"+module+".lean")
    data = json.loads(Path(module+".json").read_bytes())
    rec = {n["id"]:n for n in data}
    assert set(names) <= rec.keys()
    assert not graph.keys() & rec.keys()
    graph.update(rec)
    edges = sorted((n["id"],a) for n in data for a in set(n["typeRefs"]+n["bodyRefs"])
                   if a in rec or a.startswith(("DDM.","FEMNO.")))
    arrows = "".join(f"{u} -> {v}\n" for u,v in edges).encode()
    Path(module+".edges.txt").write_bytes(arrows)
    got = (sum(rec[n]["kind"]=="theorem" for n in names),len(names),len(data),len(edges))
    print(module,got,sha,flush=True)
    assert counts==got and hashlib.sha256(arrows).hexdigest()==edge_sha
    marked = diagram.split("```mermaid\n",1)[1].split("\n```",1)[0]
    assert " --> " in marked
    for line in marked.splitlines():
        chain = line.strip().split(" --> ")
        for a,b in zip(chain,chain[1:]):
            assert ns+"."+b in rec[ns+"."+a]["bodyRefs"],(module,a,b)
    print("All displayed proof dependencies checked")

audit("Substructures","DDM.Substructure",main.split("### Checking the assembled Schur proofs\n",1)[1],
      "5c02254e5bd7ae537c8e83309cf3a5a39befdd109d644bb8ffb5c6aff8a03fcb",(74,115,210,1065),
      "309ff2049a836ff0512c3d0367318fd13eb046a9c18106ac61039bb8e152b790")
audit("Equilibration","DDM.Equilibration",chapter.split("## Proof dependencies\n",1)[1],
      "019b27fdb4f49aa9d89fb718897fee6f1aaeb977d8816ef71f10bd8658ecd713",(82,102,118,407),
      "0b11c7e2678047ab357bb701582d992efa86db2c7d5df064f8814ae450730661")
audit("Directions","DDM.Directions",extra.split("### Directions graph\n",1)[1],
      "42532145a0b05765424fe748b4f2d7dff7bba26d90ccbdd37bf3aee868086d8d",(40,53,79,507),
      "b020b1ee94e90c7d6b8609b7208045769a0326d817ed516e58db30ad7e6731f9")
audit("Outputs","DDM.Output",extra.split("### Outputs graph\n",1)[1],
      "4974b70fe90baf3e32e8d04606de49e4f5d78f26b4535f63b66c918f034e6063",(18,22,26,111),
      "c4ec9810130ff84701288cb0abf99dce36135eca417825780e639155ef7ea914")
audit("Patches","DDM.Patches",extra.split("### Patches graph\n",1)[1],
      "0df03b7823f08b6eccf951f99c3b45c0a09d464b6e9f92f32bb4d04ac8a36fb6",(16,20,25,108),
      "145bb0c8601d5070d28c2854430000dd4df2da45a2f36781ea167f5007600caf")
edges = sorted((n,a) for n,r in graph.items() for a in set(r["typeRefs"]+r["bodyRefs"])
               if a in graph or a.startswith(("DDM.","FEMNO.")))
for u,v in [("Directions.solve_from_guess","Equilibration.rebalance"),
            ("Output.goal_circle","Equilibration.center_sphere"),
            ("Patches.patch_decision","Output.accept")]:
    assert "DDM."+v in graph["DDM."+u]["bodyRefs"],(u,v)
report = {"declarations":list(graph.values()),"edges":edges,
          "external":sorted(set(b for a,b in edges if b not in graph))}
Path("dependency_graph.json").write_text(json.dumps(report,ensure_ascii=False),encoding="utf8")
print(len(graph),"declarations,",len(edges),"project edges,",len(report["external"]),"external targets")
for fname in ["examples.py","directions.py","goals.py","charts.py"]:
    parts = re.findall(r"^```python "+re.escape(fname)+r"\n(.*?)^```$",
                       chapter if fname=="examples.py" else extra,re.S|re.M)
    assert len(parts)==1
    Path(fname).write_bytes(parts[0].encode())
print("Replay complete. Run python directions.py and python charts.py in the artifacts directory.")
```

</details>

## Lean sources

<details>
<summary>Directions.lean</summary>

```lean4 Directions
module
public import Equilibration

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Substructure DDM.Equilibration
open scoped Classical
namespace DDM.Directions

variable {V J R : Type} [Fintype V] [Fintype J] [Fintype R]
variable {B : Matrix J V ℝ} {K : Matrix V V ℝ} {Z : Matrix V R ℝ}
variable {u v w x z y f : V → ℝ} {g μ ν d : J → ℝ}


abbrev Dir (V J : Type) := (J → ℝ) × (V → ℝ)

structure State (V J : Type) where
  z : V → ℝ
  μ : J → ℝ
  past : Finset (Dir V J)

def loads (K : Matrix V V ℝ) (B : Matrix J V ℝ) : Submodule ℝ (V → ℝ) :=
  LinearMap.range K.mulVecLin ⊓ LinearMap.range Bᴴ.mulVecLin

def capacity (K : Matrix V V ℝ) (B : Matrix J V ℝ) : ℕ :=
  Module.finrank ℝ (loads K B)

theorem mem_loads (K : Matrix V V ℝ) (B : Matrix J V ℝ) (x : V → ℝ) :
    x ∈ loads K B ↔ (∃ y, K *ᵥ y = x) ∧ ∃ p, Bᴴ *ᵥ p = x := Iff.rfl

theorem balanced_loads (hk : K.PosSemidef) (hs : Spans K Z)
    (B : Matrix J V ℝ) (x : V → ℝ) :
    x ∈ loads K B ↔ ∃ p, (B*Z)ᴴ *ᵥ p = 0 ∧ Bᴴ *ᵥ p = x := by
  rw [mem_loads,span_work hk hs]
  constructor
  · rintro ⟨ht,p,rfl⟩
    exact ⟨p,by rwa [conjTranspose_mul,← mulVec_mulVec],rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨by rwa [mulVec_mulVec,← conjTranspose_mul],p,rfl⟩

theorem capacity_le (K : Matrix V V ℝ) (B : Matrix J V ℝ) :
    capacity K B ≤ Fintype.card J := by
  have h : loads K B ≤ LinearMap.range Bᴴ.mulVecLin := inf_le_right
  apply (Submodule.finrank_mono h).trans
  simpa only [Module.finrank_pi] using LinearMap.finrank_range_le Bᴴ.mulVecLin

theorem capacity_invariant {I : Type} [Fintype I] {A : Matrix I V ℝ}
    (same : ∀ x, B *ᵥ x = 0 ↔ A *ᵥ x = 0) (K : Matrix V V ℝ) :
    capacity K B = capacity K A := by
  have he : loads K B = loads K A := by
    ext x
    simp only [mem_loads,normal_range,same]
  unfold capacity
  rw [he]

def History (K : Matrix V V ℝ) (B : Matrix J V ℝ) (H : Finset (Dir V J)) : Prop :=
  (∀ i ∈ H, K *ᵥ i.2 = Bᴴ *ᵥ i.1 ∧ 0 < Q K i.2) ∧
  (∀ i ∈ H, ∀ j ∈ H, i ≠ j → i.2 ⬝ᵥ (K *ᵥ j.2) = 0)

def Good (K : Matrix V V ℝ) (B : Matrix J V ℝ)
    (f : V → ℝ) (g : J → ℝ) (s : State V J) : Prop :=
  Balance K B f s.z s.μ ∧ History K B s.past ∧
  ∀ i ∈ s.past, i.1 ⬝ᵥ (B *ᵥ s.z-g) = 0

variable {H : Finset (Dir V J)} {p q : Dir V J} {s t : State V J}

theorem independent (h : History K B H) :
    LinearIndependent ℝ (fun i : ↥H => K *ᵥ i.val.2) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h0 : i.val.2 ⬝ᵥ (∑ j : ↥H, a j • (K *ᵥ j.val.2)) = 0 := by
    rw [ha,dotProduct_zero]
  rw [dotProduct_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h0
  · rw [dotProduct_smul,smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right (h.1 _ i.property).2.ne'
  · intro j _ hji
    rw [dotProduct_smul,h.2 _ i.property _ j.property
      (fun he => hji (Subtype.ext he.symm)),smul_zero]

theorem count_le (h : History K B H) : H.card ≤ capacity K B := by
  let L : ↥H → loads K B := fun i => ⟨K *ᵥ i.val.2,(mem_loads K B _).mpr
    ⟨⟨_,rfl⟩,i.val.1,(h.1 _ i.property).1.symm⟩⟩
  have hi : LinearIndependent ℝ L := LinearIndependent.of_comp (loads K B).subtype (independent h)
  simpa only [Fintype.card_coe,capacity] using hi.fintype_card_le_finrank

def coeff (K : Matrix V V ℝ) (a : V → ℝ) (i : Dir V J) :=
  (i.2 ⬝ᵥ (K *ᵥ a)) / Q K i.2

def orth (K : Matrix V V ℝ) (H : Finset (Dir V J)) (d : J → ℝ) (a : V → ℝ) :
    Dir V J :=
  (d - ∑ i ∈ H, coeff K a i • i.1, a - ∑ i ∈ H, coeff K a i • i.2)

theorem orth_response (h : History K B H) (ha : K *ᵥ y = Bᴴ *ᵥ d) :
    K *ᵥ (orth K H d y).2 = Bᴴ *ᵥ (orth K H d y).1 := by
  simp only [orth,mulVec_sub,ha,mulVec_sum,mulVec_smul]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [(h.1 i hi).1]

theorem orth_conjugate (h : History K B H) (hp : p ∈ H) (d : J → ℝ) (a : V → ℝ) :
    p.2 ⬝ᵥ (K *ᵥ (orth K H d a).2) = 0 := by
  simp only [orth,mulVec_sub,dotProduct_sub,mulVec_sum,dotProduct_sum,
    mulVec_smul,dotProduct_smul,smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem p hp]
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ (h.1 _ hp).2.ne').symm
  · intro i hi hne
    rw [h.2 p hp i hi (Ne.symm hne),mul_zero]

theorem orth_work (h : Good K B f g s) (hd : Projected B Z g s.z d) (a : V → ℝ) :
    (orth K s.past d a).1 ⬝ᵥ (B *ᵥ s.z-g) = L2 d := by
  simp only [orth,sub_dotProduct,projected_work hd,sum_dotProduct,
    smul_dotProduct,smul_eq_mul]
  exact sub_eq_self.mpr (Finset.sum_eq_zero fun i hi => by rw [h.2.2 i hi,mul_zero])

theorem fresh (h : Good K B f g s) (hn : p.1 ⬝ᵥ (B *ᵥ s.z-g) ≠ 0) : p ∉ s.past :=
  fun hp => hn (h.2.2 p hp)

theorem add_history (hk : K.PosSemidef) (h : History K B H)
    (hp : K *ᵥ p.2 = Bᴴ *ᵥ p.1) (he : 0 < Q K p.2)
    (hc : ∀ i ∈ H, i.2 ⬝ᵥ (K *ᵥ p.2) = 0) : History K B (insert p H) := by
  constructor
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨hp,he⟩
    · exact h.1 i hi
  · intro i hi j hj hne
    rcases Finset.mem_insert.mp hi with rfl|hi' <;> rcases Finset.mem_insert.mp hj with rfl|hj'
    · exact (hne rfl).elim
    · rw [symmetric_work hk]
      exact hc _ hj'
    · exact hc _ hi'
    · exact h.2 i hi' j hj' hne

def along (K : Matrix V V ℝ) (B : Matrix J V ℝ) (g : J → ℝ)
    (s : State V J) (p : Dir V J) : State V J :=
  let a := step K p.2 (p.1 ⬝ᵥ (B *ᵥ s.z-g))
  ⟨s.z-a • p.2,s.μ+a • p.1,insert p s.past⟩

def Active (K : Matrix V V ℝ) (B : Matrix J V ℝ) (g : J → ℝ)
    (s : State V J) (p : Dir V J) : Prop :=
  K *ᵥ p.2 = Bᴴ *ᵥ p.1 ∧ (p.1 ⬝ᵥ (B *ᵥ s.z-g) ≠ 0) ∧
  ∀ i ∈ s.past, i.2 ⬝ᵥ (K *ᵥ p.2) = 0

theorem new_direction (h : Good K B f g s) (hd : Projected B Z g s.z d)
    (hn : d ≠ 0) (ha : K *ᵥ y = Bᴴ *ᵥ d) :
    Active K B g s (orth K s.past d y) := by
  refine ⟨orth_response h.2.1 ha,?_,fun i hi => orth_conjugate h.2.1 hi _ _⟩
  rw [orth_work h hd]
  exact mt (l2_zero d).mp hn

theorem raw_change (h : K *ᵥ q.2 = Bᴴ *ᵥ q.1) (z : V → ℝ) (g : J → ℝ)
    (y : V → ℝ) (a : ℝ) :
    q.1 ⬝ᵥ (B *ᵥ (z-a • y)-g) = q.1 ⬝ᵥ (B *ᵥ z-g) - a*(y ⬝ᵥ (K *ᵥ q.2)) := by
  rw [h,scatter,dotProduct_comm (B *ᵥ y),mulVec_sub,mulVec_smul,
    dotProduct_sub,dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_sub]
  ring

theorem after_step (hk : K.PosSemidef) (hu : B *ᵥ u = g) (h : Good K B f g s)
    (hp : Active K B g s p) : Good K B f g (along K B g s p) := by
  obtain ⟨he,hn,hc⟩ := hp
  have hq := curvature_pos hk hu he hn
  let a := step K p.2 (p.1 ⬝ᵥ (B *ᵥ s.z-g))
  refine ⟨force_step h.1 he a,add_history hk h.2.1 he hq hc,?_⟩
  intro i hi
  change i ∈ insert p s.past at hi
  change i.1 ⬝ᵥ (B *ᵥ (s.z-a • p.2)-g) = 0
  rcases Finset.mem_insert.mp hi with rfl|hi'
  · rw [raw_change he]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hq.ne').symm
  · rw [raw_change (h.2.1.1 i hi').1,h.2.2 i hi',symmetric_work hk,hc i hi',
      mul_zero,sub_self]

theorem grows (h : Good K B f g s) (hp : Active K B g s p) :
    (along K B g s p).past.card = s.past.card + 1 :=
  Finset.card_insert_of_notMem (fresh h hp.2.1)

theorem drop_eq (hk : K.PosSemidef) (hu : B *ᵥ u = g) (hp : Active K B g s p) :
    Q K ((along K B g s p).z-u) =
      Q K (s.z-u) - gain K p.2 (p.1 ⬝ᵥ (B *ᵥ s.z-g)) := by
  simp only [along]
  rw [sub_right_comm,exact_line hk (dual_pairing hu hp.1 s.z)]

theorem strict_drop (hk : K.PosSemidef) (hu : B *ᵥ u = g) (hp : Active K B g s p) :
    Q K ((along K B g s p).z-u) < Q K (s.z-u) := by
  rw [drop_eq hk hu hp]
  exact sub_lt_self _ (div_pos (sq_pos_of_ne_zero hp.2.1)
    (curvature_pos hk hu hp.1 hp.2.1))

theorem room (hk : K.PosSemidef) (hu : B *ᵥ u = g)
    (h : Good K B f g s) (hp : Active K B g s p) :
    s.past.card < capacity K B := by
  have hle := count_le (after_step hk hu h hp).2.1
  rw [grows h hp] at hle
  exact hle

def Move (K : Matrix V V ℝ) (B : Matrix J V ℝ) (Z : Matrix V R ℝ)
    (g : J → ℝ) (s t : State V J) : Prop :=
  ∃ d, Projected B Z g s.z d ∧
    ((d = 0 ∧ t = s) ∨ (d ≠ 0 ∧ ∃ y, K *ᵥ y = Bᴴ *ᵥ d ∧
      t = along K B g s (orth K s.past d y)))

def Stop (B : Matrix J V ℝ) (Z : Matrix V R ℝ) (g : J → ℝ) (s : State V J) : Prop :=
  Projected B Z g s.z 0

theorem move_exists (hk : K.PosSemidef) (hs : Spans K Z) (B : Matrix J V ℝ)
    (g : J → ℝ) (s : State V J) : ∃ t, Move K B Z g s t := by
  obtain ⟨d,hd⟩ := projected_exists B Z g s.z
  by_cases hn : d = 0
  · exact ⟨s,d,hd,Or.inl ⟨hn,rfl⟩⟩
  · obtain ⟨y,hy⟩ := projected_load hk hs hd
    exact ⟨_,d,hd,Or.inr ⟨hn,y,hy,rfl⟩⟩

theorem persistent (hm : Move K B Z g s t) (hstop : Stop B Z g s) : t = s := by
  obtain ⟨d,hd,⟨_,h⟩|⟨hn,_⟩⟩ := hm
  · exact h
  · exact (hn (repair_unique hd hstop)).elim

theorem active_or_stop (h : Good K B f g s) (hm : Move K B Z g s t) :
    (Stop B Z g s ∧ t = s) ∨ ∃ p, Active K B g s p ∧ t = along K B g s p := by
  obtain ⟨d,hd,⟨rfl,h'⟩|⟨hn,y,hy,rfl⟩⟩ := hm
  · exact Or.inl ⟨hd,h'⟩
  · exact Or.inr ⟨_,new_direction h hd hn hy,rfl⟩

theorem move_good (hk : K.PosSemidef) (hu : B *ᵥ u = g)
    (h : Good K B f g s) (hm : Move K B Z g s t) : Good K B f g t := by
  rcases active_or_stop h hm with ⟨_,rfl⟩|⟨p,hp,rfl⟩
  · exact h
  · exact after_step hk hu h hp

theorem move_progress (hk : K.PosSemidef) (hu : B *ᵥ u = g)
    (h : Good K B f g s) (hm : Move K B Z g s t) (hn : ¬ Stop B Z g s) :
    t.past.card = s.past.card+1 ∧ Q K (t.z-u) < Q K (s.z-u) := by
  rcases active_or_stop h hm with ⟨he,_⟩|⟨p,hp,rfl⟩
  · exact (hn he).elim
  · exact ⟨grows h hp,strict_drop hk hu hp⟩

theorem at_capacity (hk : K.PosSemidef) (hs : Spans K Z) (hu : B *ᵥ u = g)
    (h : Good K B f g s) (hc : capacity K B ≤ s.past.card) : Stop B Z g s := by
  obtain ⟨t,ht⟩ := move_exists hk hs B g s
  rcases active_or_stop h ht with ⟨he,_⟩|⟨p,hp,_⟩
  · exact he
  · exact (not_lt_of_ge hc (room hk hu h hp)).elim

theorem stop_eq (hk : K.PosSemidef) (hs : Spans K Z) (hu : Solution K B f g u)
    (h : Good K B f g s) : Stop B Z g s ↔ Q K (s.z-u) = 0 := by
  obtain ⟨d,hd⟩ := projected_exists B Z g s.z
  rw [← projected_exact hk hs hd h.1 hu]
  exact ⟨fun he => repair_unique hd he,fun he => by rw [he] at hd; exact hd⟩

theorem recover_at_stop (hs : Spans K Z) (h : Good K B f g s)
    (ht : Stop B Z g s) :
    ∃ r, B *ᵥ (s.z-Z *ᵥ r) = g ∧ Balance K B f (s.z-Z *ᵥ r) s.μ := by
  obtain ⟨x,hx,he⟩ := projected_shift hs ht
  obtain ⟨r,rfl⟩ := (hs x).mp hx
  exact ⟨r,sub_eq_zero.mp he,shift_balance h.1 ((hs _).mpr ⟨r,rfl⟩)⟩

def initial (z : V → ℝ) (μ : J → ℝ) : State V J := ⟨z,μ,∅⟩

theorem start (h : Balance K B f z μ) (g : J → ℝ) : Good K B f g (initial z μ) := by
  exact ⟨h,by simp [History,initial],by simp [initial]⟩

theorem trajectory (hk : K.PosSemidef) (hs : Spans K Z)
    (B : Matrix J V ℝ) (g : J → ℝ) (s : State V J) :
    ∃ S : ℕ → State V J, S 0 = s ∧ ∀ n, Move K B Z g (S n) (S (n+1)) := by
  let next := fun x => Classical.choose (move_exists hk hs B g x)
  let S : ℕ → State V J := Nat.rec s (fun _ x => next x)
  exact ⟨S,rfl,fun n => Classical.choose_spec (move_exists hk hs B g (S n))⟩

variable {S : ℕ → State V J}

theorem every_state (hk : K.PosSemidef) (hu : B *ᵥ u = g) (h0 : Good K B f g (S 0))
    (run : ∀ n, Move K B Z g (S n) (S (n+1))) (n : ℕ) : Good K B f g (S n) := by
  induction n with
  | zero => exact h0
  | succ n ih => exact move_good hk hu ih (run n)

theorem stopped_or_growing (hk : K.PosSemidef) (hu : B *ᵥ u = g)
    (h0 : Good K B f g (S 0)) (run : ∀ n, Move K B Z g (S n) (S (n+1))) (n : ℕ) :
    Stop B Z g (S n) ∨ (S n).past.card = (S 0).past.card+n := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    by_cases he : Stop B Z g (S n)
    · exact Or.inl (by rwa [persistent (run n) he])
    have hg := move_progress hk hu (every_state hk hu h0 run n) (run n) he
    exact Or.inr (by rw [hg.1,ih.resolve_left he,Nat.add_assoc])

theorem finite_stop (hk : K.PosSemidef) (hs : Spans K Z) (hu : B *ᵥ u = g)
    (h0 : Good K B f g (S 0)) (run : ∀ n, Move K B Z g (S n) (S (n+1)))
    {n : ℕ} (hn : capacity K B ≤ (S 0).past.card+n) : Stop B Z g (S n) := by
  rcases stopped_or_growing hk hu h0 run n with he|he
  · exact he
  · exact at_capacity hk hs hu (every_state hk hu h0 run n) (by rwa [he])

theorem terminal_field (hk : K.PosSemidef) (hs : Spans K Z) (hu : Solution K B f g u)
    (h0 : Good K B f g (S 0)) (run : ∀ n, Move K B Z g (S n) (S (n+1))) :
    let s := S (capacity K B)
    Q K (s.z-u) = 0 ∧
    ∃ r, B *ᵥ (s.z-Z *ᵥ r) = g ∧ Balance K B f (s.z-Z *ᵥ r) s.μ := by
  have h := every_state hk hu.1 h0 run (capacity K B)
  have ht := finite_stop hk hs hu.1 h0 run (Nat.le_add_left (capacity K B) (S 0).past.card)
  exact ⟨(stop_eq hk hs hu h).mp ht,recover_at_stop hs h ht⟩

theorem solve_from_guess (hk : K.PosSemidef) (hs : Spans K Z)
    (hf : Compatible K B f) (hg : ∃ v, B *ᵥ v = g) (ν : J → ℝ) :
    ∃ S : ℕ → State V J, Repair (B*Z)ᴴ (Zᴴ *ᵥ f) ν (S 0).μ ∧ (S 0).past = ∅ ∧
      (∀ n, Good K B f g (S n)) ∧ (∀ n, Move K B Z g (S n) (S (n+1))) ∧
      ∃ r, Solution K B f g ((S (capacity K B)).z-Z *ᵥ r) := by
  obtain ⟨u,hu⟩ := (saddle_iff hk B f g).mpr ⟨hg,hf⟩
  obtain ⟨μ,z,hμ,hz⟩ := rebalance hk hs hf ν
  obtain ⟨T,hT,hstep⟩ := trajectory hk hs B g (initial z μ)
  have h0 : Good K B f g (T 0) := hT.symm ▸ start hz g
  obtain ⟨_,r,hr,he⟩ := terminal_field hk hs hu h0 hstep
  exact ⟨T,by rw [hT]; exact hμ,by rw [hT]; rfl,
    every_state hk hu.1 h0 hstep,hstep,r,hr,_,he⟩

theorem capacity_formula (hk : K.PosSemidef) (hs : Spans K Z) (B : Matrix J V ℝ) :
    capacity K B + Module.finrank ℝ (LinearMap.range (B*Z)ᴴ.mulVecLin) =
      Module.finrank ℝ (LinearMap.range Bᴴ.mulVecLin) := by
  let U := LinearMap.range Bᴴ.mulVecLin
  let F := Zᴴ.mulVecLin.comp U.subtype
  have hr : LinearMap.range F = LinearMap.range (B*Z)ᴴ.mulVecLin := by
    ext t
    constructor
    · rintro ⟨⟨x,hx⟩,rfl⟩
      obtain ⟨p,hp⟩ := hx
      change Bᴴ *ᵥ p = x at hp
      refine ⟨p,?_⟩
      change (B*Z)ᴴ *ᵥ p = Zᴴ *ᵥ x
      rw [conjTranspose_mul,← mulVec_mulVec,hp]
    · rintro ⟨p,rfl⟩
      refine ⟨⟨Bᴴ *ᵥ p,⟨p,rfl⟩⟩,?_⟩
      change Zᴴ *ᵥ Bᴴ *ᵥ p = (B*Z)ᴴ *ᵥ p
      rw [mulVec_mulVec,conjTranspose_mul]
  have he : loads K B = (LinearMap.ker F).map U.subtype := by
    ext x
    rw [mem_loads,span_work hk hs,Submodule.mem_map]
    constructor
    · rintro ⟨hz,hx⟩
      exact ⟨⟨x,hx⟩,hz,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨ha,a.property⟩
  rw [capacity,he,Submodule.finrank_map_subtype_eq,← hr,add_comm]
  exact F.finrank_range_add_finrank_ker

theorem history_work (h : Good K B f g s) (hu : B *ᵥ u = g)
    (a : Dir V J → ℝ) (hx : K *ᵥ x = ∑ i ∈ s.past, a i • (K *ᵥ i.2)) :
    (s.z-u) ⬝ᵥ (K *ᵥ x) = 0 := by
  rw [hx,dotProduct_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [dotProduct_smul,dual_pairing hu (h.2.1.1 i hi).1,h.2.2 i hi,smul_zero]

theorem best_in_history (hk : K.PosSemidef) (h : Good K B f g s)
    (hu : B *ᵥ u = g) (a : Dir V J → ℝ)
    (hx : K *ᵥ x = ∑ i ∈ s.past, a i • (K *ᵥ i.2)) :
    Q K (s.z+x-u) = Q K (s.z-u) + Q K x ∧ Q K (s.z-u) ≤ Q K (s.z+x-u) := by
  rw [show s.z+x-u = (s.z-u)+x by abel,q_add hk,history_work h hu a hx,mul_zero,add_zero]
  exact ⟨rfl,le_add_of_nonneg_right (nonneg hk x)⟩

theorem split_response (hk : K.PosSemidef) (h : History K B H) (d : J → ℝ) (y : V → ℝ) :
    Q K y = Q K (orth K H d y).2 + Q K (y-(orth K H d y).2) := by
  have hz : (y-(orth K H d y).2) ⬝ᵥ (K *ᵥ (orth K H d y).2) = 0 := by
    have he : y-(orth K H d y).2 = ∑ i ∈ H, coeff K y i • i.2 := sub_sub_cancel _ _
    rw [he,sum_dotProduct]
    exact Finset.sum_eq_zero fun i hi => by rw [smul_dotProduct,orth_conjugate h hi,smul_zero]
  have ha := q_add hk (y-(orth K H d y).2) (orth K H d y).2
  rw [hz,mul_zero,add_zero,sub_add_cancel,add_comm] at ha
  exact ha

theorem advantage (hk : K.PosSemidef) (hu : B *ᵥ u = g)
    (h : Good K B f g s) (hd : Projected B Z g s.z d)
    (hn : d ≠ 0) (hy : K *ᵥ y = Bᴴ *ᵥ d) :
    let p := orth K s.past d y
    Q K (s.z-step K y (L2 d) • y-u) - Q K ((along K B g s p).z-u) =
      (L2 d)^2 * Q K (y-p.2) / (Q K p.2 * Q K y) := by
  dsimp only
  have hp := new_direction h hd hn hy
  have hpq := curvature_pos hk hu hp.1 hp.2.1
  have hyq := projected_pos hk hu hd hy hn
  have hh := split_response hk h.2.1 d y
  rw [drop_eq hk hu hp,orth_work h hd,sub_right_comm,
    exact_line hk ((dual_pairing hu hy s.z).trans (projected_work hd))]
  unfold gain
  field_simp
  linarith only [congrArg (fun a : ℝ => (L2 d)^2*a) hh]

theorem no_worse (hk : K.PosSemidef) (hu : B *ᵥ u = g)
    (h : Good K B f g s) (hd : Projected B Z g s.z d)
    (hn : d ≠ 0) (hy : K *ᵥ y = Bᴴ *ᵥ d) :
    let p := orth K s.past d y
    Q K ((along K B g s p).z-u) ≤ Q K (s.z-step K y (L2 d) • y-u) := by
  apply sub_nonneg.mp
  rw [advantage hk hu h hd hn hy]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (nonneg hk _))
    (mul_nonneg (nonneg hk _) (nonneg hk _))

theorem tie_iff (hk : K.PosSemidef) (hu : B *ᵥ u = g)
    (h : Good K B f g s) (hd : Projected B Z g s.z d)
    (hn : d ≠ 0) (hy : K *ᵥ y = Bᴴ *ᵥ d) :
    let p := orth K s.past d y
    Q K (s.z-step K y (L2 d) • y-u) = Q K ((along K B g s p).z-u) ↔ K *ᵥ (y-p.2) = 0 := by
  dsimp only
  have hp := new_direction h hd hn hy
  have hq := mul_pos (curvature_pos hk hu hp.1 hp.2.1) (projected_pos hk hu hd hy hn)
  have hsq := sq_pos_of_ne_zero (mt (l2_zero d).mp hn)
  rw [← sub_eq_zero,advantage hk hu h hd hn hy,div_eq_zero_iff,mul_eq_zero,
    or_iff_left hq.ne',or_iff_right hsq.ne',q_zero hk]

end DDM.Directions
```

</details>

<details>
<summary>Outputs.lean</summary>

```lean4 Outputs
module
public import Equilibration

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Substructure DDM.Equilibration
open scoped Classical
namespace DDM.Output

variable {V J R : Type} [Fintype V] [Fintype J] [Fintype R]
variable {B : Matrix J V ℝ} {K : Matrix V V ℝ} {Z : Matrix V R ℝ}
variable {u v w x z y f : V → ℝ} {g μ ν d : J → ℝ}

variable {a b L r t : V → ℝ} {C : ℝ}


def corrected (K : Matrix V V ℝ) (f L w a : V → ℝ) :=
  L ⬝ᵥ w + a ⬝ᵥ (f-K *ᵥ w)

def midpoint (K : Matrix V V ℝ) (f L w a z b : V → ℝ) :=
  corrected K f L w a + ((z-w) ⬝ᵥ (K *ᵥ (b-a)))/2

def radius (K : Matrix V V ℝ) (w a z b : V → ℝ) :=
  √(Q K (w-z) * Q K (a-b))/2

theorem correction_identity (hk : K.PosSemidef) (hu : Solution K B f g u)
    (ha : B *ᵥ a = 0) (w L : V → ℝ) :
    L ⬝ᵥ u - corrected K f L w a = (u-w) ⬝ᵥ (L-K *ᵥ a) := by
  obtain ⟨_,μ,hm⟩ := hu
  rw [corrected,dotProduct_sub,dotProduct_sub,symmetric_work hk (u-w) a,mulVec_sub,
    dotProduct_sub,tested hm,ha,zero_dotProduct,sub_zero,sub_dotProduct,
    dotProduct_comm u L,dotProduct_comm w L]
  ring

theorem tested_goal (hu : B *ᵥ u = g) (hw : B *ᵥ w = g)
    (hb : Balance K B L b ν) (a : V → ℝ) :
    (u-w) ⬝ᵥ (L-K *ᵥ a) = (u-w) ⬝ᵥ (K *ᵥ (b-a)) := by
  rw [mulVec_sub,dotProduct_sub,dotProduct_sub,tested hb,mulVec_sub,hu,hw,
    sub_self,zero_dotProduct,sub_zero]

theorem signed_remainder (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (ha : B *ᵥ a = 0) (hb : Balance K B L b ν) (z : V → ℝ) :
    2*(L ⬝ᵥ u - midpoint K f L w a z b) =
      -(((w-u)+(z-u)) ⬝ᵥ (K *ᵥ (b-a))) := by
  rw [midpoint,← sub_sub,correction_identity hk hu ha,tested_goal hu.1 hw hb]
  simp only [add_dotProduct,sub_dotProduct]
  ring

theorem goal_circle (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (hz : Balance K B f z μ)
    (ha : B *ᵥ a = 0) (hb : Balance K B L b ν) :
    |L ⬝ᵥ u - midpoint K f L w a z b| ≤ radius K w a z b := by
  have hc := q_cauchy hk ((w-u)+(z-u)) (b-a)
  have he : Q K (b-a) = Q K (a-b) := by
    rw [q_sub hk,q_sub hk,symmetric_work hk b a]
    ring
  rw [center_sphere hk hu hw hz,he,← neg_sq,← signed_remainder hk hu hw ha hb z] at hc
  have h := abs_le_of_sq_le_sq (hc.trans_eq
    (Real.sq_sqrt (mul_nonneg (nonneg hk (w-z)) (nonneg hk (a-b)))).symm)
    (Real.sqrt_nonneg _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  unfold radius
  linarith only [h]

def TangentBound (K : Matrix V V ℝ) (B : Matrix J V ℝ) (C : ℝ) : Prop :=
  ∀ x, B *ᵥ x = 0 → L2 x ≤ C*Q K x

omit [Fintype J] in
theorem reduced_test {P : Matrix V R ℝ}
    (span : ∀ x, B *ᵥ x = 0 → ∃ a, P *ᵥ a = x)
    (h : (C • (Pᴴ*K*P) - Pᴴ*P).PosSemidef) : TangentBound K B C := by
  intro x hx
  obtain ⟨v,rfl⟩ := span _ hx
  have hp := nonneg h v
  rw [Q,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    ← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,scatter,scatter] at hp
  exact sub_nonneg.mp hp

theorem projection_work (hr : Repair B 0 v r) (hx : B *ᵥ x = 0) :
    x ⬝ᵥ v = x ⬝ᵥ r := by
  obtain ⟨d,hd⟩ := hr.2
  rw [← sub_eq_zero,← dotProduct_sub,← hd,scatter,hx,zero_dotProduct]

theorem projected_primal (hu : Solution K B f g u) (hw : B *ᵥ w = g)
    (hr : Repair B 0 (f-K *ᵥ w) r) : Q K (u-w) = (u-w) ⬝ᵥ r := by
  obtain ⟨h,μ,hm⟩ := hu
  have he : B *ᵥ (u-w) = 0 := by rw [mulVec_sub,h,hw,sub_self]
  rw [Q,mulVec_sub,dotProduct_sub,tested hm,he,zero_dotProduct,sub_zero,
    ← dotProduct_sub,projection_work hr he]

theorem projected_goal (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (ha : B *ᵥ a = 0) (ht : Repair B 0 (L-K *ᵥ a) t) :
    L ⬝ᵥ u - corrected K f L w a = (u-w) ⬝ᵥ t := by
  rw [correction_identity hk hu ha,projection_work ht (by rw [mulVec_sub,hu.1,hw,sub_self])]

theorem euclidean (x y : V → ℝ) : (x ⬝ᵥ y)^2 ≤ L2 x * L2 y := by
  simpa only [L2,Q,one_mulVec] using
    (q_cauchy (K := (1 : Matrix V V ℝ)) Matrix.PosSemidef.one x y)

theorem residual_energy (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (hr : Repair B 0 (f-K *ᵥ w) r) (hc : TangentBound K B C)
    (hp : 0 ≤ C) : Q K (u-w) ≤ C * L2 r := by
  have hm := hc (u-w) (by rw [mulVec_sub,hu.1,hw,sub_self])
  rcases (nonneg hk (u-w)).eq_or_lt with he|he
  · rw [← he]
    exact mul_nonneg hp (l2_nn r)
  have hh := (euclidean (u-w) r).trans (mul_le_mul_of_nonneg_right hm (l2_nn r))
  rw [← projected_primal hu hw hr] at hh
  apply (mul_le_mul_iff_right₀ he).mp
  linarith only [hh]

theorem residual_displacement (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (hr : Repair B 0 (f-K *ᵥ w) r) (hc : TangentBound K B C)
    (hp : 0 ≤ C) : L2 (u-w) ≤ C^2 * L2 r := by
  apply (hc (u-w) (by rw [mulVec_sub,hu.1,hw,sub_self])).trans
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (residual_energy hk hu hw hr hc hp) hp

theorem goal_residual (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (ha : B *ᵥ a = 0) (hr : Repair B 0 (f-K *ᵥ w) r)
    (ht : Repair B 0 (L-K *ᵥ a) t) (hc : TangentBound K B C) (hp : 0 ≤ C) :
    |L ⬝ᵥ u - corrected K f L w a| ≤ C * √(L2 r * L2 t) := by
  rw [projected_goal hk hu hw ha ht]
  apply abs_le_of_sq_le_sq _ (mul_nonneg hp (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (l2_nn _) (l2_nn _)),← mul_assoc]
  exact (euclidean _ _).trans
    (mul_le_mul_of_nonneg_right (residual_displacement hk hu hw hr hc hp) (l2_nn _))

theorem best_residual (hr : Repair B 0 v r) (μ : J → ℝ) :
    L2 (v-Bᴴ *ᵥ μ) = L2 r + L2 (v-r-Bᴴ *ᵥ μ) := by
  obtain ⟨hb,d,hd⟩ := hr
  have he : Repair B 0 (v-Bᴴ *ᵥ μ) r :=
    ⟨hb,d-μ,by rw [mulVec_sub,hd]; abel⟩
  have hp := repair_pythagoras he (u := 0) (by rw [mulVec_zero])
  rw [sub_zero,sub_zero,sub_right_comm v,add_comm] at hp
  exact hp

theorem arbitrary_forces (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (ha : B *ᵥ a = 0) (hc : TangentBound K B C) (hp : 0 ≤ C)
    (L : V → ℝ) (μ ν : J → ℝ) :
    |L ⬝ᵥ u - corrected K f L w a| ≤
      C * √(L2 (f-K *ᵥ w-Bᴴ *ᵥ μ) * L2 (L-K *ᵥ a-Bᴴ *ᵥ ν)) := by
  obtain ⟨r,hr⟩ := repair_exists (B := B) (g := 0) ⟨0,mulVec_zero B⟩ (f-K *ᵥ w)
  obtain ⟨t,ht⟩ := repair_exists (B := B) (g := 0) ⟨0,mulVec_zero B⟩ (L-K *ᵥ a)
  apply (goal_residual hk hu hw ha hr ht hc hp).trans
  apply mul_le_mul_of_nonneg_left _ hp
  apply Real.sqrt_le_sqrt
  rw [best_residual hr μ,best_residual ht ν]
  exact mul_le_mul (le_add_of_nonneg_right (l2_nn _)) (le_add_of_nonneg_right (l2_nn _))
    (l2_nn _) (add_nonneg (l2_nn _) (l2_nn _))

theorem bracket {trueValue center rad : ℝ} (candidate : ℝ) (bound : |trueValue-center| ≤ rad) :
    max 0 (|candidate-center|-rad) ≤ |candidate-trueValue| ∧
    |candidate-trueValue| ≤ |candidate-center|+rad := by
  have ht := abs_le.mp bound
  have ha := abs_le.mp (le_refl |candidate-center|)
  have hb := abs_le.mp (le_refl |candidate-trueValue|)
  constructor
  · apply max_le (abs_nonneg _)
    rw [sub_le_iff_le_add,abs_le]
    constructor <;> linarith only [ht.1,ht.2,hb.1,hb.2]
  · rw [abs_le]
    constructor <;> linarith only [ht.1,ht.2,ha.1,ha.2]

theorem accept {trueValue center rad candidate tol : ℝ} (bound : |trueValue-center| ≤ rad)
    (ok : |candidate-center|+rad ≤ tol) : |candidate-trueValue| ≤ tol :=
  (bracket candidate bound).2.trans ok

theorem reject {trueValue center rad candidate tol : ℝ} (bound : |trueValue-center| ≤ rad)
    (bad : tol < |candidate-center|-rad) : tol < |candidate-trueValue| :=
  bad.trans_le ((le_max_right _ _).trans (bracket candidate bound).1)

theorem certified_output (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (ha : B *ᵥ a = 0) (hr : Repair B 0 (f-K *ᵥ w) r)
    (ht : Repair B 0 (L-K *ᵥ a) t) (hc : TangentBound K B C) (hp : 0 ≤ C)
    (candidate tol : ℝ) :
    let dist := |candidate-corrected K f L w a|
    let err := C * √(L2 r * L2 t)
    (dist+err ≤ tol → |candidate-L ⬝ᵥ u| ≤ tol) ∧
    (tol < dist-err → tol < |candidate-L ⬝ᵥ u|) := by
  have bound := goal_residual hk hu hw ha hr ht hc hp
  exact ⟨accept bound,reject bound⟩

end DDM.Output
```

</details>

<details>
<summary>Patches.lean</summary>

```lean4 Patches
module
public import Outputs

@[expose] public section
noncomputable section
open Matrix DDM.MatrixEnergy DDM.Substructure DDM.Equilibration
open DDM.Output
open scoped Classical
namespace DDM.Patches

variable {V J R : Type} [Fintype V] [Fintype J] [Fintype R]
variable {B : Matrix J V ℝ} {K : Matrix V V ℝ} {Z : Matrix V R ℝ}
variable {u v w x z y f : V → ℝ} {g μ ν d : J → ℝ}

variable {a b L r t : V → ℝ} {C : ℝ}

variable {I : Type} [Fintype I]
variable {P : Matrix V I ℝ} {M : Matrix I I ℝ} {i j k : I → ℝ}


def Stable (K : Matrix V V ℝ) (B : Matrix J V ℝ) (P : Matrix V I ℝ) (M : Matrix I I ℝ)
    (C : ℝ) : Prop :=
  ∀ x, B *ᵥ x = 0 → ∃ y, P *ᵥ y = x ∧ Q M y ≤ C*Q K x

omit [Fintype J] in
theorem split_test {U : Matrix V R ℝ} {D : Matrix I R ℝ}
    (span : ∀ x, B *ᵥ x = 0 → ∃ r, U *ᵥ r = x) (he : P*D=U)
    (h : (C • (Uᴴ*K*U)-Dᴴ*M*D).PosSemidef) : Stable K B P M C := by
  intro x hx
  obtain ⟨r,rfl⟩ := span x hx
  refine ⟨D *ᵥ r,by rw [mulVec_mulVec,he],?_⟩
  have hh := nonneg h r
  simp only [Q,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    ← mulVec_mulVec,scatter] at hh
  exact sub_nonneg.mp hh

def LocalSolve (M : Matrix I I ℝ) (P : Matrix V I ℝ) (v : V → ℝ) (i : I → ℝ) : Prop :=
  M *ᵥ i = Pᴴ *ᵥ v

theorem local_pair (h : LocalSolve M P v i) (he : P *ᵥ k = x) :
    k ⬝ᵥ (M *ᵥ i) = x ⬝ᵥ v := by
  unfold LocalSolve at h
  rw [h,scatter,he]

theorem local_energy (hu : Solution K B f g u) (hw : B *ᵥ w = g)
    (hi : LocalSolve M P (f-K *ᵥ w) i) (he : P *ᵥ k = u-w) :
    k ⬝ᵥ (M *ᵥ i) = Q K (u-w) := by
  obtain ⟨hb,μ,hm⟩ := hu
  rw [local_pair hi he,Q,mulVec_sub,dotProduct_sub,dotProduct_sub,tested hm,
    mulVec_sub,hb,hw,sub_self,zero_dotProduct,sub_zero]

theorem local_goal (hk : K.PosSemidef) (hu : Solution K B f g u) (ha : B *ᵥ a = 0)
    (hj : LocalSolve M P (L-K *ᵥ a) j) (he : P *ᵥ k = u-w) :
    k ⬝ᵥ (M *ᵥ j) = L ⬝ᵥ u - corrected K f L w a := by
  rw [local_pair hj he,correction_identity hk hu ha]

theorem local_ball (hm : M.PosSemidef) (h : Q M k ≤ C*(k ⬝ᵥ (M *ᵥ i))) :
    Q M ((2:ℝ) • k-C • i) ≤ C^2 * Q M i := by
  rw [q_sub hm,q_smul,q_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul]
  linarith only [h]

theorem weighted_test (hm : M.PosSemidef) (hc : 0 ≤ C)
    (h : Q M k ≤ C*(k ⬝ᵥ (M *ᵥ i))) (j : I → ℝ) :
    |2*(k ⬝ᵥ (M *ᵥ j))-C*(i ⬝ᵥ (M *ᵥ j))| ≤ C*√(Q M i * Q M j) := by
  have hp := (q_cauchy hm ((2:ℝ) • k-C • i) j).trans
    (mul_le_mul_of_nonneg_right (local_ball hm h) (nonneg hm j))
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at hp
  apply abs_le_of_sq_le_sq _ (mul_nonneg hc (Real.sqrt_nonneg _))
  rwa [mul_pow,Real.sq_sqrt (mul_nonneg (nonneg hm i) (nonneg hm j)),← mul_assoc]

def shifted (K : Matrix V V ℝ) (f L w a : V → ℝ) (M : Matrix I I ℝ)
    (i j : I → ℝ) (C : ℝ) := corrected K f L w a+C*(i ⬝ᵥ (M *ᵥ j))/2

def width (M : Matrix I I ℝ) (i j : I → ℝ) (C : ℝ) := C*√(Q M i * Q M j)/2

theorem patch_goal (hk : K.PosSemidef) (hm : M.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (ha : B *ᵥ a = 0) (hc : 0 ≤ C) (hs : Stable K B P M C)
    (hi : LocalSolve M P (f-K *ᵥ w) i) (hj : LocalSolve M P (L-K *ᵥ a) j) :
    |L ⬝ᵥ u - shifted K f L w a M i j C| ≤ width M i j C := by
  obtain ⟨k,he,hk'⟩ := hs (u-w) (by rw [mulVec_sub,hu.1,hw,sub_self])
  rw [← local_energy hu hw hi he] at hk'
  have ht := weighted_test hm hc hk' j
  rw [local_goal hk hu ha hj he,abs_le] at ht
  rw [shifted,width,abs_le]
  constructor <;> linarith only [ht.1,ht.2]

theorem shift_cost (hm : M.PosSemidef) (hc : 0 ≤ C) (K : Matrix V V ℝ)
    (f L w a : V → ℝ) (i j : I → ℝ) :
    |shifted K f L w a M i j C - corrected K f L w a| ≤ width M i j C := by
  have h := abs_le_of_sq_le_sq ((q_cauchy hm i j).trans_eq
    (Real.sq_sqrt (mul_nonneg (nonneg hm i) (nonneg hm j))).symm) (Real.sqrt_nonneg _)
  rw [shifted,add_sub_cancel_left,abs_div,abs_mul,abs_of_nonneg hc,
    abs_of_pos (by norm_num : (0:ℝ)<2),width]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hc) (by norm_num)

theorem patch_nested (hm : M.PosSemidef) (hc : 0 ≤ C)
    (K : Matrix V V ℝ) (f L w a : V → ℝ) (i j : I → ℝ) (pred : ℝ) :
    |pred-shifted K f L w a M i j C|+width M i j C ≤
      |pred-corrected K f L w a|+2*width M i j C := by
  have h := abs_le.mp (shift_cost hm hc K f L w a i j)
  have h' := abs_le.mp (le_refl |pred-corrected K f L w a|)
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> linarith only [h.1,h.2,h'.1,h'.2]

theorem patch_decision (hk : K.PosSemidef) (hm : M.PosSemidef) (hu : Solution K B f g u)
    (hw : B *ᵥ w = g) (ha : B *ᵥ a = 0) (hc : 0 ≤ C) (hs : Stable K B P M C)
    (hi : LocalSolve M P (f-K *ᵥ w) i) (hj : LocalSolve M P (L-K *ᵥ a) j)
    (pred tol : ℝ) :
    let dist := |pred-shifted K f L w a M i j C|
    let err := width M i j C
    (dist+err ≤ tol → |pred-L ⬝ᵥ u| ≤ tol) ∧
    (tol < dist-err → tol < |pred-L ⬝ᵥ u|) := by
  have h := patch_goal hk hm hu hw ha hc hs hi hj
  exact ⟨accept h,reject h⟩

theorem patch_lower (hk : K.PosSemidef) (hm : M.PosSemidef)
    (hu : Solution K B f g u) (hw : B *ᵥ w = g)
    (hc : 0 ≤ C) (hs : Stable K B P M C)
    (hi : LocalSolve M P (f-K *ᵥ w) i) : Q K (u-w) ≤ C * Q M i := by
  obtain ⟨k,he,h⟩ := hs (u-w) (by rw [mulVec_sub,hu.1,hw,sub_self])
  have hp := (q_cauchy hm k i).trans (mul_le_mul_of_nonneg_right h (nonneg hm i))
  rw [local_energy hu hw hi he] at hp
  rcases (nonneg hk (u-w)).eq_or_lt with ho|ho
  · rw [← ho]
    exact mul_nonneg hc (nonneg hm i)
  · apply (mul_le_mul_iff_right₀ ho).mp
    linarith only [hp]

theorem patch_upper {D : ℝ} (h : (D • M-Pᴴ*K*P).PosSemidef) (i : I → ℝ) :
    Q K (P *ᵥ i) ≤ D * Q M i := by
  have he := nonneg h i
  simp only [Q,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,← mulVec_mulVec,scatter] at he
  exact sub_nonneg.mp he

theorem two_patches (hk : K.PosSemidef) {S : Matrix I I ℝ}
    (he : (2:ℝ) • M-Pᴴ*K*P = Sᴴ*(Pᴴ*K*P)*S) :
    ( (2:ℝ) • M-Pᴴ*K*P ).PosSemidef := by
  rw [he]
  exact (hk.conjTranspose_mul_mul_same P).conjTranspose_mul_mul_same S

theorem correction_work (hk : K.PosSemidef) (hu : Solution K B f g u)
    (hp : B*P = 0) (hi : LocalSolve M P (f-K *ᵥ w) i) :
    (u-w) ⬝ᵥ (K *ᵥ (P *ᵥ i)) = Q M i := by
  obtain ⟨_,μ,hμ⟩ := hu
  rw [symmetric_work hk,mulVec_sub,dotProduct_sub,tested hμ,mulVec_mulVec i B P,
    hp,zero_mulVec,zero_dotProduct,sub_zero,← dotProduct_sub,Q,local_pair hi rfl]

theorem additive_step (hk : K.PosSemidef) (hm : M.PosSemidef)
    (hu : Solution K B f g u) (hw : B *ᵥ w = g) (hp : B*P = 0)
    (hc : 0 < C) (hs : Stable K B P M C)
    (hi : LocalSolve M P (f-K *ᵥ w) i)
    {D α : ℝ} (hD : (D • M-Pᴴ*K*P).PosSemidef) (ha : 0 < α*(2-D*α)) :
    B *ᵥ (w+α • (P *ᵥ i)) = g ∧ Q K (u-(w+α • (P *ᵥ i))) ≤
      (1-α*(2-D*α)/C)*Q K (u-w) := by
  refine ⟨by rw [mulVec_add,mulVec_smul,mulVec_mulVec,hp,zero_mulVec,smul_zero,add_zero,hw],?_⟩
  have hlo := patch_lower hk hm hu hw hc.le hs hi
  have hhi := mul_le_mul_of_nonneg_left (patch_upper hD i) (sq_nonneg α)
  have hgain := mul_le_mul_of_nonneg_left hlo (div_nonneg ha.le hc.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at hgain
  rw [← sub_sub,line_expansion hk (correction_work hk hu hp hi)]
  linarith only [hgain,hhi]

open Filter Topology

theorem additive_limit (hk : K.PosSemidef) (hm : M.PosSemidef)
    (hu : Solution K B f g u) (hp : B*P = 0)
    (hc : 0 < C) (hs : Stable K B P M C) {D α : ℝ}
    (hD : (D • M-Pᴴ*K*P).PosSemidef) (ha : 0 < α*(2-D*α)) (hb : α*(2-D*α) ≤ C)
    (W : ℕ → V → ℝ) (X : ℕ → I → ℝ) (hw : B *ᵥ W 0 = g)
    (hi : ∀ n, LocalSolve M P (f-K *ᵥ W n) (X n))
    (it : ∀ n, W (n+1) = W n+α • (P *ᵥ X n)) :
    (∀ n, Q K (u-W n) ≤ (1-α*(2-D*α)/C)^n * Q K (u-W 0)) ∧
    Tendsto (fun n => Q K (u-W n)) atTop (𝓝 0) := by
  let E := fun n => Q K (u-W n)
  have hq := sub_nonneg.mpr ((div_le_one hc).mpr hb)
  have hlt : 1-α*(2-D*α)/C < 1 := sub_lt_self _ (div_pos ha hc)
  have hf (n : ℕ) : B *ᵥ W n = g := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      rw [it]
      exact (additive_step hk hm hu ih hp hc hs (hi n) hD ha).1
  have hr (n : ℕ) : E (n+1) ≤ (1-α*(2-D*α)/C)*E n := by
    dsimp [E]
    rw [it]
    exact (additive_step hk hm hu (hf n) hp hc hs (hi n) hD ha).2
  refine ⟨?_,DDM.Error.exact_limit hq hlt (fun n => nonneg hk _) hr⟩
  intro n
  have h := DDM.Error.tube hq hlt (e := E) (ε := 0) (by simpa using hr) n
  simpa only [zero_div,zero_mul,add_zero] using h

end DDM.Patches
```

</details>

## Exact computations and plot

<details>
<summary>directions.py · finite termination with repeated constraints</summary>

```python directions.py
"""Full-history projected conjugate directions in exact rational arithmetic."""
import sympy as s
from examples import mesh,assemble,inv

if not __debug__:
    raise SystemExit("Use Python without -O")

def run(dim,height,moduli):
    nodes,cells = mesh(dim,height)
    A,b,global_dofs = assemble(dim,nodes,cells,moduli)
    parts = [assemble(dim,[p for p in nodes if a<=p[0]<=a+1],
                      [(k,v) for k,v in cells if k==a],moduli) for a in range(3)]
    K = s.diag(*(p[0] for p in parts))
    f = s.Matrix.vstack(*(p[1] for p in parts))
    dofs = [q for _,_,local in parts for q in local]
    R = s.zeros(K.rows,A.rows)
    links = []
    for c,q in enumerate(global_dofs):
        ix = [i for i,p in enumerate(dofs) if p==q]
        for j in ix:
            R[j,c] = 1
        if len(ix)==2:
            links.append(ix)
    B = s.zeros(len(links),K.rows)
    for i,(j,k) in enumerate(links):
        B[i,j],B[i,k] = 1,-1
    assert R.T*K*R==A and R.T*f==b
    u = R*inv(A)*b
    Z = s.Matrix.hstack(*K.nullspace())
    N = inv(K+Z*Z.T)
    def q(y):
        return y.dot(K*y)
    def solve(J):
        C = J*Z
        left = inv(C.T*C)*C.T
        m = J.rank()-C.rank()
        mu = left.T*(Z.T*f)
        z = N*(f-J.T*mu)
        hist,values = [],[]
        for k in range(m+1):
            r = J*z
            d = r-C*left*r
            assert K*z+J.T*mu==f and C.T*d==s.zeros(C.cols,1)
            assert all(p.dot(r)==0 for p,y in hist)
            E = q(z-u)
            values.append(E/q(u))
            if d.is_zero_matrix:
                assert E==0 and z-Z*left*r==u
                assert len(hist)==k<=m
                return m,values
            raw = N*J.T*d
            assert K*raw==J.T*d
            p,y = d,raw
            for pi,yi in hist:
                coef = yi.dot(K*raw)/q(yi)
                p,y = p-coef*pi,y-coef*yi
            assert K*y==J.T*p and all(yi.dot(K*y)==0 for pi,yi in hist)
            n = d.dot(d)
            assert n==p.dot(r)>0 and q(raw)==q(y)+q(raw-y) and q(y)>0
            a = n/q(y)
            plain = q(z-(n/q(raw))*raw-u)
            z,mu = z-a*y,mu+a*p
            hist.append((p,y))
            assert q(z-u)==E-a*n<E
            assert plain-q(z-u)==n**2*q(raw-y)/(q(y)*q(raw))>=0
        raise AssertionError("nonzero projected jump at the dimension limit")
    m,series = solve(B)
    redundant = B.col_join(2*B)
    assert solve(redundant)==(m,series)
    assert len(series)==m+1 and series[-1]==0
    print("rank test",dim,moduli,"rows",B.rows,redundant.rows,"bound",m,
          "steps",len(series)-1,"final",series[-1],flush=True)
    print("relative energies"," ".join(f"{float(v):.6g}" for v in series),flush=True)

if __name__ == "__main__":
    run(2,2,[1,1,1])
    run(2,2,[1,50,2])
    run(3,1,[1,5,2])
```

</details>

<details>
<summary>goals.py · three output bounds and two overlapping solves</summary>

```python goals.py
"""Discrete output decisions for a plane strain mesh, all decisions rational."""
import sympy as s
from examples import mesh,assemble,inv

if not __debug__:
    raise SystemExit("Use Python without -O")

def system():
    nodes,cells = mesh(2,2)
    moduli = [1,50,2]
    A,b,gd = assemble(2,nodes,cells,moduli)
    blocks = [assemble(2,[p for p in nodes if j<=p[0]<=j+1],
                       [(k,v) for k,v in cells if k==j],moduli) for j in range(3)]
    K = s.diag(*(k for k,_,_ in blocks))
    f = s.Matrix.vstack(*(c for _,c,_ in blocks))
    dofs = [(j,p,a) for j,(_,_,ds) in enumerate(blocks) for p,a in ds]
    R = s.zeros(K.rows,A.rows)
    jumps = []
    for j,(p,a) in enumerate(gd):
        ix = [i for i,(_,x,t) in enumerate(dofs) if x==p and t==a]
        for i in ix:
            R[i,j] = 1
        if len(ix)==2:
            jumps.append(ix)
    B = s.zeros(len(jumps),K.rows)
    for i,(p,q) in enumerate(jumps):
        B[i,p],B[i,q] = 1,-1
    assert R.T*K*R==A and R.T*f==b
    assert R.rank()+B.rank()==K.rows and (B*R).is_zero_matrix
    tip,stress = s.zeros(K.rows,1),s.zeros(K.rows,1)
    tip[dofs.index((2,(3,1),1))] = 1
    v = [(2,0),(3,0),(3,1)]
    assert (2,v) in cells
    grad = inv(s.Matrix([[1,*p] for p in v]))[1:,:]
    for i,p in enumerate(v):
        stress[dofs.index((2,p,0))] = 3*moduli[2]*grad[0,i]
        stress[dofs.index((2,p,1))] = moduli[2]*grad[1,i]
    return K,B,R,f,A,b,tip,stress

def positive(M):
    if M.det(method="domain-ge")==0:
        return False
    if any(M[i,i]<=0 for i in range(M.rows)):
        return False
    try:
        L,T = M.LDLdecomposition(hermitian=False)
    except ValueError:
        return False
    return M==L*T*L.T and T.is_diagonal() and all(q>0 for q in T.diagonal())

def decision(prediction,truth,center,radius2,tol):
    assert (truth-center)**2<=radius2
    dist = abs(prediction-center)
    if dist<=tol and radius2<=(tol-dist)**2:
        assert abs(prediction-truth)<=tol
        return "A"
    if dist>tol and radius2<(dist-tol)**2:
        assert abs(prediction-truth)>tol
        return "R"
    return "?"

def patches(K,B,R,A):
    # Free global columns are ordered by x = 1, 2, 3 with six entries each.
    assert A.rows==18
    U,V = s.eye(18)[:,:12],s.eye(18)[:,6:]
    P = R*U.row_join(V)
    M = s.diag(U.T*A*U,V.T*A*V)
    assert (B*P).is_zero_matrix and positive(M)
    options = []
    for part in (s.Integer(0),s.Rational(1,2),s.Integer(1)):
        W = s.diag(*([1]*6+[part]*6+[0]*6))
        D = (U.T*W).col_join(V.T*(s.eye(18)-W))
        assert P*D==R
        L = D.T*M*D
        c = 1
        while c<2**16 and not positive(c*A-L):
            c *= 2
        assert positive(c*A-L)
        options.append((c,part))
    print("patch (constant, share)",options)
    return P,M,inv(M),min(options)[0]

def main():
    K,B,R,f,A,b,tip,stress = system()
    u = R*inv(A)*b
    const = 1
    while const<2**16 and not positive(const*A-R.T*R):
        const *= 2
    assert positive(const*A-R.T*R)
    print("tangent constant",const)
    Z = s.Matrix.hstack(*K.nullspace())
    C = B*Z
    left = inv(C.T*C)*C.T
    N = inv(K+Z*Z.T)
    H = R*inv(R.T*R)*R.T
    assert H==s.eye(K.rows)-B.T*inv(B*B.T)*B
    def q(v):
        return v.dot(K*v)
    def states(load):
        mu = left.T*(Z.T*load)
        z = N*(load-B.T*mu)
        history = []
        for k in range(7):
            polished = z-Z*left*(B*z)
            w = H*polished
            assert (B*w).is_zero_matrix and K*polished+B.T*mu==load
            yield w,polished,mu
            d = B*polished
            if d.is_zero_matrix:
                continue
            p,y = d,N*B.T*d
            raw = y
            for pj,yj in history:
                coef = yj.dot(K*raw)/q(yj)
                p,y = p-coef*pj,y-coef*yj
            assert p.dot(B*z)==d.dot(d) and K*y==B.T*p
            alpha = d.dot(d)/q(y)
            z,mu = z-alpha*y,mu+alpha*p
            history.append((p,y))
    tol = s.Rational(1,100)
    P,M,Minv,cap = patches(K,B,R,A)
    flip = s.diag(*([1]*12+[-1]*12))
    assert 2*M-P.T*K*P==flip.T*(P.T*K*P)*flip
    w = s.zeros(K.rows,1)
    for k in range(13):
        if k in (0,1,4,8,12):
            print("additive",k,f"{float(q(u-w)/q(u)):.7g}")
        i = Minv*P.T*(f-K*w)
        w1 = w+(P*i)/2
        assert (B*w1).is_zero_matrix and q(u-w)<=cap*i.dot(M*i)
        assert q(u-w1)<=(1-s.Rational(1,2*cap))*q(u-w)
        w = w1
    forward = list(states(f))
    curves = {}
    for name,L in (("tip",tip),("stress",stress)):
        curves[name] = []
        truth = L.dot(u)
        print(name,"reference",float(truth))
        for k,((w,z,mu),(a,h,nu)) in enumerate(zip(forward,states(L))):
            predicted = L.dot(w)
            center = predicted+a.dot(f-K*w)
            mid = center+(z-w).dot(K*(h-a))/2
            G,T = q(w-z),q(a-h)
            e2 = G*T/4
            r,t = H*(f-K*w),H*(L-K*a)
            c2 = const**2*r.dot(r)*t.dot(t)
            assert q(u-w)<=const*r.dot(r)
            assert (u-w).dot(u-w)<=const**2*r.dot(r)
            assert r.dot(r)<=(f-K*w-B.T*mu).dot(f-K*w-B.T*mu)
            assert t.dot(t)<=(L-K*a-B.T*nu).dot(L-K*a-B.T*nu)
            i = Minv*P.T*(f-K*w)
            j = Minv*P.T*(L-K*a)
            assert M*i==P.T*(f-K*w) and M*j==P.T*(L-K*a)
            shift = cap*i.dot(M*j)/2
            w2 = cap**2*i.dot(M*i)*j.dot(M*j)/4
            assert shift**2<=w2
            tests = [decision(pred,truth,m,h2,tol)
                     for pred in (predicted,predicted+s.Rational(1,20))
                     for m,h2 in ((mid,e2),(center,c2),(center,4*w2),(center+shift,w2))]
            curves[name].append([abs(predicted-truth),abs(predicted-mid)+s.sqrt(e2),
                abs(predicted-center-shift)+s.sqrt(w2),abs(predicted-center)+s.sqrt(c2)])
            print(name,k,*(f"{float(v):.5g}" for v in
                 (predicted,abs(predicted-truth),s.sqrt(e2),s.sqrt(c2),s.sqrt(w2))),"".join(tests))
        assert truth==predicted and "".join(tests)=="AAAARRRR"
    print("output tests passed")
    return curves

if __name__=="__main__":
    main()
```

</details>

<details>
<summary>charts.py · two panels with a common scale and legend</summary>

```python charts.py
"""Render two discrete decisions. Plot only strictly positive samples."""
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import LogFormatterMathtext
from goals import main

def draw(curves):
    mpl.rcParams.update({"font.family":"serif","font.serif":
        ["Times New Roman","Liberation Serif","DejaVu Serif"],"font.size":9,
        "mathtext.fontset":"stix","axes.titlesize":9,"axes.linewidth":.6,
        "xtick.labelsize":8,"ytick.labelsize":8,"svg.hashsalt":"goal-bounds-15",
        "svg.fonttype":"path","text.color":"#142f48","axes.edgecolor":"#223d55",
        "axes.labelcolor":"#142f48"})
    fig = plt.figure(figsize=(7.32,3.15),facecolor="white")
    for i,(key,title) in enumerate([("tip","(a)  Vertical displacement at (3, 1)"),
                                    ("stress",r"(b)  Element stress $\sigma_{xx}$")]):
        ax = fig.add_axes([.09+.49*i,.285,.377,.588])
        vals = np.array(curves[key],float)
        assert np.all(vals[-1]==0) and np.all(vals[:-1]>0)
        vals = vals[:-1].T
        assert np.all(vals[1:]>=vals[0])
        ax.axhspan(1e-7,.01,color="#ebf4f1",lw=0)
        ax.axhline(.01,color="#658480",ls=(0,(2,2)),lw=.75)
        for j,col,m,ls,title2 in [(3,"#b95116","s","--","Euclidean bound"),
                                  (2,"#13786a","^","-.","Overlapping patches"),
                                  (1,"#5c5da4","D","-","Balanced fields"),
                                  (0,"#172c43","o",":","Observed error")]:
            ax.plot(range(6),vals[j],ls=ls,color=col,marker=m,ms=3.9,mew=.85,
                    mfc=col if j==0 else "white",label=title2,lw=1.07)
        ax.set_yscale("log")
        ax.set(xlim=(-.2,5.2),ylim=(5e-7,1e5),xticks=range(6),
               yticks=[1e-6,1e-4,.01,1,100,1e4],xlabel="Conjugate direction step")
        ax.yaxis.set_major_formatter(LogFormatterMathtext())
        ax.set_title(title,loc="left",pad=8)
        ax.set_axisbelow(True)
        ax.grid(axis="y",lw=.4,color="#a8b5c0",alpha=.55)
        ax.spines[["right","top"]].set_visible(False)
        ax.tick_params(length=2.6,width=.6)
        if i==0:
            ax.set_ylabel("Absolute error or bound")
    handles,labels = ax.get_legend_handles_labels()
    fig.legend(handles[::-1],labels[::-1],ncol=4,loc="lower center",
               bbox_to_anchor=(.5,.02),columnspacing=1.65,handlelength=2.8,
               handletextpad=.5,frameon=False)
    # Black labels and axes. Retain line colors, field values and white overlays.
    for pane in fig.axes:
        pane.tick_params(axis="both", which="both", colors="black")
        for spine in pane.spines.values():
            spine.set_edgecolor("black")
    for text in fig.findobj(mpl.text.Text):
        if mpl.colors.to_hex(text.get_color()) != "#ffffff":
            text.set_color("black")
    fig.savefig("checks.svg",metadata={"Date":None})
    fig.savefig("checks.png",dpi=600)
    plt.close(fig)

if __name__=="__main__":
    draw(main())
```

</details>
