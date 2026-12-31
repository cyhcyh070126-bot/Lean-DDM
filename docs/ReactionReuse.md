# Checking and correcting a trace with one reference solve

[Problem and data](../Experiments/ReactionBounds/README.md) · [Exact conditioning](../Supplements/Probes/README.md#exact-conditioning) · [Energy guarantee](../Supplements/Probes/README.md#the-minimax-displacement) · [Code for the table](#reproduction) · [Sixteen materials](#finite-catalogue-check) · [Optimal input](#a-sharp-design-result-for-this-mesh)

The nonmatching experiment evaluates the target reaction at a fixed displacement and corrects the trace with two updated endpoint systems. We derive an alternative correction that reuses a fixed reference factorization.

For these seven trials, **one solve with the original lower stiffness after the measurement** gives both endpoint displacements. A solve for the prescribed load is shared across trials. The price is a larger prior interval. The test includes five supervised predictions and two controls without a network.

## The information supplied to the correction

Use the [same seven-dimensional interface and transpose transfer](../Experiments/ReactionBounds/study.py). Denote the original bounds by $L,U$ and the true stiffness by $A$. Set $q=5/3$. Rational symmetric elimination verifies $q^2L-U\succ0$ using the two **known** bounds. This choice was made for the present comparison after inspecting the bounds. The original study uses $q=2$. Here the admissible family is enlarged from $[L,U]$ to $[L,q^2L]$. The conclusions use only containment.

Compute $a=L^{-1}f$ once for the given load. At a proposed trace $x$ obtain one target response $z=Ax$, including the known right contribution. Write

```math
\begin{aligned} r&=f-z,\quad p=z-Lx,\\[7pt]
w&=q^2Lx-z,\quad \eta=p^\top x,\\[7pt] \beta&=w^\top x. \end{aligned}
```

The [conditioned endpoints](../Supplements/Probes/ReactionData.lean) for this enlarged prior are

```math
G=L+pp^\top/\eta,\qquad H=q^2L-ww^\top/\beta.
```

These quotient formulas require positive pivots. All seven trials in the first table have strictly positive pivots. In exact arithmetic a zero pivot with a zero column contributes zero. A zero pivot with a nonzero column makes the data inconsistent. The script permits a zero lower column for the all-low material in the catalogue and checks strict positivity for the upper update. It has no rule for rounding noisy pivots.

## Reuse of the reference solve

Let $t=L^{-1}r$ be the one additional solve. The two inverse products needed for the changes in stiffness are already known.

```math
\begin{aligned} v&=L^{-1}p=a-t-x,\\[7pt] b&=L^{-1}w=q^2x-a+t. \end{aligned}
```

The rank-one inverse identity gives the following two corrections. See [Hager, SIAM Review 31 (1989), p. 221, Eq. (2)](https://people.clas.ufl.edu/hager/files/update-1.pdf#page=1).

```math
\begin{aligned} d&=G^{-1}r=t-v\frac{p^\top t}{\eta+p^\top v},\\[7pt]
e&=H^{-1}r=\frac{1}{q^2}\left(t+b\frac{w^\top t}{q^2\beta-w^\top b}\right). \end{aligned}
```

Multiplying by $G$ and $H$ respectively gives $Gd=He=r$. For the strict branch the first denominator is positive. If the lower update vanishes, use $G=L$ and $d=t$. For the second, $w\ne0$ and positive definiteness imply $H[b]=(w^\top b)(q^2\beta-w^\top b)/\beta>0$ with $w^\top b>0$.

Since $Gx=Hx=z$, the endpoint solutions are $x+d$ and $x+e$. The error equation $A(y-x)=r$ for the exact trace $y$ is the discrete counterpart of [Patera and Rozza, Eqs. (4.21)–(4.24)](https://personal.math.vt.edu/beattie/MoRTransDomPhen/materials/Rozza/AddnlBkgrMat/Patera_Rozza_bookPartI_BV1.pdf#page=133). The [stopping theorem](../Supplements/Probes/StoppingBand.lean#L23) gives the tight lower and upper squared errors for the measured trial over this enlarged, conditioned family.

```math
r^\top e\le A[x-y]\le r^\top d .
```

To correct the trial, compare two traces using the same observed column. The first uses the original proportional prior on the residual equation. The second uses the conditioned endpoints, with $H\preceq q^2G$.

| Rule | Returned trace | Upper bound on squared error |
|---|---|---|
| Reference correction | $x+t/q$ | $(1-1/q)^2r^\top t$ |
| Conditioned center | $x+(d+qe)/(1+q)$ | $\frac{q-1}{q+1}r^\top(d-e)$ |

Both estimates follow from the [weighted trace bound](../Supplements/Probes/README.md#the-minimax-displacement) applied to the appropriate interval with load $r$. A tighter upper bound need not give a smaller actual error for a particular material.

## Results and controls

All entries are in units of $10^{-6}$. The squared energy threshold is **1,000** in these units. Bounds are rounded outward. Actual losses are rounded to the nearest integer. The nominal control uses the exact unit-coefficient FE solve. The reference control starts at $a/q$ and costs no additional nominal solve.

| Starting trace | Trial lower | Trial upper | Reference bound | Center bound | Reference loss | Center loss |
|---|---:|---:|---:|---:|---:|---:|
| 617 | 2768 | 5716 | 1214 | 737 | 467 | 505 |
| 618 | 2722 | 5651 | 1196 | 732 | 460 | 493 |
| 619 | 2770 | 5751 | 1218 | 746 | 465 | 493 |
| 620 | 2811 | 5785 | 1233 | 744 | 462 | 491 |
| 621 | 2939 | 6053 | 1289 | 779 | 499 | 524 |
| Nominal FE | 3095 | 6095 | 1336 | 750 | 457 | 502 |
| Reference | 3630 | 6641 | 1063 | 753 | 816 | 508 |

Every original trial fails the tolerance by its lower bound. Every corrected center passes by its upper bound. For every reference correction the upper bound alone is inconclusive, even though all seven actual losses pass. Among the five neural starts, the reference correction actually has smaller loss in every row. This is a concrete distinction between improving the guarantee and improving performance on a single target.

The reference start gives a certified result comparable with the neural starts. These data cannot support a claim that prediction is necessary or faster. The accounting includes the precomputed $a$, the action $Lx$, the observed reaction, one further application of the inverse of $L$, and vector operations. It excludes training from the query count. The exact Python test assembles the target to simulate observations and perform independent checks. Its dense rational solves do not measure the runtime of a factorization-based production solver.

## Reproduction

Run the following block from the repository root in the [experiment environment](../Experiments/ReactionBounds/README.md#reproduction). It reads the saved decimal traces, verifies the grid spacing, and uses rational arithmetic for all acceptance decisions. The oracle and the evaluation routines have access to the reference solution. The function `repair` receives the trace and its response, and uses the known reference data. This calculation uses Lean-checked interval and energy results. The two rank-one substitutions and the Python implementation are checked separately by direct multiplication and independent solves.

```python
import json
from pathlib import Path
import sys

sys.path.insert(0, "Experiments/ReactionBounds")
from study import F, Q, positive, quadratic, s, setup, solve, update

L, A, U, true, right, D0 = setup()
data = json.loads(Path("Experiments/ReactionBounds/results.json").read_text())
trials = {k["seed"]: s.Matrix([Q(str(t)) for t in k["trace"]]) for k in data["fits"]}
assert all((10**8*x).applyfunc(s.floor) == 10**8*x for x in trials.values())
q, tol = Q(5, 3), Q(1, 1000)
positive(q**2*L - U)
a = solve(L, F)
trials["Nominal FE"] = solve(right + D0, F)
trials["Reference"] = a/q


def repair(x, z):
    p, w, r = z - L*x, q**2*L*x - z, F - z
    t = solve(L, r)
    v, b = a - t - x, q**2*x - a + t
    eta, beta = p.dot(x), w.dot(x)
    den = q**2*beta - w.dot(b)
    assert L*v == p and L*b == w
    assert beta > 0 and den > 0 and eta >= 0
    assert eta > 0 or p.is_zero_matrix
    d = t if eta == 0 else t - v*(p.dot(t)/(eta + p.dot(v)))
    e = (t + b*(w.dot(t)/den))/q**2
    lo, hi = r.dot(e), r.dot(d)
    base = x + t/q
    center = x + (d + q*e)/(1+q)
    cap0 = (1-1/q)**2*r.dot(t)
    cap1 = (q-1)/(q+1)*(hi-lo)
    return d, e, lo, hi, base, center, cap0, cap1


for name, x in trials.items():
    z = A*x
    d, e, lo, hi, base, center, cap0, cap1 = repair(x, z)
    # Independent verification only. No results from here enter repair.
    G, H = update(L, q**2*L, x, z)
    assert G*d == H*e == F-z
    assert x+d == solve(G, F) and x+e == solve(H, F)
    assert tol < lo <= quadratic(A, x-true) <= hi
    err0, err1 = [quadratic(A, y-true) for y in (base, center)]
    assert err0 <= cap0 and cap0 > tol
    assert err1 <= cap1 <= tol
    vals = [s.floor(10**6*lo), s.ceiling(10**6*hi)]
    vals += [s.ceiling(10**6*z) for z in (cap0, cap1)]
    vals += [s.floor(10**6*z+Q(1, 2)) for z in (err0, err1)]
    print("|", name, "|", " | ".join(map(str, vals)), "|")
```

## Finite catalogue check

<p align="center"><a href="figures/material-catalogue.pdf?raw=1"><picture><source media="(max-width: 680px)" srcset="figures/material-catalogue-mobile.svg"><img src="figures/material-catalogue.svg" width="1080" alt="The two correction bounds for all material and starting-trace combinations."></picture></a></p><p><strong>Fig. 1.</strong> Each row fixes one of 16 materials. Across seven starts per row, the bounds certify 3 reference corrections and 112 conditioned ones.</p>

[Cell-by-cell record](../Visualization/catalogue.csv) · [Vector drawing](figures/material-catalogue.pdf?raw=1) · [Exact calculations and plot](../Visualization/catalogue.py)

The colors distinguish success established by the bound, success found only by evaluating the actual error, and failure of the actual error test. The numbers are upper bounds in units of $10^{-6}$ rounded up. FE starts at the nominal FE solution and Ref. starts at $a/q$. The CSV gives decimal approximations to 18 significant digits. Decisions and integer ceilings use exact fractions before conversion. Run `python Visualization/catalogue.py` from the root in the [experiment environment](../Experiments/ReactionBounds/README.md#reproduction). The script recalculates both endpoint solutions, checks the table and compares the SVG with a fresh render. The graphics comparison requires matching fonts and Matplotlib versions.

Keep the right block, interpolation, load and seven starting traces fixed. On the left split the $8\times8$ cells into four equal squares. A bit assigns coefficient $1/2$ (zero) or $2$ (one) to each square, in order from lower left to lower right, then upper left to upper right. All 16 assignments enter the test. The target of the first table uses a different coefficient field. These are repeated deterministic comparisons on a fixed mesh.

For each pair of a start and a material, evaluate both corrections using the same single full response. The correction has no access to the catalogue. Solve the actual interface system independently to score the loss. The threshold remains $10^{-3}$ in squared energy.

| Trace evaluated | Actual passes | Certified passes | Certified failures | Inconclusive |
|---|---:|---:|---:|---:|
| Uncorrected | 0 | 0 | 112 | 0 |
| Reference correction | 84 | 3 | — | 109 |
| Conditioned center | 112 | 112 | — | 0 |

A dash means no lower-bound test was run. The two correction tests only compute upper bounds on the corrected loss. For the reference correction 109 cases lack an acceptance certificate. Of those, 81 satisfy the threshold and 28 fail it. All three certified reference passes use the non-neural reference start. No independence or frequency model is assumed.

### Identifiability from a single response

Let $A_i$ denote one of the 16 assembled operators. For nonzero input $x$ define the worst pair separation and its optimal value in Euclidean nodal coordinates by

```math
\begin{aligned}
s(x)&=\min_{i\lt j}\frac{\lVert (A_i-A_j)x\rVert_2}{\lVert x\rVert_2},\\[8pt]
s_*&=\max_{\lVert x\rVert_2=1}s(x).
\end{aligned}
```

This question follows [Isaacson's distinguishability criterion](https://pubmed.ncbi.nlm.nih.gov/18243992/) and the [dependence on the input constraint](https://arxiv.org/pdf/physics/0003094#page=1). Here a displacement is imposed, a full reaction vector is measured and every pair competes for the same input. The [source comparisons](../Supplements/Probes/Sources.md#domain-decomposition-and-learned-subdomains) distinguish this finite test from continuum uniqueness.

For **every** one of the seven starts, $0.002189<s(x)<0.002190$. The closest pair is `0010` and `1000`. Both have a single high-conductivity square on the side farthest from the interface. If the true material belongs to this known catalogue and the observation is $A_i x+e$ with $\lVert e\rVert_2\le 0.001\lVert x\rVert_2$, the nearest stored response recovers its label uniquely. Indeed every other response is at distance at least $s(x)\lVert x\rVert_2-\lVert e\rVert_2>\lVert e\rVert_2$. At half the minimum distance a midpoint can cause a tie. This noise margin applies only to identification. The stopping results above require exact reactions.

Run this continuation in the same interpreter as the first block. Counts are trial upper passes, trial lower failures, trial actual passes, then upper and actual passes for the reference and the center in turn.

```python
from itertools import combinations, product
from study import block, N

labels = ["".join(m) for m in product("01", repeat=4)]
operators = {}
for m in labels:
    def material(i, j):
        return (Q(1, 2), Q(2))[int(m[int(i >= 4) + 2*int(j >= 4)])]

    _, D, _ = block(N, True, material)
    operators[m] = right + D

assert operators["0000"] == L and operators["1111"] == U
truth = {m: solve(K, F) for m, K in operators.items()}
for name, x in trials.items():
    columns = {m: K*x for m, K in operators.items()}
    sep2, i, j = min(((u-v).dot(u-v)/x.dot(x), i, j)
                     for (i, u), (j, v) in combinations(columns.items(), 2))
    assert Q(2189, 10**6)**2 < sep2 < Q(2190, 10**6)**2
    assert (i, j) == ("0010", "1000")
    counts = [0]*7
    for m, K in operators.items():
        z = columns[m]
        d, e, lo, hi, base, center, cap0, cap1 = repair(x, z)
        G, H = update(L, q**2*L, x, z)
        assert G*d == H*e == F-z
        loss = quadratic(K, x-truth[m])
        assert lo <= loss <= hi
        err0, err1 = [quadratic(K, y-truth[m]) for y in (base, center)]
        assert err0 <= cap0 and err1 <= cap1
        for k, ok in enumerate((hi <= tol, lo > tol, loss <= tol, cap0 <= tol,
                                err0 <= tol, cap1 <= tol, err1 <= tol)):
            counts[k] += int(bool(ok))
    assert counts[:3] == [0, 16, 0] and counts[4:] == [12, 16, 16]
    assert counts[3] == (3 if name == "Reference" else 0)
    print(name, i, j, counts)
```

### A sharp design result for this mesh

**Proposition.** Write $D=A_{0010}-A_{1000}$, with subscripts interpreted as bit strings. Then

```math
\begin{gathered} s_*=\lVert D\rVert_2,\\[7pt] 0.0022034742923574319242\\[7pt]
{}\lt s_*\lt 0.0022034742923574319243 . \end{gathered}
```

In particular the seven existing inputs all attain more than **99.3%** of the best worst-pair separation, including the two controls. Maximizing separation is a different objective from minimizing the solution error.

**Proof.** Denote the displayed endpoints by $\ell,u$, let $T=D^\top D$ and let $v$ be the normalized integer vector $h$ in the last block. For any unit input, the minimum over pairs is at most its response under $D$. Direct rational tests give $u^2I-T\succ0$ and $\lVert Cv\rVert_2>\ell$ for every pair difference $C$. This already brackets the optimum. To establish equality with the operator norm, it remains to check that an exact maximizing direction of $D$ also separates the other 119 pairs.

Let $J$ reverse the nodes and $P=(I+J)/2$. The tests give $D=D^\top$, $JDJ=-D$ and $Pv=v$. Thus $T=D^2$ preserves the even and odd subspaces of $J$, and $D$ interchanges them. The top eigenvalue $\lambda=\lVert D\rVert_2^2>0$ occurs on the even subspace. Indeed, if a top eigenvector is odd, applying $D$ gives a nonzero even eigenvector of $T$ at the same eigenvalue.

On the even subspace the trace is less than $1.01\ell^2$. Since $\lambda>\ell^2$ and $T$ is positive semidefinite, each remaining even eigenvalue is below $0.01\ell^2$. Choose an even unit top eigenvector $w$ with $w^\top v\ge0$. Expanding $v$ in this eigenbasis yields

```math
\begin{gathered} 0.99\ell^2(1-(w^\top v)^2)\\[7pt]
\le\lambda-v^\top T v\\[7pt] \lt u^2-\ell^2\lt 10^{-19}\ell^2 . \end{gathered}
```

Consequently $\lVert w-v\rVert_2^2=2(1-w^\top v)$, which is at most $2(1-(w^\top v)^2)$, and $\lVert w-v\rVert_2<2\cdot10^{-9}$. All other pairs satisfy $\lVert Cv\rVert_2>0.004$ and $\lVert C\rVert_F<8$. By the triangle inequality their responses at $w$ exceed $0.004-8(2\cdot10^{-9})>u$. Thus the minimizing pair at $w$ is exactly the one defining $D$, which proves the claim.

**Verification scope.** A numerical eigensolve suggested the even input after symmetrization and rounding. The certificate uses only integers and rational matrix operations. The proof above uses the finite-dimensional spectral theorem. This mesh-specific proposition and its arithmetic checks have not been formalized in Lean. Neither the worst pair nor the noise margin is asserted to persist under refinement, different transfer rules or other norms.

```python
# An integer approximation to a symmetric probe, in increasing node order.
h = s.Matrix([3503243827, 5669463383, 6162049560, 5935252792,
              6162049560, 5669463383, 3503243827])
lower = Q(22034742923574319242, 10**22)
upper = lower + Q(1, 10**22)
D = operators["0010"] - operators["1000"]
positive(upper**2*s.eye(7) - D.T*D)
diffs = [K-J for K, J in combinations(operators.values(), 2)]
assert len(diffs) == 120
for C in diffs:
    u = C*h
    assert u.dot(u) > lower**2*h.dot(h)
assert Q(2189, 10**6) > Q(993, 1000)*upper
I = s.eye(7)
J = I[::-1, :]
P = (I+J)/2
T = D.T*D
assert D == D.T and J*D*J == -D and P*h == h
assert (P*T).trace() < Q(101, 100)*lower**2
assert upper**2 - lower**2 < Q(1, 10**19)*lower**2
assert diffs.count(D) == 1
for C in diffs:
    if C != D:
        u = C*h
        assert u.dot(u) > Q(4, 1000)**2*h.dot(h)
        assert (C.T*C).trace() < 64
assert Q(4, 1000) - 8*Q(2, 10**9) > upper
print("All 120 pairs checked")
```

## Under mesh refinement

**Proposition.** Keep the binary quadrant family, three homogeneous outer edges, uniform left mesh and unweighted nodal norms above. Let $N=2m\ge2$ be the number of cells on a side. With one nonzero displacement and a full reaction, even the best possible worst-pair separation satisfies

```math
s_{*,N}<\frac{3}{10N}.
```

Thus a noise allowance of $0.001\lVert x\rVert_2$ cannot guarantee identification for every material for any even $N\ge150$. This sufficient cutoff need not be the first failure. The bound concerns integrated nodal forces and raw displacement coordinates. A mass-scaled traction or a different input norm changes the question.

**Proof.** It suffices to compare `0000` with `1010`, whose far half is entirely high. Any fixed contribution from the right cancels. Denote the two left Schur matrices by $S_0,S_1$. The following discrete calculation uses [sine separation](https://www.math.umd.edu/~petersd/464/html/LaplaceD.html) and the [Dirichlet difference matrix](https://www.math.purdue.edu/~zhan1966/teaching/598/Opt_notes.pdf#page=148).

In the transverse direction use the orthonormal sine modes proportional to $\sin(k\pi j/N)$, $1\le k<N$. For a given mode write $\mu=2-2\cos(k\pi/N)$ and $2\cosh\theta=2+\mu$. The [cell assembly](../Experiments/ReactionBounds/study.py) counts each interior edge twice with weight one half and each end edge once. Hence the unit-coefficient energy of a strip of width $m$ on this mode, with column amplitudes $r_i$, is

```math
\sum_{i=0}^{m-1}\left[(r_{i+1}-r_i)^2+
\frac{\mu}{2}(r_i^2+r_{i+1}^2)\right].
```

Orthogonality removes the cross terms between modes. The interior equations give $r_{i+1}+r_{i-1}=2\cosh(\theta)r_i$. Thus $r_i=\alpha_{m-i}r_0+\alpha_i r_m$ with $\alpha_j=\sinh(j\theta)/\sinh(m\theta)$. Substitution into the left reaction $\cosh(\theta)r_0-r_1$ and its reflection gives the two-end matrix

```math
\begin{gathered} \begin{pmatrix}c&-p\\-p&c\end{pmatrix},\\[7pt]
c=\sinh\theta\coth(m\theta),\\[7pt]
p=\frac{\sinh\theta}{\sinh(m\theta)}. \end{gathered}
```

With far coefficient $a$ and near coefficient $b=1/2$, the middle stiffness is $(a+b)c$ and the coupling to the trace is $-bp$. Eliminating the middle gives $bc-b^2p^2/((a+b)c)$. Subtract the value for $a=b$ from the value for $a=2$ to obtain the eigenvalue of $S_1-S_0$,

```math
\frac{3}{20}\frac{p^2}{c}
=\frac{3}{10}\frac{\sinh\theta}{\sinh(N\theta)}
<\frac{3}{10N}.
```

The last step follows from strict convexity of the hyperbolic sine on positive arguments. Every eigenvalue is positive. The norm of this pair difference bounds the minimum separation for every unit input. At the stated cutoff the midpoint of these two responses lies within both permitted noise balls. This proves the impossibility claim without assuming the closest pair remains unchanged.

**Exact cross-check outside Lean.** Continue after the preceding blocks. The recurrence for `curr` has modal value $\sinh(N\theta)/\sinh\theta$. As a second check, evaluate the extra far-half energy $W$ on the original harmonic lift. Its middle amplitude is $p/(2c)$ for a unit trace, so the extra energy is $(2-b)c(p/(2c))^2$. This predicts $S_1-S_0=(2/5)W$. Both identities are checked directly on the assembled matrices. The general result rests on the derivation above.

```python
# Multiple grids, independent of the supplied right stiffness.
for n in (2, 4, 6, 8, 10, 12):
    m = n//2
    K0, S0, Z = block(n, True, lambda i, j: Q(1, 2))
    K1, S1, _ = block(n, True, lambda i, j: Q(2) if i < m else Q(1, 2))
    W = Z.T*(K1-K0)*Z
    R = s.eye(n-1)
    H = 4*R
    for j in range(n-2):
        H[j, j+1] = H[j+1, j] = -1
    prev, curr = s.zeros(n-1), R
    for k in range(1, n):
        prev, curr = curr, H*curr-prev
    assert W*curr == Q(3, 4)*R
    positive(Q(3, 4*n)*R-W)
    assert S1-S0 == Q(2, 5)*W
    positive(S1-S0)
    positive(W-(S1-S0))
    print(n, "verified")
```
