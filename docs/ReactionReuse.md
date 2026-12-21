# Checking and correcting a trace with one reference solve

[Problem and data](../Experiments/ReactionBounds/README.md) · [Exact conditioning](../Supplements/Probes/README.md#exact-conditioning) · [Energy guarantee](../Supplements/Probes/README.md#the-minimax-displacement) · [Code for the table](#reproduction)

The nonmatching experiment uses a target reaction at a frozen displacement. Its corrected trace uses two updated endpoint systems. Can the same observation support a correction when only a fixed reference factorization is available?

For these seven trials, **one solve with the original lower stiffness after the measurement** gives both endpoint displacements. A solve for the prescribed load is shared across trials. The price is a larger prior interval. The test includes five supervised predictions and two controls without a network.

## The information supplied to the correction

Use the [same seven-dimensional interface and transpose transfer](../Experiments/ReactionBounds/study.py). Denote the original bounds by $L,U$ and the true stiffness by $A$. Set $q=5/3$. Rational symmetric elimination verifies $q^2L-U\succ0$ using the two **known** bounds. This choice was made for the present comparison after inspecting the bounds. The original study uses $q=2$. Here the admissible family is enlarged from $[L,U]$ to $[L,q^2L]$. The conclusions use only containment.

Compute $a=L^{-1}f$ once for the given load. At a proposed trace $x$ obtain one target response $z=Ax$, including the known right contribution. Write

```math
r=f-z,\qquad p=z-Lx,\qquad w=q^2Lx-z,\qquad
\eta=p^\top x,\qquad \beta=w^\top x.
```

The [conditioned endpoints](../Supplements/Probes/ReactionData.lean) for this enlarged prior are

```math
G=L+pp^\top/\eta,\qquad H=q^2L-ww^\top/\beta.
```

All seven trials have strictly positive pivots. In exact arithmetic a zero pivot with a zero column contributes zero. A zero pivot with a nonzero column makes the data inconsistent. The script below asserts the strict case. It has no rule for rounding noisy pivots.

## Reuse of the reference solve

Let $t=L^{-1}r$ be the one additional solve. The two inverse products needed for the changes in stiffness are already known.

```math
v=L^{-1}p=a-t-x,\qquad b=L^{-1}w=q^2x-a+t.
```

The rank-one inverse identity gives the following two corrections. See [Hager, SIAM Review 31 (1989), p. 221, Eq. (2)](https://people.clas.ufl.edu/hager/files/update-1.pdf#page=1).

```math
d=G^{-1}r=t-v\frac{p^\top t}{\eta+p^\top v},\qquad
e=H^{-1}r=\frac{1}{q^2}\left(t+b\frac{w^\top t}{q^2\beta-w^\top b}\right).
```

Multiplying by $G$ and $H$ respectively gives $Gd=He=r$. The first denominator is positive. For the second, $w\ne0$ and positive definiteness imply $H[b]=(w^\top b)(q^2\beta-w^\top b)/\beta>0$ with $w^\top b>0$.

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
    # These seven cases use the strict branch of each update.
    assert eta > 0 and beta > 0 and den > 0
    d = t - v*(p.dot(t)/(eta + p.dot(v)))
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
