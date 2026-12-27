"""Relative norm guarantees for three independent local reaction errors.

The middle component transmits opposite forces to two trace degrees of freedom.
The terminal uncertainty sets have radius one. Use the terminal radius to
normalize arbitrary positive common scales. All costs count exact local reads.
"""
from itertools import product
from math import hypot, sqrt


def prices(h, D):
    """Squared minimax relative errors at zero, one, two and three reads."""
    if not (h > 0 and D >= 0):
        raise ValueError((h, D))
    c = h+1
    ends = D*D/(D*D+h*h)
    if h*(1+D) <= D*D:
        initial = ends
    elif (1+D)**2 <= c*D:
        initial = (1+D)**2/(c*c+(1+D)**2)
    else:
        initial = (2*D*D+2*D+1)/(c+D)**2
    u = min(h, D)
    size = lambda x: x*x+(1+x)**2
    A, B, p = size(h), size(u), h*(1+u)+c*u
    terminal = 2*B/(A+B+hypot(A-B, 2*p))
    one = min(1/c**2, terminal)
    fixed = min(ends, 1/(c*c+h*h))
    adaptive = min(ends, 1/(c*c-h+h*hypot(c, 1)))
    return initial, one, fixed, adaptive, 0.


def section_table():
    """Rows in the exported columns are errors, not squared errors."""
    forD = (0., .025, .06, .1, .25, .5, 1., 2., 4.)
    data = []
    for j in range(241):
        h = 2**((j-120)/24)
        for D in forD:
            t0, t1, tf, ta, t3 = prices(h, D)
            c = 1+h
            assert 1+1e-13 >= t0 >= t1-1e-13 and t1+1e-13 >= tf >= ta-1e-13 >= -1e-12
            data.append([h, D, *(sqrt(x) for x in (t0, t1, tf, ta, t3)),
                         sqrt(h/(c+hypot(c, 1))), sqrt(h/(2*c))])
    return ["load_margin", "shared_radius", "no_read", "one_read", "fixed_pair",
            "adaptive_pair", "three_reads", "gain_onset", "fixed_switch"], data


def free(q, radius, t):
    return (1-t)*(radius**2-t*q*q)-max(0, t*q-radius)**2


def paid(q, radius, t):
    return -t*max(0, q-radius)**2


def uniform_price(q, radii, t, subset):
    """Exact active-piece formula. Infinity means all radii are observed."""
    if not (0 <= t < 1 and len(q) == len(radii) and min(*q, *radii) >= 0):
        raise ValueError((q, radii, t))
    C = sum((1-t)*x*x for i, x in enumerate(radii) if i not in subset)
    D = sum((1-t)*t*y*y for i, y in enumerate(q) if i not in subset)
    if C == 0:
        return float("inf")
    terms = [(t if i in subset else 1., y if i in subset else t*y, x)
             for i, (y, x) in enumerate(zip(q, radii))]
    cuts = sorted({0., float("inf")} | {b/r for _, b, r in terms if r > 0})
    for left, right in zip(cuts, cuts[1:]):
        mid = (left+right)*.5 if right < float("inf") else left+1
        active = [(w, b, r) for w, b, r in terms if b > mid*r]
        A = C - sum(w*r*r for w, b, r in active)
        B = sum(w*b*r for w, b, r in active)
        N = D + sum(w*b*b for w, b, r in active)
        disc = B**2+A*N
        if disc < -1e-11*max(1., B**2, abs(A*N)):
            continue
        rate = 0. if N == 0 else N/(B+sqrt(max(disc, 0.)))
        if left-1e-12 <= rate <= right+1e-12:
            slack = sum((paid if i in subset else free)(y, rate*x, t)
                        for i, (y, x) in enumerate(zip(q, radii)))
            if abs(slack) < 5e-12*max(1., D, C*rate**2):
                return rate
    raise ArithmeticError("Root outside all pieces")


BLOCKS = ((4., 3.), (0., 2.), (3., .9), (1., .7), (1.5, 1.1), (.01, .45))


def block_table():
    from itertools import combinations
    q, radii = zip(*BLOCKS)
    rows = []
    for j in range(1, 100):
        e = j/100
        for k in range(len(BLOCKS)):
            scale, S = max((uniform_price(q, radii, e**2, A), A)
                           for A in combinations(range(len(q)), k))
            by_size = sorted(range(len(q)), key=lambda i: -radii[i])[:k]
            ref = uniform_price(q, radii, e**2, by_size)
            rank = sorted(range(len(q)), key=lambda i:
                          paid(q[i], scale*radii[i], e**2)-free(q[i], scale*radii[i], e**2))
            best = uniform_price(q, radii, e**2, rank[:k])
            assert abs(scale-best) <= 2e-11*max(1., scale)
            rows.append([e, k, scale, ref, sum(1 << i for i in S)])
    return ["relative_tolerance", "reads", "maximum_scale", "by_radius", "query_mask"], rows
