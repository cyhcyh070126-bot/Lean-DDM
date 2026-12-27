"""Independent checks by disks in the returned-force plane.

The program below does not use the axial formulas or the analytic optimizers
to solve a finite game. Each hidden scalar ranges over its two endpoints.
Known replies may be interior. A finite decision tree is evaluated by
backward induction, with all choices of the next component available.
"""
from itertools import combinations, product
from math import sqrt
import read_cost


def disk_price(points):
    """Smallest relative radius squared for nonzero vectors in a half-plane.

    For a given t the permitted estimates are disks about each point z
    with radius sqrt(t)*|z|. Enumerate two-disk tangencies and the common
    boundary of three disks, also allowing the singleton case. For a triple,
    inversion gives a Euclidean circumcenter c with estimate (1-t)*c.
    """
    S = tuple(dict.fromkeys(points))
    assert min(map(abs, S)) > 0
    if len(S) == 1:
        return 0.
    value = 1.
    for z, w in combinations(S, 2):
        center = (abs(w)*z+abs(z)*w)/(abs(z)+abs(w))
        value = min(value, max(abs(center-x)/abs(x) for x in S))
    for z, w, y in combinations(S, 3):
        a, b = w-z, y-z
        cross = a.real*b.imag-a.imag*b.real
        if abs(cross) < 1e-12*abs(a)*abs(b):
            continue
        c = z + .5j*(abs(b)**2*a-abs(a)**2*b)/cross
        if abs(c) < 1e-14:
            continue
        center = (1-(abs(c-z)/abs(c))**2)*c
        value = min(value, max(abs(center-x)/abs(x) for x in S))
    return value**2


def finite_game(h, D):
    """All three first choices and both possible continuations."""
    radii = D, 1., 1.
    special = min(h/(1+2*h), D)
    probes = (sorted({-D, D, 0., special, -special, min(D, h), -min(D, h),
                      -.625*D, .625*D}), (-1., -.5, 0., .5, 1.), (-1., -.5, 0., .5, 1.))

    def leaf(observed):
        cases = [(observed[i],) if i in observed else (-r, r)
                 for i, r in enumerate(radii)]
        return disk_price(complex(1+h+u+v, 1+h-u+w) for u, v, w in product(*cases))

    first, fixed, adapted = [], [], []
    for i in range(3):
        j, k = [l for l in range(3) if i != l]
        first.append(max(leaf({i:z}) for z in probes[i]))
        matrix = [[max(leaf({i:z, a:y}) for y in probes[a]) for a in [j, k]] for z in probes[i]]
        fixed.append(min(max(v) for v in zip(*matrix)))
        adapted.append(max(min(v) for v in matrix))
    return leaf({}), min(first), min(fixed), min(adapted), leaf(dict(enumerate(radii)))


def raw_blocks(h, r, e, observe, alpha):
    """In each unknown interval test both endpoints and the center.

    On a line the best common estimate of the two endpoints is either the
    least-magnitude endpoint or the intersection of their loss parabolas.
    """
    total = 0.
    for i, (q, v) in enumerate(zip(h, r)):
        lo, hi = q-alpha*v, q+alpha*v
        if i in observe:
            total -= e*e*max(lo, 0.)**2
        else:
            total += min(max((x-z)**2-e*e*z*z for z in (lo, q, hi))
                         for x in (lo, hi, q, (lo+hi)*(1-e*e)/2))
    return total


def block_search(q, r, e, k):
    lo, hi = 0., 1.

    def val(a):
        return min(raw_blocks(q, r, e, S, a) for S in combinations(range(len(q)), k))

    while val(hi) <= 0:
        hi *= 2.
    for _ in range(55):
        m = (lo+hi)*.5
        if val(m) > 0:
            hi = m
        else:
            lo = m
    return (lo+hi)*.5


def check():
    errors = []
    for h in (1/32, .1, .225, .5, 1., 1.5, 2., 3., 3.5, 8., 19.):
        c = 1+h
        for D in (0., h, .1, .75, 1., 3., 5., 10., h/(1+2*h),
                  sqrt(h/(2*c)), sqrt(h/(c+sqrt(c*c+1)))):
            observed = finite_game(h, D)
            formula = read_cost.prices(h, D)
            gap = max(abs(x-y) for x, y in zip(observed, formula))
            assert gap < 8e-12, (h, D, formula, observed)
            errors.append(gap)
    print("Three-component games", len(errors), "largest absolute gap", max(errors))
    q, r = zip(*read_cost.BLOCKS)
    errors = []
    for e, k, exact, _, mask in read_cost.block_table()[1]:
        if round(e*100) not in (1, 10, 25, 33, 50, 65, 75, 80, 90, 99):
            continue
        ref = block_search(q, r, e, k)
        idx = [i for i in range(len(q)) if mask & (1 << i)]
        assert len(idx) == k
        assert abs(raw_blocks(q, r, e, idx, exact)) < 3e-11
        gap = abs(ref-exact)/max(1., abs(exact))
        assert gap < 3e-12, (ref, exact, gap)
        errors.append(gap)
    print("Block budgets", len(errors), "largest scaled gap", max(errors))


if __name__ == "__main__":
    check()
