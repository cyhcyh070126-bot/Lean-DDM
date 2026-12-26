"""Exact experiments for one attenuated vector in a trace-constrained fit.

The inputs s are sorted in decreasing order. Probe i loses 1/s[i] of
its squared amplitude with no renormalization of the other probes.
"""

from fractions import Fraction as F
from math import isqrt
from typing import NamedTuple


class Policy(NamedTuple):
    heads: int
    clipped: int
    costs: tuple
    level2: F
    gamma: tuple

    def score_interval(self, bits=100):
        """Enclose the proposed optimum, even for an irrational level."""
        n, p = len(self.costs), self.clipped
        b = sum(1 / c for c in self.costs[p:])
        if p == 0:
            val = n * n / (b * b * self.level2)
            return val, val
        num, den = self.level2.as_integer_ratio()
        exact = F(isqrt(num), isqrt(den))
        if exact * exact == self.level2:
            val = (n / (p + exact * b)) ** 2
            return val, val
        scale = 1 << bits
        root = isqrt((num << (2 * bits)) // den)
        lo = F(root, scale)
        hi = lo + F(1, scale)
        return (n / (p + hi * b)) ** 2, (n / (p + lo * b)) ** 2

    def masses(self):
        """Diagonal moment of the optimizer when it has rational entries."""
        if self.clipped:
            num, den = self.level2.as_integer_ratio()
            level = F(isqrt(num), isqrt(den))
            if level * level != self.level2:
                raise ValueError("Use score_interval for this irrational level")
            weights = tuple(max(F(1), level / c) for c in self.costs)
        else:
            weights = tuple(1 / c for c in self.costs)
        total = sum(weights)
        return tuple(w / total for w in weights)


def policy(n, s):
    """Find the tail average and the clipping index by exact comparisons."""
    s = tuple(map(F, s))
    if not (1 <= n <= len(s) and s[-1] >= 1 and all(x >= y for x, y in zip(s, s[1:]))):
        raise ValueError("Expected m >= n >= 1 and s[0] >= ... >= s[m-1] >= 1")
    if sum(s[n - 1 :]) == 1:
        raise ValueError("A complete erasure leaves fewer than n probes")
    k, tail = 0, sum(s)
    while (n - k) * s[k] > tail:
        tail -= s[k]
        k += 1
    c = tuple(v - 1 for v in s[:k]) + (tail / (n - k) - 1,) * (n - k)
    assert k < n and c[-1] > 0
    # The largest entry stays at unit weight when c[p]^2 >= a/b.
    # Dropping it subtracts c[p] from both sides of c[p]^2 b >= a.
    p, a, b = 0, 1 + sum(c), sum(1 / v for v in c)
    while c[p] ** 2 * b >= a:
        a -= c[p]
        b -= 1 / c[p]
        p += 1
    level2 = a / b
    assert all((v * v >= level2) == (i < p) for i, v in enumerate(c))
    gamma = tuple(max(F(0), level2 / v**2 - 1) for v in c)
    assert sum(u * v for u, v in zip(c, gamma)) == 1
    gamma += (gamma[-1],) * (len(s) - n)
    assert sum(g * v for g, v in zip(gamma, s)) - sum(gamma[:n]) == 1
    return Policy(k, p, c, level2, gamma)


def dyads(n, s, q, k):
    """Represent w_i w_i^T by its diagonal and a signed off-diagonal.

    The only possible off-diagonal is in the last two coordinates, with
    value sign * sqrt(rho). Its square is sufficient for all inverses.
    """

    def axis(i, energy):
        return tuple(energy if i == j else F(0) for j in range(n)), 0

    terms = [axis(i, q[i]) for i in range(k)]
    if k == n - 1:
        terms.extend(axis(k, q[k] * v / sum(s[k:])) for v in s[k:])
        return terms, F(0)
    if k != n - 2 or len(s) != k + 3:
        raise ValueError("The planar tail requires three probes")
    # After one horizontal probe, split the remaining diagonal (a,b)
    # into two rank-one matrices with opposite off-diagonal entries.
    b = q[-1]
    assert b == q[-2]
    e, f, h = (2 * b * v / sum(s[k:]) for v in s[k:])
    a = b - e
    x = a * (b - f) / e
    y = f - x
    assert x + y == f and a - x + b - y == h
    terms.extend([axis(k, e), ((F(0),) * k + (x, y), 1), ((F(0),) * k + (a - x, b - y), -1)])
    return terms, x * y


def check(n, s):
    """Compute every post-loss inverse trace directly from its small blocks."""
    s = tuple(map(F, s))
    if n < 2:
        raise ValueError("The explicit examples have dimension at least two")
    plan = policy(n, s)
    q = plan.masses()
    terms, rho = dyads(n, s, q, plan.heads)
    assert rho >= 0 and sum(q) == 1 and len(terms) == len(s)
    assert tuple(map(sum, zip(*(d for d, _ in terms)))) == q
    assert sum(sign for _, sign in terms) == 0
    t = sum(1 / v for v in q)
    scores, leverage, energy = [], [], []
    for v, (diag, sign) in zip(s, terms):
        assert min(diag) >= 0 and sum(diag) > 0
        assert sum(entry > 0 for entry in diag[:-2]) <= 1
        assert not any(diag[:-2]) or not any(diag[-2:])
        assert diag[-2] * diag[-1] == sign**2 * rho
        post = tuple(x - d / v for x, d in zip(q, diag))
        det = post[-2] * post[-1] - sign**2 * rho / v**2
        assert min(post) > 0 and det > 0
        inv_trace = sum(1 / x for x in post[:-2]) + sum(post[-2:]) / det
        scores.append(n * n / inv_trace)
        ell = sum(d / x for d, x in zip(diag, q))
        b = sum(d / x**2 for d, x in zip(diag, q))
        assert 0 <= ell <= 1 and ell < v
        assert inv_trace == t + b / (v - ell)
        leverage.append(ell)
        energy.append(b)
    assert sum(leverage) == n and sum(energy) == t
    optimum = min(scores)
    assert plan.score_interval() == (optimum, optimum)
    assert sum((1 + g) * b for g, b in zip(plan.gamma, energy)) == n * n / optimum
    assert all(g == 0 or u == optimum for g, u in zip(plan.gamma, scores))
    return plan.heads, plan.clipped, tuple(sum(d) for d, _ in terms), n * n / t, tuple(scores)


def series():
    """Two rational sweeps including both sides of every transition."""
    for j in range(108, 253):
        x = F(j, 84)
        yield 2, (x, F(9, 7), 1)
    for j in range(154, 253):
        x = F(j, 84)
        yield 4, (x, F(11, 6), F(22, 15), 1, 1)


def rows():
    for n, s in series():
        k, p, masses, base, post = check(n, s)
        yield n, s[0], k, p, masses, base, min(post), post


def damaged_spectrum(n, s, q, k):
    """Smallest eigenvalue and inverse trace score for each attenuated example."""
    terms, rho = dyads(n, s, q, k)
    assert sum(q) == 1 and min(q) > 0 and rho >= 0
    assert tuple(map(sum, zip(*(diag for diag, _ in terms)))) == q
    assert sum(sign for _, sign in terms) == 0
    gains, scores = [], []
    for v, (diag, sign) in zip(s, terms, strict=True):
        assert min(diag) >= 0 and sum(diag) > 0
        assert sum(a > 0 for a in diag[:-2]) <= 1
        assert not any(diag[:-2]) or not any(diag[-2:])
        assert diag[-2] * diag[-1] == sign**2 * rho
        post = tuple(x - d / v for x, d in zip(q, diag))
        u, w = post[-2:]
        det = u * w - sign**2 * rho / v**2
        rad = (u + w) ** 2 - 4 * det
        assert min(post) > 0 and det > 0 and rad >= 0
        root = F(isqrt(rad.numerator), isqrt(rad.denominator))
        assert root**2 == rad
        gains.append(min((*post[:-2], (u + w - root) / 2)))
        scores.append(n * n / (sum(1 / x for x in post[:-2]) + (u + w) / det))
    return sum(terms[0][0]), tuple(gains), min(scores)


def direction_rows():
    """Compare both objectives on the same planar and four-dimensional profiles."""
    for n, start, tail in ((2, 108, (F(9, 7), F(1))),
                           (4, 154, (F(11, 6), F(22, 15), F(1), F(1)))):
        for j in range(start, 589):
            x = F(j, 84)
            s = (x, *tail)
            plan = policy(n, s)
            # The common Parseval frame admits two different scalings.
            f = tuple(1 + 1 / c for c in plan.costs)
            d = 1 / sum(f)
            a = plan.masses()
            e = tuple(d * z for z in f)
            pa, ga, sa = damaged_spectrum(n, s, a, plan.heads)
            pe, ge, se = damaged_spectrum(n, s, e, plan.heads)
            assert plan.score_interval() == (sa, sa) and se <= sa
            assert min(ga) <= d and all(value == d for value in ge)
            assert (sa == se) == (min(ga) == d) == (a == e)
            yield n, x, pa, pe, ga, ge, sa, se


def frontier_rows():
    """Vary the first squared norm between the two optimizers."""
    for x in (F(3), F(5)):
        s = (x, F(9, 7), F(1))
        plan = policy(2, s)
        assert plan.heads == 1
        pa = plan.masses()[0]
        u, v = (1 + 1 / c for c in plan.costs)
        pe = u / (u + v)
        _, ga, sa = damaged_spectrum(2, s, (pa, 1 - pa), 1)
        base = min(ga)
        previous = None
        for j in range(169):
            t = F(j, 168)
            p = pa + (pe - pa) * t
            _, gains, score = damaged_spectrum(2, s, (p, 1 - p), 1)
            d = min(gains)
            if previous is not None:
                assert previous[0] < d and previous[1] > score
            previous = d, score
            yield x, t, p, *gains, d, score, 1 - score / sa, d / base - 1
        assert previous[0] == 1 / (u + v)


def main():
    data = list(rows())
    by_index = {(n, x): (k, p, g) for n, x, k, p, _, _, g, _ in data}
    assert by_index[2, F(16, 7)] == (0, 0, F(18, 25))
    assert by_index[2, F(17, 7)] == (1, 0, F(180, 247))
    assert by_index[2, F(19, 7)] == (1, 1, F(36, 49))
    assert by_index[4, F(23, 12)] == (2, 1, F(400, 529))
    assert all(g == F(36, 49) for n, x, _, _, _, _, g, _ in data if n == 2 and x >= F(19, 7))
    assert all(g == F(400, 529) for n, x, _, _, _, _, g, _ in data if n == 4 and x >= F(23, 12))
    k, p, _, _, post = check(4, (3, 2, F(9, 7), 1, 1))
    assert (k, p, min(post)) == (2, 2, F(36, 49))
    lo, hi = policy(3, (3, 2, 2)).score_interval()
    assert 0 < hi - lo < F(1, 2**95)
    pairs = list(direction_rows())
    assert len(pairs) == 916
    pa, pe, ga, ge, sa, se = next(r[2:] for r in pairs if r[:2] == (2, 3))
    assert (pa, pe, min(ga), min(ge)) == (F(3, 7), F(27, 59), F(2, 7), F(18, 59))
    assert min(ge) / min(ga) - 1 == F(4, 59) and 1 - se / sa == F(1, 295)
    frontier = list(frontier_rows())
    assert len(frontier) == 338
    assert frontier[168][-2:] == (F(1, 295), F(4, 59))
    assert frontier[-1][-2:] == (F(1, 981), F(3, 109))
    print(len(frontier), "points on the two design frontiers")
    print(len(pairs), "paired designs for two criteria")
    print(len(data), "designs,", sum(len(row[-1]) for row in data), "individual losses")
    print("Worst scores on the two plateaus:", by_index[2, 3][-1], by_index[4, 3][-1])
    print("Fully clipped head, individual scores:", *post)


if __name__ == "__main__":
    main()
