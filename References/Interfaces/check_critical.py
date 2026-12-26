"""Exact independent stress tests for real, energy-normalized joint designs.

Run with python -B References/Interfaces/check_critical.py. Only the standard library is used.
No repository imports, files, tolerances, fitting, plot samples or floating point.
The tests examine examples. They do not replace the proofs in Lean.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from random import Random

C = Counter()
rng = Random(812934)


def dot(a, b):
    return sum(i*j for i, j in zip(a, b, strict=True))


def outer(v):
    return [[i*j for j in v] for i in v]


def gram(blocks, coeff):
    n = len(blocks[0])
    return [[sum(c*a[i][j] for a, c in zip(blocks, coeff, strict=True))
             for j in range(n)] for i in range(n)]


def definiteness(a, shift):
    # Return 1 for positive definite, 0 for singular PSD and -1 otherwise.
    a = [[v - (shift if i == j else 0) for j, v in enumerate(row)]
         for i, row in enumerate(a)]
    flag = 1
    while a:
        p = a[0][0]
        if p < 0 or (not p and any(a[0])):
            return -1
        if not p:
            flag = 0
            a = [row[1:] for row in a[1:]]
        else:
            a = [[x - row[0]*y/p for x, y in zip(row[1:], a[0][1:])]
                 for row in a[1:]]
    return flag


def invtrace(a):
    n = len(a)
    b = [row + [F(i == j) for j in range(n)] for i, row in enumerate(a)]
    for j in range(n):
        p = b[j][j]
        if not p:
            return None  # input is PSD
        assert p > 0
        b[j] = [x/p for x in b[j]]
        for i in range(n):
            if i != j:
                b[i] = [x - b[i][j]*y for x, y in zip(b[i], b[j])]
    assert all(b[i][j] == (i == j) for i in range(n) for j in range(n))
    return sum(b[i][i+n] for i in range(n))


def damaged(s, blocks):
    t = sum(sum(row[i] for i, row in enumerate(b)) for b in blocks)
    return [gram(blocks, [(1 - F(i == j)/v)/t for i in range(len(blocks))])
            for j, v in enumerate(s)]


def test_lines(lines, n, s, count):
    # Raw probes are arbitrary signed vectors, with a common energy scaling.
    # Check each support against the actual matrices, without estimating any
    # eigenvalue. If beta < 0 a violation requires Q_j > (d+(g-G)/beta) I
    # for every j. Strict definiteness uses exact Schur complements.
    for _ in range(count):
        blocks = [outer([F(rng.randrange(-4, 5)) for _ in range(n)]) for _ in s]
        if not any(any(any(row) for row in b) for b in blocks):
            continue
        qs = damaged(s, blocks)
        vals = [invtrace(a) for a in qs]
        if None in vals:
            C["singular designs"] += 1
            continue
        g = n*n/max(vals)
        for d, G, beta in lines:
            assert beta <= 0
            if beta == 0:
                assert g <= G
            else:
                critical = d+(g-G)/beta
                assert any(definiteness(a, critical) < 1 for a in qs)
            C["support checks against arbitrary full-rank designs"] += 1


def profile(ell, h):
    n = int(sum(ell))
    s = [l*(1+1/z) for l, z in zip(ell, h, strict=True)]
    q = 1+1/max(h)
    assert min(s) >= 1 and sum(ell) == n
    assert ell == [min(F(1), z/q) for z in s]
    return n, s


def verify(ell, h, physical=None, count=0):
    # Recover the entire admissible interval of mu from directional tests.
    # The scalar cut test is evaluated separately below.
    ell, h = list(map(F, ell)), list(map(F, h))
    n, s = profile(ell, h)
    ix = range(len(h))
    lines, cuts, scores = [], {}, []
    ceiling = 1/dot(ell, [1+z for z in h])
    for k in sorted(set(h)):
        ratio = 1+1/k
        d = 1/dot(ell, [max(1+z, ratio*z) for z in h])
        y = ratio*d
        x = [max(d*(1+z), y*z) for z in h]
        assert dot(ell, x) == 1 and d <= ceiling
        active = [i for i in ix if y*h[i] == x[i]]
        free = [i for i in ix if x[i] > d*(1+h[i])]
        tied = [i for i in active if i not in free]
        assert tied and len(tied) == h.count(k)

        def derivative(J):
            return ((1/y**2+sum(ell[i]*h[i]/x[i]**2 for i in J))
                    / sum(ell[i]*h[i] for i in J))
        lo = max(1/min(x)**2, derivative(active))
        hi = derivative(free) if free else None
        threshold = ratio/(1+min(h))
        score = sum(l*(threshold**2*z-1/z) for l, z in zip(ell, h) if z > k)
        if scores:
            assert score < scores[-1]
        scores.append(score)
        if hi is None:
            assert d == ceiling and k == max(h) and score == 0
            C["endpoints with slope rays"] += 1
            values = (lo, lo+1)
        else:
            assert k < max(h) and d < ceiling
            assert (lo < hi) == (score < 1)
            assert (lo == hi) == (score == 1)
            if hi < lo:
                C["false threshold candidates"] += 1
                continue
            if hi == lo:
                C["exact equalities with unique price"] += 1
            else:
                C["interior corners"] += 1
                cuts[k] = d
            values = (lo, hi)
        L = sum(a/b for a, b in zip(ell, x)) + 1/y
        G = n*n/L
        if physical:
            assert all(dot(v, v) == 1 for v in physical)
            bs = [gram([outer(v)], [a*b]) for a, b, v in zip(ell, x, physical, strict=True)]
            qs = damaged(s, bs)
            assert min(definiteness(a, d) for a in qs) == 0
            assert max(invtrace(a) for a in qs) == L
            C["matrix-level exact constructions"] += 1
        for mu in values:
            gamma = [F(0)] * len(h)
            for i in free:
                gamma[i] = mu*y**2*h[i]-1/h[i]
            share = (1-dot(ell, gamma))/sum(ell[i] for i in tied)
            for i in tied:
                gamma[i] = share
            assert dot(ell, gamma) == 1 and min(gamma) >= 0
            lam = [mu - (1+gamma[i]*h[i])/x[i]**2 for i in ix]
            assert min(lam) >= 0 and all(lam[i] == 0 for i in free)
            B = sum(ell[i]*lam[i]*(1+h[i]) for i in ix)
            assert d*B+L == mu
            beta = -(n*n)*B/L**2
            lines.append((d, G, beta))
            assert (G-d*beta)*L**2/n**2 == mu
        assert (lines[-1][2] != lines[-2][2]) == (values[0] != values[1])
    assert sorted(cuts.values()) == list(cuts.values())
    assert len(set(cuts.values())) == len(cuts) <= n-1
    assert all(g <= G+beta*(e-d) for (d, G, beta), (e, g, _) in product(lines, repeat=2))
    test_lines(lines, n, s, count)
    C["profiles"] += 1
    return cuts, lines


def axis(n, j):
    return [F(i == j) for i in range(n)]


def cases():
    # Two distinct lines at one optimum, then equality and failed tests.
    pair = [axis(2, j) for j in range(2)]
    cuts, lines = verify([1, 1], [2, 3], pair, 50)
    assert cuts == {2: F(2, 15)}
    assert lines[0] == (F(2, 15), F(24, 55), F(0))
    assert lines[1][2] == -F(84, 121)
    cuts, lines = verify([1, 1], [F(3, 2), 3], pair, 50)
    assert not cuts and lines[0] == lines[1] == (F(2, 15), F(4, 9), F(0))
    cuts, lines = verify([1, 1], [1, 3], pair, 50)
    assert not cuts and lines[0][0] == F(1, 6)
    # The naive threshold allocation at d=1/8 is strictly inferior here.
    gain = lambda a: 4/(1/a + 1/(1-a) + max(1/a, 3/(1-a)))
    assert gain(F(1, 3)) > gain(F(1, 4))
    # Two equal minimal values produce just one interior level.
    cuts, _ = verify([1]*3, [9, 9, 10], [axis(3, j) for j in range(3)], 40)
    assert len(cuts) == 1
    # Complete loss on a redundant tail spanning several nonparallel directions.
    v = [axis(3, j) for j in range(3)] + [[0, F(3, 5), F(4, 5)], [0, F(-4, 5), F(3, 5)]]
    cuts, _ = verify([1]+[F(1, 2)]*4, [F(9, 10)]+[1]*4, v, 60)
    assert len(cuts) == 1
    # Complete loss in a square design kills the positive-gain domain.
    a, _ = damaged([1, 2], [outer(v) for v in pair])
    assert invtrace(a) is None and definiteness(a, F(0)) == 0
    for n in range(1, 17):
        h = [F(4*n+i) for i in range(n)]
        cuts, _ = verify([1]*n, h)
        assert len(cuts) == n-1
        for i, z in enumerate(h[:-1]):
            assert 1/cuts[z] == F(n*(9*n+1), 2)+F((n-i)*(n-i-1), 2*(4*n+i))
        for p in (1, 2, 4, 21):
            H = F(1, p)
            delta = F(1, n*p*(4*n*p+1))
            h = [H-delta*(n-1-i) for i in range(n-1)]+[H]*p
            ell = [F(1)]*(n-1)+[H]*p
            physical = [axis(n, min(i, n-1)) for i in range(n+p-1)] if n <= 4 and p <= 4 else None
            cuts, _ = verify(ell, h, physical, 8 if physical else 0)
            assert len(cuts) == n-1
            for j in range(1, n):
                z = H-j*delta
                assert 1/cuts[z] == n*(1+H) - delta*n*(n-1)/2 + delta*j*(j+1)/(2*z)
    for _ in range(70):
        n = rng.randint(2, 9)
        verify([1]*n, [F(rng.randint(1, 18), rng.randint(1, 6)) for i in range(n)])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    cases()
    print("Exact checks passed.")
    for name, total in sorted(C.items()):
        print(f"{total:5d}  {name}")
