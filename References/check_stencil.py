"""Cross-check the trace recurrence against two independently solved residual equations."""
from fractions import Fraction as Q


def solve(rhs):
    """Solve the tridiagonal Dirichlet system by exact forward and back substitution."""
    d = []
    y = []
    for r in rhs:
        pivot = 2 - 1 / d[-1] if d else Q(2)
        assert pivot > 0
        d.append(pivot)
        y.append((r + (y[-1] if y else 0)) / pivot)
    for i in range(len(y) - 2, -1, -1):
        y[i] += y[i + 1] / d[i]
    ext = [0] + y + [0]
    assert stencil(ext) == rhs
    return y


def stencil(e):
    return [2*e[j] - e[j - 1] - e[j + 1] for j in range(1, len(e) - 1)]


def matvec(cols, vector):
    """The two nonzero columns are the only ones needed after assembly."""
    return [sum(column[j] * vector[i] for i, column in cols.items()) for j in range(len(vector))]


def verify(measured=None):
    splits = cuts = columns = 0
    for L in range(3, 13):
        for b in range(1, L - 1):
            for a in range(b + 1, L):
                splits += 1
                alpha, beta = Q(L - a, L - b), Q(b, a)
                assert 0 < alpha * beta < 1
                cuts += a - b
                ops = {m: {} for m in range(b, a)}
                for i in range(1, L):
                    e = [int(j == i) for j in range(L + 1)]
                    f = stencil(e)
                    left, right = solve(f[:a-1]), solve(f[b:])
                    for m in range(b, a):
                        columns += 1
                        correction = left[:m] + right[m-b:]
                        assert len(correction) == L-1
                        t = [0] + [x - y for x, y in zip(e[1:-1], correction)] + [0]
                        for j in range(1, L):
                            expected = Q(j, a)*e[a] if j <= m else Q(L-j, L-b)*e[b]
                            assert t[j] == expected
                        if any(t):
                            ops[m][i] = t
                        assert (t[a], t[b]) == (alpha*e[b], beta*e[a])
                        assert (alpha*t[b], beta*t[a]) == (alpha*beta*e[a], alpha*beta*e[b])
                        if (L, a, b, m) == (5, 4, 1, 2):
                            assert t[1:-1] == [Q(e[4],4), Q(e[4],2), Q(e[1],2), Q(e[1],4)]
                for m, op in ops.items():
                    if measured is not None:
                        # Row sums of |T^2| from the two independently assembled nonzero columns.
                        squared = [matvec(op, v) for v in op.values()]
                        gains = [sum(map(abs, row)) for row in zip(*squared, strict=True)]
                        assert gains[a] == gains[b] == alpha * beta
                        measured[m,L,a,b] = max(gains[1:m+1]), max(gains[m+1:L]), gains[a]
                    # T^3 = (alpha*beta) T. All other columns vanish on the first step.
                    assert set(op) == {a, b}
                    for column in op.values():
                        third = matvec(op, matvec(op, column))
                        assert third == [alpha * beta * v for v in column]
                    if (L, a, b) == (6, 3, 1):
                        assert (alpha, beta, alpha*beta) == (Q(3,5), Q(1,3), Q(1,5))
    return splits, cuts, columns


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions")
    counts = verify()
    assert counts == (220, 715, 6578)
    print("Endpoint triples, ownership choices and matrix columns", counts)
