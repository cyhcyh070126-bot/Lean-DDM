"""Independent finite tests of interpolation and sharpness. Run with assertions enabled."""
from itertools import combinations
from random import Random

from study import np, s, update
from numpy import linalg as la


def psd(A):
    # All principal minors, not just the leading ones. For tiny exact matrices only.
    if A != A.T:
        return False
    return all(A.extract(ids, ids).det() >= 0
               for k in range(1, A.rows + 1) for ids in combinations(range(A.rows), k))


def feasible(X, Y):
    # The two pivot conditions and the residual order condition in ReactionData.lean.
    low, high = s.eye(X.rows), 4*s.eye(X.rows)
    for k in range(X.cols):
        x, y = X[:, k], Y[:, k]
        for gap in (y-low*x, high*x-y):
            pivot = gap.dot(x)
            if pivot < 0 or (pivot == 0 and gap != s.zeros(X.rows, 1)):
                return False
        low, high = update(low, high, x, y)
        if not psd(high-low):
            return False
        assert low*X[:, :k+1] == high*X[:, :k+1] == Y[:, :k+1]
    return True


def gram(X, Y):
    # Bousselmi, Hendrickx and Glineur, Theorem 3.3, Eq. (3.3), mu=1 and L=4.
    return X.T*Y == Y.T*X and psd((Y-X).T*(4*X-Y))


def exact():
    rng = Random(48504)
    # Invalid zero pivot, positive pivots but impossible update, repeated queries,
    # a zero direction and a common response at both eigenvalue bounds.
    i, j = s.eye(2).columnspace()
    for x, y in [(i, i+j), (i, 2*i+2*j), (0*i, j),
                 (i.row_join(i), (2*i).row_join(3*i))]:
        assert not feasible(x, y) and not gram(x, y)
    assert feasible(s.eye(2), s.diag(1, 4)) and gram(s.eye(2), s.diag(1, 4))
    passes = 0
    count = 0
    for n in [2, 3, 4]:
        for k in [1, 2, 3]:
            for r in range(20):
                def mat(rows, cols):
                    return s.Matrix(rows, cols, lambda *_: rng.randrange(-2, 3))

                X, v = mat(n, k), mat(n, 1)
                if not v.dot(v):
                    v[0] = 1
                # Two attained eigenvalues. Alternate with arbitrary observations.
                A = s.eye(n) + 3*v*v.T/v.dot(v)
                y = A*X if r % 2 else mat(n, k)
                value = gram(X, y)
                assert value == feasible(X, y) == feasible(X[:, ::-1], y[:, ::-1])
                assert r % 2 == 0 or value
                passes += int(value)
                count += 1
    assert 0 < passes < count
    print(f"Gram vs. recursive feasibility, {count} exact data sets, {passes} accepted, both orders.")


def sharpness():
    # Independent binary64 reconstruction of both signs of the adverse completion.
    rng = np.random.default_rng(27423)
    worst = 0.
    count = 0
    for n in [1, 2, 3, 4, 8, 18]:
        for rank in range(1, n+1):
            for _ in range(10):
                M = rng.normal(size=(n, n))
                L = M.T@M + .5*np.eye(n)
                R = rng.normal(size=(rank, n))
                D = R.T@R
                U = L+D
                C = la.solve(la.cholesky(L), np.eye(n))
                lam, V = la.eigh(C@D@C.T)
                h = C.T@V[:, -1]
                q = np.sqrt(1+lam[-1])
                t = (q-1)/(q+1)
                f = rng.normal(size=n)
                a, b = la.solve(L, f), la.solve(U, f)
                x = ((1-t)*a+(1+t)*b)/2
                y0 = ((1+t)*a+(1-t)*b)/2
                bound = t*f@(a-b)
                alpha = (1-t*t)*(h@D@h)
                beta = 2*t*((1+t)*b-(1-t)*a)@D@h
                gamma = 4*t*t*(a@D@b)
                for sign in [-1, 1]:
                    z = h*((beta+sign*np.sqrt(beta**2+4*alpha*gamma))/(2*alpha))
                    y, p = y0+z, 2*t*b-(1-t)*z
                    v = D@p
                    # The exact zero-pivot case can leave roundoff. This cutoff
                    # applies only to this numerical diagnostic.
                    A = L if la.norm(v) <= 1e-11 else L + np.outer(v, v)/(p@v)
                    diff = abs((x-y)@A@(x-y)-bound)/(1+abs(bound))
                    residual = la.norm(A@y-f)/(1+la.norm(f))
                    outside = -min(la.eigvalsh(A-L)[0], la.eigvalsh(U-A)[0])/(1+la.norm(U))
                    assert max(diff, residual, outside) < 1e-9
                    worst = max(worst, diff, residual, outside)
                    count += 1
    assert count == 720
    print(f"Tested {count} completions. Largest scaled discrepancy {worst:.3g}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required.")
    exact()
    sharpness()
