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


def momentum(B, A, f, q, n):
    """Fixed reference solve, symmetric initialization. Assert the bound at every step."""
    S = B.inv()
    a = S*f
    x = a/q
    p = -x
    r = (q-1)/(q+1)
    alpha = 4/(q+1)**2
    width = (1-1/q**2)*f.dot(a)
    xs = [x]
    for _ in range(n):
        z = A*x
        p, x = x, x + r**2*(x-p) + alpha*S*(f-z)
        xs.append(x)
    # Reference evaluation is deliberately outside the query loop.
    y = A.inv()*f
    for i, v in enumerate(xs):
        assert (v-y).dot(A*(v-y)) <= r**(2*i+1)*width
    return xs


def weighted_momentum():
    # Congruence by an integer shear gives a nondiagonal reference.
    M = s.Matrix([[1, 1, -2], [0, 1, 3], [0, 0, 1]])
    B = M.T*M
    f = M.T*s.Matrix([2, -1, 1])
    for q in [s.Rational(5, 4), s.Integer(2), s.Integer(9)]:
        for A in [B, q**2*B, M.T*s.diag(1, q, q**2)*M]:
            xs = momentum(B, A, f, q, 10)
            if A == B or A == q**2*B:
                r = (q-1)/(q+1)
                y = A.inv()*f
                for i, v in enumerate(xs):
                    assert (v-y).dot(A*(v-y)) == 6*r**(2*i+1)*(1-1/q**2)
    # Starting with equal iterates at the same current value breaks the sharp bound.
    z = s.Rational(1, 2)
    wrong = z+s.Rational(4, 9)*(1-4*z)
    assert 4*(wrong-s.Rational(1, 4))**2 == s.Rational(49, 324) > s.Rational(1, 36)
    print("Momentum checked for nine rational systems and ten steps. Both scalar endpoints are sharp.")


def chain(n):
    """Ordered extremal pair from GameLift. Dedicated extra coordinate for energy."""
    # A single unresolved active direction, then one spare and n passive directions.
    G, H = s.diag(s.Rational(3, 2), *([1]*(n+1))), s.diag(3, 4, *([1]*n))
    for i in reversed(range(n)):
        if i == 0:
            m, h = 2, s.Rational(1, 2)
        else:
            m, h = s.Rational(9, 4), s.Rational(1, 3)
        v = s.zeros(G.rows+1, 1)
        v[0], v[1] = 1, h
        G, H = [s.diag(0, A)+m*v*v.T for A in (G, H)]
    return G, H


def repeated():
    """Exact sharpness on one path of the center strategy, at q=2."""
    for n in range(1, 7):
        G, H = chain(n)
        I = s.eye(2*n+2)
        f, spare = I[:, 0], I[:, n+1]
        # Rational semidefinite elimination, explicitly requiring zero rows at zero pivots.
        for gap in [G-I, H-G, 4*I-H]:
            assert gap == gap.T
            while gap.rows:
                p = gap[0, 0]
                assert p >= 0
                if p == 0:
                    assert gap[:, 0] == s.zeros(gap.rows, 1)
                    gap = gap[1:, 1:]
                else:
                    gap = gap[1:, 1:] - gap[1:, 0]*gap[0, 1:]/p
        target = s.Rational(3, 4*9**n)
        assert f.dot((G.inv()-H.inv())*f) == target
        L, U = I, 4*I
        for i in range(n+1):
            a, b = L.inv()*f, U.inv()*f
            assert f.dot(a-b) == s.Rational(3, 4*9**i)
            c = (a+2*b)/3
            if i < n:
                assert G*c == H*c
                L, U = update(L, U, c, G*c)
        # For the fixed pair the spare direction has energies 1 and 4.
        # The matching completion at this center uses z = sqrt(target/6) * spare.
        assert G*spare == spare and H*spare == 4*spare
        a, b = G.inv()*f, H.inv()*f
        assert (a+2*b)/3 == c
        z = s.sqrt(target/6)*spare
        y = (2*a+b)/3+z
        v = b-z
        p = (H-G)*v
        assert v.dot(p) > 0
        A = G+p*p.T/v.dot(p)
        assert A*y == f and (c-y).dot(A*(c-y)) == target/3
    print("Six exact chains attain the width and squared energy bounds at q=2.")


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
    repeated()
    weighted_momentum()
    sharpness()
