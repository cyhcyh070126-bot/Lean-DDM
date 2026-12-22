"""Independent exact check of the four-piece family's stiffness polynomial."""
import sympy as sp


def main():
    if not __debug__:
        raise SystemExit("Assertions are required")
    k, s = sp.symbols("k s")
    # Incidence of eight springs after fixing the two outer nodes.
    incidence = sp.zeros(8, 7)
    for i in range(7):
        incidence[i, i] = 1
        incidence[i+1, i] = -1
    v = sp.Matrix([0, 1, 0, -2, 0, 1, 0])
    K = 2 * incidence.T * incidence + k * v * v.T
    chi = K.charpoly(s).as_expr()
    assert sp.degree(chi, k) == 1
    assert sp.expand(sp.diff(chi, k) + 2*(s-4)**2*(s**2-8*s+8)*(3*s**2-24*s+8)) == 0
    cap = 4 - sp.sqrt(sp.Rational(40, 3))
    assert sp.simplify(chi.subs(s, cap) - 1024*sp.sqrt(30)/81) == 0
    # Exact inertia checks at the reported rational bracket for k = 1.
    lower = sp.Rational(11740698719131, 35184372088832)
    upper = sp.Rational(46962794876525, 140737488355328)
    M = K.subs(k, 1)
    assert 0 < lower < upper < cap
    B = M - lower * sp.eye(7)
    assert all(B[:n, :n].det() > 0 for n in range(1, 8))
    assert (M - upper * sp.eye(7)).det() < 0
    print("Verified curvature coefficient and rational enclosure at unit stiffness")


if __name__ == "__main__":
    main()
