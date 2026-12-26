"""Cross-check the planar cost thresholds against an integer matrix grid.

Run with Python 3 and assertions enabled. No plotting data are read.
The counts refer to this deterministic grid, not to a probability law.
"""
from fractions import Fraction
from itertools import product


def gain_cutoff(k, w):
    """Smallest integer at least eight times the squared one-step threshold."""
    if k == 0 or w == 2:
        return 8 * (k + 4)
    t, g = Fraction(k, 4), Fraction(w, 2)

    def residual(r):
        return g * r * (2 + r)**3 - 4 * t * (2 + r + t)

    lo, hi = Fraction(0), Fraction(6)
    assert residual(lo) <= 0 <= residual(hi)
    for _ in range(110):
        r = (lo + hi) / 2
        if residual(r) < 0:
            lo = r
        else:
            hi = r
    lower = 8 * ((2 + 2*t/(2 + hi))**2 + g*lo**2)
    upper = 8 * ((2 + 2*t/(2 + lo))**2 + g*hi**2)

    def ceil(z):
        return -(-z.numerator // z.denominator)

    assert ceil(lower) == ceil(upper)
    return ceil(lower)


def test_step(a, b, h, d, k):
    """Return norm and spectral failure flags for T = (k I + 4 A)/(k+8)."""
    # The entries of 2 A in row order are a, b, h, d.
    x, y, z, u = k + 2*a, 2*b, 2*h, k + 2*d
    m = k + 8
    # Strict planar Schur test, scaled by m².
    det = x*u - y*z
    unstable = not (abs(det) < m*m and abs(x + u)*m < m*m + det)
    # Sylvester test on m²(I - TᵀT).
    p, q = m*m - x*x - z*z, m*m - y*y - u*u
    noncontracting = p <= 0 or p*q <= (x*y + z*u)**2
    return noncontracting, unstable


def scan():
    # k = 4t and w = 2g. All squared costs below have been multiplied by 8.
    cases = {}
    for k in (0, 1, 4, 8, 20):
        cases[k] = [(w, gain_cutoff(k, w), min(2*(k+4)**2, 2*(k+8)*(2+w)))
                    for w in (2, 7, 50)]
    matrices = gains = spectra = one_step_only = equal = comparisons = 0
    # The work constraint forces the two diagonal entries of 2 A to be at most 2.
    for a, d in product(range(-12, 3), repeat=2):
        for b, h in product(range(-12, 13), repeat=2):
            if 4*(2-a)*(2-d) < (b+h)**2:
                continue
            matrices += 1
            for k, thresholds in cases.items():
                gain, spectral = test_step(a, b, h, d, k)
                assert not spectral or gain
                gains += gain
                spectra += spectral
                one_step_only += gain and not spectral
                for w, norm_limit, spectral_limit in thresholds:
                    cost = 2*(a*a + h*h) + w*(b*b + d*d)
                    comparisons += 1
                    assert not spectral or cost >= spectral_limit, (a, b, h, d, k, w)
                    assert not gain or cost >= norm_limit, (a, b, h, d, k, w)
                    equal += spectral and cost == spectral_limit
    assert (matrices, comparisons) == (90413, 1356195)
    assert (gains, spectra, one_step_only, equal) == (342675, 276651, 66024, 18)
    print(f"{matrices:,} matrices, {comparisons:,} weighted comparisons, "
          f"{one_step_only:,} single-step failures with strict spectral stability.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    scan()
