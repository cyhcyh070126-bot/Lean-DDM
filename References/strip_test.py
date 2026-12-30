"""Exact P1 assembly and a Dirichlet–Neumann iteration on eight triangles.

The global solve uses all six free nodes. Subdomain solves reconstruct both
fields for each common displacement. The modal formulas only enter the tests.
"""
import argparse
import csv
from fractions import Fraction as Q
import io
from pathlib import Path

HERE = Path(__file__).resolve().parent
POINTS = [(Q(x), Q(y)) for x in range(5) for y in range(2)]
NORMAL = ((0, 2, 1), (3, 1, 2), (2, 4, 3), (5, 3, 4))
REFLECTED = tuple(tuple(8 - 2 * (i // 2) + i % 2 for i in cell) for cell in NORMAL)
CELLS = (*NORMAL, *REFLECTED)
MODULI = (5, 5, 1, 1, 1, 1, 5, 5)
FREE = (2, 3, 4, 5, 6, 7)
TRACE = (4, 5)
STEPS = (Q(53, 202), Q(53, 149), Q(1, 2))
LAST = 12


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), Q(0))


def matvec(matrix, x):
    return tuple(dot(row, x) for row in matrix)


def norm2(x):
    return dot(x, x)


def add(a, b, scale=1):
    return tuple(x+scale*y for x, y in zip(a, b, strict=True))


def part(matrix, ii, jj):
    return tuple(tuple(matrix[i][j] for j in jj) for i in ii)


def solve(matrix, f):
    """Gauss–Jordan elimination in the rationals with an exact residual test."""
    n = len(f)
    a = [[Q(x) for x in row] + [Q(y)] for row, y in zip(matrix, f, strict=True)]
    assert all(len(row) == n+1 for row in a)
    for i in range(n):
        j = next(j for j in range(i, n) if a[j][i])
        a[i], a[j] = a[j], a[i]
        pivot = a[i][i]
        a[i] = [v/pivot for v in a[i]]
        for j in range(n):
            if j != i:
                a[j] = list(add(a[j], a[i], -a[j][i]))
    u = tuple(row[n] for row in a)
    assert matvec(matrix, u) == tuple(f)
    return u


def cell_form(cell, shear, points=POINTS):
    a, b, c = (points[j] for j in cell)
    twice_area = abs((b[0]-a[0])*(c[1]-a[1])-(c[0]-a[0])*(b[1]-a[1]))
    assert twice_area > 0
    # Solve the interpolation system once per basis function.
    v = tuple((1, *x) for x in (a, b, c))
    grads = [solve(v, tuple(int(i == j) for j in range(3)))[1:] for i in range(3)]
    return tuple(tuple(shear*twice_area*dot(x, y)/2 for y in grads) for x in grads)


def assemble(ids, points=POINTS, moduli=MODULI):
    k = [[Q(0)]*10 for _ in range(10)]
    for index in ids:
        cell = CELLS[index]
        ke = cell_form(cell, moduli[index], points)
        for i, row in zip(cell, ke, strict=True):
            for j, value in zip(cell, row, strict=True):
                k[i][j] += value
    assert matvec(k, (1,)*10) == (0,)*10
    assert all(k[i][j] == k[j][i] for i in range(10) for j in range(10))
    return k


def force():
    # Simpson's rule is exact for the quadratic traction times shape function.
    ys = (Q(0), Q(1, 2), Q(1))
    q = (Q(1, 6), Q(2, 3), Q(1, 6))
    f = tuple(dot(q, [2*(1-y)*b(y) for y in ys]) for b in (lambda y: 1-y, lambda y: y))
    assert f == (Q(2, 3), Q(1, 3))
    return f


def fixed(k, interior, x):
    u = solve(part(k, interior, interior),
              matvec(part(k, interior, TRACE), tuple(-v for v in x)))
    reaction = matvec(part(k, TRACE, interior+TRACE), u+x)
    return u, reaction


def tested():
    kn, kd, k = assemble(range(4)), assemble(range(4, 8)), assemble(range(8))
    assert k == [list(add(a, b)) for a, b in zip(kn, kd, strict=True)]
    f = force()
    zero = (Q(0), Q(0))
    reference = solve(part(k, FREE, FREE), zero+f+zero)
    assert reference[:2] == (Q(226, 2235), Q(221, 2235))
    assert reference[4:] == (Q(226, 447), Q(221, 447))
    target = reference[2:4]
    assert target == (Q(3, 5)+Q(3, 149), Q(3, 5)-Q(3, 149))
    for mode, left, right in (((1, 1), Q(5, 12), Q(5, 12)),
                              ((1, -1), Q(53, 36), Q(245, 36))):
        for subdomain, indices, value in ((kn, (2, 3), left), (kd, (6, 7), right)):
            reaction = fixed(subdomain, indices, mode)[1]
            assert reaction == tuple(value*t for t in mode)
    denominator = dot(target, fixed(kn, (2, 3), target)[1])
    a, b = Q(2), Q(298, 53)
    assert STEPS[:2] == (2/(a+b), 2/b)
    assert (b-a)/(a+b) == Q(48, 101)
    data = []
    for theta, side in [*((w, 'left') for w in STEPS), (Q(1, 2), 'right')]:
        left = side == 'left'
        odd = b if left else 1 + Q(53, 245)
        ii = (2, 3, 4, 5) if left else (6, 7, 4, 5)
        x = zero
        for n in range(LAST+1):
            ul, rl = fixed(kn, (2, 3), x)
            ur, rr = fixed(kd, (6, 7), x)
            state = ul+x+ur
            imbalance = add(add(rl, rr), f, -1)
            res = add(matvec(part(k, FREE, FREE), state), zero+f+zero, -1)
            assert res == zero+imbalance+zero
            e = add(x, target, -1)
            mean, alternating = sum(e)/2, (e[0]-e[1])/2
            assert mean == -Q(3, 5)*(1-theta*a)**n
            assert alternating == -Q(3, 149)*(1-theta*odd)**n
            trace = dot(e, fixed(kn, (2, 3), e)[1])/denominator
            if theta == STEPS[0]:
                assert trace == Q(48, 101)**(2*n)
            assert dot(state, res) == dot(x, imbalance)
            data.append((side, theta, n, *state, *rl, *rr, mean, alternating, trace,
                         norm2(imbalance)/norm2(f)))
            # The receiver accepts the line load minus the other reaction.
            rhs = add(f, rr if left else rl, -1)
            new = solve(part(kn if left else kd, ii, ii), zero+rhs)[2:]
            assert fixed(kn if left else kd, ii[:2], new)[1] == rhs
            x = add(x, add(new, x, -1), theta)
    return reference, data


def contrast():
    """Extract both modal ratios independently from the cell matrices."""
    for aspect in (Q(1, 2), Q(1), Q(2)):
        points = [(x*aspect, y) for x, y in POINTS]
        for n in range(91):
            k = 1 + Q(n, 10)
            moduli = (k, k, 1, 1, 1, 1, k, k)
            nl = assemble(range(4), points, moduli)
            nr = assemble(range(4, 8), points, moduli)
            ratios = []
            for z in ((1, 1), (1, -1)):
                left = fixed(nl, (2, 3), z)[1]
                right = fixed(nr, (6, 7), z)[1]
                assert all(w[0] > 0 and w[1] == z[1]*w[0] for w in (left, right))
                ratios.append(right[0]/left[0])
            lo, hi = ratios
            t = 1 + 2*aspect**2
            delta = (t*t-1)*(k*k-1)/(t*t*(1+k)-1)
            assert lo == 1 and hi == 1+delta
            forward = (hi-1)/2
            reverse = (1-1/hi)/2
            assert reverse == delta/(2+2*delta) < Q(1, 2)
            assert (forward < 1) == (delta < 2)
            if (aspect, k) == (1, 5):
                assert (forward, reverse) == (Q(96, 53), Q(96, 245))
            yield aspect, k, lo, hi, forward, reverse


def records(write=False):
    ref, data = tested()
    names = ['receiver', 'omega', 'step', *(f'u{i}' for i in FREE), 'left0', 'left1', 'right0', 'right1',
             'mean_error', 'alternating_error', 'relative_energy_squared', 'relative_residual_squared']
    for name, header, rows in (
        ('strip_trace', names, data),
        ('strip_contrast', ['aspect', 'contrast', 'low', 'high', 'left_factor', 'right_factor'],
         contrast()),
        ('strip_field', ['node', 'x', 'y', 'displacement'],
         [(i, *point, ref[FREE.index(i)] if i in FREE else 0) for i, point in enumerate(POINTS)])):
        text = io.StringIO()
        writer = csv.writer(text, lineterminator='\n')
        writer.writerow(header)
        writer.writerows(rows)
        path = HERE / (name+'.csv')
        if write:
            path.write_bytes(text.getvalue().encode())
        assert path.read_text(encoding='utf8') == text.getvalue(), path
    print(f"Checked {len(CELLS)} cells, {len(FREE)} free nodes and {len(data)} exact states.")
    print("Lower and upper displacements", *map(str, ref[2:4]))
    return ref, data


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    records(parser.parse_args().write)
