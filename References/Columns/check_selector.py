"""Compare the closed-form cuts with exhaustive search on small, exact inputs."""
from itertools import accumulate, product


def minimizers(gains):
    best = min(gains.values())
    return {m for m, value in gains.items() if value == best}


def chains():
    """Use every interior node of each stitched field to score every legal cut."""
    cases = candidates = ties = 0
    for n in range(3, 9):
        for edges in product((1, 2, 5), repeat=n):
            x = list(accumulate(edges, initial=0))
            d = x[n]
            for b in range(1, n - 1):
                for a in range(b + 1, n):
                    p, r = x[b], d - x[a]
                    # All gains share the positive denominator X_a (D - X_b).
                    gain = {
                        m: max(x[i] * r if i <= m else (d - x[i]) * p
                               for i in range(1, n))
                        for m in range(b, a)
                    }
                    bracket = {m for m in gain
                               if x[m] * (p + r) <= p * d <= x[m + 1] * (p + r)}
                    assert minimizers(gain) == bracket, (edges, b, a, gain, bracket)
                    cases += 1
                    candidates += len(gain)
                    ties += len(bracket) > 1
    return cases, candidates, ties


def columns():
    """Allow repeated or absent columns, ties and empty sides of the cut."""
    cases = ties = 0
    b, a = 1, 4
    layouts = [(0, 1, 2, 3), (0, 1, 1, 2, 3), (0, 1, 3, 3, 4),
               (0, 0, 1, 1, 1), (0, 2, 2, 3, 5)]
    for labels in layouts:
        for costs in product((0, 1, 2), repeat=2 * len(labels)):
            nodes = list(zip(labels, costs[::2], costs[1::2], strict=True))
            gain = {m: max(left if c <= m else right for c, left, right in nodes)
                    for m in range(b, a)}
            marked = [c for c, _, right in nodes
                      if c < a and all(left < right for j, left, _ in nodes if j <= c)]
            k = max([b] + marked)
            v = gain[k]
            # A right cost above v forces its node to the left, and conversely.
            lower = max([b] + [c for c, _, right in nodes if right > v])
            upper = min([a - 1] + [c - 1 for c, left, _ in nodes if left > v])
            best = minimizers(gain)
            assert k in best, (nodes, k, gain)
            assert set(range(lower, upper + 1)) == best, (nodes, lower, upper, gain)
            cases += 1
            ties += len(best) > 1
    return cases, ties


def check_selectors():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    assert chains() == (179604, 461322, 6074)
    assert columns() == (242757, 222363)
    print("Exact minimizers checked on 179,604 chain configurations and 242,757 cost tables")


if __name__ == "__main__":
    check_selectors()
