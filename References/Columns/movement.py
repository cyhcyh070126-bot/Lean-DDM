"""Exact comparison of constrained Schwarz reconstructions on the 15 by 9 grid."""
import argparse
import csv
import io
from verify import HERE, a, b, CUTS, H, audit, profiles

ROWS = range(1, H+1)


def by_pairs(L, R, s):
    # Values outside the overlap are compulsory. Neither extension is needed
    # past its exchange boundary. Omitted pair terms are dominated by a compulsory term.
    compulsory = max(max(v for (x,_),v in L.items() if x <= b),
                     max(v for (x,_),v in R.items() if x >= a))
    pairs = (min(r, l) for (x,p),r in R.items() if x < a
             for (y,q),l in L.items() if b < y and y+s*abs(p-q) <= x)
    v = max(compulsory, max(pairs))
    cut = tuple(max([b] + [x-s*abs(p-q) for (x,p),r in R.items() if r > v]) for q in ROWS)
    assert all(x in CUTS for x in cut)
    assert all(abs(x-y) <= s for x,y in zip(cut,cut[1:]))
    assert max(selected(L, R, cut).values()) == v
    return v, cut


def selected(L, R, cut):
    return {(side,x,p): v for side,field in enumerate((L, R))
            for (x,p),v in field.items() if (x <= cut[p-1]) == (side == 0)}


def by_paths(L, R, s):
    # Bellman recursion on the last column of each admissible row prefix.
    prev = {}
    for q in ROWS:
        costs = profiles(L, R, q)
        prev = {j: max(max(pair), min((v for i,v in prev.items()
                                       if abs(i-j) <= s), default=0))
                for j,pair in zip(CUTS,costs,strict=True)}
    return min(prev.values())


def evaluate(studies):
    result = []
    for gamma,r,L,R,straight,free,_ in studies:
        # Obtain a lower bound on the true unconstrained optimum. The directly
        # optimized rows have already been certified in verify.summary.
        floor = max(selected(L[-1], R[-1], free).values())
        same = selected(L[1], R[1], free)
        sequence = []
        for s in range(a-b):
            low, high = [by_pairs(L[e], R[e], s) for e in (-1, 1)]
            for sign, (v,_) in zip((-1,1), (low,high), strict=True):
                assert v == by_paths(L[sign], R[sign], s)
            assert low[0] <= high[0]
            if s == 0:
                assert high[1] == (straight,)*H
            if sequence:
                assert low[0] <= sequence[-1][0] and high[0] <= sequence[-1][1]
            # A new retained site must be harmless even at its upper endpoint.
            # Shared sites use the very same solution component as the free cut.
            extra = [v for k,v in selected(L[1], R[1], high[1]).items() if k not in same]
            ties = all(v <= floor for v in extra)
            if not ties:
                assert low[0] > max(same.values()), "Unresolved comparison with free rows"
            sequence.append((low[0], high[0], high[1], ties))
        threshold = next(s for s,row in enumerate(sequence) if row[-1])
        assert all(equal == (s >= threshold) for s,(*_,equal) in enumerate(sequence))
        for s,(lo,hi,cut,equal) in enumerate(sequence):
            result.append((gamma, r, s, lo/r, hi/r, " ".join(map(str,cut)), int(equal), threshold))
    return result


def table(studies):
    rows = evaluate(studies)
    assert len(rows) == 120
    assert [t for _,_,s,*_,t in rows if s == 0] == [2]*6 + [1]*3 + [0]*3
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(["gamma","radius","step","lower_gain","upper_gain",
                     "upper_score_cut","attains_free_optimum","minimum_step"])
    writer.writerows(rows)
    return buf.getvalue()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = table(audit((HERE/"witnesses.json").read_bytes())[1])
    dest = HERE/"movement.csv"
    if args.write:
        dest.write_bytes(data.encode())
    assert dest.read_text(encoding="utf8") == data
    print("120 rational gain brackets, 240 path comparisons and 12 minimum steps verified.")
