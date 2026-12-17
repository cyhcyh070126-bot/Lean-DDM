"""Compare a single anchor, exact sample spans and a tangent-only control.

The policy receives the exact left action only through an instrumented callback.
All full-solution diagnostics run after the policy has returned.
"""
import csv
import io
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from Experiments import trace_operator as model
import numpy as np

if not __debug__:
    raise RuntimeError("Keep Python assertions enabled")
OUT = HERE / "history.csv"
REL = 1e-6
ANCHORS = ("zero", "last", "span1", "span3", "span7")
PREDICTORS = ("net", "linear", "sharp")
POLICIES = {"reference": ("zero","exact")}
for anchor in ANCHORS:
    for predictor in PREDICTORS:
        name = anchor if predictor == "net" else predictor + anchor.removeprefix("span")
        POLICIES[name] = (anchor,predictor)
ETA = model.ETA
solve = np.linalg.solve


def run(N, C, f, net, P, beta, upper, policy, query):
    """Return the full trajectory. No reference solution or left matrix input."""
    omega = (1-ETA**2)/upper
    assert 0 < omega*upper < 2*(1-ETA)
    threshold = REL**2 * (f @ solve(N, f))
    x = np.zeros_like(f)
    anchor, predictor = POLICIES[policy]
    window = int(anchor[-1]) if anchor.startswith("span") else 1
    history, log = [], []
    for n in range(101):
        accepted = False
        defect_bound = 0.
        if policy != "reference":
            # One stored anchor, or a weighted LS combination of recent queries.
            if anchor == "zero" or not history:
                a = np.zeros_like(x)
                r = np.zeros_like(x)
            elif anchor == "last":
                a, r = history[-1]
            else:
                W, Y = [np.column_stack(cols) for cols in zip(*history)]
                coeff = np.linalg.lstsq(C.T @ W, C.T @ x, rcond=1e-10)[0]
                a, r = W @ coeff, Y @ coeff
            dx = x - a
            h = P @ dx if predictor in ("linear","sharp") else net(x) - net(a)
            pred = r + h
            v = solve(N, N @ x - f + pred)
            u = solve(N, h - P @ dx)
            radius_sq = beta**2*(dx @ N @ dx)
            defect_bound = radius_sq if predictor == "sharp" else 2*(u @ N @ u + radius_sq)
            accepted = defect_bound <= ETA**2*(v @ N @ v)
            if accepted and predictor != "sharp":
                # Same-state implication. No D action is needed for this check.
                centered = v-u
                assert (2-ETA**2)*radius_sq <= ETA**2*(centered @ N @ centered)+1e-24
        if not accepted:
            pred = query(x)
            if anchor != "zero":
                history.append((x.copy(), pred.copy()))
                history = history[-window:]
            v = solve(N, N @ x - f + pred)
            defect_bound = 0.
        score = (1+ETA)**2 * (v @ N @ v)
        log.append((x, pred, v, score, accepted, defect_bound))
        if score <= threshold:
            return log
        x = x - omega*v
    raise ArithmeticError("Tolerance not reached")


def audit(D, N, f, upper, log):
    """Post hoc oracle. Its outputs are never passed back into the policy."""
    A = N+D
    z = solve(A, f)
    scale = f @ solve(N, f)
    omega = (1-ETA**2)/upper
    drop = omega*(2*(1-ETA)-omega*upper)
    for i, (x, pred, v, U, accepted, B) in enumerate(log):
        d = pred-D@x
        actual = d @ solve(N, d)
        e = x-z
        E = e @ A @ e
        q = v @ N @ v
        # These tolerances allow floating-point validation, never online acceptance.
        slack = 1e-11*max(U, B, E, 0.) + 1e-24*scale
        assert actual <= B+slack and B <= ETA**2*q+slack, (i,actual,B,slack)
        assert E <= U+slack
        assert (U <= REL**2*scale) == (i == len(log)-1)
        if i+1 < len(log):
            next_x = log[i+1][0]
            np.testing.assert_array_equal(next_x, x-omega*v)
            err = next_x-z
            assert err @ A @ err + drop*q <= E+slack
    return np.sqrt(U/scale), np.sqrt(E/scale), np.linalg.norm(A@x-f)/np.linalg.norm(f)


def study():
    _, D0, _ = model.subdomain(True)
    _, N, _ = model.subdomain(False)
    C, F = np.linalg.cholesky(N), model.features()
    loads = {"smooth": F[:, 0], "oscillatory": F[:, -1],
             "point": np.eye(len(N))[len(N)//2],
             "mixed": F@np.array([1.2,-.4,.8,.2,-.2,.3,-.15])}
    for seed in range(617, 627):
        weights, _ = model.train(D0, F, np.random.default_rng(seed))
        W, b, B, U, d = weights
        tangent = np.tanh(F @ U+d) @ B.T @ ((1-np.tanh(b)**2)[:,None]*W.T)
        for factor in (.5, 1., 2.):
            D, P = factor*D0, factor*tangent
            def transformed(M):
                return solve(C, solve(C,M).T).T
            upper = float(np.linalg.eigvalsh(transformed(N+D)).max())+1e-8
            beta = float(np.linalg.norm(transformed(P-D), 2))+1e-8
            # Exact rational pivot checks for the offline binary64 matrices.
            model.rational_bounds(N, D, P, beta, upper)
            def net(x):
                return factor*model.forward(weights, x, F)
            for name, f in loads.items():
                for rule in POLICIES:
                    calls = []
                    def query(x):
                        calls.append(x.copy())
                        return D@x
                    log = run(N, C, f, net, P, beta, upper, rule, query)
                    assert len(calls)==sum(not q[4] for q in log)
                    metrics = audit(D, N, f, upper, log)
                    yield [seed,factor,name,rule,len(log)-1,len(calls),
                           int(log[-1][4]),*[float(a) for a in metrics]]


def check_summary(records):
    """Check the paired claims and all 15 cells of the published table."""
    indexed = {tuple(r[:4]):r for r in records}
    assert len(indexed)==len(records)
    cases = {k[:3] for k in indexed}
    assert len(cases)==120
    def compare(first, second, field=5):
        from collections import Counter
        return Counter(indexed[(*k,first)][field]-indexed[(*k,second)][field] for k in cases)
    assert compare("last","span1")=={0:91,1:29}
    assert compare("span1","span3")=={0:18,1:88,2:14}
    assert compare("last","sharplast")=={0:112,-1:8}
    assert compare("span3","linear3")==compare("span3","linear3",4)=={0:120}
    assert compare("span3","linear3",6)[0]==117
    assert compare("linear3","sharp3")=={0:100,1:20}
    assert compare("linear3","sharp3",4)=={0:104,-1:16}
    assert max(r[8] for r in records)<6.27e-7
    page=(HERE/"HistoryGuard.md").read_text(encoding="utf8")
    rows=[v for v in page.splitlines() if v.startswith("| ") and v.count(" / ")==3]
    def total(rule, field):
        return sum(indexed[(*k,rule)][field] for k in cases)
    assert (total("reference",5),total("reference",4))==(1170,1050)
    for line,anchor in zip(rows,ANCHORS,strict=True):
        actual=[x.strip().strip("*") for x in line.split("|")[2:-1]]
        expected=[f"{total(rule,5):,} / {total(rule,4):,}"
                  for rule,(a,pred) in POLICIES.items() if a==anchor and pred!="exact"]
        assert actual==expected, (anchor,actual,expected)


def main():
    records = list(study())
    assert len(POLICIES)==16 and len(records)==1920
    if "--write" not in sys.argv:
        check_summary(records)
    stream = io.StringIO()
    writer = csv.writer(stream,lineterminator="\n")
    writer.writerow(["seed","left_scale","load","policy","updates","reference_calls",
                     "stop_without_query","bound","energy_error","force_residual"])
    for r in records:
        writer.writerow(r[:7]+[format(v,'.10g') for v in r[7:]])
    if "--write" in sys.argv:
        OUT.write_bytes(stream.getvalue().encode())
    else:
        got = list(csv.reader(io.StringIO(stream.getvalue())))
        with OUT.open(encoding="utf8", newline="") as inp:
            saved = list(csv.reader(inp))
        assert saved[0]==got[0]
        for a,b in zip(got[1:],saved[1:],strict=True):
            assert a[:7]==b[:7], (a,b)
            np.testing.assert_allclose(np.array(a[7:],float),np.array(b[7:],float),
                                       rtol=2e-4,atol=1e-11)
    for rule in POLICIES:
        rows = [r for r in records if r[3]==rule]
        print(rule,len(rows),"runs, updates",sum(r[4] for r in rows),
              "calls",sum(r[5] for r in rows),"final query avoided",sum(r[6] for r in rows),
              "max normalized energy norm",max(r[8] for r in rows))


if __name__=="__main__":
    main()
