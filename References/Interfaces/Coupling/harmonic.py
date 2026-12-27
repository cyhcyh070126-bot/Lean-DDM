"""Harmonic tests of the same learned displacement, with no refit.

The conventional nodal readout subtracts T r in harmonic coordinates.
Setting this transfer of the free residual to zero tests with harmonic
functions on the reference grid. This does not change the physical
interpolation or its transpose on the shared degrees of freedom.
"""
import argparse
from csv import DictWriter
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path

from flint import arb, arb_mat, ctx
from enclose import Certified, col, norm, rounded, run, verify
from line import predicted, trace


DATA = Path(__file__).resolve().parent/'data'


def evaluate(P, w):
    """Find a trial root. Its accuracy is verified separately."""
    z = col(w['trace'])
    f = P.traction(w['scale'],w['mode'])
    for _ in range(5):
        mid = arb_mat([[arb(float(v))] for v in z.entries()])
        z = mid - P.tangent(mid, arb(0)).solve(P.raw(mid)-f)
    p = [float(v) for v in z.entries()]
    y = col(p)
    assert norm(P.raw(y)-f) < arb('1e-13')
    ranks = []
    tests, record, bad = verify(P, dict(w, trace=p), raw=False, audit=ranks)
    assert not bad
    e, radius, _, defect, dist, low, high, _, _ = record
    u = col(w['field'])
    x = trace(P,u)
    base = norm(u)
    assert base > e
    field = predicted(P,y)
    gap = norm(field-u)
    target = arb('1/100')
    assert high < target
    assert gap-e > target*(base+e) or gap+e < target*(base-e)
    failed = gap-e > target*(base+e)
    out = dict(trace_lo=max(0, rounded(low, 10**9, False)),
               trace_hi=rounded(high, 10**9, True),
               free_gap=rounded(gap,10**9, True),
               radius=rounded(radius,10**9, True),
               defect=rounded(defect,10**15, True))
    for method in ('fixed','Aitken','IQN'):
        k, _, v, status = run(P,f,y,radius,norm(f)/10**8,method,[])
        assert status == 'stop' and k == tests[method] and norm(v-y) < dist
        g = norm(predicted(P,v)-u)
        lower, upper = (g-e)/(base+e), (g+e)/(base-e)
        assert (lower > target if failed else upper < target)
        assert norm(v-x)+e < target*(norm(x)-e)
        out[method]=k
        out[method+'_full_lo']=rounded(lower,10**9, False)
        out[method+'_full_hi']=rounded(upper,10**9, True)
    return dict(**out, full_pass=int(not failed), filtered_ranks=' '.join(map(str,ranks)))


def run_all():
    raw = (DATA/'shear_weights.json').read_bytes()
    key = sha256(raw).hexdigest()
    for i,d in enumerate(json.loads(raw)):
        P = Certified(d)
        # Only the test functions change. The same nodal interpolation
        # and the same left, right and fitted matrices are retained.
        P.readout = P.readout*0
        P.bare = P.harmonic.transpose()
        for j,w in enumerate(d['checkpoints']):
            yield dict(model=i,load=j, **evaluate(P,w), weights_sha256=key)


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bits',type=int,default=896)
    ap.add_argument('--write',action='store_true')
    args = ap.parse_args()
    ctx.prec = args.bits
    rows = list(run_all())
    assert len(rows)==60
    text = StringIO()
    out = DictWriter(text,fieldnames=rows[0],lineterminator='\n')
    out.writeheader()
    out.writerows(rows)
    target = DATA/'harmonic.csv'
    if args.write:
        target.write_bytes(text.getvalue().encode('ascii'))
    assert target.read_text(encoding='ascii')==text.getvalue()
    print('Trace checks:',len(rows),'full checks:',sum(r['full_pass'] for r in rows))
    print('Largest bound (parts per billion)',max(r['trace_hi'] for r in rows))


if __name__ == '__main__':
    main()
