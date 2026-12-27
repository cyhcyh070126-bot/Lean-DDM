"""An enclosure of continuous force paths on the nonlinear P1 examples.

The map analyzed here uses half the force residual in reference coordinates.
The experiment varies the discrepancy in the assembled response at the same
trace. No inference about retraining or a universal field-error rate is used.
"""
import argparse
from csv import DictWriter
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path

from flint import arb, arb_mat, ctx
from enclose import (Certified, col, norm, rounded, schur_jet, spectral,
                     strain_box)


DATA = Path(__file__).resolve().parent/'data'
DEN = 10**10


def trace(P, x):
    return col(x.entries()[:P.p])


def advance(P, f, v, a):
    """A bound on the step defect, allowing a nonzero free residual."""
    h = P.reference_residual(v, f)
    x = trace(P, v)
    free = norm(col(h.entries()[P.p:]))
    # Energy orthogonality gives one over sqrt(area) as a row-pair
    # bound. Free equilibrium lies within 'free' at fixed trace.
    blocks = (P.grad*v).tolist()
    peak = max((norm(arb_mat(blocks[2*i:2*i+2]))+free/w.sqrt()).upper()
               for i,w in enumerate(P.area))
    M = 1+3*P.beta*peak*peak
    theta = (M-1)/(2*M.sqrt())
    r = (1-a)*trace(P,h)+a*(P.raw(x)-f)
    return (norm(r)+(1-a)*theta*free)/2


def certify(P, source, record):
    u = col(source['field'])
    x = trace(P,u)
    f = P.traction(source['scale'],source['mode'])
    n = norm(f)
    err = norm(P.reference_residual(u,f)).upper()
    assert n > 0 and norm(x) > err
    # The unobserved exact center is within err of the stored trial.
    drift = norm(P.raw(x)-f)/2
    radius = (arb('15/4')*drift).upper()
    _, L = schur_jet(P,u)
    h, cap = strain_box(P,u,L,err,radius,P.beta)
    q = arb('13/20')
    # With M=3 the sector yields k=1/2. The mixed step has the same
    # 1/2 force scaling; its derivative is bounded on a larger ball.
    assert cap < 3 and h >= 0
    raw = spectral(P.eye-P.tangent(x,radius+err)/2)
    assert raw < q and q*q+arb('1/4') < 1
    slip = (1+q)*err
    assert drift > slip and drift+slip < (1-q)*radius
    bias_lo, bias_hi = 2*(drift-slip)/n, 2*(drift+slip)/n
    out = dict(radius_ppb=rounded(radius/n, 10**9, True),
               tangent_ppm=rounded(raw, 10**6, True),
               ceiling_ppm=rounded(cap, 10**6, True),
               bias_lo=rounded(bias_lo, 10**12, False),
               bias_hi=rounded(bias_hi, 10**12, True))
    tests = record['points']
    assert len(tests) in (1,4)
    base = norm(x)
    tol = n/(2*10**8)
    for j, item in enumerate(tests):
        m = item['index']
        a = arb(m)/DEN
        assert isinstance(m,int) and 0 <= m <= DEN
        v = col(item['trial'])
        r = advance(P, f, v, a)
        assert r < n/10**12
        shift = norm(trace(P,v)-x)
        assert shift+err < radius
        price = (r+(tol if j>=2 or len(tests)==1 else 0))/(1-q)
        if j%2:
            assert shift > (base+err)/100+err+price
        else:
            assert shift+err+price < (base-err)/100
    if len(tests)==1:
        assert m == DEN
        out.update(result='within', lo=m, hi='', safe=m, excluded='',
                   critical_lo='', critical_hi='')
    else:
        assert (base+err)/100 < radius
        low, high, left, right = [v['index'] for v in tests]
        assert left < low < high < right
        out.update(result='crossing',lo=low,hi=high,safe=left,excluded=right,
                   critical_lo=rounded(bias_lo*low/DEN,10**10,False),
                   critical_hi=rounded(bias_hi*high/DEN,10**10,True))
    return out


def verify():
    sources = (DATA/'shear_weights.json').read_bytes()
    trials = (DATA/'path_trials.json').read_bytes()
    test = iter(json.loads(trials))
    key = sha256(sources+trials).hexdigest()
    for i, d in enumerate(json.loads(sources)):
        P = Certified(d)
        for j, w in enumerate(d['checkpoints']):
            row = next(test)
            assert (row['model'],row['load']) == (i,j)
            yield dict(model=i, load=j, **certify(P,w,row), inputs_sha256=key)
    assert next(test,None) is None


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, default=384)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    ctx.prec = args.bits
    results = list(verify())
    assert len(results) == 60
    count = [r for r in results if r['result']=='crossing']
    assert len(count) == 6
    buf = StringIO()
    writer = DictWriter(buf,fieldnames=results[0],lineterminator='\n')
    writer.writeheader()
    writer.writerows(results)
    dest = DATA/'path_bounds.csv'
    if args.write:
        dest.write_bytes(buf.getvalue().encode('ascii'))
    assert dest.read_text(encoding='ascii') == buf.getvalue()
    print('Checked',len(results),'branches with',len(count),'crossings.')
    for row in count:
        print(*[row[k] for k in ('model','load','lo','hi','critical_lo','critical_hi')])


if __name__ == '__main__':
    main()
