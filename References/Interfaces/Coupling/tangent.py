"""What one tangent elimination buys at a fixed trace in nonlinear shear.

Vary only the free-coordinate defect, keeping trace, load, material,
mesh and readout weights fixed. All diagnostics use a reference close
to true FE equilibrium at that trace. The reference error itself is
bounded in the output norm.
"""
import argparse
from csv import DictWriter
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path

from flint import arb, arb_mat, ctx
from enclose import Certified, col, norm, rounded, rowjet, row_pair, eye
from line import predicted, trace, free, blocks


DATA = Path(__file__).resolve().parent/'data'


def peaks(P, v):
    return [norm(arb_mat(rows)) for rows in blocks(P.grad*v)]


def gain(M):
    return (M-1)/(2*M.sqrt())


def base_radius(P, v, F, rownorms):
    defect = norm(free(P,F))
    # These two-row block norms act only on the free coordinates.
    maximum = max((s+ell*defect).upper() for s,ell in zip(peaks(P,v),rownorms))
    return gain(1+3*P.beta*maximum**2)*defect


def compare(P, u, f, rownorms, j):
    """Compute four outputs. The two Newton variants share a solve."""
    x = trace(P,u)
    v = u+(predicted(P,x)-u)*arb(j)/32
    h = P.reference_residual(v,f)
    r = free(P,h)
    err = norm(r)
    g = trace(P,h)
    V = P.free
    S = P.harmonic
    derivative = rowjet(P.grad*v,P.weights,V)
    A = eye(V.ncols())+V.transpose()*derivative
    dy = A.solve(r)
    correction = S.transpose()*derivative*dy
    advance = col(x.entries()+(free(P,v)-dy).entries())
    extra = P.reference_residual(advance,f)
    after = trace(P,extra)
    R = P.reference_residual(u,f)
    anchor = trace(P,R)
    a = base_radius(P,u,R,rownorms)
    high = norm(g-anchor)+a
    d = g-correction
    lift_bound = base_radius(P,v,h,rownorms)
    assert high < lift_bound
    levels = peaks(P,v)
    M = 1+3*P.beta*max(s.upper() for s in levels)**2
    K = max((P.beta*(3*s+ell*err)*ell).upper() for s,ell in zip(levels,rownorms))
    bound = (1+gain(M)**2).sqrt()*K*err**2
    assert norm(d-anchor)+a < bound
    new_bound = base_radius(P,advance,extra,rownorms)
    # Even if the reference uncertainty dominates the final error,
    # two enclosures of the same physical force must intersect.
    assert norm(after-anchor) < new_bound+a
    n = norm(f)
    measured = {'free':err, 'reference':a, 'nodal':norm(g-P.transfer*r-anchor)+a,
                'lifted':high, 'linearized':norm(d-anchor)+a, 'updated':norm(after-anchor)+a,
                'lift_bound':lift_bound,'tangent_bound':bound,'update_bound':new_bound}
    # Each logged number is a rational upper endpoint divided by 10^18.
    # A zero lower endpoint is allowed for a very small force difference.
    return {k: rounded(v/n,10**18,True) for k,v in measured.items()}


def results():
    raw = (DATA/'shear_weights.json').read_bytes()
    key = sha256(raw).hexdigest()
    for i,d in enumerate(json.loads(raw)):
        P = Certified(d)
        L = [row_pair(b) for b in blocks(P.free)]
        for j,w in enumerate(d['checkpoints']):
            u = col(w['field'])
            f = P.traction(w['scale'],w['mode'])
            steps = (1,2,4,8,16,32,64) if (i,j) in ((1,3),(9,4),(8,2)) else (32,)
            for k in steps:
                out = compare(P,u,f,L,k)
                yield dict(model=i,load=j,numerator=k,**out,weights_sha256=key)


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits',type=int,default=384)
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    ctx.prec = args.bits
    rows = list(results())
    assert len(rows)==78
    text = StringIO()
    out = DictWriter(text,fieldnames=rows[0],lineterminator='\n')
    out.writeheader()
    out.writerows(rows)
    target = DATA/'tangent.csv'
    if args.write:
        target.write_bytes(text.getvalue().encode('ascii'))
    assert target.read_text(encoding='ascii')==text.getvalue()
    tests = [r for r in rows if r['numerator']==32]
    for k in ('nodal','lifted','linearized','updated','lift_bound','tangent_bound','update_bound'):
        print(k, max(r[k] for r in tests)/1e18)


if __name__ == '__main__':
    main()
