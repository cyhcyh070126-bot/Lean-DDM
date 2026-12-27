"""Effect of three adjacent binary64 spacings in a fitted bar coefficient.

The *inputs* are dyadic numbers. The iteration uses exact real arithmetic
enclosed by integer endpoints, with outward division at every update. The
two coefficients are reproducible inputs of a perturbation experiment.
No platform-specific floating-point implementation enters the proof.
"""
import argparse
from fractions import Fraction as F

from examples import check


A, B, C, LOAD = [F(float.fromhex(s)) for s in (
    '0x1.0857d2552fdcdp-1', '0x1.f39b7e381bb64p-5',
    '0x1.f39b7e381bb67p-5', '0x1.4ae04189374bcp+4')]
assert C-B==F(3,2**57)
assert max(abs(b-F(320,5247)) for b in (B,C))<=F(4,2**57)
assert abs(A-F(301,583))<F(2,2**53)


def step(box, b, w, scale):
    """Image of [p/scale,q/scale] under x+w(load-(2-A)x-b x²)."""
    p,q=box
    assert p<=q
    x,y=F(p,scale),F(q,scale)
    linear=1-w*(2-A)
    lo=0 if p<=0<=q else min(x*x,y*y)
    hi=max(x*x,y*y)
    left=w*LOAD+min(linear*x,linear*y)-w*b*hi
    right=w*LOAD+max(linear*x,linear*y)-w*b*lo
    return left*scale//1,-((-right*scale)//1)


def evaluate(bits):
    scale=2**bits
    # At a quarter step both maps are increasing contractions on [0,10].
    c=2-A
    assert 0<c<c+20*C<4 and 0<LOAD<10*c+100*B
    cap=100*(C-B)/c
    assert cap<F(141,10**17)
    rows=[]
    for w in [F(1),F(1,4)]:
        x=y=(0,0)
        for k in range(1,81):
            x,y=step(x,B,w,scale),step(y,C,w,scale)
            a,b=F(x[0]-y[1],scale),F(x[1]-y[0],scale)
            assert b-a<F(1,10**60)
            lo=0 if a<=0<=b else min(abs(a),abs(b))
            hi=max(abs(a),abs(b))
            if k>=2:
                assert lo>0
            if w==1 and k==79:
                assert F(113,1000)<lo<hi<F(114,1000)
            if w<1:
                assert hi<cap
            rows.append([float(w),k,float(F(x[0]+x[1],2*scale)),
                         float(F(y[0]+y[1],2*scale)),float(hi),float(cap)])
    return ['relaxation','iteration','first_trace','second_trace','separation','stable_bound'],rows


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    names,values=evaluate(448)
    assert (names,values)==evaluate(640)
    check('sensitivity',names,values,args.write)
    from study import as_csv, DATA
    assert (DATA/'sensitivity.csv').read_text('ascii')==as_csv([
        dict(zip(names,row,strict=True)) for row in values])
