"""Numerical evaluations of the formulas illustrated in the theory plates.

Angles, the returning branch and the restart envelope are evaluated without
using trajectories from the shear tests. The two pairs of rational bounds
in weights() are the endpoints of the Lean theorems in DualPrimal.lean.
"""
import argparse
from math import asin, cos, hypot, pi, sin, sqrt

from scipy.optimize import brentq

from examples import check


def sampling():
    columns = ['lower','upper','tests','angle','multiplier','index','coordinate','test',
               'next_coordinate','left_ratio','right_ratio']
    rows = []
    for L,U in [(0.,1.),(.2,.8),(.5,.8)]:
        for n in range(1,33):
            phase = lambda t,w: asin((2*w-1)*cos(t))
            theta = brentq(lambda t: phase(t,U)-phase(t,L)-2*n*t,
                           0.,pi/2,xtol=1.e-15)
            c = cos(theta)
            if not L:
                assert abs(theta-pi/(2*(n+1)))<2.e-14
            a = phase(theta,L)
            edge = lambda i: (1+sin(a+2*i*theta)/c)/2
            distance = lambda w,t: sqrt(w**2/t+(1-w)**2/(1-t))
            assert abs(edge(0)-L)+abs(edge(n)-U)<3.e-14
            for i in range(n):
                x = (1+sin(a+(2*i+1)*theta))/2
                u,v = edge(i),edge(i+1)
                assert u<x<v and 0<x<1
                left,right = distance(u,x),distance(v,x)
                assert max(abs(left*c-1),abs(right*c-1))<2.e-13
                rows.append([L,U,n,theta,c,i,u,x,v,left,right])
    return columns,rows


def hinged_path():
    columns = ['fraction','first','second','distance','residual']
    rows = []
    # p = 2, a = 1/16, b = 1/10. G1 is constant.
    assert sqrt(.8)/.9<1
    for j in range(2001):
        x = j/2000
        a = 1/16
        v = 2*x*(1-x+5*a)/(1+4*x)
        w = 2*a-2*(1-x)*(x-a)/(.5+4*x)
        y = min(v,w)
        f = min(2*(x+2*y)/5,2*a-2*((x-a)-2*(y-2*a))/(5*.9))
        error = abs(y-((1-x)*f+x*2*a))
        assert error < 1.e-14
        assert abs(y-(v if x<=a else w))<1.e-14
        rows.append([x,x,y,hypot(x,y),error])
    target = 1/8
    changes = sum((w[3]>target)!=(v[3]>target) for w,v in zip(rows,rows[1:]))
    assert changes==3 and rows[125][3]>target>rows[200][3]
    return columns,rows


def margins():
    columns = ['direction','direction_limit','slope_error','all_outputs','robust_root',
               'possible_root','measured_error','lower','upper']
    rows = []
    for j in range(181):
        t = pi*j/360
        v = 1/hypot(cos(t),sin(t)/4)
        assert abs(hypot(v*cos(t),v*sin(t)/4)-1)<1.e-14
        g = .8*j/180
        # Unit target and minimum gain, residual tolerance 0.1.
        e = 2.4*j/180
        rows.append([j/2,v,g,.9-g,1.1-g,1.1+g,e,max(0.,e-.1)/2,(e+.1)/.8])
    return columns,rows


def weights():
    columns = ['price','lo','hi','quadratic_lo','quadratic_hi','step_shift',
               'cubic_lower','cubic_upper','leading']
    rows = []
    for j in range(201):
        m=1+j/10
        t=18*2**(j/25)
        lo=max(1.,12.570137/m)
        hi=max(1.,12.570138/m)
        qlo=max(1.,12.980696/m)
        qhi=max(1.,12.980697/m)
        assert lo<=hi<=qhi and lo<=qlo<=qhi
        left = ((2*t+2)**2-1)*(t-1)/(16*t**3)
        right = (t+10)**3/(4*t**3)
        assert 0<left<right
        rows.append([m,lo,hi,qlo,qhi,t,left,right,.25])
    return columns,rows


def restarts():
    columns = ['slope','feedback','updates','relative_error','factor','limit']
    rows = []
    for k in [15/64,.45]:
        for g in [.125,.25,.4]:
            delta = 1/80
            h = (k+delta)/(1-delta)
            t = h
            for j in range(1,21):
                u = (h+g-(1+h)*g**j)/(1-g)
                assert abs(t-u)<1.e-13
                rows.append([k,g,j,delta,t,(h+g)/(1-g)])
                t = h+g+g*t
    assert abs(((15/64+1/80)/(1-1/80)+1/8)/(1-1/8)-3/7)<1.e-14
    return columns,rows


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    for calc in (sampling, hinged_path, margins, weights, restarts):
        check(calc.__name__, *calc(), args.write)
