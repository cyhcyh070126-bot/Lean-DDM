"""Independent rational bounds for designs with n displacement probes in R^n.

The finite arithmetic uses the standard library. The interpretation as
bounds for general square designs also needs the compression and witness
arguments. Run scaling.py --write to export the data and certificate.
"""
from fractions import Fraction as Q
from decimal import Decimal, localcontext
import json


def decimal(z, digits=28):
    with localcontext() as ctx:
        ctx.prec = digits
        return str(Decimal(z.numerator)/Decimal(z.denominator))


def support(r):
    return (2+4/(2+r))**2, r**2


def residual(r, g):
    return g*r*(2+r)**3-8*(r+4)


def interval(g, depth=108):
    """Rational outward bracket of m(g), plus an explicit test length."""
    assert g >= 1
    lo, hi = Q(0), Q(2)
    for _ in range(depth):
        r = (lo+hi)/2
        if residual(r, g) < 0:
            lo = r
        else:
            hi = r
    assert residual(lo, g) <= 0 <= residual(hi, g)
    r = (lo+hi)/2
    A, B = support(r)
    lower = support(hi)[0] + g*lo**2
    upper = A+g*B
    assert 0 <= upper-lower < Q(100, 2**depth)
    # For this rational length the attaining planar map is
    # R diag(a,r), cos(R)=(2-a+r)/(a+r), with positive sine.
    # Check PSD via diagonal entries and exact determinants.
    a = 2+4/(2+r)
    c = (2-a+r)/(a+r)
    sin2 = 1-c*c
    assert 0 <= sin2 <= 1 and a*a == A and r*r == B
    assert 2-2*a*c >= 0 and 2-2*r*c >= 0
    assert 4*(1-a*c)*(1-r*c) == sin2*(a-r)**2
    d1, d2 = 12-4*a*c-A, 12-4*r*c-B
    assert min(d1, d2) >= 0 and d1*d2 == 4*sin2*(a-r)**2
    return lower, upper, r


def branches(tau, n=6, depth=108):
    m = 4*n+1
    rest = sum(range(m+1,m+n))
    v = 1/(m*tau+rest)
    u = v*tau
    assert m*u+rest*v == 1 and 0 < u <= v <= m*u < (m+1)*v
    l, h, first = interval((m+1)*v/u, depth)
    p, q, other = interval(m*u/v, depth)
    return (u*l,u*h),(v*p,v*q),first,other,u,v


def solve(n):
    """Enclose the crossing and give exact multipliers for an upper bound."""
    m = 4*n+1
    rest = sum(range(m+1,m+n))
    low, high = Q(3,4), Q(1)
    assert branches(low,n)[0][1] < branches(low,n)[1][0]
    assert branches(high,n)[0][0] > branches(high,n)[1][1]
    for _ in range(75):
        tau = (low+high)/2
        left, right, *_ = branches(tau,n)
        if left[1] < right[0]:
            low = tau
        elif right[1] < left[0]:
            high = tau
        else:
            raise ArithmeticError("Increase the inner bracket depth")
    trial = (low+high)/2
    left,right,r,s,u,v = branches(trial,n)
    lower = min(left[0], right[0])
    # The two rational test lengths need not minimize the cost.
    # They define actual feasible unit-gain witnesses at every allocation.
    A,B = support(r)
    C,D = support(s)
    l1 = m*(C-rest*D)/(A*C-m*(m+1)*B*D)
    l2 = (m+1)*(1-B*l1)/C
    lam = [l1,l2]+[Q(j)/C for j in range(m+2,m+n)]
    assert len(lam)==n and min(lam)>0
    assert A*l1+m*D*sum(lam[1:]) == m
    assert (m+1)*B*l1+C*l2 == m+1
    assert all(C*lam[j]==m+j for j in range(2,n))
    upper = 1/sum(lam)
    assert lower <= upper and upper-lower < Q(1,10**21)
    balanced_lo, balanced_hi, _ = interval(Q(m))
    balanced_lo /= m+rest
    balanced_hi /= m+rest
    assert balanced_hi < lower
    premium_lo, premium_hi = 100*(lower/balanced_hi-1),100*(upper/balanced_lo-1)
    data = dict(tau_lo=low,tau_hi=high,tau_trial=trial,u=u,v=v,first_length=r,other_length=s,
                optimum_lo=lower,optimum_hi=upper,baseline_lo=balanced_lo,baseline_hi=balanced_hi,
                gain_percent_lo=premium_lo,gain_percent_hi=premium_hi)
    data.update({f"multiplier_{i+1}":value for i,value in enumerate(lam)})
    return data


def probe_chord(tau_hi):
    """Enclose the concavity gap on the active six-probe branch."""
    def outward(value, upper):
        # Round toward the outside of the rational interval, including near zero.
        scale = 10**29
        q, r = divmod(value.numerator*scale, value.denominator)
        q += int(upper and r != 0)
        assert 0 <= q < scale
        return f"0.{q:029d}"

    start = tau_hi/(25*tau_hi+140)
    end = Q(1,165)
    samples = []
    for j in range(101):
        # The chord is affine in S = 36u. Linear spacing in tau would change it.
        t = Q(j,100)
        u = start+t*(end-start)
        v = (1-25*u)/140
        tau = u/v
        first, active, _, _, a, b = branches(tau)
        assert a==u and b==v and first[0]>active[1]
        samples.append((t,tau,36*u,*active))
    l0,h0 = samples[0][-2:]
    l1,h1 = samples[-1][-2:]
    for t,tau,s,lo,hi in samples:
        if t in (0,1):
            delta_lo = delta_hi = Q(0)
        else:
            delta_lo = lo-((1-t)*h0+t*h1)
            delta_hi = hi-((1-t)*l0+t*l1)
            assert 0 < delta_lo <= delta_hi
        yield (t,tau,s,outward(lo,False),outward(hi,True),
               outward(delta_lo,False),outward(delta_hi,True))


def design_tables(encode):
    """Keep exact witnesses alongside 28-significant-digit plotting values."""
    grid = (2,3,4,5,6,8,12,16,32,64)
    designs = {n:solve(n) for n in grid}
    exact = {n:{k:str(v) for k,v in row.items()} for n,row in designs.items()}
    keys = [k for k in designs[6] if not k.startswith("multiplier_")]
    examples = [(n, *(decimal(row[k]) for k in keys)) for n,row in designs.items()]
    peak = []
    ratios = {Q(i,10000) for i in range(9950,10001)} | {designs[6]["tau_trial"]}
    for tau in sorted(ratios):
        a,b,*_ = branches(tau)
        peak.append([decimal(z) for z in (tau,*a,*b,min(a[0],b[0]))])
    return {
        "balance_examples": encode("n "+" ".join(keys), examples),
        "near_peak": encode("ratio first_lo first_hi other_lo other_hi lower", peak),
        "probe-chord": encode("fraction ratio spectral contraction_lo contraction_hi gap_lo gap_hi",
                              probe_chord(designs[6]["tau_hi"])),
        "balance_exact.json": json.dumps(exact,indent=2)+"\n",
    }
