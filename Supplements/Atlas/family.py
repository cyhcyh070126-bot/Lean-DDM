"""Exact two-patch RAS tests for the step ratios in KrylovTrace.md. SymPy 1.14.0."""
from sympy import Integer, Rational, symbols, expand, simplify, summation
if not __debug__:
    raise SystemExit("Enable assertions")

def stiffness(x):
    z = [0,*x,0]
    return [2*z[i]-z[i-1]-z[i+1] for i in range(1,len(z)-1)]

def inverse(f):
    # Thomas elimination on the actual local stiffness matrix.
    p, y = [], []
    for v in f:
        diag = Integer(2) - (1/p[-1] if p else 0)
        y.append(v+(y[-1]/p[-1] if p else 0))
        p.append(diag)
    x = [Integer(0)]*len(f)
    for j in reversed(range(len(f))):
        x[j] = (y[j]+(x[j+1] if j+1<len(f) else 0))/p[j]
    assert stiffness(x)==f
    return x

def test(m):
    def ras(f):
        return inverse(f[:m+1])[:m]+inverse(f[m-1:])[1:]
    def R(z):
        return [z[m-2],z[m+1]]
    def optimum(v,w):
        return sum(x*y for x,y in zip(v,w))/sum(y*y for y in w)
    half = [Integer(j==m-1) for j in range(1,m+1)]
    r = half+half[::-1]
    # Manufacture an actual load and check it by two independent local solves.
    x = [z+Rational(j,3) for j,z in enumerate(half,1)]
    assert ras(stiffness(x+x[::-1]))==r
    w = ras(stiffness(r))
    a, b = optimum(r,w), optimum(R(r),R(w))
    S = sum(j*j for j in range(1,m+1) if j!=m-1)
    assert b==Rational(m+2,3) and a/b==Rational(9,9+S)
    assert 0<a/b<1 and a/b<=Rational(54,m**3)
    return a,b,a/b

m,i,t = symbols("m i t")
h = m*(m+1)*(2*m+1)/6-(m-1)**2
assert simplify(summation(i**2,(i,1,m))-(m-1)**2-h)==0
rho = 9/(9+h)
def score(t):
    return 2*((1-t)**2+h*(t/3)**2)
assert simplify(score(t)-score(rho)-2*(9+h)/9*(t-rho)**2)==0
for size in [*range(2,129),256,512,1024]:
    a,b,ratio=test(size)
    if size in (2,4,8,16,64,1024):
        print(size,a,b,ratio)
print("130 exact two-patch tests passed.")
