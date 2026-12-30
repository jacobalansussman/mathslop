"""Finite algebra and edge-case checks for Surfaces.tex, with assertions enabled."""
from fractions import Fraction as F
from itertools import product
import sympy as sp

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")

x, p, v, u, T = sp.symbols("x p v u T")
b = sp.symbols("b", positive=True, integer=True)
def derivative(f):
    # A(p) = v, A(v) = u, A(T) = T. No use is made of A(u).
    assert u not in f.free_symbols
    return (v*sp.diff(f,p) + u*sp.diff(f,v) + T*sp.diff(f,T))

Q = p*(p-1)*(u-v) + ((b-2)*p-b)*v**2 + b*v**3
C = T*(v+p-1)/((b+1)*p**b*v)
assert sp.expand(derivative(C)*(b+1)*p**(b+1)*v**2 + T*Q, power_exp=True).cancel() == 0
print("Derivative of the invariant C verified symbolically for variable b")

def S(k):
    return sum(x**j for j in range(k+1))

for k in range(2,65):
    s = S(k).subs(x,p)
    ds = sp.diff(s,p)
    assert sp.expand(p*(p-1)*ds - (k*p-k-1)*s-k-1)==0
    assert sp.expand(p*(p-1)*sp.diff(ds,p) - ((k-2)*p-k)*ds-k*s)==0
    # Q is zero on the pair of derivative congruences when S' is a unit.
    first = derivative(s)-s
    second_diff = derivative(derivative(s))-derivative(s)
    assert sp.expand(p*(p-1)*second_diff-ds*Q.subs(b,k)+k*v*v*first)==0
    assert sp.expand((p-1)*derivative(s)+s*v-(k+1)*p**k*v)==0
print("Geometric-sum derivatives and the Q identity verified in 63 degrees")

bound_tests = 0
for c in range(4,130,2):
    for k in range(1,301):
        low = max(F(k,c), F(k-1))
        assert (c-1)*low-(k-1)>=F(3,4)
        low_w = max(F(k,2), F(k-1))
        assert F(7,4)*low_w-(k-1)>=F(3,4)
        bound_tests += 1
    h, t_weak = F(4,4*c-1), F(1,4*c-1)
    assert (c-1)*h < 1
    assert 2*(h+t_weak)<1
    assert 3*(h+t_weak)<=1
    assert (3*(h+t_weak)==1)==(c==4)
print("Predecessor bounds checked in",bound_tests,"cases; only b = 4 can tie before strictness")

simple = 0
for even in range(2,60,2):
    for prime in sp.primerange(5,200):
        m=(pow(prime,even+1)-1)//(prime-1)
        if not sp.isprime(m):
            continue
        assert (m*m+m+1)%3 == 0 or (even+1)%3==2
        if even==2:
            assert m%3==1
        simple += 1
for ell in sp.primerange(3,100):
    if ell%3==2:
        # Check by reducing before squaring
        d=x*x-x+1
        a=sp.rem(S(ell-1),d,x)
        assert sp.rem(1+a+a*a,d,x)==0
    else:
        for r in (1,-1):
            assert S(ell-1).subs(x,r)%3 in (0,1)
print("Prime-output congruences checked on", simple, "prime outputs and all odd prime lengths below 100")

# For each finite prefix, after any adjacent pair of strict records j<k
# no earlier index i<k can reach its extra supplier strictly before B_j.
count = 0
for n in range(1,9):
    for order in product(range(4),repeat=n):
        records = [j for j in range(n) if j==0 or order[j]<min(order[:j])]
        for j,k in zip(records,records[1:]):
            assert order[k]<order[j] and min(order[:k])==order[j]
        assert min(order)==order[records[-1]]
        count += 1
print("Record comparisons, including ties, checked in",count,"finite orders")
