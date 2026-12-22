"""PS16, Python 3.10+ and SymPy. Run with assertions enabled."""
from fractions import Fraction as Q
from itertools import product
from math import prod
import sympy as s

if not __debug__:
    raise RuntimeError("Assertions required")
x = s.Symbol("x")
m = x**5+x**4-4*x**3-3*x**2+3*x+1
assert s.discriminant(m, x) == 11**4
assert (m.subs(x,2), m.subs(x,-2)) == (11,-1)
assert all(s.Poly(m,x,modulus=p).is_irreducible for p in (2,3))

def red(y):
    z = s.Poly(s.rem(y,m,x),x)
    return sum(int(z.nth(i))%4*x**i for i in range(5))

B = []
r = x
for j in range(5):
    v = 1
    for _ in range(31):
        v = red(v*r)
    z = s.Poly((v-1)/2,x,domain=s.ZZ)
    B.append([int(z.nth(i)) for i in range(5)])
    r = red(r*r-2)
assert r == x and s.Matrix(B).det() == -3
assert s.Matrix([[int((j-i)%5>=2) for j in range(5)] for i in range(5)]).det()%2
print("Unit map rows", B, "determinant -3")
counts = {}
for signs in product((0,1), repeat=5):
    k = min(sum(signs),5-sum(signs))
    c,d = [sum(signs[i]!=signs[(i+j)%5] for i in range(5)) for j in (1,2)]
    assert c+d == k*(5-k)
    key = (k,c,d)
    counts[key] = counts.get(key,0)+1
assert counts == {(0,0,0):2, (1,2,2):10, (2,2,4):10, (2,4,2):10}
print("Sign allocations (minority, cuts 1, cuts 2)",counts)

# s_k = 1/sin(k*pi/11). Work exactly in Q(zeta_44).
M = s.cyclotomic_poly(44,x)
order = [1,2,4,3,5]
z = [2*s.invert(x**(11-2*k)+x**(33+2*k),M,x) for k in order]
def orbit(vals,j):
    return prod((vals[i]+vals[(i+j)%5])/2 for i in range(5))
def orbit_mod(j):
    w = 1
    for i in range(5):
        w = s.rem(w*(z[i]+z[(i+j)%5])/2,M,x)
    return w
ratio = s.rem(orbit_mod(1)*s.invert(orbit_mod(2),M,x),M,x)
coeff = [1,-7,-482,358,97,1]
v = 0
for c in coeff:
    v = s.rem(v*ratio+c,M,x)
assert v == 0
F = sum(c*x**(20-4*i) for i,c in enumerate(coeff))
assert s.Poly(F,x).count_roots(s.Rational(98,100),s.Rational(99,100)) == 1
# Ascending k gives descending s_k and r_k = 2-4/s_k^2.
lo = [Q(n,100000) for n in [354946,184965,109934,132318,101028]]
hi = [w+Q(1,100000) for w in lo]
def test(w):
    t = 2-4/w**2
    return t**5+t**4-4*t**3-3*t**2+3*t+1
assert all(test(l)*test(h)<0 for l,h in zip(lo,hi))
assert all(lo[order.index(i)]>hi[order.index(i+1)] for i in range(1,5))
assert Q(98,100)**4 < orbit(lo,1)/orbit(hi,2)
assert orbit(hi,1)/orbit(lo,2) < Q(99,100)**4
print("Cyclotomic identity and unique root in (0.98,0.99) confirmed")

# Newton approximations only propose a bracket. Check both endpoints exactly.
def eval_scaled(n,D):
    h = n**4
    g = D**4
    w,scale = 1,1
    for c in coeff[1:]:
        scale *= g
        w = w*h+c*scale
    return w
def bracket(digits):
    n,D = 98633,100000
    for _ in range(17):
        # Evaluate F and F' after increasing precision.
        if D.bit_length() < 4*digits:
            n,D = n*D,D*D
        h,g = n**4,D**4
        v,der,scale = 1,0,1
        for c in coeff[1:]:
            der = der*h+v
            scale *= g
            v = v*h+c*scale
        n -= v//(4*n**3*der)
    L,H = n-100,n+100
    assert 98*D < 100*L < 100*H < 99*D
    assert eval_scaled(L,D)>0>eval_scaled(H,D)
    return L,H,D

def check_cf(digits):
    L,H,D = bracket(2*digits+100)
    left,right = (L,D),(H,D)
    q0,q = 1,0
    limit = 10**digits
    checked = 0
    while q <= limit:
        a,u = divmod(*left)
        b,v = divmod(*right)
        assert a == b and u and v
        if q:
            # A solution with V=q requires both strict lower bounds.
            assert 8*(a+2) <= 1320 or 2*1024*8**5*(a+2)**5 <= q*q
            checked += 1
        q0,q = q,q0+a*q
        left,right = (left[1],u),(right[1],v)
    print("Convergents excluded:",checked,"through denominator 10^",digits)
check_cf(10000)
print("PS16 checks passed. The unbounded case remains open.")
