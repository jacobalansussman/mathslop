"""Finite algebra checks for FixedPlaces.md. Run with Python 3.10+ and SymPy.
These tests do not use, enumerate or assume a known odd perfect number.
"""
from collections import Counter
from math import comb
import sympy as sp

Q = sp.Rational
x, E, t = sp.symbols('x E t')
K = Q(7, 4)
I = Q(1, 3) + K/2
J = Q(1, 6) + K/2 + K**2/2
L = I - Q(1, 6)
assert J/I == Q(247, 116) and L/I == Q(25, 29)
assert J/I - 2 <= 1 - L/I == Q(4, 29)
assert Q(4, 33) < Q(1, 8)
a = 1 + 2/sp.sqrt(3)
rho = 1 - sp.sqrt(3)/2
assert sp.simplify(6*a*(a-1) - (3*a*a + 1)) == 0
assert sp.simplify(2/(3*a*a+1) - rho) == 0
assert sp.simplify(1/(3-rho) - 2/(4+sp.sqrt(3))) == 0
assert Q(1, 8) < rho
assert sp.expand(Q(1, 8) - (x - 2*x*x) - 2*(x-Q(1, 4))**2) == 0
print('Exact constants OK')

for D in range(2, 45):
    for nu in range(1, D//2+1):
        for h in range(1, 70):
            u = max(0, h-nu)
            assert h*(h+1)-u*(u+1) <= 2*nu*h <= D*h
    for M in range(1, 22):
        r = (M+1)*D
        assert sum(2*r-D*h for h in range(1, 2*M+2)) == (2*M+1)*r
print('Curve multiplicities and codimension sums OK')

for n in range(4, 65, 4):
    pairs = {(i, j) for i in range(n+1) for j in range(i+7*n//4+1)}
    assert all((not j or (i,j-1) in pairs) and
               (not i*j or (i-1,j-1) in pairs) for i,j in pairs)
    s1 = sum(i for i,j in pairs)
    s2 = sum(j for i,j in pairs)
    s3 = sum(min(i,j) for i,j in pairs)
    assert s1 == n*(n+1)*(2*n+1)//6 + (1+7*n//4)*n*(n+1)//2
    assert s2 == sum((i+7*n//4)*(i+7*n//4+1)//2 for i in range(n+1))
    assert s1-s3 == n*(n+1)*(n+2)//6
    # The sums are cubic in n. Their third differences give leading terms.
    if n == 4:
        data = [(0, 0, 0)]
    data.append((s1, s2, s3))
for col, limit in enumerate((I, J, L)):
    seq = [row[col] for row in data]
    for _ in range(3):
        seq = [v-u for u,v in zip(seq,seq[1:])]
    assert set(seq) == {6*4**3*limit}
print('Trapezoid closure and moments OK')

# Independent check of changes of basis in the Laurent ring, after
# eliminating m. Evaluate the same filtration dimensions using rational
# coefficients at x=0 (a translated simple root).
def dual_flags(b, n, width):
    G = sum((x+1)**i for i in range(b+1)) - (b+1)
    assert G.subs(x,0) == 0 and G.diff(x).subs(x,0) != 0
    rows = [(i,j,l) for i in range(n+1)
            for j in range(i+width+1) for l in range(b)]
    normal, diag, shift = [], [], []
    for i,j,l in rows:
        h = min(i,j)
        # Clear denominator E^n, which is a unit along both divisors.
        normal.append(G**i * E**(n+j-i) * x**l)
        diag.append(G**(i-h) * E**(n+j-i) * x**(b*h+l))
        shift.append(G**i * E**(n-i) * (E+1)**j * x**l)
    def matrix(polys):
        polys = [sp.Poly(f.subs(E,t-1),x,t).as_dict() for f in polys]
        keys = sorted(set().union(*(f.keys() for f in polys)))
        return sp.Matrix([[f.get(key,0) for key in keys] for f in polys]), keys
    A, _ = matrix(normal + diag + shift)
    r = len(rows)
    assert A.rank() == r
    assert all(A[start:start+r,:].rank() == r for start in (0,r,2*r))
    U, keys = matrix(normal)
    bounds = [sum(i+(b-1)*min(i,j)+l for i,j,l in rows),
              sum(j for i,j,l in rows)]
    for axis in range(2):
        codims = [r - U[:,[s for s,key in enumerate(keys) if key[axis]<h]].rank()
                  for h in range(1, max(key[axis] for key in keys)+1)]
        assert sum(codims) >= bounds[axis]
for b,n,width in [(2,2,2), (4,1,2), (6,1,1)]:
    dual_flags(b,n,width)
print('Both Laurent polynomial filtrations OK')

def choose(h, s):
    return comb(h, s) if h >= 0 else (-1)**s*comb(s-h-1,s)

def pivot_test(n, m, k):
    rows = [(i,j) for i in range(n+1) for j in range(m+1)]
    lengths = Counter(j-i for i,j in rows)
    N = [sum(h>r for h in lengths.values()) for r in range(n+1)]
    assert N == [n+m+1-2*r for r in range(n+1)]
    # Incremental Gaussian elimination over the rationals in weight order.
    # T^s columns for s>n+m cannot add rank at fixed r (n+m+1 diagonals).
    order = sorted((r+k*s,r,s) for r in range(n+1) for s in range(n+m+1))
    pivots, counts, gain = {}, Counter(), 0
    for weight,r,s in order:
        vec = [sp.Integer(comb(i,r)*choose(j-i,s)) for i,j in rows]
        for idx in sorted(pivots):
            multiple = vec[idx]
            if multiple:
                vec = [v-multiple*u for u,v in zip(pivots[idx],vec)]
        head = next((i for i,v in enumerate(vec) if v), None)
        if head is not None:
            pivots[head] = [v/vec[head] for v in vec]
            counts[r] += 1
            gain += weight
        if len(pivots) == len(rows):
            break
    assert len(pivots) == len(rows) == sum(N)
    assert all(sum(counts[h] for h in range(r+1)) <= sum(N[:r+1])
               for r in range(n+1))
    def cost(M):
        return sum(r*v+k*v*(v-1)/2 for r,v in enumerate(M))
    assert gain >= cost([counts[r] for r in range(n+1)]) >= cost(N)

cases = 0
for n in range(1, 5):
    for m in sorted({n, 2*n, 2*n+1}):
        for k in [Q(1, 12), Q(3, 16), Q(1, 3), Q(1, 2)]:
            pivot_test(n,m,k)
            cases += 1
print('Exact rectangle rank and pivot-weight tests OK:', cases)

a, k, r = sp.symbols('a k r')
integrand = r*(1+a-2*r)+k*(1+a-2*r)**2/2
assert sp.simplify(6*sp.integrate(integrand,(r,0,1)) -
                   (3*a-1+(3*a*a+1)*k)) == 0
for m in [2,4,6,10,20,50,100]:
    region = [(r,s) for r in range(m+1) for s in range(2*(m-r)+1)]
    assert len(region) == (m+1)**2
    assert sum(2*r+s for r,s in region) == m*(m+1)*(8*m+7)//6
print('Rectangle integral and example triangle counts OK')
