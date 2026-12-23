"""FM52 finite checks. Python 3.9+, no dependencies. Keep assertions enabled."""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod
from random import Random

if not __debug__:
    raise RuntimeError("Use Python without -O")


def G(x, n):
    return sum(x**i for i in range(n))


def I(x, n):
    return F(G(x,n), x**(n-1))


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def vp(u, p):
    assert u > 0
    b = 0
    while not u % p:
        b += 1
        u //= p
    return b


def small():
    rows = roots = nontriv = congruences = 0
    for p in range(3, 240):
        if not prime(p):
            continue
        for n in (3, 5):
            for x in range(2, 900):
                a = vp(G(x, n), p)
                if not a:
                    continue
                rows += 1
                if p == n:
                    assert x % n == 1 and a == 1
                    continue
                assert (p-1)%n == 0
                roots += 1
                r = x % p
                for j in range(1, a+1):
                    assert G(r, n) % p**j == 0 and (x-r) % p**j == 0
                    if j == a:
                        break
                    deriv = sum(i*r**(i-1) for i in range(1, n))
                    r += (-G(r,n)//p**j * pow(deriv, -1, p) % p) * p**j
                    nontriv += 1
    for x in range(7, 730):
        if not prime(x):
            continue
        R = [u for u in range(1, x) if G(u, 3)%x == 0]
        for a,b in product(R,repeat=2):
            residue = pow(a*b, -1, x)
            assert (residue == a == b) if a == b else (residue == 1)
            congruences += 1
    for t in range(1, 800):
        value = G(-t, 5)
        assert 0 < value <= t**4
        for x in range(2, 33):
            assert (t**4*G(x,5)-value) % (1+t*x) == 0
    print("Local payments, unramified, extra lifts, cube-root pairs:",
          rows,roots,nontriv,congruences)


def windows():
    # Relax primality and integrality. Keep G3(y)=uv, G5(x)=B*l*r
    # and the incoming shifts B=t*x+l exactly over the rationals.
    count = 0
    for seed, t0,t1,t2 in product([11,23,37],range(1,4),range(1,4),range(1,4)):
        y0 = F(seed)
        u = F(seed**2 + seed + 1, 2)
        b0 = t0*u+y0
        left = G(u,5)/(b0*y0)
        x = G(left,3)/u
        b1 = t1*x+left
        right = G(x,5)/(b1*left)
        v = G(right,3)/x
        b2 = t2*v+right
        assert u*v*b1**2 == x**6*I(x,5)**2*I(left,3)*I(right,3)
        ratio = b0*b2*t1**6/(b1**4*t0*t2)
        e0,e1,e2 = y0/(t0*u),left/(t1*x),right/(t2*v)
        assert ratio == ((1+e0)*(1+e2)*I(x,5)**2*I(left,3)
                         *I(right,3)/(1+e1)**6)
        assert ratio > 1
        count += 1
    print("Exact rational windows with relaxed prime and size conditions:",count)


def residual_count():
    # Enumerate simple small residual graphs of max degree 2.
    # Exclude components lacking any boundary incidence.
    tested = 0
    for k in range(1,7):
        for types in product((2,4), repeat=k):
            edges = [(a,b) for a in range(k) for b in range(a) if types[a]!=types[b]]
            for mask in range(1<<len(edges)):
                adj = [set() for _ in types]
                for j,(a,b) in enumerate(edges):
                    if mask>>j & 1:
                        adj[a].add(b)
                        adj[b].add(a)
                if any(len(row)>2 for row in adj):
                    continue
                seen = set()
                for a in range(k):
                    if a in seen:
                        continue
                    stack,vertices = [a],set()
                    while stack:
                        b = stack.pop()
                        if b in vertices:
                            continue
                        vertices.add(b)
                        stack += list(adj[b]-vertices)
                    seen |= vertices
                    ends = sum(len(adj[b])<2 for b in vertices)
                    assert ends in (0,1,2)
                    if ends:
                        assert len(vertices)<=2*sum(types[b]==4 for b in vertices)+1
                    else:
                        assert all(len(adj[b])==2 for b in vertices)
                    tested += 1
    print("Components of finite alternating graphs inspected:",tested)


def arithmetic():
    # Threshold 2^2000, delta=1/1000. All checks on rational exponents.
    d = F(1,1000)
    assert 3-2*d > F(29,10)
    assert (1-F(10,29))/2 > F(3,10)
    assert F(1,2)+d < F(51,100)
    assert F(29,10)*F(3,10) == F(87,100)
    assert F(29,10)*F(1,4) > F(3,5)
    assert 64*(1+d)+(1+d)+48*d < 80
    assert 4*8*(1+d)+65*d < 80
    assert F(1,4)-113*d > 80*d
    assert 14*F(1,28000)==d/2
    assert 2**8002+56029**14 * 10**9 * 2**4 * 2**14 * 2000**3 * 30**2 < 2**10000
    # Upper and lower perturbation estimates at the smallest allowed scale.
    t = F(1,2**600)
    assert (1+2*t)**6 < 1+20*t and 20*t < F(1,2**500)
    z = F(1,2**1740)
    assert (1+z)**6 <= 1+7*z and 7*z < F(1,4*2**1020)
    assert F(1,2*2**1020)>F(1,2**1200)
    for e in range(1,31):
        for h in range(1,31):
            for f in [1,2,10,100]:
                assert h+5*e+20*e*(4*f+25) <= h+500*e*(1+f)
    rng = Random(5197)
    for _ in range(1000):
        # Generate a composition with enough weight for the grid rounding.
        cuts = [0]+sorted(rng.randrange(56029) for _ in range(13))+[56028]
        k = [b-a for a,b in zip(cuts,cuts[1:])]
        assert sum(k)-14==56014
        assert sum(F(a,28000) for a in k)-14*F(1,28000) == 2+d/2
    for q in range(7, 1000):
        if not prime(q) or q%5 != 4:
            continue
        assert all(G(x,5)%q for x in range(q))
    print("Rational inequalities and exponent grid checks passed.")


if __name__=="__main__":
    small()
    windows()
    residual_count()
    arithmetic()
    print("FM52 finite checks passed.")

