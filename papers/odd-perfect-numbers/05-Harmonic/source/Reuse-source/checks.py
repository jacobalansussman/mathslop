"""Finite checks accompanying Prime reuse across two generations of divisor sums.

Run with assertions enabled. No numerical test below certifies (V) or its
geometric applications. Values compared as integers or symbolic expressions.
"""
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd, prod
import sympy as sp

if not __debug__:
    sys.exit("Run without -O to enable checks.")


def S(y, b):
    return (y**(b+1)-1)//(y-1)


@lru_cache(None)
def factors(v):
    return {int(r): int(a) for r, a in sp.factorint(v).items()}


def verify_radical(values):
    """Two independent decompositions of the loss from a joint radical."""
    total = prod(values)
    count = Counter()
    for v in values:
        count.update(factors(v))
    radical = prod(count)
    repeats = prod(q**(a-1) for q, a in count.items())
    assert radical*repeats == total
    seen = 1
    lost = 1
    for v in values:
        r = prod(factors(v))
        lost *= (v//r)*gcd(seen, r)
        seen = int(sp.ilcm(seen, r))
    assert (radical, repeats) == (seen, lost)
    for a,b in combinations(values, 2):
        assert repeats % gcd(a,b) == 0
    return repeats


def rows():
    assert 11**7 - 1 == 10*43*45319
    assert S(43, 2) == 3*631
    assert S(45319, 2) == 3*127*5390701
    assert gcd(S(43, 2), S(45319, 2)) == 3
    groups, pairs, collisions, same = [], 0, 0, 0
    for p, m in product(sp.primerange(3, 43), (3, 5, 7, 11, 13)):
        x = p**m
        recipients = [q for q in factors(S(p,m-1)) if q < 200000]
        for q, r in combinations(recipients, 2):
            for b,d in product((1,2,3,4), repeat=2):
                verify_radical([x-1, S(q,b), S(r,d)])
                same += 1
        for q in recipients:
            groups.append((p,x,q,S(q,2)))
    for (p,x,q,u), (r,y,s,v) in combinations(groups, 2):
        if p == r or q == s:
            continue
        verify_radical([x-1, y-1, u, v])
        pairs += 1
        collisions += int(gcd(u,v)>1)
    assert collisions > 0 and same > 0
    print("Shared recipient example: gcd(S_2(43), S_2(45319)) = 3")
    print("Same-source tests:", same, "Cross-source tests:", pairs,
          "Cross-source second-output gcds > 1:", collisions)


def identities():
    x = sp.Symbol("x")
    assert sp.cancel(1/(x-1)-1/x-1/(x*(x-1))) == 0
    ntests = 0
    for n in range(1, 6):
        ys = sp.symbols("y0:"+str(n))
        c = sp.Symbol("c")
        f = 1+c*prod(ys)
        for pos in range(n):
            jac = sp.eye(n)
            for j, y in enumerate(ys):
                jac[pos,j] = sp.cancel(sp.diff(f,y)*y/(f-1))
            assert jac.det() == 1
            assert sp.cancel(jac.det()/f - (1/(f-1)-1/f)*(f-1)) == 0
            ntests += 1
    for b in range(1, 26):
        poly = sum(x**i for i in range(b+1))
        assert sp.gcd(poly,sp.diff(poly,x)) == 1 and poly.subs(x,0) == 1
        assert sp.expand((x-1)*poly-x**(b+1)+1) == 0
    print("Logarithmic coordinate changes:", ntests, "Simple root checks:", 25)


def rotation_check():
    x = sp.Symbol("x")
    assert sp.Poly(x**10 - 5**11,x,domain=sp.QQ).is_irreducible
    f = sp.cyclotomic_poly(10,x)
    # If zeta is primitive of order 10, zeta + zeta^-1 gives a quadratic unit.
    assert sp.rem((2*(x+x**9)-1)**2 - 5, f, x) == 0
    tests = 0
    for d in range(2, 15):
        for a in range(1, d):
            if gcd(a,d) != 1:
                continue
            p = int(sp.nextprime(d))
            assert sp.Poly(x**d - p**a, x, domain=sp.QQ).is_irreducible
            tests += 1
    assert not sp.Poly(x**6-5**9,x,domain=sp.QQ).is_irreducible
    print("Irreducible binomials:", tests, "plus d=10 cyclotomic intersection and a noncoprime control")


def coefficient_check():
    # Count contributions after including 2R+C-z. Scale log q to 1.
    tests = 0
    for b in range(1, 101):
        c = max(0,b-2)
        j = b if b <= 5 else 0
        u = 2*j+c
        if b == 1:
            assert u-1 == 4-3
        else:
            assert u >= 4
            if b <= 5:
                assert u-b >= 4-2
        tests += 1
    # Compare the full inequalities over several recipients and sizes.
    tuples = 0
    for bs in product(range(1,10),repeat=3):
        if bs.count(1)>1 or sum(b%2 for b in bs)>1:
            continue
        for ts in product((1,2,5,13),repeat=3):
            mass = sum(ts)
            extra = sum(max(b-2,0)*t for b,t in zip(bs,ts))
            second = sum(b*t for b,t in zip(bs,ts) if b<=5)
            before = 2*(mass+second)+extra
            if 1 in bs:
                z = ts[bs.index(1)]
                assert before-z >= 6*mass-3*max(ts)
            else:
                assert before >= 6*mass
                for b,t in zip(bs,ts):
                    if b<=5 and all(c%2==0 for c in bs):
                        assert before-b*t >= 6*mass-2*max(ts)
            tuples += 1
    print("Coefficient checks:", tests, "Three-recipient cases:", tuples)


def small_outputs():
    x = sp.Symbol("x")
    tests = 0
    for m in (3*5,5*7,7*11,3*5*7,5*7*11,7*11*13):
        vals = [int(sp.cyclotomic_poly(d,x).subs(x,3)) for d in sp.divisors(m) if d > 1]
        assert prod(vals)==S(3,m-1)
        assert max(vals)<=4**int(sp.totient(m))
        if m<50:
            assert all(q<=max(vals) for q in factors(S(3,m-1)))
        tests += 1
    print("Composite-length factorizations:", tests)


def split_checks():
    x = sp.Symbol("x")
    c = [1,-13,91,-507,2535,-10985,41743,-142805,428415,-1113879,2599051,-4826809,4826809]
    F = sum(a*x**j for j,a in enumerate(c))
    assert sp.expand(F*F.subs(x,-x) - sp.cyclotomic_poly(13,13*x**2)) == 0
    assert sp.Poly(F,x,domain=sp.QQ).is_irreducible
    assert F.subs(x,1) == 1803647 and sp.isprime(F.subs(x,1))
    assert sp.gcd(F+1,(13*x**2)**39-1)==169*x**4+13*x**2+1
    assert all(F.subs(x,a)%4==3 for a in (1,3))
    # Elementary expansion of L_+(sqrt(13) x) in Q[zeta_13] via its Gauss sum.
    z = sp.Symbol("z")
    mod = sp.cyclotomic_poly(13,z)
    gauss = sum(int(sp.legendre_symbol(j,13))*z**j for j in range(1,13))
    assert sp.rem(gauss**2-13,mod,z)==0
    coeff = [sp.Integer(1)]
    for j in range(1,13):
        a = sp.rem(-int(sp.legendre_symbol(j,13))*gauss*z**j,mod,z)
        coeff = [sp.rem(y + a*v,mod,z) for y,v in zip(coeff+[0],[0]+coeff)]
    assert coeff==c
    tests = 0
    tiny = {}
    for p in sp.primerange(5,1000):
        if p % 8 != 5:
            continue
        def chi(x):
            a = pow(int(x), (p-1)//2, p)
            return -1 if a == p-1 else a
        trace = sum(chi(v**3-v) for v in range(p))
        candidates = sum(chi(v)==1 and chi(v*v-1)==-1 for v in range(p))
        assert 4*candidates == p-3-trace
        assert trace**2 <= 4*p
        assert 3*candidates <= p-1
        assert (p*(1-2*((p-1)//4)))%4==3
        if p<41:
            tiny[p]=candidates
        tests += 1
    assert tiny == {5:0,13:4,29:4,37:8}
    print("Split-polynomial identity and gcd verified for 13, exceptional counts:", tiny)
    print("Character and parity checks for primes 5 mod 8 below 1000:", tests)


if __name__ == "__main__":
    rows()
    identities()
    rotation_check()
    coefficient_check()
    small_outputs()
    split_checks()
    print("All finite checks passed.")
