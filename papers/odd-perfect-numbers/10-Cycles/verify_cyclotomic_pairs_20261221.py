"""Exact finite checks for the cyclotomic pairing note. Python 3.9+, SymPy."""
import itertools as it
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from math import gcd, prod
import sympy as s

assert __debug__
t = s.symbols('t')


@lru_cache(None)
def poly(d):
    return s.cyclotomic_poly(d, t, polys=True)


@lru_cache(None)
def phi_value(d, x):
    return int(poly(d).eval(x))


def pairs(d, xs, twists):
    # Count at shared primes independently of the norm calculation.
    vs = [phi_value(d, x) for x in xs]
    qs = set()
    for a, b in it.combinations(vs, 2):
        qs.update(int(q) for q in s.factorint(gcd(a, b)) if d % q)
    out = Counter()
    for q in qs:
        h = Counter()
        for x, u, m in zip(xs, twists, vs):
            if m % q:
                continue
            assert s.n_order(x, q) == d
            root = pow(x, pow(u, -1, d), q)
            while m % q == 0:
                h[root] += 1
                m //= q
        for z in h:
            y = pow(z, -1, q)
            if y > z:
                out[q] += min(h[z], h[y])
    return +out


def rem(d, expr):
    return s.Poly(expr, t, domain=s.ZZ).rem(poly(d)).as_expr()


def test(d, xs, twists, report=False):
    assert d % 2 and d >= 3 and len(xs) == len(twists) and len(xs) > 0
    assert all(gcd(u, d) == 1 and 0 < u < d for u in twists)
    assert all(x >= 3 and x % 2 for x in xs)
    I = prod(Q(x*x+x+1, x*x) for x in xs)
    assert I <= 2
    w = prod(phi_value(d, x) for x in xs)
    hits = pairs(d, xs, twists)
    c = prod(q**e for q, e in hits.items())
    assert w % (c*c) == 0
    a = b = 1
    for x, u in zip(xs, twists):
        a = rem(d, a*(x-t**u))
        b = rem(d, b*(x-t**(d-u)))
    assert abs(int(s.resultant(poly(d).as_expr(), a, t))) == w
    # Compute the divided difference as an exact polynomial in the quotient.
    num = s.Poly(a-b, t, domain=s.QQ)
    den = s.Poly(t-t**(d-1), t, domain=s.QQ)
    div = (num*den.invert(poly(d).set_domain(s.QQ))).rem(poly(d).set_domain(s.QQ))
    assert all(u.q == 1 for u in div.all_coeffs())
    norm = abs(int(s.resultant(poly(d).as_expr(), div.as_expr(), t)))
    assert norm % (c*c) == 0
    assert not (a == b and (max(twists)*2 < d or sum(twists) % d))
    m = poly(d).degree()
    if norm:
        assert c*c <= norm
        # Exact rational upper bounds via log I < 2(y+y^3/(3(1-y^2))).
        y = (I-1)/(I+1)
        upper = 2*(y+y**3/(3*(1-y*y)))
        assert Q(norm, w) <= (Q(49,24)*upper**2)**(m//2)
        assert Q(norm, w) < Q(991,1000)**m
        if s.isprime(d):
            assert Q(norm, w) <= (2*sum(Q(1,x) for x in xs)**2)**(m//2)
        if d == 3:
            assert Q(norm, w) <= sum(Q(1,x) for x in xs)**2
    if report:
        print(f'd={d} bases={xs} twists={twists} paired={dict(sorted(hits.items()))}')
        print(f'  W={w} C={c} W/C^2={w//(c*c)} norm(D)={norm} real={a==b}')
        if not norm:
            print('  real product =', a)
        if not norm and d == 3:
            assert Q(c*c,w) > Q(49,24)*(I-1)**2
    return c, norm


def interval_checks():
    r = t
    for d in range(3, 2002, 2):
        # Check the initial and tail coefficients used in the composite proof.
        if s.isprime(d):
            continue
        def A(j):
            u = d // gcd(j, d)
            return Q(int(s.mobius(u)), int(s.totient(u)))
        assert A(2) == A(1) == A(4) >= -Q(1,48)
        if d != 9:
            assert A(1)-A(3) <= Q(3,8)
            assert A(3)-A(5) <= Q(3,4)
        else:
            assert A(1)-A(3) == Q(1,2) and A(3)-A(5) == -Q(1,2)
    assert Q(13,24) < Q(6,11)
    y = Q(1,3)
    log2_upper = 2*(y+y**3/3+y**5/(5*(1-y*y)))
    assert Q(49,24)*log2_upper**2 < Q(991,1000)**2
    assert s.factor((2-2*r)/(2+r+r*r)-Q(6,11)) == s.factor((1-3*r)*(2*r+10)/(11*(2+r+r*r)))
    print('Coefficient checks through d=2001 and rational constant checks passed.')


def mixed():
    # A single target q=31 is reached in orders 3 and 5.
    q = 31
    rows = [(5, 3), (157, 5)]
    assert all(phi_value(d,x) % q == 0 and phi_value(d,x) % (q*q) for x,d in rows)
    g = next(i for i in range(2,q) if s.n_order(i,q)==15)
    def h(a):
        return sum(pow(g, a*(15//d), q)==x%q for x,d in rows)
    mass = sum(min(h(a),h(-a)) for a in range(15) if gcd(a,15)==1)
    assert mass == 2
    f = prod(x-t**(15//d) for x,d in rows)
    fc = prod(x-t**(15-15//d) for x,d in rows)
    nf = abs(int(s.resultant(poly(15).as_expr(), f, t)))
    nd = abs(int(s.resultant(poly(15).as_expr(), f-fc, t)))
    assert nf == prod(phi_value(d,x)**(8//poly(d).degree()) for x,d in rows)
    assert 0 < nd and nd % q**mass == 0
    I = prod(Q(x*x+x+1,x*x) for x,d in rows)
    assert I <= 2 and Q(nd,nf) < 3**4*(I-1)**8
    print(f'Mixed d=3,5 at 31, overlap={mass}/8, norm(H-Hbar)={nd}, norm(H)={nf}.')


def main():
    print('SymPy', s.__version__)
    interval_checks()
    mixed()
    for d, xs in [(3,(7,11,23)), (5,(53,71,89)), (7,(11,47,97)),
                  (9,(5,23,43,137)), (15,(7,71)), (21,(13,53)),
                  (3,(5**3,7**3,11**3))]:
        test(d, xs, (1,)*len(xs), True)
    xs = (19,29,37,107)
    c, norm = test(3, xs, (1,2,2,1), True)
    assert (c,norm) == (7*13*67*127,0)
    test(3, xs, (1,1,1,1), True)
    n = nontrivial = real = 0
    for d in (3,5,7,9,15):
        units = [i for i in range(1,d) if gcd(i,d)==1]
        for xs in it.combinations(tuple(s.primerange(5,48)),2):
            for u in units:  # normalize first twist by conjugating
                c, norm = test(d,xs,(1,u))
                n += 1
                nontrivial += (c>1)
                real += (norm==0)
    print(f'Normalized two-source cases={n}, C>1 in {nontrivial}, real in {real}.')
    # A small independent count check for the 14:20 UTC handoff only.
    print('Odd primes below 50021 and 200002:', *(int(s.primepi(b-1))-1 for b in (50021,200002)))
    print('All assertions passed. These are finite tests, not a proof of nonexistence.')


if __name__ == '__main__':
    main()

