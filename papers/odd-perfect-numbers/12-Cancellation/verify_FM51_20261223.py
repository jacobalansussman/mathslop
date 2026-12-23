"""FM51. Finite arithmetic tests only. Run with Python 3.9+ and no -O."""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def prime(x):
    return x >= 2 and all(x % j for j in range(2, isqrt(x) + 1))


def G(x, n):
    return n if x == 1 else (x**n - 1) // (x - 1)


def val(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def factors(n):
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n


@lru_cache(None)
def divs(n):
    return [i for i in range(1, n+1) if n % i == 0]


def order(q, x):
    r = q % x
    assert r
    j = 1
    while r != 1:
        r = r*q % x
        j += 1
    return j


@lru_cache(None)
def cyclo(q, m):
    a, b = divmod(q**m - 1, prod(cyclo(q, j) for j in divs(m)[:-1]))
    assert b == 0
    return a


def layers():
    nlayers = ram = clean = imperfect = extra = 0
    primes = [p for p in range(5, 105) if prime(p) and p % 4 == 1]
    for q in primes:
        masks = set()
        for d in range(3, 402, 2):
            m = 2*d
            P = cyclo(q, m)
            t = d // prod(factors(d))
            assert val(P-1, q) == t
            assert val(P**(q-1) - 1, q) == t
            assert m // gcd(m, 15) >= 2*t
            assert P > m
            nlayers += 1
            ell = max(factors(m))
            if P % ell == 0:
                assert ell != q and val(P, ell) == 1
                e = order(q, ell)
                assert m == e * ell**val(m, ell)
                ram += 1
                if val(ell**(q-1)-1, q) == t:
                    assert ell not in masks
                    masks.add(ell)
                    extra += 1
            if P < 10**10:
                primitive = []
                for x in factors(P):
                    f = order(q, x)
                    if f == m:
                        primitive.append(x)
                    else:
                        assert x == ell
                assert primitive
                imperfect += 1
        for x in range(3, 1201, 2):
            if not prime(x) or x == q:
                continue
            m = order(q, x)
            for n in (3, 5, 7, 11, 13, 17, 19, 23, 29):
                b = val(G(x, n), q)
                if b and m % 2 == 0 and b % 2 == 0:
                    assert n != q and val(x**(q-1)-1, q) >= b
                    clean += 1
    print("Even layers, small fully factored, ramified, matching valuations, even returns:",
          nlayers, imperfect, ram, extra, clean)


def group_test():
    pairs = groups = 0
    for h in range(3, 102, 2):
        if not prime(h):
            continue
        grouped = {}
        for x in range(3, 1601, 2):
            if x == h or not prime(x):
                continue
            m = order(h, x)
            for n in (3, 5):
                b = val(G(x, n), h)
                if not b:
                    continue
                if m == 1:
                    assert h % x == 1
                # Every distinct factor of the cofactor would have to return.
                cofactor = G(x, n) // h**b
                assert (pow(cofactor, 15, x) == 1) == (15*b % m == 0)
                if 15*b % m:
                    continue
                pairs += 1
                grouped.setdefault(m, {})[x] = (n, b)
        for m, rows in grouped.items():
            groups += 1
            assert (h**m - 1) % prod(rows) == 0
            # Test the bound on a subset below the abundancy threshold.
            units = count = 0
            num = den = 1
            for x, (n, b) in rows.items():
                if num * G(x, n) > 2 * den * x**(n-1):
                    continue
                num *= G(x, n)
                den *= x**(n-1)
                units += b
                count += 1
            assert units < 4*m and count < 4*gcd(m, 15)
    print("Order-compatible pairs and nonempty groups:", pairs, groups)


def lift(x, residue, j, steps=0):
    # y = residue + x*j modulo x^2, with y = 11 modulo 30.
    y = (residue + x*j) % (x*x)
    y += ((11-y)*pow(x*x, -1, 30) % 30) * x*x
    y += steps*30*x*x
    while not prime(y):
        y += 30*x*x
    return y


def triples():
    cases = low = pos = neg = 0
    seen = set()
    example = None
    for x in range(7, 600, 2):
        if not prime(x) or x % 30 not in (7, 13, 19):
            continue
        for r in range(1, x):
            if G(r, 3) % x:
                continue
            j0 = -(G(r, 3)//x)*pow(2*r+1, -1, x) % x
            for j1 in (0, 1, 2, 3):
                j2 = (r+2*j0-j1) % x
                if len({j0, j1, j2}) != 3:
                    continue
                for off0, off2 in ((0, 0), (8, 0), (0, 12)):
                    z = lift(x, r, j0, off0)
                    y = lift(x, r, j1)
                    w = lift(x, r, j2, off2)
                    if w < y:
                        w, y = y, w
                    assert all(p % 30 == 11 and prime(p) for p in (z, y, w))
                    assert val(G(z, 3), x) >= 2
                    assert val(G(y, 3), x) == val(G(w, 3), x) == 1
                    assert (z*y*w - G(x, 5)) % (x*x) == 0
                    # Product can pass the first two places but exceeds the target.
                    assert z*y*w > G(x, 5)
                    s = (y+w-2*z)//x
                    assert s % 30 == 0 and s % x == r
                    a, b, c = ((p-s)//x for p in (y, w, z))
                    assert s == a+b-2*c
                    assert all(v % 30 == 11*pow(x, -1, 30) % 30 for v in (a,b,c))
                    u = G(s, 3)//x
                    U = u+(2*s+1)*c
                    V = 2*u+(2*s+1)*(a+b)+s+2
                    assert U % x == V % x == 0 and V == 2*U+2*u*x
                    if y < x:
                        low += 1
                        k, l = (z-y)//x, (w-y)//x
                        t = G(y, 3)//x
                        A = (t+(2*y+1)*k)//x
                        B = 2*t+y+2+(2*y+1)*l
                        assert (t+(2*y+1)*k) == A*x and A >= 3
                        assert B > 0 and B % x == 0
                        m = (2*k+y-l)//x
                        assert m % 30 in (17,23,29)
                        seen.add(m > 0)
                    if s > 0:
                        pos += 1
                    else:
                        neg += 1
                    cases += 1
                    if not example and val(G(z, 3), x) == 2:
                        example = x,z,y,w
    assert seen == {True,False} and pos and neg
    print("Modular triples, small neighbor, positive and negative s:", cases, low, pos, neg)
    print("Example (x, doubled supplier, other suppliers):", example)


def bounds():
    assert {11*pow(x, -1, 30)%30 for x in (7,13,19)} == {17,23,29}
    assert F(7,6)*(2+F(1,11)+F(1,30)) < 3
    assert F(7,48)*(2+F(1,11)+(3+F(2,11))/30) < 1
    assert F(7,6*31) < F(1,25)
    assert F(7,6)*(1+F(2,25))**3 < F(3,2)
    assert F(2,25)*(1+F(1,30)+F(1,900)) < F(1,10)
    assert F(3,2)*(F(8,17)+F(2,289)) < 1
    assert F(3,2)*F(6,17) < 1
    for j in range(1, 2001):
        assert 2*len(list(factors(j))) <= len(divs(j))
    profiles = 0
    for t,e2,e4 in product(range(51), repeat=3):
        if e4 < t or e4 > 4*t:
            continue
        internal = 4*t-e4
        s = (internal+2*e2)//2
        assert 2*(s+t) <= 5*(e2+e4)
        profiles += 1
    for r,D,h in product(range(41), repeat=3):
        B = r+D+h
        assert 1+h+11*(2*r+D+10)+590*(B+1) <= 701+612*B
        assert 1+h+11*(2*r+D+10+59) <= 760+612*B
    print("Finite incidence profiles:", profiles)


if __name__ == "__main__":
    payments = tuple(val(G(x, n), 31) for x, n in ((439, 3), (3257, 5)))
    assert prime(439) and prime(3257) and prime(31)
    assert payments == (2, 2) and max(payments) <= 2 < sum(payments)
    print("Mixed payments into the same column at 31:", payments)
    bounds()
    layers()
    group_test()
    triples()
    print("All finite FM51 checks passed.")
