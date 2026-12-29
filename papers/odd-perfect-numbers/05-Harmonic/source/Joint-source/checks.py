"""Exact checks for Joint ramification of divisor-sum Frey curves.

Python 3.12, SymPy 1.14. The proof uses the threshold comparisons and the
complete small p=ell test. Other computations illustrate the claims.
"""
import sys
from collections import Counter
from fractions import Fraction
from math import comb, gcd, prod
from itertools import product
import sympy as sp

if not __debug__:
    sys.exit("Run without -O to enable the exact checks.")


def rep(x, m):
    return (x**m - 1) // (x-1)


def valuation(n, p):
    assert n > 0 and p >= 2
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def finite_proof():
    assert sum((-1)**(i-1)*Fraction(9, 40)**i / i for i in range(1, 5)) > Fraction(1, 5)
    for x in [3, 4]:
        assert x**340 * 40**1000 > 49**1000 * (x-1)**235
    assert 67**16 < 3**67
    print("Logarithm comparisons and threshold 67 passed.")
    counts = {}
    for p in sp.primerange(5, 67):
        counts[p] = 0
        for m in range(2, 17):
            if m % 2 == 0 and (m % 4 != 2 or p % 4 != 1):
                continue
            s = rep(p, m)
            assert valuation(s, 2) == (m % 2 == 0)
            s //= 2**valuation(s, 2)
            assert s > 1
            a, b = p**m-1, 1
            while (g := gcd(a, s)) != 1:
                a, b = a//g, b*g
            assert a*b == p**m-1 and b % s == 0 and gcd(a, b) == 1
            y, exact = sp.integer_nthroot(b, p)
            assert not exact and y**p < b < (y+1)**p
            # Second computation by factoring the odd part of the divisor sum.
            rs = sp.factorint(s)
            vs = [valuation(p**m-1, r) for r in rs]
            assert any(v % p for v in vs)
            assert prod(r**v for r, v in zip(rs, vs)) == b
            counts[p] += 1
    print("p=ell short rows checked:", counts, "Total:", sum(counts.values()))


def degree_three():
    z, t = sp.symbols("z t")
    poly = 3*z**4 - 4*(1+t)*z**3 + 6*t*z**2 - t**2
    assert sp.factor(sp.discriminant(poly, t)) == 16*z**3*(z-1)**3
    # All signed factor pairs of 9 from (2u-3-2v)(2u-3+2v)=9.
    us = set()
    for a in (1, -1, 3, -3, 9, -9):
        b = 9//a
        if (a+b+6) % 4 == 0 and (b-a) % 4 == 0:
            us.add((a+b+6)//4)
    assert us == {-1, 0, 3, 4}
    ts = {r for u in us for r in sp.solve(poly.subs(z, sp.Rational(u, 3)), t)}
    assert ts == {sp.Rational(-5, 27), 0, 1, sp.Rational(32, 27)}
    print("Three-isogeny parameters:", sorted(ts))


def rank(A, ell):
    a = [[int(x) % ell if ell else Fraction(x) for x in row] for row in A]
    k = 0
    for j in range(len(a[0])):
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        v = pow(a[k][j], -1, ell) if ell else 1/a[k][j]
        for i in range(k+1, len(a)):
            if a[i][j]:
                m = v*a[i][j]
                for c in range(j, len(a[i])):
                    a[i][c] -= m*a[k][c]
                    if ell:
                        a[i][c] %= ell
        k += 1
    return k


def iterate(blocks, ell):
    nxt = Counter()
    for d, count in blocks.items():
        if ell and d % ell == 0:
            nxt[d] += 2*count
        else:
            if d > 1:
                nxt[d-1] += count
            nxt[d+1] += count
    return nxt


def jordan_checks():
    tests = 0
    for ell in (0, 5, 7, 11):
        for d in range(1, 15):
            J = sp.eye(d)
            for i in range(d-1):
                J[i, i+1] = 1
            M = sp.kronecker_product(sp.Matrix([[1,1],[0,1]]), J) - sp.eye(2*d)
            blocks = iterate(Counter({d: 1}), ell)
            power = sp.eye(2*d)
            for a in range(1, d+2):
                power = power*M
                assert rank(power.tolist(), ell) == sum(c*max(j-a,0) for j,c in blocks.items())
                tests += 1
        blocks = Counter({1: 1})
        mat = sp.eye(1)
        for s in range(1, 41):
            blocks = iterate(blocks, ell)
            assert sum(j*c for j,c in blocks.items()) == 2**s
            assert sum(blocks.values()) <= 2**(s-1)
            if not ell:
                assert sum(blocks.values()) == comb(s, s//2)
            if s <= 6:
                mat = sp.kronecker_product(mat, sp.Matrix([[1,1],[0,1]]))
                assert rank((mat-sp.eye(2**s)).tolist(), ell) == 2**s-sum(blocks.values())
                tests += 1
    print("Independent Jordan matrix ranks:", tests)


def even_controls():
    for u in (2, 3, 5, 7, 13, 17, 19, 31):
        P = 2**u-1
        assert sp.isprime(P)
        N = 2**(u-1)*P
        assert rep(2, u)*rep(P, 2) == 2*N
        bs = [valuation(t*(t-1), P) for t in (2**u, P**2)]
        assert bs == [1, 2]
        for ell in (5, 7, 11, 13, 17):
            if P == ell:
                continue
            mats = [sp.Matrix([[1, 2*b], [0, 1]]) for b in bs]
            assert rank((sp.kronecker_product(*mats)-sp.eye(4)).tolist(), ell) == 2
        print("Even perfect control", N, "largest prime", P, "v(Delta)", [2*b for b in bs])


def prime_selection():
    count = drops = 0
    for p, h in product((3, 5, 7, 11, 13), (17, 19, 23, 29)):
        factors = sp.factorint(rep(p,h))
        r = min(int(t) for t, v in factors.items() if t != h and v <= 2)
        assert sp.isprime(r) and p % r != 1
        assert sp.n_order(p, r) == h
        c = valuation(p**h-1, r)
        for ell in (5, 7, 11, 13):
            # Force loss of the selected prime r by increasing v_r(m).
            k = ell-c
            m = h*r**k
            assert pow(p, m, r**ell) == 1 and pow(p, m, r**(ell+1)) != 1
            F = h*r**(k*(k+1)//2)
            assert r**((ell-2)*(ell-1)//2) <= F
            drops += 1
        count += 1
    print("Low-valuation primitive selections:", count, "constructed losses:", drops)


def depth_checks():
    n = 0
    for q, d, j, u in product((5, 7, 11, 13, 17), range(1, 6), range(1, 10), (1,2,3,4)):
        p = 1 + u*q**d
        modulus = q**(d+j+1)
        x = pow(p, q**(j-1), modulus)
        y = sum(pow(x, i, modulus) for i in range(q)) % modulus
        assert y % q == 0 and valuation(y//q-1, q) == d+j-1
        n += 1
    print("Exact cyclotomic valuation checks:", n)


if __name__ == "__main__":
    finite_proof()
    degree_three()
    jordan_checks()
    even_controls()
    prime_selection()
    depth_checks()
    print("All finite checks passed.")
