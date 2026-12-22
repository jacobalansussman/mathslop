#!/usr/bin/env python3
"""Finite arithmetic checks for JR40. Use Python 3.9+ without -O."""
from itertools import product
from math import isqrt, prod, gcd

if not __debug__:
    raise RuntimeError("Assertions required")


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def vp(n, p):
    assert n > 0 and p > 1
    j = 0
    while n % p == 0:
        n //= p
        j += 1
    return j


def geom(x, a):
    return (x ** (a + 1) - 1) // (x - 1)


def sigma_plus_one_mod(p, A, m):
    s = 1
    for _ in range(A):
        s = (s * p + 1) % m
    return (s + 1) % m


def check_lift():
    # Test both directions without assuming that p or q is prime.
    n = hits = 0
    for a in range(1, 121):
        for u in range(3, 100, 2):
            if not prime(u):
                continue
            H = 1 + (2*u - 1) * (u - 1)**(2*a)
            j = vp(H, u)
            assert (j >= 3) == ((2*a + 2 + u) % (u*u) == 0)
            for b in range(2, 14, 2):
                p = geom(u, b)
                d = sigma_plus_one_mod(p, 2*a, u**(b + 1))
                found = d != 0 and d % (u**b) == 0
                assert found == (b == j - 1)
                hits += int(found)
                n += 1
    print("Direct valuation comparisons:", n, "exact matches to b:", hits)


def check_small():
    # All possible u divide a+1. Only b determined by H can work.
    table = []
    possible = []
    for a in range(1, 40):
        for u in range(3, a + 2, 2):
            if not prime(u) or (a + 1) % u:
                continue
            b = vp(1 + (2*u - 1) * (u - 1)**(2*a), u) - 1
            if b < 2:
                continue
            table.append((a, u, b))
            p = geom(u, b)
            q = geom(p, 2*a)
            assert vp(q+1, u) == b
            if b % 2 == 0 and prime(p) and q % 4 == 1:
                possible.append((a, u, b, p))
    assert table == [(2,3,3), (9,5,4), (11,3,2), (20,3,2), (20,7,2),
                     (29,3,4), (34,5,2), (38,3,2)]
    assert possible == [(20,3,2,13), (34,5,2,31), (38,3,2,13)]
    print("Small cases (a,u,b) with b>=2:", table)
    print("After even b, prime p, q=1 mod 4 (q primality untested):", possible)
    # For t>=3 the product of t distinct odd primes is at least 5*7*3^(t-2).
    assert 5*7*3 >= 20*3 + 1
    assert 3*(20*3+1) > 20*4+1


def rank(rows, p):
    # Gaussian elimination over a prime field.
    a = [list(x) for x in rows]
    k = 0
    for j in range(len(a[0])):
        i = next((i for i in range(k, len(a)) if a[i][j] % p), None)
        if i is None:
            continue
        a[i], a[k] = a[k], a[i]
        t = pow(a[k][j], -1, p)
        a[k] = [(t*x) % p for x in a[k]]
        for i in range(k+1, len(a)):
            t = a[i][j]
            a[i] = [(x - t*y) % p for x, y in zip(a[i], a[k])]
        k += 1
    return k


def check_joint():
    p = 31
    pairs = list(zip([5, 67, 191, 563, 811], [149, 211, 397, 769, 1327]))
    assert len({u for pair in pairs for u in pair}) == 10
    for pair in pairs:
        for i, u in enumerate(pair):
            assert prime(u) and u % p == (5, 25)[i]
            assert vp(geom(u, 2), p) == 1
    classes = [[], []]
    for x in product((0, 1), repeat=5):
        R = prod(pair[i] for i, pair in zip(x, pairs))
        k = sum(x)
        passes = R % p == 1
        assert passes == (R**2 % p == 1) == (k in (1, 4))
        assert passes == ((k-1)*(k-4) % p == 0)
        classes[int(passes)].append((1,) + x)
    assert [len(v) for v in classes] == [22, 10]
    assert [rank(v, p) for v in classes] == [6, 6]
    print("Five-block split: 10 pass, 22 fail; both affine ranks 6 modulo 31")
    print("One quadratic test separates all 32 assignments")


def check_cut_ranks():
    results = []
    for h in (3, 5, 7, 11, 13, 17):
        p = next(i for i in range(3, 10000, 2) if (i-1) % h == 0 and prime(i))
        roots = [r for r in range(2, p) if pow(r, h, p) == 1]
        assert len(roots) == h - 1
        # Realize all nonidentity roots by separate primes on two sides.
        choices = {r: [] for r in roots}
        for u in range(3, 100000, 2):
            if u % p in choices and prime(u) and vp(geom(u, h-1), p) == 1:
                choices[u % p].append(u)
                if all(len(v) >= 2 for v in choices.values()):
                    break
        assert all(len(v) >= 2 for v in choices.values())
        left = [v[0] for v in choices.values()]
        right = [v[1] for v in choices.values()]
        eq = [[(u*v-1) % p for v in right] for u in left]
        mask = [[int(x == 0) for x in row] for row in eq]
        assert rank(eq, p) == 2 and rank(mask, p) == h-1
        results.append((h, p, rank(eq,p), rank(mask,p)))
    print("Cut ranks (h,p,equation,indicator):", results)


def determinant(m):
    # Fraction-free elimination with row swaps.
    a = [row[:] for row in m]
    prev = sign = 1
    for i in range(len(a)-1):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            sign = -sign
        for k in range(i+1, len(a)):
            for j in range(i+1, len(a)):
                num = a[i][i]*a[k][j] - a[k][i]*a[i][j]
                assert num % prev == 0
                a[k][j] = num // prev
        prev = a[i][i]
    return sign*a[-1][-1]


def check_resultants():
    # Multiplication by 1 + sum(X^j for 0<=j<=A) in Z[X]/(1+...+X^(e-1)).
    checked = 0
    for e in range(2, 16):
        for A in range(2, 42, 2):
            mat = []
            for k in range(e-1):
                c = [0]*e
                c[k] += 1
                for j in range(A+1):
                    c[(j+k) % e] += 1
                mat.append([x-c[-1] for x in c[:-1]])
            d = abs(determinant(mat))
            assert 0 < e*d <= 4**(e-1)
            for u in (3,5,7,11,13,17,19,23,29,31,37,41,43):
                for x in range(2,u):
                    if pow(x,e,u) == 1 and sigma_plus_one_mod(x,A,u) == 0:
                        assert d % u == 0
                        checked += 1
    print("280 nonzero determinants and bounds; common-root incidences:", checked)


def check_exception():
    for u in (3,5,7,11):
        for b in (2,4,6):
            assert gcd(u, 1-u) == 1
            assert ((1-u)*geom(u,b)-1) % u**(b+1) == 0
    assert geom(3,4) == 11**2
    assert 3**4 % 11 != 1
    assert all((geom(11,A)+1) % 3 == 2 for A in range(2, 202, 2))
    print("Repunit exception 3^4 -> 11^2 checked; general exclusion is symbolic")


if __name__ == "__main__":
    check_lift()
    check_small()
    check_joint()
    check_cut_ranks()
    check_resultants()
    check_exception()
    print("PASS (finite checks only, no proof of the external classification)")
