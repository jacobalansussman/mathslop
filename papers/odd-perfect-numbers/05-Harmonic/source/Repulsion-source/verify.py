"""Finite checks for Repulsion.md, Python 3.10+ standard library.
These check supporting identities, not (H) or the asymptotic theorem.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def coefficients():
    p = F(1015, 1000) + F(1, 2)
    q = F(515, 1000)
    assert p == F(101, 100)*F(3, 2)
    for n in range(7, 10001):
        scale = 3 + F(2*n, 101)
        assert (p + q*scale)/(n-scale) < F(812, 1000)
        assert (p-F(495, 1000))/(n-1) <= F(17, 100)
    assert F(812, 1000) + F(17, 100) < 1
    for a in range(4, 1002, 2):
        m = 10*a-a//2+2
        assert F(43*m*m, 384*a) > F(197*m, 192)
    return 10000-7+1


def odd_primes(n):
    ans = []
    while not n % 2:
        n //= 2
    p = 3
    while n > 1:
        if n % p == 0:
            ans.append(p)
            while n % p == 0:
                n //= p
        p += 2
    return ans


def recurrence():
    # eta + eta^-1 = trace. The norm of eta^j + 1 is T_j+2.
    # Compare the odd-divisor product with the norm obtained by
    # recursively stripping all proper factors of X^m+1.
    cases = 0
    for trace in range(3, 13):
        t = [2, trace]
        cyclo = {}
        for m in range(1, 501):
            t.append(trace*t[-1]-t[-2])
            proper = [j for j in range(1, m) if m % j == 0 and (m//j) % 2]
            denom = prod(cyclo[j] for j in proper)
            cyclo[m], rem = divmod(t[m]+2, denom)
            assert rem == 0 and cyclo[m] > 0
            roots = odd_primes(m)
            value = F(1)
            for h in range(len(roots)+1):
                for sub in combinations(roots, h):
                    value *= F(t[m//prod(sub)] + 2)**((-1)**h)
            assert value == cyclo[m]
            cases += 1
    # c=3, eta=2+sqrt(3), alpha=sqrt(3)*eta^j with j odd.
    a, b = 1, 0
    for j in range(1, 121):
        a, b = 2*a+3*b, a+2*b
        if j % 2:
            x, U = (3*b-1)//2, a//2
            assert x % 3 == 1 and x*x+x+1 == 3*U*U
            assert 2+2*(a*a+3*b*b) == 16*U*U
    return cases


def deletion():
    # Split into residual coordinates. Every projection output must
    # determine its residual and the ordered tuple after one deletion.
    cases = 0
    for s in (2, 3, 4):
        fibers = defaultdict(set)
        outputs = defaultdict(set)
        decoding = {}
        for m in range(1, 24001):
            factors = odd_primes(m)
            if len(factors) < s:
                continue
            z, row = m, []
            for p in factors[::-1][:s]:
                w = 1
                while z % p == 0:
                    w *= p
                    z //= p
                row.append(w)
            fibers[z].add(tuple(row))
            for i in range(s):
                word = tuple(row[:i]+row[i+1:])
                val = z*prod(word)
                assert decoding.setdefault(val, (z, word)) == (z, word)
                outputs[z].add(val)
            cases += 1
        for z, rows in fibers.items():
            assert len(rows)**(s-1) <= len(outputs[z])**s
        assert sum(map(len, fibers.values()))**(s-1) <= len(decoding)**s
    return cases


def cycles():
    beta = F(23, 7)
    v = [F(j*j+3, 2*j+1) for j in range(6)]
    count = 0
    for n in range(1, 7):
        for f in product(range(n), repeat=n):
            seen, i = {}, 0
            while i not in seen:
                seen[i] = len(seen)
                i = f[i]
            length = len(seen)-seen[i]
            val = F(1)
            for _ in range(length):
                val *= 2*v[i]/(beta*v[f[i]])
                i = f[i]
            assert val == (2/beta)**length
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Lengths:", coefficients())
    print("Cyclotomic identities:", recurrence())
    print("Index decompositions:", deletion())
    print("Directed maps:", cycles())
