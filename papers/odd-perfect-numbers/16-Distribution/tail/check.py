"""Exact finite checks for the reciprocal-tail note. Run with Python 3.9+."""
from fractions import Fraction
from itertools import combinations
from math import gcd, prod


def factor(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = 1
    return out


def geometric(p, n):
    return (p ** n - 1) // (p - 1)


def split(s, targets):
    w = s
    for q in targets:
        while w % q == 0:
            w //= q
    return w, s // w


def roots():
    checked = 0
    for d in range(3, 406, 2):
        fs = factor(d)
        for n in range(3, 44, 2):
            count = sum(pow(x, n, d) == 1 for x in range(d))
            assert count == prod(gcd(n, (q - 1) * q ** (a - 1))
                                 for q, a in fs.items())
            assert count <= n * prod(gcd(n, q - 1) for q in fs)
            assert count <= n ** len(fs)
            checked += 1
    return checked


def relations(primes):
    # Rank-one projection with overlapping bases and cofactor supports.
    checks = 0
    for q in (3, 7, 11, 13, 19, 31):
        rows = []
        for p in primes:
            for n in (3, 5, 7, 9, 15):
                w, gamma = split(geometric(p, n), [q])
                if gamma > 1:
                    a = factor(gamma)[q]
                    assert gamma == q ** a and w % p
                    rows.append((p, n, w, a))
        for (p, n, w, a), (u, k, v, b) in combinations(rows, 2):
            if p == u:
                continue
            x = Fraction(p ** n, (p - 1) * w) ** b
            y = Fraction(u ** k, (u - 1) * v) ** a
            assert x != y
            assert x / y == Fraction(p ** n, p ** n - 1) ** b / (
                Fraction(u ** k, u ** k - 1) ** a)
            checks += 1
    assert checks > 100
    return checks


def support(primes):
    checks = 0
    for p in primes:
        for n in range(3, 24, 2):
            s = geometric(p, n)
            for targets in ((3,), (7, 13), (3, 5, 7, 11, 13, 19)):
                w, gamma = split(s, targets)
                assert w * gamma == s and gcd(w, prod(targets)) == 1
                assert (p ** n - 1) % gamma == 0
                if w ** 2 <= p ** 3:
                    assert gamma ** 2 >= p and w <= p ** 2
                for k in (3, 5, 7):
                    if n % k == 0:
                        assert s % geometric(p, k) == 0
                checks += 1
    return checks


def cost(primes):
    # Compare log costs exactly via integer products.
    checks = 0
    for k in range(1, len(primes)):
        target = sum(Fraction(1, p) for p in primes[:k])
        for size in range(len(primes) + 1):
            for subset in combinations(primes, size):
                if sum(Fraction(1, p) for p in subset) >= target:
                    assert prod(subset) >= prod(primes[:k])
                    checks += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    bases = [p for p in range(3, 300, 2) if factor(p) == {p: 1}]
    print("Root counts checked:", roots())
    print("Cofactor splits checked:", support(bases))
    print("Nonzero logarithmic forms checked exactly:", relations(bases))
    print("Reciprocal cost comparisons checked:", cost(bases[:10]))
