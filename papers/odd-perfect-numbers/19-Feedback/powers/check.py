"""Exact finite checks for the supplier sizes note. Run with Python 3."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt


def geometric(x, d):
    return (x**d - 1) // (x - 1)


def nu(n, p):
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


@lru_cache(None)
def order(x, p):
    y = x % p
    assert y
    for i in range(1, p):
        if y == 1:
            return i
        y = y * x % p
    raise AssertionError("nonunit")


@lru_cache(None)
def valuations(n):
    """Used only for the small rank fixtures."""
    result = {}
    q = 2
    while q * q <= n:
        if n % q == 0:
            result[q] = nu(n, q)
            n //= q ** result[q]
        q += 1
    if n > 1:
        result[n] = 1
    return result


def rank(vectors):
    """Sparse rational row elimination with prime-indexed columns."""
    basis = {}
    for row in vectors:
        r = {p: Fraction(v) for p, v in row.items() if v}
        while r:
            p = min(r)
            f = r[p]
            if p not in basis:
                basis[p] = {q: c / f for q, c in r.items()}
                break
            for q, v in basis[p].items():
                r[q] = r.get(q, 0) - f * v
                if not r[q]:
                    del r[q]
    return len(basis)


def main():
    primes = [p for p in range(3, 200, 2)
              if all(p % q for q in range(2, isqrt(p) + 1))]
    counts = Counter()
    full = defaultdict(list)
    small = defaultdict(dict)
    for x in primes:
        for d in range(3, 26, 2):
            g = geometric(x, d)
            for p in primes:
                if g % p:
                    continue
                counts["edges"] += 1
                e = nu(g, p)
                w = g // p**e
                assert x**d == 1 + (x - 1) * w * p**e
                if x < 80 and d <= 7:
                    small[p].setdefault(x, (d, e, w))
                k = order(x, p)
                assert d % k == 0
                if d != k:
                    assert 3 * k <= d and p**e <= x**k * d
                    counts["proper"] += 1
                else:
                    full[p].append((x, d, e))
                    ell = min(valuations(d))
                    if d > ell:
                        assert w % geometric(x, d // ell) == 0
                        assert w ** (2 * ell) >= x ** (d - 1)
                        counts["composite"] += 1
                t = order(p, x)
                for A in range(2, 81):
                    n = nu(geometric(p, A), x)
                    if not n:
                        continue
                    assert A % t == 0
                    if t == 1:
                        assert n == nu(A, x)
                        counts["reverse_one"] += 1
                    else:
                        assert n == nu(geometric(p, t), x) + nu(A // t, x)
                        counts["reverse_lifting"] += 1

    for p, rows in full.items():
        for (x, d, e), (y, f, j) in combinations(rows, 2):
            g = gcd(d, f)
            if g == 1:
                continue
            assert x != y
            M = p ** min(e, j)
            assert x**d * y**(f // g) > M**2
            assert y**f * x**(d // g) > M**2
            counts["separations"] += 1

    for p, rows in small.items():
        for m in range(2, 5):
            for bases in combinations(rows, m):
                values, inputs = [], [{p: 1}]
                for x in bases:
                    d, e, w = rows[x]
                    T = (x - 1) * w
                    inputs.extend([{x: 1}, valuations(T)])
                    v = Counter({x: d})
                    v[p] -= e
                    v.subtract(valuations(T))
                    assert Fraction(x**d, T * p**e) == Fraction(x**d, x**d - 1)
                    values.append(v)
                assert rank(values) == m
                assert rank(inputs + values) == rank(inputs) >= m
                counts["independent_form_samples"] += 1
                if rank(inputs) < len(inputs):
                    counts["dependent_input_samples"] += 1

    for label in ("edges", "proper", "composite", "reverse_one",
                  "reverse_lifting", "separations", "independent_form_samples",
                  "dependent_input_samples"):
        assert counts[label] > 0
        print(label, counts[label])


if __name__ == "__main__":
    main()
