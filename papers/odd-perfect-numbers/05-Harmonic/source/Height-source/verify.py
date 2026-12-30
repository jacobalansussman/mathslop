"""Finite consistency checks for Height.md. Run with Python 3.10+ without -O.
No asymptotic estimate or nonexistence result is inferred from these checks.
"""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb, fsum, gcd, isclose, log, prod

stats = Counter()


def factors(n):
    result = {}
    d = 3
    assert n > 0 and n % 2 == 1
    while d * d <= n:
        while n % d == 0:
            result[d] = result.get(d, 0) + 1
            n //= d
        d += 2
    if n > 1:
        result[n] = 1
    return result


def valuation(n, q):
    assert n > 0
    v = 0
    while n % q == 0:
        v += 1
        n //= q
    return v


def order(p, q):
    assert p != q
    z = p % q
    d = 1
    while z != 1:
        d += 1
        z = z * p % q
    return d


def xlogx(x):
    return 0 if not x else x * log(x)


def entropy(xs):
    return xlogx(fsum(xs)) - fsum(xlogx(x) for x in xs)


def check(a):
    primes = list(a)
    n = prod(p ** e for p, e in a.items())
    s = {p: (p ** (a[p]+1) - 1) // (p - 1) for p in primes}
    sigma = prod(s.values())
    g = gcd(n, sigma)
    U, V = sigma // g, n // g
    stats["numbers"] += 1
    if U**2 <= n:
        stats["small_numerator"] += 1
    for seq in [primes, primes[::-1]]:
        rem = dict(a)
        counts = {}
        kept = {}
        for p in seq:
            kept[p] = 1
            for q in primes:
                raw = valuation(s[p], q)
                m = counts[p,q] = min(raw, rem[q])
                rem[q] -= m
                kept[p] *= q**m
                if raw:
                    d = order(p, q)
                    length = a[p] + 1
                    assert length % d == 0 and (q-1) % d == 0
                    assert raw <= valuation(p**d - 1, q) + valuation(length, q)
                    e = max(0, m - valuation(length, q))
                    assert pow(p, q-1, q**e) == 1 % (q**e)
                    stats["incidences"] += 1
                    if e >= 2:
                        stats["repeated_after_lifting"] += 1
        assert prod(kept.values()) == g
        assert prod(s[p] // kept[p] for p in primes) == U
        assert prod(q ** rem[q] for q in primes) == V
        rows = [[counts[p,q] * log(q) for q in primes] for p in primes]
        cols = list(zip(*rows))
        R = [fsum(row) for row in rows]
        C = [fsum(col) for col in cols]
        assert fsum(abs(x-y) for x,y in zip(R,C)) <= 2 * log(U) + 1e-9
        hdiff = fsum(entropy(row) for row in rows) - fsum(entropy(col) for col in cols)
        assert isclose(hdiff, fsum(map(xlogx,R))-fsum(map(xlogx,C)), abs_tol=1e-8)
        for p in primes:
            q = max(primes, key=lambda z: counts[p,z]*log(z))
            m = counts[p,q]
            if not m:
                continue
            A, remainder = divmod(p**(a[p]+1)-1, q**m)
            assert not remainder and A >= p-1
            assert A == (p-1)*(s[p]//kept[p])*(kept[p]//q**m)


def check_products():
    # Model the strict size cutoff of (10) directly, before log rounding.
    primes = [p for p in range(3, 504, 2) if factors(p) == {p: 1}]
    for q in primes:
        for e in (1, 2, 3, 4):
            pool = [p for p in primes if p != q and pow(p,q-1,q**e)==1]
            for j in range(1, 5):
                used = [p for p in pool if p**j < q**e]
                if not used:
                    continue
                values = {prod(t) for u in range(j+1)
                          for t in combinations_with_replacement(used,u)}
                assert len(values) == comb(len(used)+j,j) <= q-1
                assert all(x < q**e and pow(x,q-1,q**e)==1 for x in values)
                stats["product_tests"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    for n in range(3, 100002, 2):
        check(factors(n))
    for j in range(1, 61):
        check({3:2*j,5:2*j+1,7:2*j,11:2,13:4,19:2,31:2,37:6,61:2,127:1})
    check_products()
    print("Passed:", dict(sorted(stats.items())))
