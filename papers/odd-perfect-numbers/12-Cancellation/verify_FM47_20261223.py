"""Finite tests for Two-step returns (FM47). Python 3.9+, standard library."""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def prime(x):
    return x > 1 and all(x % d for d in range(2, isqrt(x) + 1))


def val(x, b):
    assert x > 0 and b > 1
    s = 0
    while x % b == 0:
        s += 1
        x //= b
    return s


def factors(m):
    d = 2
    while d * d <= m:
        if m % d == 0:
            e = val(m, d)
            yield d, e
            m //= d**e
        d = 3 if d == 2 else d + 2
    if m > 1:
        yield m, 1


def row(b, a):
    return (b**(a + 1) - 1) // (b - 1)


def sigma(m):
    return prod(row(q, e) for q, e in factors(m))


def triangle(b, n, u, q, h, lift):
    mod = q**h if lift else q
    v = u * (1 - q) if lift else u
    scale = 2 if lift else 1
    seen = set()
    x = 1
    while scale * x < mod:
        y = x
        while scale * abs(y) < mod:
            assert y % mod not in seen and pow(y, n, mod) == 1
            seen.add(y % mod)
            y *= v
        x *= b
    assert len(seen) <= n


def local():
    count = powers = tests = pure = 0
    hits = []
    for b in range(2, 2001):
        if not prime(b):
            continue
        a = 1
        while b**a <= 10**8:
            count += 1
            n = a + 1
            r = row(b, a)
            y = r // gcd(r, 2)
            total = 0
            for q, e in factors(y):
                powers += 1
                m = q**e
                assert pow(b, n, m) == 1
                v = row(q, e)
                s = val(v, b)
                total += s
                u = v // b**s
                assert v % q == 1 and (v * (1 - q)) % m == 1
                if u == 1:
                    pure += 1
                    if q == 2:
                        assert s == 1
                    elif e == 1:
                        assert b == 2 and prime(s) and n % s == 0
                    else:
                        assert n % (q**(e - 1)) == 0
                elif m <= 100000:
                    tests += 1
                    for h in range(1, e + 1):
                        triangle(b, n, u, q, h, False)
                        triangle(b, n, u, q, h, True)
            assert total == val(sigma(y), b)
            if total >= a + (b == 2):
                hits.append((b, a))
            a += 1
    expected = []
    for p in range(2, 29):
        b = 2**p - 1
        if prime(b):
            if 2**(p - 1) <= 10**8:
                expected.append((2, p - 1))
            if b <= 2000:
                expected.append((b, 1))
    assert sorted(hits) == sorted(expected)
    assert row(5, 5) == 2 * 3**2 * 7 * 31
    assert val(row(3, 41), 7) == 2 and row(7, 2) == 3 * 19
    triangle(3, 42, 19, 7, 2, True)
    assert row(3, 4) == 121 and row(11, 2) == 7 * 19
    assert val(row(5, 4), 11) == val(row(71, 4), 11) == 1
    print("prime rows, target powers, triangle examples, pure powers:", count, powers, tests, pure)
    print("weight-one rows in range:", hits)


def mersenne():
    cases = composite = intervals = 0
    for p in range(2, 60):
        if not prime(p):
            continue
        m = 2**p - 1
        fs = list(factors(m))
        cases += 1
        v = val(sigma(m), 2)
        if fs == [(m, 1)]:
            assert v == p and sigma(2**(p - 1) * m) == 2**p * m
            continue
        composite += 1
        assert v < p
        small = []
        for q, a in fs:
            assert (q - 1) % (2 * p) == 0
            s = val(q + 1, 2)
            u = (q + 1) >> s
            k, r = divmod(p, s)
            assert u > 1 and u**k >= q + 2**r
            assert u**p >= 2**(s * s)
            if u < p:
                small.append((s, u))
            assert val(row(q, a), 2) == (s + val(a + 1, 2) - 1 if a % 2 else 0)
        for (s, u), (t, w) in combinations(sorted(small), 2):
            assert t > s and (w << (t - s)) > p
            intervals += 1
    # Two actual short odd parts for one larger prime exponent.
    p = 1931
    assert prime(p)
    for s, u, q in [(3, 483, 3863), (5, 1569, 50207)]:
        assert prime(q) and pow(2, p, q) == 1 and q + 1 == (u << s)
        assert u < p and u**p >= 2**(s*s)
    assert (1569 << 2) > 1931
    intervals += 1
    # Exercise spacing where the order condition is relaxed to q = 1 mod 2p.
    artificial = 0
    for p in (11, 23, 59, 101, 191, 467):
        data = []
        for s in range(1, 130):
            u = pow(2, 1 - s, p)
            if u % 2:
                data.append((s, u))
        for (s, _), (t, w) in combinations(data, 2):
            assert (w << (t - s)) > p
            artificial += 1
    # Exact enclosure of c = atanh(lambda) - lambda via positive series.
    e2 = F(1)
    term = F(1)
    for i in range(1, 29):
        term *= F(2, i)
        e2 += term
    lo, hi = F(929873495, 10**9), F(929873496, 10**9)
    assert lo**2 < 1 - 1 / e2 < 1 - 1 / (e2 + term) < hi**2
    def partial(x):
        return sum(x**(2 * j + 1) / (2 * j + 1) for j in range(1, 100))
    assert F(72758, 100000) < partial(lo)
    assert partial(hi) + hi**201 / (201 * (1 - hi**2)) < F(72759, 100000)
    print("complete prime exponents, composites, interval pairs incl. 1931, relaxed pairs:",
          cases, composite, intervals, artificial)
    print("0.72758 < c_star < 0.72759 (rational enclosure)")


def graph():
    # All partial functions on four labels without self-loops. Complete all
    # unselected directed edges in every possible way subject to reciprocity.
    labels = range(4)
    maps = configurations = cuts = 0
    edges = {(i, j) for i in labels for j in labels if i != j}
    for dest in product(*[[None] + [j for j in labels if j != i] for i in labels]):
        maps += 1
        chosen = {(i, j) for i, j in enumerate(dest) if j is not None}
        need = chosen | {(j, i) for i, j in chosen}
        rest = sorted(edges - need)
        reverse = {(j, i) for i, j in chosen if dest[j] != i}
        assert not (reverse & chosen)
        ancestors = []
        cycles = set()
        for i in labels:
            walk = []
            j = i
            while j is not None and j not in walk:
                walk.append(j)
                j = dest[j]
            if j is not None:
                cycles.add(frozenset(walk[walk.index(j):]))
        for c in cycles:
            assert all(dest[i] in c for i in c)
            if len(c) >= 3:
                assert all((dest[i], i) in reverse for i in c)
        for i, j in chosen:
            if any(i in c for c in cycles):
                continue
            a = {i}
            for _ in labels:
                a |= {u for u, v in chosen if v in a}
            assert j not in a and not any(u not in a and v in a for u, v in chosen)
            ancestors.append(a)
        for mask in range(1 << len(rest)):
            configurations += 1
            all_edges = need | {e for k, e in enumerate(rest) if (mask >> k) & 1}
            # Mixed synthetic integer valuations with exact column capacities.
            wt = {(i, j): 1 + (2*i + j + mask) % 4 for i, j in all_edges}
            cap = [sum(w for (i, j), w in wt.items() if j == v) for v in labels]
            assert reverse <= all_edges - chosen
            # Distinct tails pay distinct reverse primes. Check the factorial.
            primes = (3, 5, 7, 11)
            assert prod(primes[j] for i, j in reverse) >= factorial(1 + len(reverse))
            for a in ancestors + list(cycles):
                cuts += 1
                missing = sum(cap[j] for j in a) - sum(w for (i, j), w in wt.items() if i in a and j in a)
                assert missing == sum(w for (i, j), w in wt.items() if i not in a and j in a)
    print("maps, compatible supports per map summed, mixed cut checks:", maps, configurations, cuts)


def pair_test():
    # Endpoint inequalities in the exponent-one case for any odd base >= 3.
    n = 0
    for q in range(3, 150, 2):
        for h in range(1, 15):
            m = q**h
            u = m - row(q, h - 1)
            assert 2 * u > m and (2*m - 1)*u > row(q, 2*h - 1)
            n += 1
    for b in range(3, 40, 2):
        for a in range(1, 21):
            for q in (3, 5, 7, 11, 13):
                if b == q:
                    continue
                for e in (1, 2, 4, 9):
                    exact = F(row(b, a)*row(q, e), b**a*q**e)
                    limit = F(b*q, (b-1)*(q-1))
                    assert 0 < limit - exact <= F(2, min(b**a, q**e))
                    assert (limit - exact)*exact.denominator*b*q >= 1
    print("exponent-one inequalities:", n)


if __name__ == "__main__":
    local()
    mersenne()
    graph()
    pair_test()
    print("All finite tests passed. Synthetic graphs need not be arithmetically realizable.")
