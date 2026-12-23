"""Exact finite checks for the square cut. Python 3.9+, standard library."""
from math import gcd, prod, isqrt
from itertools import product
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def F(p):
    return p*p+p+1


def v(x, q):
    k = 0
    while x % q == 0:
        x //= q
        k += 1
    return k


def primes(n):
    return [p for p in range(3, n+1, 2)
            if all(p % d for d in range(3, isqrt(p)+1, 2))]


def charge(p, q):
    return min(q-1, max(0, p-q))


def check(S):
    S = sorted(S, reverse=True)
    A = prod(p*p for p in S)
    f = prod(F(p) for p in S)
    g = gcd(A, f)
    D, U = A//g, f//g
    roots = [q for q in S if D % q == 0]
    assert D % prod(roots) == 0 and U % 3**len(S) == 0
    if S:
        assert S[0] in roots and S[0] <= D < U
    for i, q in enumerate(S, 1):
        assert i*q <= 9*D
        if q not in roots:
            hits = [p for p in S for _ in range(v(F(p), q))]
            assert max(hits) * 2 > 3*q
            assert sum(charge(p, q) for p in hits) >= q-1
    for y in S:
        if y**3 < S[0]**2:
            continue
        upper = [p for p in S if p >= y]
        loss = 0
        for p in upper:
            slots = sum(v(F(p), q) for q in upper)
            assert slots <= 2
            used = sum(v(F(p), q)*charge(p, q) for q in upper)
            assert used <= p-1
            loss += p-1-used
        assert y*sum(2*p <= 3*y for p in upper) <= 3*loss
        assert loss <= sum(q-1 for q in roots if q >= y)
    return A, D, U


def test_mixed():
    count = 0
    for es in product((0, 1, 2, 4, 5, 8), repeat=6):
        rows = list(zip((3, 5, 7, 13, 19, 31), es))
        n = prod(p**e for p, e in rows)
        f = prod(sum(p**k for k in range(e+1)) for p, e in rows)
        H = prod(p**e for p, e in rows if e != 2 or p == 3)
        B = prod(p*p for p, e in rows if e == 2 and p % 3 == 2)
        S = [p for p, e in rows if e == 2 and p % 3 == 1]
        A, D, U = check(S)
        X = H*(f//gcd(f, n) >> v(f, 2))
        assert A*B*H == n and X % U == 0 and B <= X
        assert n <= H*X**(1+2*len(S))
        count += 1
    print("mixed exponent vectors", count)


def test_rows():
    P = [p for p in primes(15000) if p % 3 == 1]
    hits = defaultdict(list)
    for p in P:
        for q in P:
            hits[q].extend([p]*v(F(p), q))
    count = 0
    for q, ps in hits.items():
        for i, p in enumerate(ps):
            for r in ps[:i]:
                assert 2*max(p, r) > 3*q
                assert charge(p, q)+charge(r, q) >= q-1
                count += 1
    assert F(7) % 19 == F(11) % 19 == 0
    check([907,1291,1429])
    assert v(F(229), 181) == 1 and v(F(313), 181) == 2
    assert v(F(1291), 907) == v(F(1429), 907) == 1
    assert charge(1291, 907)+charge(1429, 907) == 906
    print("primes in class", len(P), "pairs of valuation units", count)
    print("229 and 313 overspend 181 by one unit")
    print("1291 and 1429 attain the charge bound at 907")


if __name__ == "__main__":
    test_rows()
    P = (7, 13, 19, 31, 61, 67, 181, 229, 313, 907, 1291, 1429)
    for mask in range(2**len(P)):
        check([p for i, p in enumerate(P) if mask >> i & 1])
    print("subsets", 2**len(P))
    test_mixed()
    count = 0
    for mask in range(1, 4096):
        T = [p for j,p in enumerate(primes(41)) if mask >> j & 1]
        m = prod(p*p for p in T)
        d = m//gcd(m, prod(F(p) for p in T))
        assert d*(16 if 3 in T else 1) > 2**len(T)
        count += 1
    print("FM43 first twelve odd primes, nonempty subsets", count)
    print("finite checks passed")
