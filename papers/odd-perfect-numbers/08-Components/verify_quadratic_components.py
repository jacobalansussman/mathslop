"""Exact certificates for Odd-perfect-quadratic-components.md. Python 3.9+."""
from fractions import Fraction as F
from functools import lru_cache
from math import prod, isqrt


@lru_cache(None)
def factors(n):
    assert n > 0
    ans = set()
    p = 2
    while p*p <= n:
        if n % p == 0:
            ans.add(p)
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        ans.add(n)
    return frozenset(ans)


def B(p):
    return p*p + p + 1


def forced(p, special):
    # Only a subset of the forced primes is needed to obtain a contradiction.
    n = (p+1)//2 if special else B(p)
    if not special and p == 3737657091169:
        divisors = {181, 26042690887}
    elif not special and p == 934415109937:
        divisors = {61, 79}
    else:
        assert n < 10**15
        divisors = factors(n) - {3}
    assert all(d != 3 and n % d == 0 and factors(d) == {d} for d in divisors)
    return divisors


def exclude(j, pending, seen=frozenset(), q=None):
    """The real support may contain additional primes, including an unseen q."""
    primes = pending | seen
    if min(primes) <= 3**(j//2):
        return 1
    split = {p for p in primes if p % 3 == 1}
    if len(split) > j + 1 or len((split & seen) - {q}) > j:
        return 1
    assert pending, ('unresolved branch', j, seen, q)
    p = min(pending)
    rest = pending - {p}
    done = seen | {p}
    leaves = 0
    for special in (False, True):
        if special and (q is not None or p % 12 != 1):
            continue
        newq = p if special else q
        if len((split & done) - {newq}) > j:
            leaves += 1
            continue
        extra = forced(p, special) - done
        leaves += exclude(j, rest | extra, done, newq)
    return leaves


def checks():
    for j in (2, 4):
        x = 3**j
        cases = {}
        for d in range(x+1, (3*x+1)//2):
            if d % 2 and d % 3 and min(factors(d)) > isqrt(x):
                cases[d] = exclude(j, factors(d))
        print('j', j, 'D and leaves', cases)
        assert list(cases) == ({2:[11,13], 4:[83,89,97,101,103,107,109,113,121]}[j])

    primes = [p for p in range(2, 100) if factors(p) == {p}]
    assert [q for q in primes if q % 12 == 1 and q < 97] == [13,37,61,73]
    assert all(factors(h) == {h} for h in (7,19,31,37))
    assert B(29) % 13 == 0
    top = [p for p in primes if p >= 31][:15]
    assert len(top) == 15
    large = prod(F(p,p-1) for p in top)/(1-F(2,29*6))
    assert large < F(4,3)
    print('j=6 bound', large)
    assert F(19,81)+F(2,79*6) < F(5,18)
    assert F(7,6)*F(19,18)*F(14,13) < F(4,3)
    assert [p for p in primes if p > 9 and p % 3 == 1][:4] == [13,19,31,37]
    assert prod(F(p,p-1) for p in (13,19,31,37))*F(83,82) < F(4,3)
    assert F(6,27)+F(1,82) < F(5,18)
    assert F(5,4)/(1-F(10,243)) < F(4,3)

    for q, a, b, omitted in (
        (97, F(1,9), F(2,5), []),
        (37, F(1,6), F(1,4), [(1,0)]),
        (13, F(2,7), F(2,5), [(1,0),(1,1),(2,0),(1,2)]),
    ):
        assert a*a*q > 1 and b*b*(19 if q == 37 else 7) > 1
        if q == 13:
            for u,v in omitted:
                n = 13**u * 7**v
                p = isqrt(n)
                assert B(p) != n or p in (3,9)
        if q == 37:
            assert all(B((s+1)//2) > s for s in (37,61,73))
        bound = F(1,q-1) + F(6,5)*(a/((1-a)*(1-b))
                                      - sum(a**u*b**v for u,v in omitted))
        print('k=0 group', q, 'log bound', bound)
        assert bound < F(5,18)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    checks()
