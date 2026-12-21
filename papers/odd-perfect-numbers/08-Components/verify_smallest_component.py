"""Exact finite test of the proposed inequality. Run with python3 -B."""

from collections import Counter
from math import gcd, isqrt

LIMIT = 10**8


def primes(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n - p*p)//p + 1)
    return (p for p in range(2, n + 1) if sieve[p])


def factor(n):
    assert n > 0 and n % 2 == 1
    p = 3
    while p*p <= n:
        a = 0
        while n % p == 0:
            n //= p
            a += 1
        if a:
            yield p, a
        p += 2
    if n > 1:
        yield n, 1


def check():
    counts = Counter()
    small = []
    matches = []

    def record(m, s, minimum, kind):
        if not (4*m < 3*s and s < 2*m):
            return
        assert s % 4
        counts[kind] += 1
        u = s // gcd(m, s)
        x = u // gcd(2, u)
        if x < minimum:
            small.append((m, x, minimum))
        if gcd(x, m) != 1 or x <= 1:
            return
        if kind == 'nonsquare' and isqrt(x)**2 != x:
            return
        ff = list(factor(x))
        if len(ff) != 1:
            return
        p, a = ff[0]
        if s*((p**(a+1)-1)//(p-1)) % 4 != 2:
            return
        assert x >= minimum, (m, x, minimum)
        counts[kind+' eligible'] += 1
        matches.append((m, x, minimum))

    square_parts = []
    for r in range(3, isqrt(LIMIT)+1, 2):
        f = list(factor(r))
        s = 1
        for p, a in f:
            s *= (p**(2*a+1)-1)//(p-1)
        y = min(p**(2*a) for p, a in f)
        if len(f) >= 2:
            record(r*r, s, y, 'square')
        if 5*r*r <= LIMIT and s < 2*r*r:
            square_parts.append((r, s, y))

    # Exactly one odd exponent, at q, with q and that exponent both 1 mod 4.
    for q in primes(LIMIT//9):
        if q % 4 != 1:
            continue
        z = q
        while 9*z <= LIMIT:
            w = (q*z-1)//(q-1)
            for r, s, y in square_parts:
                m = z*r*r
                if m > LIMIT:
                    break
                if r % q:
                    record(m, s*w, min(y, z), 'nonsquare')
            z *= q**4

    print('counts', dict(counts))
    print('small odd numerator before shape test (m,x,minimum)', sorted(small))
    print('eligible (m,x,minimum)', sorted(matches))
    print('by distinct prime count', dict(Counter(len(list(factor(m))) for m,_,_ in matches)))
    assert counts == {'square':1797, 'nonsquare':489295,
                      'square eligible':3, 'nonsquare eligible':12}
    assert sorted(small) == [(117,7,9), (796797,547,729)]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check()
