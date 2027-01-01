"""Check all two-new-prime extensions of the Descartes square.

The bounds and completeness proof are in README.md. Uses plain integer
arithmetic. The candidate list for q is a superset; no q primality test
is required. Run with Python 3.10 or later, with assertions enabled.
"""

from math import gcd, isqrt, prod


def geometric(x, a):
    return (x ** (a + 1) - 1) // (x - 1)


def primes_leq(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\0\0"
    for d in range(2, isqrt(n) + 1):
        if sieve[d]:
            for j in range(d * d, n + 1, d):
                sieve[j] = 0
    return [p for p in range(n + 1) if sieve[p]]


def candidates(t, D, divisors, p, a):
    U = t * geometric(p, a)
    L = (t + 1) * p**a - U
    assert L > 0 and p >= t + 2
    # k >= 2. The upper bound is strict, so the extra endpoint is harmless.
    lo = 1 + U // L
    hi = 1 + (U * (p + 1) + D * p**a) // (L * (p + 1))
    pool = set(range(lo, hi + 1))
    for u in range(a + 1):
        for d in divisors:
            V = d * p**u
            if L > V:  # k = 0
                pool.add(1 + U // (L - V))
            # k = 1
            pool.add(1 + (U + V) // L)
    return sorted(q for q in pool if p < q < p**2)


def verify():
    if not __debug__:
        raise SystemExit("Please run Python with assertions enabled.")
    seed = (3, 7, 11, 13)
    Y = prod(p**2 for p in seed)
    T = prod(geometric(p, 2) for p in seed)
    H = gcd(Y, T)
    t, D = T // H, Y // H
    assert (Y, t, D) == (9_018_009, 22_021, 11_011)
    assert t + 1 == 2 * D and gcd(Y, t) == 1 and t == 19**2 * 61
    assert max(p * geometric(p, 2) for p in seed) == 2379 < t
    print("Seed square, odd label and denominator:", Y, t, D)
    divisors = [d for d in range(1, D + 1) if D % d == 0]
    primes = [p for p in primes_leq(3 * t + 2) if p > t]
    assert primes[0] == t + 6
    pairs = [(a, b) for a in range(2, 17, 2) for b in range(2, 13, 2)
             if a <= 4*b and b <= 2*a and (a <= 6 or b <= 4)]
    print("Allowed exponent pairs:", pairs)
    triples = tests = hits = 0
    for p in primes:
        for a in sorted({a for a, b in pairs}):
            exponents = [b for i, b in pairs if i == a]
            qs = candidates(t, D, divisors, p, a)
            triples += len(qs)
            part_Y = Y * p**a
            part_T = T * geometric(p, a)
            for q in qs:
                # Compute the original ratio directly; do not rely on the d test here.
                for b in exponents:
                    tests += 1
                    new_Y = part_Y * q**b
                    new_T = part_T * geometric(q, b)
                    deficit = 2 * new_Y - new_T
                    if deficit > 0 and new_T % deficit == 0:
                        print("Check candidate:", p, a, q, b, new_T // deficit)
                        hits += 1
    print("Smaller primes:", len(primes))
    print("Distinct (p,a,q) tested, retaining composite q as well:", triples)
    print("Exact (p,a,q,b) tests:", tests)
    print("Positive integral labels:", hits)
    assert (len(pairs), len(primes), triples, tests, hits) == (18, 4129, 544441, 1224992, 0)


if __name__ == "__main__":
    verify()
