"""FM32 finite and exact-integer checks. Standard library only."""
from fractions import Fraction
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run Python without -O.")

KNOWN_FERMAT_PRIMES = [3, 5, 17, 257, 65537]
DENOMINATOR_CONSTANT = 10**16


def sigma_prime_power(p, a):
    return (p ** (a + 1) - 1) // (p - 1)


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def ceil_cuberoot(n):
    if n <= 0:
        return 0
    lo, hi = 0, 1
    while hi**3 < n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**3 >= n:
            hi = mid
        else:
            lo = mid
    return hi


def fermat_identities():
    fs = [2 ** (2**n) + 1 for n in range(13)]
    product = 1
    congruences = 0
    for k in range(13):
        assert product == 2 ** (2**k) - 1
        assert product == fs[k] - 2
        product *= fs[k]
        for n in range(k):
            assert fs[k] % fs[n] == 2
            congruences += 1
    print("Fermat identities levels 0..12; ordered congruences", congruences)


def known_subsets():
    checked = 0
    for k in range(6):
        floor = 2 ** (2**k) - 1
        for subset in combinations(KNOWN_FERMAT_PRIMES, k):
            product = 1
            for f in subset:
                product *= f
            assert product >= floor
            assert product * product >= floor * floor
            checked += 1
    print("known-Fermat subsets", checked)


def canonical_examples():
    examples = [(3, 313, 181, 2), (5, 11, 3221, 1)]
    for f, x, z, e in examples:
        assert sigma_prime_power(x, f - 1) == f * z**e
        assert x % (2 * f) == 1
        assert z % (2 * f) == 1
        assert is_prime(x) and is_prime(z)
        assert x not in KNOWN_FERMAT_PRIMES
        assert z not in KNOWN_FERMAT_PRIMES
    print("canonical examples", len(examples))


def denominator_thresholds():
    rows = []
    for k in range(1, 13):
        label_floor = 2 ** (2**k) - 1
        quotient_floor = (
            label_floor + DENOMINATOR_CONSTANT - 1
        ) // DENOMINATOR_CONSTANT
        d_floor = ceil_cuberoot(quotient_floor)
        assert DENOMINATOR_CONSTANT * d_floor**3 >= label_floor
        if d_floor > 1:
            assert DENOMINATOR_CONSTANT * (d_floor - 1) ** 3 < label_floor
        shown = d_floor if k <= 7 else "-"
        rows.append((k, len(str(label_floor)), len(str(d_floor)), shown))
    print("denominator thresholds (k,digits(L),digits(min D),min D if short)")
    for row in rows:
        print(*row)


def abundancy_sanity():
    # A proper divisor of a perfect number is deficient because every local
    # geometric abundancy factor strictly increases with its exponent.
    for p in [3, 5, 7, 11]:
        previous = Fraction(0)
        for a in range(8):
            current = Fraction(sigma_prime_power(p, a), p**a)
            assert current > previous
            previous = current
    print("prime-power abundancy monotonicity checked")


if __name__ == "__main__":
    fermat_identities()
    known_subsets()
    canonical_examples()
    denominator_thresholds()
    abundancy_sanity()
    print("PASS finite checks only. No OPN existence or formal verification claim.")
