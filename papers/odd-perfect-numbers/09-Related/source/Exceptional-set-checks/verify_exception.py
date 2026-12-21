"""Verify the prime pools in Exceptional-set-degree.pdf. Python 3.9+, no dependencies."""
from pathlib import Path
from math import prod
from functools import lru_cache

# The pools for these three dimensions replace the ordinary prefix of primes.txt.
alternate = {
  11: (19,23,29,37,47,61,67,79,137,149,163,191,211,373,439,811,919,1451,2557,39209),
  12: (19,23,29,37,47,61,67,79,137,163,191,211,263,373,439,499,653,811,919,1451,2557,39209),
  13: (23,29,37,47,61,67,79,137,149,163,181,191,211,263,373,439,499,653,811,919,1451,2557,31873,39209),
}

@lru_cache(None)
def prime_divisors(n):
    """Return all distinct prime divisors by trial division."""
    if n < 1:
        raise ValueError(n)
    ds = set()
    d = 2
    while d*d <= n:
        if n % d == 0:
            ds.add(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        ds.add(n)
    return frozenset(ds)

@lru_cache(None)
def cube_primes(p):
    if p <= 13 or prime_divisors(p) != {p}:
        raise ValueError(f"Invalid ordinary prime {p}")
    return prime_divisors(p-1) | prime_divisors(p*p+p+1)

def certificate(r, pool):
    if len(pool) != 2*r-2 or len(set(pool)) != len(pool):
        raise ValueError(f"Invalid pool in dimension {r}")
    support = set(prime_divisors(13*(13**2 - 1)))
    for p in pool:
        support.update(cube_primes(p))
    U = prod(support)
    weights = sorted(p**(12 if p in support else 7) for p in pool)
    lhs, rhs = U**5, 13**8 * prod(weights[:r-1])
    if lhs >= rhs:
        raise ArithmeticError(f"Failed at r = {r}")
    return rhs // lhs

def check():
    def primorial(n):
        return prod(t for t in range(2,n+1) if prime_divisors(t) == {t})
    if not (primorial(60) < 2**71 and 2**(71*25) < 18**(48*9)
            and primorial(90) < 2**115 and 2**(115*25) < 26**(48*13)
            and 4**125 < 38**48):
        raise ArithmeticError("Constant for integer squares failed")
    data = Path(__file__).with_name('primes.txt')
    primes = [int(t) for t in data.read_text(encoding='ascii').split()]
    if len(primes) != 1998:
        raise ValueError("Unexpected pool data length")
    ratios = {}
    for r in range(9, 1001):
        pool = alternate.get(r, primes[:2*r-2])
        ratios[r] = certificate(r, pool)
    print("All integer square constants verified.")
    print(f"Verified all {len(ratios)} prime pools for 9 <= r <= 1000.")
    print("For each pool, every allowed tuple satisfies 5T < 4H.")
    print("Minimum floor of RHS/LHS =", min(ratios.values()),
          "at r =", min(ratios, key=ratios.get))
    print("No search for odd perfect numbers was performed.")

if __name__ == '__main__':
    check()
