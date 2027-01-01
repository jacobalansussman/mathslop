"""Exact compact certificates for 4096 prescribed supplier graphs.
Python 3.10+ with no external packages. No giant prime powers are expanded.
"""
from fractions import Fraction as F
from math import gcd, prod, isqrt
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

P = (400000000006637, 400000000039517, 400000000141109, 400000001985293)
M = tuple((p - 1)//4 for p in P)
CORE = (3, 5, 17, 257, 65537)
E = 500000000000057
BASES = CORE + P


def prime(n):
    if n <= 3:
        return n in (2, 3)
    if n % 2 == 0 or n % 3 == 0:
        return False
    for d in range(5, isqrt(n)+1, 6):
        if n % d == 0 or n % (d+2) == 0:
            return False
    return True


def nontrivial_divisors(factors):
    for s in range(1, len(factors)+1):
        for bunch in combinations(factors, s):
            yield prod(bunch)


def bound(p, factors):
    # The primes of each order d>1 are distinct 1 mod 2d and multiply
    # to at most p**d. See Realization.md for the harmonic bound.
    assert gcd(prod(factors), p-1) == 1
    assert all(f > 48 for f in factors)
    return sum((F(1+(d*p.bit_length()).bit_length(), 2*d)
                for d in nontrivial_divisors(factors)), F(0))


for r in BASES + M + (E,):
    assert prime(r)
assert len(set(BASES + M + (E,))) == len(BASES + M) + 1
assert all(p == 4*m+1 for p, m in zip(P, M))
assert E % 4 == 1 and E > max(P)
assert gcd(E-1, prod(M)) == 1

# Core rows cannot supply any listed target, since E exceeds every target.
# No graph row can supply a core target, since every nontrivial order is
# greater than max(CORE) and p-1 is coprime to its length.
assert min(M) > max(CORE)
for i, p in enumerate(P):
    for j, q in enumerate(P):
        if i == j:
            continue
        assert p % q != 1
        assert pow(p, M[j], q) == 1 and pow(p, M[j], q*q) != 1

# The exact abundance is B times the product of nine (1-p**(-n)).
B = prod(F(p, p-1) for p in BASES)
lower = B * (1 - F(len(BASES), 2**48))
assert lower > 2 - F(1, 10**9)
cap = 2 - F(1, 10**10)
assert B * F(E+1, E) < cap  # Euler-form candidate E*Y
core_bound = sum(bound(p, (E,)) for p in CORE)
rows = {}
for i, p in enumerate(P):
    possible = [j for j in range(4) if i != j]
    for choice in range(8):
        out = [j for t, j in enumerate(possible) if choice & (1 << t)]
        factors = tuple(M[j] for j in out) or (E,)
        n = prod(factors)
        assert n % 2 == 1 and n > 4
        for j, q in enumerate(P):
            if j != i:
                # As p != 1 mod q we may test the numerator alone.
                assert (pow(p, n, q) == 1) == (j in out)
                assert pow(p, n, q*q) != 1
        rows[i, choice] = bound(p, factors)

worst = F(0)
for graph in range(4096):
    eps = core_bound + sum(rows[i, (graph >> (3*i)) & 7] for i in range(4))
    assert 0 < eps < 1
    upper = B/(1-eps)  # exp(eps) <= 1/(1-eps)
    assert upper < cap
    worst = max(worst, upper)
print("Trial division passed for", len(BASES + M) + 1, "primes.")
print("All 32 row choices and all 4096 directed graphs passed.")
print("Exact interval for sigma(Y)/Y, sigma(A)/D and sigma(EY)/(EY):")
print("2 - 10^-9 < ratio < 2 - 10^-10")
print("Approximate uniform lower and upper bounds for sigma(A)/D:",
      float(lower), float(worst))
print("Absolute deficit 2D-A > D / 10^10; D >= 3^", E-1, sep="")
