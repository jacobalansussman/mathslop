#!/usr/bin/env python3
"""Exact finite checks for FM38. Requires SymPy; not a proof checker."""

from math import gcd

from sympy import N, Rational, primerange, sqrt


def step(A, B):
    return 2 * A + 3 * B, A + 2 * B


def valuation(a, p):
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


limit_n = 5000
A = [0] * (2 * limit_n + 2)
B = [0] * (2 * limit_n + 2)
A[0] = 1
for k in range(2 * limit_n + 1):
    A[k + 1], B[k + 1] = step(A[k], B[k])
    assert A[k + 1] ** 2 - 3 * B[k + 1] ** 2 == 1


# Exact half-index identities and gcd through n=999.
identity_checks = 0
for n in range(1000):
    m = 2 * n + 1
    x = (3 * B[m] - 1) // 2
    z = A[m] // 2
    assert x - 1 == 3 * B[n] * A[n + 1]
    assert z - 1 == 3 * B[n] * B[n + 1]
    assert gcd(A[n + 1], B[n + 1]) == 1
    assert gcd(x - 1, z - 1) == 3 * B[n]
    assert 2 * z - x - 1 == 3 * B[n] ** 2
    assert x * x + x + 1 == 3 * z * z
    identity_checks += 1


# Prime-index Frobenius lift and full p-adic valuation retention.
eligible = [p for p in primerange(2, 5001) if p % 12 == 1]
for p in eligible:
    n = (p - 1) // 2
    x = (3 * B[p] - 1) // 2
    z = A[p] // 2
    assert B[n] % p == 0
    assert x % p == 1 and z % p == 1
    assert (2 * z - x - 1) // (3 * p * p) == (B[n] // p) ** 2
    assert valuation(x - 1, p) == valuation(B[n], p)
    assert valuation(z - 1, p) == valuation(B[n], p)


# Numerical approach to the two asymptotic constants.
n = 999
m = 2 * n + 1
x = (3 * B[m] - 1) // 2
z = A[m] // 2
G = 3 * B[n]
ratio_x = sqrt(Rational(G * G, x))
ratio_z = sqrt(Rational(G * G, z))
target_x = 3 ** Rational(1, 4) / sqrt(2 + sqrt(3))
target_z = sqrt(3) / sqrt(2 + sqrt(3))
assert abs(N(ratio_x - target_x, 30)) < Rational(1, 10**20)
assert abs(N(ratio_z - target_z, 30)) < Rational(1, 10**20)


# Bounded diagnostic: small prime factors of the two candidate primes.
trial_primes = list(primerange(3, 100_000))
uncovered = []
for p in eligible:
    x = (3 * B[p] - 1) // 2
    z = A[p] // 2
    fx = next((r for r in trial_primes if x % r == 0 and x != r), None)
    fz = next((r for r in trial_primes if z % r == 0 and z != r), None)
    if fx is None and fz is None:
        uncovered.append(p)

expected_uncovered = [
    277, 457, 541, 577, 661, 937, 1117, 1129, 1297, 1381, 1657,
    1777, 1861, 2029, 2161, 2341, 2377, 2389, 2689, 2917, 3049,
    3061, 3109, 3169, 3457, 3469, 3541, 3697, 4549, 4597, 4657,
    4789,
]
assert uncovered == expected_uncovered


print("FM38 half-index square-bridge checks: PASS")
print(f"half-index identities/gcd checks: {identity_checks}")
print(f"eligible prime-index valuation checks through 5000: {len(eligible)}")
print(f"sqrt-height ratios at m={m}: "
      f"x={float(N(ratio_x, 15)):.12f}, z={float(N(ratio_z, 15)):.12f}")
print("prime-index pairs without a factor <100000 in either coordinate: "
      f"{len(uncovered)} of {len(eligible)}")
print(f"uncovered indices: {uncovered}")
print("scope: finite exact checks; no formal verification or OPN claim")
