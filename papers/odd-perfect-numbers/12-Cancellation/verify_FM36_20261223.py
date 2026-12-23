#!/usr/bin/env python3
"""Exact finite checks for FM36.  Requires SymPy; not a proof checker."""

from sympy import isprime, perfect_power


A = (97, 336, 28, 97)
IDENTITY = (1, 0, 0, 1)


def matmul(P, Q, modulus=None):
    a, b, c, d = P
    e, f, g, h = Q
    R = (a * e + b * g, a * f + b * h,
         c * e + d * g, c * f + d * h)
    if modulus is not None:
        R = tuple(v % modulus for v in R)
    return R


def step(X, y):
    return 97 * X + 336 * y, 28 * X + 97 * y


def prime_power(n):
    if isprime(n):
        return True
    pp = perfect_power(n)
    return bool(pp) and isprime(pp[0])


# Matrix invariants.
assert 97 * 97 - 336 * 28 == 1
assert matmul((97, -336, -28, 97), A) == IDENTITY


# Exact Pell preservation and monotone positivity for 1,000 iterates.
X, y = 3, 1
pell_checks = 0
for n in range(1001):
    assert X % 2 == 1 and y % 2 == 1
    assert X * X - 12 * y * y == -3
    x = (X - 1) // 2
    assert x * x + x + 1 == 3 * y * y
    X2, y2 = step(X, y)
    assert X2 > X and y2 > y
    X, y = X2, y2
    pell_checks += 1


def matrix_order(modulus, limit=1_000_000):
    P = IDENTITY
    for n in range(1, limit + 1):
        P = matmul(P, A, modulus)
        if P == IDENTITY:
            return n
    raise AssertionError("order search limit too small")


# Concrete orders modulo 2M.  These certify explicit returning subsequences.
return_orders = {}
for M, expected in ((60, 6), (816, 72), (197_376, 16_512)):
    T = matrix_order(2 * M)
    assert T == expected
    return_orders[M] = T


# Exact examples in the paper.
X, y = 3, 1
orbit = [(1, 1)]
for _ in range(6):
    X, y = step(X, y)
    orbit.append(((X - 1) // 2, y))

x3, y3 = orbit[3]
assert (x3, y3) == (11_798_281, 6_811_741)
assert x3 == 11 * 877 * 1223
assert x3 % 60 == y3 % 60 == 1
assert x3 * x3 + x3 + 1 == 3 * y3 * y3

x6, y6 = orbit[6]
assert x6 == 86_136_917_171_761
assert isprime(x6)
assert y6 == 181 * 274_757_858_101
assert y6 % 60 == 1
assert not prime_power(y6)


# Finite experiment for the prime/prime-power terminal conjecture.
X, y = 3, 1
prime_x_return_indices = []
prime_power_hits = []
for n in range(1, 301):
    X, y = step(X, y)
    x = (X - 1) // 2
    if x % 60 == 1 and isprime(x):
        prime_x_return_indices.append(n)
        if prime_power(y):
            prime_power_hits.append(n)

assert prime_x_return_indices == [6, 30, 90]
assert prime_power_hits == []


print("FM36 Pell-terminal checks: PASS")
print(f"exact Pell recurrence checks: {pell_checks}")
print("matrix return orders mod 2M: " +
      ", ".join(f"M={M}:T={T}" for M, T in return_orders.items()))
print(f"M=60 prime-x return indices through 300: {prime_x_return_indices}")
print("simultaneous prime-x / prime-power-y hits through 300: 0")
print("scope: finite exact checks; no formal verification or OPN claim")
