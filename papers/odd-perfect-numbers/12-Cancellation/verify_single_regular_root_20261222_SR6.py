#!/usr/bin/env python3
"""Finite checks for SR6.  Published classifications remain external inputs."""

from math import gcd, isqrt

from sympy import factorint, isprime, primerange


def sigma_prime_power(p: int, a: int) -> int:
    return (p ** (a + 1) - 1) // (p - 1)


def is_square(n: int) -> bool:
    z = isqrt(n)
    return z * z == n


# Exact identities for the published exceptional solutions used in SR6.
assert sigma_prime_power(3, 4) == 11**2
assert sigma_prime_power(7, 3) == 20**2
assert 23**3 + 1 == 2 * 78**2
assert 23 % 4 == 3


# Verify the Euler half-sigma split and coprimality on a finite range.
split_checks = 0
square_A = []
for q in primerange(5, 2000):
    if q % 4 != 1:
        continue
    for alpha in range(5, 102, 4):
        m = (alpha + 1) // 2
        A = (q**m + 1) // 2
        B = (q**m - 1) // (q - 1)
        assert A * B == sigma_prime_power(q, alpha) // 2
        assert gcd(A, B) == 1
        if is_square(A):
            square_A.append((q, alpha, m, isqrt(A)))
        split_checks += 1

assert not square_A


# Exact finite search for the surviving alpha=1 terminal system
#   sigma(r^a) = q X^2,  (q+1)/2 = r^b Y^2,
# where r,q are distinct odd primes, a is positive and even, and q=1 mod 4.
terminal_hits = []
terminal_candidates = 0
for r in primerange(3, 200):
    for a in range(2, 13, 2):
        S = sigma_prime_power(r, a)
        fac = factorint(S)
        squarefree_part = 1
        for p, e in fac.items():
            if e % 2:
                squarefree_part *= p
        q = squarefree_part
        if q == r or not isprime(q) or q % 4 != 1:
            continue
        X2 = S // q
        assert is_square(X2)
        terminal_candidates += 1

        half = (q + 1) // 2
        b = 0
        while half % r == 0:
            half //= r
            b += 1
        if is_square(half):
            Y = isqrt(half)
            # Congruence consequences proved in the note.
            assert q % 8 == 1
            if b == 0:
                assert q % 16 == 1
            else:
                assert r % 4 == 1
                assert (X2 + 1) % r == 0
            terminal_hits.append((r, a, q, b, isqrt(X2), Y))

assert not terminal_hits

print("Nagell--Ljunggren square exceptions checked:", [(3, 5, 11), (7, 4, 20)])
print("Zhu--Le--Togbe exceptional identity checked:", (23, 78, 3))
print("Euler half-sigma coprime splits checked:", split_checks)
print("Finite alpha=1 square-kernel candidates checked:", terminal_candidates)
print("Terminal-system hits:", terminal_hits)
print("PASS. Finite checks only; published classifications and forest identities remain external.")
