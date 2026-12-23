#!/usr/bin/env python3
"""Exact checks for FM39's Pell shift tensor and four-gcd cycle.

This is finite integer experimentation, not formal verification.
"""

from math import gcd


def pell(k: int) -> tuple[int, int]:
    """Return A_k,B_k defined by A_k+B_k*sqrt(3)=(2+sqrt(3))^k."""
    a, b = 1, 0
    for _ in range(k):
        a, b = 2 * a + 3 * b, a + 2 * b
    return a, b


def check(kmax: int = 2000) -> None:
    samples = []
    step_a, step_b = pell(6)
    a, b = 1, 0
    for k in range(1, kmax + 1):
        n = 6 * k
        m = 2 * n + 1
        a, b = a * step_a + 3 * b * step_b, a * step_b + b * step_a
        u, v = 2 * a + 3 * b, a + 2 * b
        # Doubling followed by one Pell step avoids recomputing from scratch.
        a2, b2 = a * a + 3 * b * b, 2 * a * b
        am, bm = 2 * a2 + 3 * b2, a2 + 2 * b2
        x = (3 * bm - 1) // 2
        z = am // 2

        # Pell and terminal equation.
        assert a * a - 3 * b * b == 1
        assert u * u - 3 * v * v == 1
        assert x * x + x + 1 == 3 * z * z

        # Exact four-slot rank-one factorization.
        assert x - 1 == 3 * b * u
        assert z - 1 == 3 * b * v
        assert z + 1 == a * u
        assert x + 2 == 3 * a * v
        assert (x - 1) * (x + 2) == 3 * (z - 1) * (z + 1)
        assert (x + 2) % 3 == 0

        # The half-index factors have precisely the coprimalities used in
        # the gcd proof when n is a positive multiple of 6.
        assert gcd(a, b) == 1
        assert gcd(u, v) == 1
        assert gcd(a, 3 * b) == 1
        assert gcd(u, 3 * v) == 1

        # Exact cyclic gcd tensor.
        assert gcd(x - 1, z - 1) == 3 * b
        assert gcd(x - 1, z + 1) == u
        assert gcd(z - 1, x + 2) == 3 * v
        assert gcd(z + 1, x + 2) == a
        assert gcd(z - 1, (x + 2) // 3) == v
        assert gcd(z + 1, (x + 2) // 3) == a

        # Opposite corners are uniformly bounded (indeed exactly 2).
        assert gcd(x - 1, x + 2) == 3
        assert gcd(z - 1, z + 1) == 2
        assert gcd(x + 1, z - 1) == 2
        assert gcd(x + 1, z + 1) == 2

        if k <= 3:
            samples.append((m, 3 * b, u, 3 * v, a))

    print(f"checked k=1..{kmax}, n=6k, m=12k+1")
    print("sample rows (m, gcd--, gcd-+, gcd transitional, gcd++shift):")
    for row in samples:
        print(row)
    print("all exact identities and gcd assertions passed")


if __name__ == "__main__":
    check()
