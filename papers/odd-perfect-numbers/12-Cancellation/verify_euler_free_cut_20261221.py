#!/usr/bin/env python3
"""Exact checks for the Euler-free cut-duality note.

This is not a search for odd perfect numbers.  It checks the scalar
factorization on the Descartes spoof boundary and independently scans
deficient exponent-two blocks r^2 for the proposed cut-cube inequality.
All comparisons are integer comparisons.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from math import gcd


def spf_sieve(n: int) -> list[int]:
    spf = list(range(n + 1))
    if n >= 1:
        spf[1] = 1
    for p in range(2, int(n**0.5) + 1):
        if spf[p] == p:
            for v in range(p * p, n + 1, p):
                if spf[v] == v:
                    spf[v] = p
    return spf


def squarefree_primes(n: int, spf: list[int]) -> list[int] | None:
    out: list[int] = []
    while n > 1:
        p = spf[n]
        n //= p
        if n % p == 0:
            return None
        out.append(p)
    return out


def sigma_square(primes: list[int]) -> int:
    value = 1
    for p in primes:
        value *= p * p + p + 1
    return value


def descartes_boundary_check() -> None:
    primes = [3, 7, 11, 13]
    root = 1
    for p in primes:
        root *= p
    m = root * root
    sigma_m = sigma_square(primes)
    common = gcd(m, sigma_m)
    numerator = sigma_m // common
    denominator = m // common

    assert root == 3003
    assert common == 3**2 * 7 * 13
    assert numerator == 19**2 * 61 == 22021
    assert denominator == 7 * 11**2 * 13 == 11011
    assert numerator == 2 * denominator - 1
    assert Fraction(sigma_m, m) == Fraction(numerator, denominator)

    # Treating 22021 as the special "prime" is the classical Descartes
    # spoof.  Its formal component sum is 22022 = 2*11011, so the two
    # cut ratios multiply to exactly 2.
    assert Fraction(numerator, denominator) * Fraction(22022, 22021) == 2
    print(
        "Descartes boundary: "
        f"M={m}, gcd={common}, B={numerator}, C=D(M)={denominator}, "
        "B=2C-1; formal complementary ratio gives product 2."
    )


def scan(limit: int) -> None:
    spf = spf_sieve(limit)
    deficient = 0
    best_cube: tuple[int, int, int, int] | None = None
    closest_two: tuple[int, int, int, int] | None = None

    for root in range(3, limit + 1, 2):
        primes = squarefree_primes(root, spf)
        if primes is None:
            continue
        m = root * root
        sigma_m = sigma_square(primes)
        if sigma_m >= 2 * m:
            continue
        deficient += 1
        den = m // gcd(m, sigma_m)

        # Maximize root/den^3 by cross multiplication.
        if best_cube is None or root * best_cube[1] ** 3 > best_cube[0] * den**3:
            best_cube = (root, den, sigma_m, m)

        # Maximize sigma(m)/m below 2.
        if closest_two is None or sigma_m * closest_two[3] > closest_two[2] * m:
            closest_two = (root, den, sigma_m, m)

        # The project target on exponent-two blocks is root <= 10^16 D^3.
        assert root <= 10**16 * den**3

    assert best_cube is not None and closest_two is not None
    br, bd, bs, bm = best_cube
    cr, cd, cs, cm = closest_two
    print(f"Squarefree odd roots scanned: 3 <= r <= {limit}")
    print(f"Deficient exponent-two blocks: {deficient}")
    print(
        "Largest exact r/D(r^2)^3: "
        f"r={br}, D={bd}, ratio={br}/{bd**3} "
        f"(~{br / bd**3:.12g})"
    )
    print(
        "Closest abundancy to 2 from below: "
        f"r={cr}, D={cd}, sigma(r^2)/r^2={cs}/{cm} "
        f"(~{cs / cm:.12g})"
    )
    print("All scanned blocks satisfy r <= 10^16 D(r^2)^3 (finite evidence only).")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=1_000_000)
    args = parser.parse_args()
    assert args.limit >= 3
    descartes_boundary_check()
    scan(args.limit)


if __name__ == "__main__":
    main()
