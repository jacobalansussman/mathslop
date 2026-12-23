#!/usr/bin/env python3
"""Exact finite checks for FM43's exponential port-cut theorem.

Uses Python integers and fractions plus SymPy for prime generation and
factorization.  This is supplementary computation, not formal verification.
"""

from fractions import Fraction
from itertools import combinations

from sympy import factorint, primerange


def sigma_square(p: int) -> int:
    return p * p + p + 1


def gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def denominator(primes: tuple[int, ...]) -> int:
    m = 1
    sigma = 1
    for p in primes:
        m *= p * p
        sigma *= sigma_square(p)
    return m // gcd(m, sigma)


def main() -> None:
    # The exact rational inequalities behind the 11:4 common lift.
    assert 49**11 > 2**15 * 19**11
    assert 25**15 > 2**15 * 31**11
    assert 13**11 < 2**41

    # 11:4 is the first positive integer weighting giving base two in both
    # residue directions.
    feasible = []
    for total in range(1, 15):
        for u in range(1, total + 1):
            v = total - u
            if (
                Fraction(49, 19) ** u > 2**total
                and Fraction(25, 1) ** v * Fraction(25, 31) ** u > 2**total
            ):
                feasible.append((u, v))
    assert not feasible
    assert Fraction(49, 19) ** 11 > 2**15
    assert Fraction(25, 1) ** 4 * Fraction(25, 31) ** 11 > 2**15

    # Exhaustive subset check on the first twelve odd primes.
    primes = tuple(primerange(3, 40))
    checked = 0
    min_ratio_no_three = None
    min_ratio_with_three = None
    minimizer_no_three = None
    minimizer_with_three = None
    for size in range(1, len(primes) + 1):
        for subset in combinations(primes, size):
            d = denominator(subset)
            a = sum(p % 3 == 1 for p in subset)
            b = sum(p % 3 == 2 for p in subset)
            assert 49**a * 25**b <= 13 * 19**a * 31**b * d
            if 3 not in subset:
                assert 49**a * 25**b <= 19**a * 31**b * d
                assert d > 2**size
                ratio = Fraction(d, 2**size)
                if min_ratio_no_three is None or ratio < min_ratio_no_three:
                    min_ratio_no_three = ratio
                    minimizer_no_three = subset
            else:
                if size <= 4:
                    assert d * 2 ** (4 - size) > 1
                else:
                    assert d > 2 ** (size - 4)
                ratio = Fraction(d * 2**4, 2**size)
                if min_ratio_with_three is None or ratio < min_ratio_with_three:
                    min_ratio_with_three = ratio
                    minimizer_with_three = subset
            # Every 2 mod 3 prime is wholly uncancelled.
            c2_square = 1
            for p in subset:
                if p % 3 == 2:
                    c2_square *= p * p
            assert d % c2_square == 0
            checked += 1

    exceptional = (3, 13, 61)
    assert denominator(exceptional) == 61
    assert factorint(sigma_square(61)) == {3: 1, 13: 1, 97: 1}

    print("verified exact common-lift constants; minimal weight is 11:4")
    print("exhaustive nonempty subsets checked:", checked)
    print("smallest D/2^|C| without 3:", min_ratio_no_three, minimizer_no_three)
    print("smallest 16D/2^|C| with 3:", min_ratio_with_three, minimizer_with_three)
    print("exceptional reciprocal triple D(3^2*13^2*61^2)=61")
    print("finite checks only; the all-size inequalities are proved separately")


if __name__ == "__main__":
    main()
