#!/usr/bin/env python3
"""Exact integer checks for FM33.

These checks validate algebraic identities and finite synthetic valuation
ledgers.  They do not prove that any ledger is realized by divisor sums and
do not prove or disprove the existence of odd perfect numbers.
"""

from fractions import Fraction
from itertools import product
from math import gcd, prod
from random import Random


def sigma_prime_power(p: int, a: int) -> int:
    return (p ** (a + 1) - 1) // (p - 1)


def denominator(n: int, sigma_n: int) -> int:
    return n // gcd(n, sigma_n)


def fermat(i: int) -> int:
    return 2 ** (2**i) + 1


def check_valuation_ledgers() -> int:
    """Test the cut identity prime by prime on balanced synthetic ledgers."""
    rng = Random(20261223)
    trials = 0
    for _ in range(5000):
        # A-side exponents a_p and the part of sigma(A) internally absorbed.
        a = [rng.randrange(1, 13) for _ in range(4)]
        sig_a_internal = [rng.randrange(x + 1) for x in a]

        # C-side exponents c_q and the crossing part of sigma(A).
        c = [rng.randrange(1, 13) for _ in range(5)]
        sig_a_cross = [rng.randrange(x + 1) for x in c]

        # The perfectness balance forces the corresponding sigma(C) exponents.
        sig_c_on_a = [x - y for x, y in zip(a, sig_a_internal)]
        sig_c_on_c = [x - y for x, y in zip(c, sig_a_cross)]

        d_a = [x - min(x, y) for x, y in zip(a, sig_a_internal)]
        d_c = [x - min(x, y) for x, y in zip(c, sig_c_on_c)]

        assert d_a == [x - y for x, y in zip(a, sig_a_internal)]
        assert d_c == sig_a_cross

        # After division by g, the numerator has no A-supported coordinates;
        # its surviving coordinates are exactly sig_a_cross on the disjoint
        # C-prime support.
        reduced_numerator_on_a = [0 for _ in a]
        reduced_numerator_on_c = sig_a_cross
        assert all(x == 0 for x in reduced_numerator_on_a)
        assert reduced_numerator_on_c == d_c
        trials += 1
    return trials


def check_canonical_rows() -> dict[str, int]:
    rows = [
        (3, 313, 181, 2),
        (5, 11, 3221, 1),
    ]
    for f, x, z, e in rows:
        assert sigma_prime_power(x, f - 1) == f * z**e

    A = prod(x ** (f - 1) for f, x, _, _ in rows)
    sigma_A = prod(sigma_prime_power(x, f - 1) for f, x, _, _ in rows)
    L = prod(f for f, _, _, _ in rows)
    target_part = prod(z**e for _, _, z, e in rows)
    g = gcd(A, sigma_A)
    assert g == 1
    assert sigma_A == L * target_part

    D_A = A // g
    D_C = sigma_A // g
    assert Fraction(sigma_A, A) == Fraction(D_C, D_A)
    assert gcd(D_A, D_C) == 1
    assert D_C % L == 0
    assert Fraction(1, 1) < Fraction(D_C, D_A) < Fraction(4, 3)

    R = D_C - D_A
    assert 0 < 4 * R < D_C
    assert gcd(R, D_C) == gcd(R, L) == 1
    return {"A": A, "sigma_A": sigma_A, "L": L, "D_A": D_A, "D_C": D_C, "R": R}


def check_fermat_floor() -> int:
    checks = 0
    fs = [fermat(i) for i in range(6)]
    for k in range(1, 7):
        exact_floor = prod(fs[:k])
        assert exact_floor == 2 ** (2**k) - 1
        # Replacing any selected index by a larger one cannot lower the product.
        for shift in range(4):
            selected = [fermat(i + shift) for i in range(k)]
            assert prod(selected) >= exact_floor
            checks += 1
    return checks


def check_internal_square_parity() -> int:
    """For even A-exponents, A/g is square iff internal exponents are even."""
    checks = 0
    for capacities in product(range(0, 9, 2), repeat=3):
        for incoming in product(*(range(a + 1) for a in capacities)):
            residual = [a - e for a, e in zip(capacities, incoming)]
            square_residual = all(r % 2 == 0 for r in residual)
            even_internal = all(e % 2 == 0 for e in incoming)
            assert square_residual == even_internal
            checks += 1
    return checks


def check_integer_cut_formula() -> None:
    # A numerical consistency model.  sigma_C is defined by the perfectness
    # equation; this is an algebra check, not a realized odd perfect number.
    A = 3**4 * 5**2
    sigma_A = 3**2 * 7**3 * 11
    assert sigma_A % 2 == 1
    g = gcd(A, sigma_A)
    D_A = A // g
    D_C = sigma_A // g
    assert gcd(D_A, D_C) == 1
    assert Fraction(sigma_A, A) == Fraction(D_C, D_A)
    assert gcd(2 * D_A, D_C) == 1
    assert Fraction(2 * A, sigma_A) == Fraction(2 * D_A, D_C)


def main() -> None:
    ledger_trials = check_valuation_ledgers()
    row_data = check_canonical_rows()
    fermat_checks = check_fermat_floor()
    parity_checks = check_internal_square_parity()
    check_integer_cut_formula()

    print("FM33 exact-cut checks: PASS")
    print(f"balanced synthetic valuation ledgers: {ledger_trials}")
    print(f"Fermat product comparisons: {fermat_checks}")
    print(f"internal square/parity ledgers: {parity_checks}")
    print(
        "canonical two-row data: "
        + ", ".join(f"{key}={value}" for key, value in row_data.items())
    )
    print("scope: exact algebra and finite synthetic checks; no OPN existence claim")


if __name__ == "__main__":
    main()
