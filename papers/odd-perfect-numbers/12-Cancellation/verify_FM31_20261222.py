"""FM31 finite and exact-rational checks. Standard library only."""
from fractions import Fraction
from itertools import combinations
from math import exp, log

if not __debug__:
    raise RuntimeError("Run Python without -O.")

FERMAT = [3, 5, 17, 257, 65537]
ODD_PRIMES = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]


def exact_constant_chain():
    first = Fraction(7, 6) * Fraction(11, 10)
    tail_sum = Fraction(13, 384)
    tail_exp_upper = Fraction(1, 1) / (1 - tail_sum)
    total = first * tail_exp_upper
    assert first == Fraction(77, 60)
    assert tail_exp_upper == Fraction(384, 371)
    assert total < Fraction(4, 3)
    assert 384 * 77 < 80 * 371
    print("rational ceiling", total, "< 4/3; decimal", format(float(total), ".12f"))


def known_fermat_subsets():
    checked = 0
    largest = Fraction(1)
    for k in range(len(FERMAT) + 1):
        for fs in combinations(FERMAT, k):
            value = Fraction(1)
            for f in fs:
                value *= Fraction(2*f + 1, 2*f)
            assert value < Fraction(4, 3)
            largest = max(largest, value)
            checked += 1
    print("known-Fermat subsets", checked, "largest", format(float(largest), ".12f"))


def support_corollaries():
    assert Fraction(5, 4) * Fraction(7, 6) < Fraction(3, 2)
    four_without_3_5 = Fraction(7, 6)*Fraction(11, 10)*Fraction(13, 12)*Fraction(17, 16)
    five_without_3_5 = four_without_3_5 * Fraction(19, 18)
    assert four_without_3_5 < Fraction(3, 2) < five_without_3_5
    print("support thresholds no-3: 3; no-3,5: 5")


def finite_core_checks():
    checked = 0
    for k in range(1, 8):
        for ps in combinations(ODD_PRIMES, k):
            upper = 1.0
            reciprocal = 0.0
            for p in ps:
                upper *= p/(p-1)
                reciprocal += 1/(p-1)
            if upper > 1.5:
                # The theorem uses actual prime-power abundancy > 3/2;
                # this looser Euler-product prefilter must then also pass.
                assert reciprocal > log(1.5)
                for Y in (2, 4, 6, 10, 20, 40):
                    if min(ps) > Y:
                        assert len(ps) > (Y-1)*log(1.5)
            checked += 1
    assert exp(Fraction(13, 384)) < float(Fraction(384, 371))
    print("finite odd-prime supports", checked)


if __name__ == "__main__":
    exact_constant_chain()
    known_fermat_subsets()
    support_corollaries()
    finite_core_checks()
    print("PASS finite checks only. No OPN existence or formal verification claim.")
