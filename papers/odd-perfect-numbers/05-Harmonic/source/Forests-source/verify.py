"""Finite checks for Forests.md. Requires Python 3 and SymPy."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import prod
from sympy import Poly, QQ, cyclotomic_poly, factorint, isprime, symbols

X = symbols("X")


def check_degrees():
    tested = 0
    for ell in (3, 5, 7, 11, 13):
        for height in range(1, 11):
            for powers in combinations_with_replacement(range(1, 5), height):
                degrees = [(ell - 1) * ell**(s - 1) for s in powers]
                alpha = Fraction(0)
                for degree in reversed(degrees):
                    assert alpha < Fraction(1, ell - 2)
                    alpha = (1 + alpha) / degree
                assert alpha.denominator == prod(degrees)
                tested += 1
    return tested


def check_polynomials():
    tested = 0
    for ell, powers in [(3, (1, 1, 1, 1)), (3, (1, 1, 2)), (3, (2, 2)),
                        (5, (1, 1)), (5, (2,)), (7, (1, 1))]:
        for offset in (0, 1):
            prior = [Poly(X, X, domain=QQ)]
            for j, power in enumerate(powers):
                m = ell * (1 + ell * (j + 1) * offset)
                phi = Poly(cyclotomic_poly(ell**power, X), X, domain=QQ)
                pol = phi.compose(prior[-1]).mul_ground(QQ(1, m))
                assert pol.degree() == phi.degree() * prior[-1].degree()
                assert pol.is_irreducible
                assert all(pol.gcd(previous).degree() == 0 for previous in prior)
                prior.append(pol)
                tested += 1
    return tested


def check_paths():
    for ell, path in [(3, (7, 19, 127, 5419)), (5, (11, 3221, 11))]:
        for x, y in zip(path, path[1:]):
            assert isprime(x) and isprime(y) and x % ell == y % ell == 1
            output = (x**ell - 1) // (x - 1)
            assert output % y == 0
            assert (output // y) % ell**2 == ell
            if ell == 3:
                assert output == 3*y
    assert factorint(5419**2 + 5419 + 1) == {3: 1, 31: 1, 313: 1, 1009: 1}
    assert factorint((3221**5 - 1)//3220) == {5: 1, 11: 1, 1957650063931: 1}


if __name__ == "__main__":
    print(check_degrees(), "valuation denominator checks")
    print(check_polynomials(), "rational irreducibility and coprimality checks")
    check_paths()
    print("Both finite paths checked")
