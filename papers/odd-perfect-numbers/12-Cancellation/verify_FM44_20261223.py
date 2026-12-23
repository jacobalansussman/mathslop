#!/usr/bin/env python3
"""Exact finite checks for FM44's cyclotomic fan-out barrier.

The general constructions use Hensel lifting, CRT, Dirichlet's theorem and LTE.
This script checks explicit instances and the valuation formula on a finite grid.
It is supplementary computation, not formal verification.
"""

from math import prod

from sympy import isprime, primerange
from sympy.ntheory import n_order
from sympy.ntheory.modular import crt


def valuation(n: int, q: int) -> int:
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v


def sigma_power(r: int, e: int) -> int:
    return (r ** (e + 1) - 1) // (r - 1)


def exact_double_root(q: int) -> tuple[int, int]:
    """A class mod q^3 with valuation exactly two in x^2+x+1."""
    q2 = q * q
    a = next(x for x in range(2, q2) if (x * x + x + 1) % q2 == 0)
    q3 = q2 * q
    for t in range(q):
        b = a + t * q2
        if (b * b + b + 1) % q3 != 0:
            return b, q3
    raise AssertionError("Hensel lift should be unique")


def first_prime_in_class(a: int, modulus: int) -> tuple[int, int]:
    t = 0
    while not isprime(a + t * modulus):
        t += 1
    return a + t * modulus, t


def check_exact_square_crt() -> list[tuple[int, tuple[int, ...], int, int]]:
    targets = tuple(q for q in primerange(7, 60) if q % 3 == 1)[:5]
    moduli: list[int] = []
    residues: list[int] = []
    rows = []
    for k, q in enumerate(targets, 1):
        residue, modulus = exact_double_root(q)
        residues.append(residue)
        moduli.append(modulus)
        a, combined = map(int, crt(moduli, residues))
        r, step = first_prime_in_class(a, combined)
        phi3 = r * r + r + 1
        assert all(valuation(phi3, target) == 2 for target in targets[:k])
        assert prod(targets[:k]) < r + 1
        rows.append((k, targets[:k], r, step))
    return rows


def check_label_encoded() -> tuple[tuple[int, ...], int, int]:
    targets = (5, 7, 11, 13)
    label = prod(q * q for q in targets)
    modulus = prod(targets)
    r, step = first_prime_in_class(1, modulus)
    assert r != 1
    assert all(r % q == 1 for q in targets)
    assert all(valuation(label, q) == 2 for q in targets)
    # LTE gives v_q(sigma(r^(label-1))) = v_q(label) = 2.
    return targets, r, label - 1


def check_valuation_formula() -> int:
    checked = 0
    for r in primerange(3, 40):
        for e in range(2, 31, 2):
            n = e + 1
            sigma = sigma_power(r, e)
            for q in primerange(3, 80):
                if q == r or sigma % q:
                    continue
                d = n_order(r, q)
                if d == 1:
                    predicted = valuation(n, q)
                else:
                    assert n % d == 0
                    predicted = valuation(r**d - 1, q) + valuation(n // d, q)
                assert valuation(sigma, q) == predicted
                checked += 1
    return checked


def main() -> None:
    rows = check_exact_square_crt()
    targets, r, e = check_label_encoded()
    checked = check_valuation_formula()
    print("exact-square CRT fan-out examples")
    for k, qs, source, step in rows:
        print(f"k={k} targets={qs} source={source} progression_step={step}")
    print(f"label-encoded targets={targets} source={r} exponent={e}")
    print("valuation-formula instances checked:", checked)
    print("finite checks only; general existence uses classical Hensel/CRT/Dirichlet/LTE")


if __name__ == "__main__":
    main()
