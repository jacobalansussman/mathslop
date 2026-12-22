#!/usr/bin/env python3
"""Exact arithmetic checks for RF9.

The script checks residue identities and representative factorizations.  It
does not formalize the SR6/CK7 forest hypotheses or the EQ8 rank computation.
"""

from sympy import factorint, primerange


def invmod(a: int, m: int) -> int:
    return pow(a, -1, m)


def normalized_layer_mod8(P: int, r: int) -> int:
    # j is irrelevant modulo 8 because P^(j-1) is odd.
    x = r % 8
    return (sum(pow(x, k, 8) for k in range(P)) * invmod(P, 8)) % 8


def check_mod8_tables() -> None:
    expected = {1: 1, 3: 5, 5: 1, 7: 5}
    for P in primerange(5, 5000):
        if P % 8 != 5:
            continue
        got = {r: normalized_layer_mod8(P, r) for r in (1, 3, 5, 7)}
        assert got == expected, (P, got)

    # P=3, first and second normalized layers in the n=9 branch.
    expected_p3 = {1: 1, 3: 7, 5: 5, 7: 3}
    for r in (1, 3, 5, 7):
        f1 = ((r * r + r + 1) * invmod(3, 8)) % 8
        f2 = ((pow(r, 6, 8) + pow(r, 3, 8) + 1) * invmod(3, 8)) % 8
        assert f1 == expected_p3[r]
        assert f2 == expected_p3[r]


def check_sigma_factor_parity() -> None:
    checked = 0
    # Keep this an inexpensive illustrative factorization check.  The proof
    # for arbitrary P,e is the mod-4 product argument in the note.
    for P in primerange(5, 100):
        if P % 8 != 5:
            continue
        for e in (1, 3):
            value = sum(P**k for k in range(2 * e + 1))
            assert value % 4 == 3
            fac = factorint(value)
            witnesses = [ell for ell, v in fac.items() if ell % 4 == 3 and v % 2 == 1]
            assert witnesses, (P, e, fac)
            checked += 1
    assert checked > 10


def check_p3_terminal() -> None:
    assert 3**2 + 3 + 1 == 13
    assert 13 % 8 == 5
    # A putative square first layer forces r=1 mod 8, and CK7 forces r=1 mod 3.
    residues = [r for r in range(24) if r % 8 == 1 and r % 3 == 1]
    assert residues == [1]
    assert 13 % 24 != 1


if __name__ == "__main__":
    check_mod8_tables()
    check_sigma_factor_parity()
    check_p3_terminal()
    print("RF9 normalized-layer mod-8 tables: PASS")
    print("RF9 odd-e sigma(P^(2e)) mod-4 witnesses: PASS")
    print("RF9 P=3 root-13 terminal contradiction arithmetic: PASS")
    print("NOT FORMALIZED: SR6/CK7 forest hypotheses and EQ8 rank/descent input")
