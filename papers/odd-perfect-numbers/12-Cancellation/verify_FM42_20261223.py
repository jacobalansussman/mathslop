#!/usr/bin/env python3
"""Finite checks for FM42's Pell-chain reciprocal-cancellation reduction.

Requires SymPy only for primality, factorization, and the bounded descent test.
The recurrence and congruence identities are checked with exact Python integers.
This is not formal verification.
"""

from sympy import divisors, factorint, isprime


def phi3(n: int) -> int:
    return n * n + n + 1


def pell_chain(count: int) -> list[int]:
    assert count >= 2
    values = [1, 3]
    while len(values) < count:
        values.append(5 * values[-1] - values[-2] - 1)
    return values


def valuation(n: int, p: int) -> int:
    out = 0
    while n % p == 0:
        out += 1
        n //= p
    return out


def main() -> None:
    terms = pell_chain(1001)

    # Exact nonlinear/linear recurrence compatibility and mutual divisibility.
    for i in range(1, len(terms) - 1):
        assert terms[i - 1] * terms[i + 1] == phi3(terms[i])
        assert phi3(terms[i]) % terms[i - 1] == 0
        assert phi3(terms[i - 1]) % terms[i] == 0
        assert terms[i + 1] > terms[i]

    # The three-state observation that separates every possible long prime run.
    for i, value in enumerate(terms):
        assert value % 3 == (0 if i % 3 == 1 else 1)
        if i >= 4 and i % 3 == 1:
            assert value > 3 and value % 3 == 0

    # Bounded independent check of Mills/Vieta descent classification.
    chain_pairs = {
        (terms[i], terms[i + 1])
        for i in range(len(terms) - 1)
        if terms[i] <= 5000
    }
    found_pairs: set[tuple[int, int]] = set()
    for a in range(1, 5001):
        for b in divisors(phi3(a)):
            if b > a and phi3(b) % a == 0:
                found_pairs.add((a, int(b)))
    assert found_pairs == chain_pairs

    # Primality experiment for the first 60 chain terms.
    prime_indices = [i for i, value in enumerate(terms[:60]) if isprime(value)]
    consecutive_prime_pairs = [
        (i, terms[i], terms[i + 1])
        for i in range(59)
        if isprime(terms[i]) and isprime(terms[i + 1])
    ]
    assert consecutive_prime_pairs == [
        (1, 3, 13),
        (2, 13, 61),
        (20, 22419767768701, 107419560853453),
    ]

    # Exact exceptional three-vertex component arithmetic.
    assert factorint(phi3(3)) == {13: 1}
    assert factorint(phi3(13)) == {3: 1, 61: 1}
    assert factorint(phi3(61)) == {3: 1, 13: 1, 97: 1}
    assert valuation(phi3(61), 3) == 1
    assert valuation(phi3(61), 13) == 1

    print("checked 1001 exact Pell-chain identities and the mod-3 separator")
    print("bounded Vieta-descent pairs through smaller entry 5000:", len(found_pairs))
    print("prime indices among the first 60 terms:", prime_indices)
    print("consecutive prime pairs among the first 60 terms:")
    for item in consecutive_prime_pairs:
        print(" ", item)
    print("exceptional component: 3 -- 13 -- 61; Phi_3(61)=3*13*97")
    print("finite checks only; Mills' all-size classification and FM42 proofs are separate")


if __name__ == "__main__":
    main()
