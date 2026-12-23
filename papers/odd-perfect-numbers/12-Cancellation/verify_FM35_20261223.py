#!/usr/bin/env python3
"""Exact finite checks for FM35.  Standard library only; not a proof checker."""

from itertools import combinations
from math import gcd, lcm, prod
from random import Random


def geom(x: int, n: int) -> int:
    """1+x+...+x^(n-1)."""
    return sum(x**j for j in range(n))


def order_mod(a: int, p: int) -> int:
    assert gcd(a, p) == 1
    y = 1
    for k in range(1, p):
        y = y * a % p
        if y == 1:
            return k
    raise AssertionError("order not found")


# 2-adic row congruence: G_(2^d+1)(x) = 1 mod 2^d.
row_congruence_checks = 0
for d in range(1, 13):
    modulus = 1 << d
    f = modulus + 1
    for x in range(3, 500, 2):
        # Modular summation avoids constructing the enormous integer at d=12.
        total = sum(pow(x, j, modulus) for j in range(f)) % modulus
        assert total == 1
        row_congruence_checks += 1


# Odd powers cannot hide any 2-adic part of z-1.
odd_lift_checks = 0
for d in range(1, 11):
    modulus = 1 << d
    for z in range(3, 1000, 2):
        for e in range(1, 20, 2):
            if pow(z, e, modulus) == 1:
                assert z % modulus == 1
            odd_lift_checks += 1


# Exact canonical rows used in the note.
assert geom(13, 3) == 3 * 61
assert order_mod(13, 61) == 3
assert (61 - 1) % (3 * (3 - 1)) == 0

assert geom(11, 5) == 5 * 3221
assert order_mod(11, 3221) == 5
assert (3221 - 1) % (5 * (5 - 1)) == 0


# Joint LCM identity for all fan-in/odd-subset choices among known labels.
fermat_primes = (3, 5, 17, 257, 65537)
fanin_checks = 0
for g in fermat_primes:
    available = tuple(f for f in fermat_primes if f != g)
    for size in range(1, len(available) + 1):
        for incoming in combinations(available, size):
            for odd_size in range(1, size + 1, 2):
                for odd_incoming in combinations(incoming, odd_size):
                    fstar = max(odd_incoming)
                    combined = g * (fstar - 1) * prod(incoming)
                    pieces = [2 * g, fstar - 1, *incoming]
                    assert lcm(*pieces) == combined
                    # The stronger modulus contains the earlier 2*g*product.
                    assert combined % (2 * g * prod(incoming)) == 0
                    fanin_checks += 1


# Finite exact stress test of the cycle contradiction.
# Sources need only satisfy x_f > f for the multiplication argument; choosing
# x_f = 1 mod 2f also preserves the canonical source congruence.
rng = Random(350123)
small_labels = (3, 5, 17)
cycle_checks = 0
for _ in range(50_000):
    k = rng.randint(1, len(small_labels))
    labels = list(rng.sample(small_labels, k))
    sources = [1 + 2 * f * rng.randint(1, 30) for f in labels]
    exponents = []
    for i in range(k):
        target_label = labels[(i + 1) % k]
        choices = tuple(range(1, target_label - 1, 2))
        exponents.append(rng.choice(choices))

    edge_ineq = []
    for i, f in enumerate(labels):
        j = (i + 1) % k
        e = exponents[i]
        assert e <= labels[j] - 2
        edge_ineq.append(f * sources[j] ** e > sources[i] ** (f - 1))

    # If all exact canonical row equations held, every inequality would hold.
    # The product cancellation theorem says that is impossible.
    assert not all(edge_ineq)
    assert prod(sources) > prod(labels)
    cycle_checks += 1


print("FM35 odd-collision DAG checks: PASS")
print(f"2-adic row congruences: {row_congruence_checks}")
print(f"odd-exponent lifting cases: {odd_lift_checks}")
print(f"joint fan-in LCM identities: {fanin_checks}")
print(f"finite exact cycle stress tests: {cycle_checks}")
print("verified rows: sigma(13^2)=3*61 and sigma(11^4)=5*3221")
print("scope: exact finite algebra; no realizability, formal, or OPN claim")
