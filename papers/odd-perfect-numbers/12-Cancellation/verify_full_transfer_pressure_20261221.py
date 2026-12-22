#!/usr/bin/env python3
"""Exact checks for Full-transfer-cofactor-pressure-2026-12-21.md."""

from math import ceil, isqrt


def primes_upto(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            start = p * p
            sieve[start : n + 1 : p] = b"\x00" * (((n - start) // p) + 1)
    return [p for p in range(2, n + 1) if sieve[p]]


def factor_with_primes(n: int, primes: list[int]) -> dict[int, int]:
    factors: dict[int, int] = {}
    x = n
    for q in primes:
        if q * q > x:
            break
        while x % q == 0:
            factors[q] = factors.get(q, 0) + 1
            x //= q
    if x > 1:
        factors[x] = factors.get(x, 0) + 1
    return factors


def square_layer_search(limit: int = 20_000) -> tuple[int, tuple[int, int, int]]:
    primes = primes_upto(limit)
    examples = 0
    sharp = None
    for p in (x for x in primes if x & 1):
        sigma = p * p + p + 1
        factors = factor_with_primes(sigma, primes)
        for q, exponent in factors.items():
            if exponent != 2:
                continue
            cofactor = sigma // (q * q)
            assert q < p
            assert cofactor >= 3 and cofactor % 2 == 1
            assert sigma == q * q * cofactor
            examples += 1
            if cofactor == 3:
                sharp = (p, q, cofactor)
    assert sharp == (313, 181, 3)
    return examples, sharp


def combinatorial_checks() -> int:
    checks = 0
    for a in range(2, 22, 2):
        c = (a - 1) / a
        gap = c ** (1 / (a + 1))
        assert 0 < gap < 1
        for k in range(2, 201):
            min_loss = ceil(k / (a + 1))
            for loss in range(min_loss, k + 1):
                full = k - loss
                assert full <= a * loss
                product_bound = c**loss
                assert product_bound <= c ** (k / (a + 1)) + 1e-15
                checks += 1
            for loss in range(0, min_loss):
                boundary_capacity = k - (a + 1) * loss
                assert boundary_capacity >= 1
                checks += 1
    return checks


def main() -> None:
    examples, sharp = square_layer_search()
    checks = combinatorial_checks()
    print(f"Exact square-layer full transfers checked (p <= 20000): {examples}")
    print(f"Sharp cofactor example: p={sharp[0]}, q={sharp[1]}, C={sharp[2]}")
    print(f"Cycle pressure cases checked exactly: {checks}")
    for a in (2, 4, 6, 10, 20):
        gap = ((a - 1) / a) ** (1 / (a + 1))
        print(f"a={a:2d}: closed-cycle loss density >= 1/{a+1}, radius <= {gap:.12f}")


if __name__ == "__main__":
    main()
