#!/usr/bin/env python3
"""Finite checks for FM41 reciprocal cyclotomic cycles.

Uses only Python's standard library and exact integers. This is not a proof
checker for the all-size label-three theorem.
"""


def primes_below(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * n
    sieve[:2] = b"\x00\x00"
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            sieve[p * p : n : p] = b"\x00" * (((n - 1 - p * p) // p) + 1)
    return [p for p in range(3, n) if sieve[p]]


def phi_prime_mod(a: int, ell: int, modulus: int) -> int:
    """Phi_ell(a) modulo modulus for prime ell."""
    return sum(pow(a, j, modulus) for j in range(ell)) % modulus


def valuation(n: int, p: int) -> int:
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def check(bound: int = 100_000) -> None:
    primes = primes_below(bound)
    expected = {
        3: [(3, 13), (13, 61)],
        5: [(5, 11), (5, 71), (11, 3221), (61, 131), (101, 491)],
        7: [(7, 29), (7, 4733)],
        11: [(11, 15797), (67, 89)],
        13: [(13, 53), (599, 45137)],
        17: [(17, 10949), (443, 953)],
        19: [(7867, 19381)],
    }

    total_pairs = 0
    for ell, expected_pairs in expected.items():
        eligible = [p for p in primes if p == ell or p % ell == 1]
        pairs = []
        square_back = []
        for i, p in enumerate(eligible):
            for q in eligible[i + 1 :]:
                if phi_prime_mod(p, ell, q) != 0:
                    continue
                if phi_prime_mod(q, ell, p) != 0:
                    continue
                pairs.append((p, q))
                if (
                    phi_prime_mod(q, ell, p * p) == 0
                    or phi_prime_mod(p, ell, q * q) == 0
                ):
                    square_back.append((p, q))

                # The larger prime always occurs only once on the forward
                # edge by the elementary size bound Phi_ell(p) < q^2 only
                # for ell=3; check exact label-three valuations here.
                if ell == 3:
                    fp = p * p + p + 1
                    fq = q * q + q + 1
                    assert valuation(fp, q) == 1
                    assert valuation(fq, p) == 1

            
        assert pairs == expected_pairs
        assert square_back == []
        total_pairs += len(pairs)
        print(
            f"ell={ell}: eligible={len(eligible)}, reciprocal={len(pairs)}, "
            f"square-back={len(square_back)}, pairs={pairs}"
        )

    assert total_pairs == 16
    print(f"checked odd prime labels through 19 and primes below {bound}")
    print("reciprocal pairs found: 16; square-back pairs found: 0")
    print("finite experiment only; label-three all-size theorem proved separately")


if __name__ == "__main__":
    check()
