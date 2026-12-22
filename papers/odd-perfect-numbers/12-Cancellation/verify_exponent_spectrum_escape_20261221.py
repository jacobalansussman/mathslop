#!/usr/bin/env python3
"""Exact checks for the exponent-spectrum escape theorem.

The theorem itself is elementary and does not depend on this finite scan.
The scan checks the modular order lemma on many primes/exponents and reports
the density of the residue classes it forces to escape.
"""

from __future__ import annotations

from math import gcd, lcm


def primes_upto(n: int) -> list[int]:
    flag = bytearray(b"\x01") * (n + 1)
    flag[:2] = b"\x00\x00"
    for p in range(2, int(n**0.5) + 1):
        if flag[p]:
            flag[p * p : n + 1 : p] = b"\x00" * (((n - p * p) // p) + 1)
    return [p for p in range(2, n + 1) if flag[p]]


def geom_mod(p: int, length: int, modulus: int) -> int:
    total = 0
    term = 1
    for _ in range(length):
        total = (total + term) % modulus
        term = (term * p) % modulus
    return total


def local_order_scan() -> None:
    ps = [p for p in primes_upto(5000) if p & 1]
    exponents = list(range(2, 22, 2))
    tests = 0
    divisibilities = 0
    for a in exponents:
        k = a + 1
        for p in ps:
            for r in ps:
                if p == r:
                    assert geom_mod(p, k, r) == 1
                    continue
                value = geom_mod(p, k, r)
                tests += 1
                if value == 0:
                    divisibilities += 1
                    # Every hit is explained either by the exceptional
                    # divisor r|k or by a nontrivial common order divisor.
                    assert k % r == 0 or gcd(k, r - 1) > 1
                if gcd(r * (r - 1), k) == 1:
                    assert value != 0
    print(
        "Local order scan: "
        f"{tests} triples (p,r,a), {divisibilities} divisibility hits; "
        "all hits satisfy r|(a+1) or gcd(r-1,a+1)>1."
    )


def spectrum_scan() -> None:
    ps = [p for p in primes_upto(3000) if p & 1]
    spectra = [
        (2,),
        (4,),
        (8,),
        (2, 4),
        (2, 8),
        (4, 10),
        (2, 4, 6, 8),
    ]
    total = 0
    for spectrum in spectra:
        K = 1
        for a in spectrum:
            K = lcm(K, a + 1)
        incompatible = [r for r in ps if gcd(r * (r - 1), K) == 1]
        for r in incompatible:
            for a in spectrum:
                for p in ps:
                    assert geom_mod(p, a + 1, r) != 0
                    total += 1
        print(
            f"Spectrum {spectrum}, K={K}: "
            f"{len(incompatible)}/{len(ps)} primes <=3000 are internally incompatible."
        )
    print(f"Spectrum cross-checks: {total} exact nondivisibility tests.")


def density_scan() -> None:
    ps = [p for p in primes_upto(1_000_000) if p & 1]
    lengths_sets = [
        (3,),
        (5,),
        (9,),
        (3, 5),
        (3, 5, 7),
        (3, 5, 7, 11),
    ]
    for lengths in lengths_sets:
        K = 1
        distinct = set()
        for k in lengths:
            K = lcm(K, k)
            n = k
            d = 3
            while d * d <= n:
                if n % d == 0:
                    distinct.add(d)
                    while n % d == 0:
                        n //= d
                d += 2
            if n > 1:
                distinct.add(n)
        good = sum(gcd(r * (r - 1), K) == 1 for r in ps)
        # Dirichlet/CRT prediction among primes away from divisors of K.
        predicted_num = 1
        predicted_den = 1
        for ell in sorted(distinct):
            predicted_num *= ell - 2
            predicted_den *= ell - 1
        print(
            f"K={K:<5} prime divisors={sorted(distinct)!s:<14} "
            f"incompatible={good}/{len(ps)} ({good/len(ps):.9f}), "
            f"predicted density={predicted_num}/{predicted_den} "
            f"({predicted_num/predicted_den:.9f})."
        )


def sharp_examples() -> None:
    # Ordinary-order hits.
    assert geom_mod(3, 3, 13) == 0 and gcd(3, 12) == 3
    assert geom_mod(7, 3, 19) == 0 and gcd(3, 18) == 3
    assert geom_mod(3, 5, 11) == 0 and gcd(5, 10) == 5
    # Exceptional r|k hit with p == 1 mod r.
    assert geom_mod(11, 5, 5) == 0
    print("Sharpness examples for both order and exceptional-length alternatives passed.")


if __name__ == "__main__":
    sharp_examples()
    local_order_scan()
    spectrum_scan()
    density_scan()
