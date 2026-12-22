#!/usr/bin/env python3
"""Finite exact checks for CK7; the published square theorem remains external."""

from math import gcd, isqrt

from sympy import factorint, isprime, primerange


def geom(x: int, n: int) -> int:
    return (x**n - 1) // (x - 1)


def is_square(n: int) -> bool:
    z = isqrt(n)
    return z * z == n


def kernel(n: int) -> int:
    out = 1
    for p, e in factorint(n).items():
        if e % 2:
            out *= p
    return out


# Finite verification of gcd(A,B)=gcd(A,h) and its largest-prime consequence.
crossings = 0
for r in primerange(3, 100):
    for n in range(3, 40, 2):
        nf = factorint(n)
        P = max(nf)
        h = n // P
        A = geom(r, P)
        B = geom(r**P, h)
        assert A * B == geom(r, n)
        assert gcd(A, B) == gcd(A, h)
        if gcd(A, B) > 1:
            assert n % (P * P) == 0
            assert r % P == 1
            assert gcd(A, B) == P
        crossings += 1


# The only two residual r=3, P=5 prime-h cases.
R = 3**5
assert geom(R, 3) == 59293 == 13 * 4561
assert geom(R, 5) == 3501192601 == 8951 * 391151
for p in (13, 4561, 8951, 391151):
    assert isprime(p)


# Normalized cyclotomic layers and their pairwise coprimality/product identity.
layer_checks = 0
for P in (3, 5, 7):
    for r in primerange(3, 100):
        if r % P != 1:
            continue
        for e in (1, 2):
            Fs = []
            for j in range(1, 2 * e + 1):
                base = r ** (P ** (j - 1))
                phi = geom(base, P)
                assert phi % P == 0
                F = phi // P
                assert F % P != 0
                Fs.append(F)
            for i in range(len(Fs)):
                for j in range(i):
                    assert gcd(Fs[i], Fs[j]) == 1
            product = 1
            for F in Fs:
                product *= F
            assert (P ** (2 * e)) * product == geom(r, P ** (2 * e))
            layer_checks += 1


# Exact Pell-family counterexamples to the false pointwise nonsquare conjecture.
pell_prime_bases = (313, 2288805793, 86136917171761)
for r in pell_prime_bases:
    assert isprime(r)
    assert r % 3 == 1
    assert is_square(geom(r, 3) // 3)

F2_313 = geom(313**3, 3) // 3
assert factorint(F2_313) == {19: 1, 33967: 1, 485661853: 1}
for p in (19, 33967, 485661853):
    assert isprime(p)


# Exact finite scan.  No composite odd n below 20 and prime r below 150 has
# geometric-sum squarefree kernel equal to one prime.
prime_kernel_rows = []
composite_rows = []
for r in primerange(3, 150):
    for n in range(3, 20, 2):
        q = kernel(geom(r, n))
        if isprime(q):
            prime_kernel_rows.append((r, n, q))
            if not isprime(n):
                composite_rows.append((r, n, q))

assert not composite_rows

print("Largest-prime crossing identities checked:", crossings)
print("Exceptional h=3,5 factorizations checked:", [(13, 4561), (8951, 391151)])
print("Normalized-layer systems checked:", layer_checks)
print("Prime Pell bases with square first layer:", list(pell_prime_bases))
print("Prime-kernel rows in finite scan:", len(prime_kernel_rows))
print("Composite-exponent rows in finite scan:", composite_rows)
print("PASS. Finite checks only; Theorem NL, forest identities, and NC-PD remain external/open.")
