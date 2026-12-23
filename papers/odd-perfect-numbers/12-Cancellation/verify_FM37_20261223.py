#!/usr/bin/env python3
"""Exact finite checks for FM37.  Requires SymPy; not a proof checker."""

from sympy import chebyshevt, div, isprime, symbols


def step(A, B):
    """Multiply A+B*sqrt(3) by 2+sqrt(3)."""
    return 2 * A + 3 * B, A + 2 * B


def odd_step(A, B):
    """Multiply A+B*sqrt(3) by (2+sqrt(3))^2=7+4sqrt(3)."""
    return 7 * A + 12 * B, 4 * A + 7 * B


# Pell parameterization and parity for the first 1,000 indices.
A, B = 1, 0
odd_checks = 0
for m in range(1, 2001):
    A, B = step(A, B)
    assert A * A - 3 * B * B == 1
    assert (A % 2 == 0) == (m % 2 == 1)
    if m % 2:
        z = A // 2
        x = (3 * B - 1) // 2
        assert x * x + x + 1 == 3 * z * z
        assert (x % 2 == 1) == (m % 4 == 1)
        odd_checks += 1


# The full odd-index state period modulo 120.
A, B = 2, 1                       # m=1
seen = {}
table = []
m = 1
while (A % 120, B % 120) not in seen:
    seen[(A % 120, B % 120)] = m
    x = (3 * B - 1) // 2
    z = A // 2
    table.append((m % 12, A % 120, B % 120, x % 60, z % 60))
    A, B = odd_step(A, B)
    m += 2

expected_table = [
    (1, 2, 1, 1, 1),
    (3, 26, 15, 22, 13),
    (5, 2, 89, 13, 1),
    (7, 2, 31, 46, 1),
    (9, 26, 105, 37, 13),
    (11, 2, 119, 58, 1),
]
assert table == expected_table
assert len(seen) == 6
assert (A % 120, B % 120) == (2, 1)


# Symbolic finite sanity checks of T_a(U)=U*R_a(U) for odd a.
U = symbols("U")
for a in range(3, 30, 2):
    T = chebyshevt(a, U)
    assert T.subs(U, 0) == 0
    quotient, remainder = div(T, U)
    assert remainder == 0 and quotient.is_polynomial(U)


# Finite exact tests of A_ab=T_a(A_b), and target compositeness.
def pell_A_B(n):
    a, b = 1, 0
    for _ in range(n):
        a, b = step(a, b)
    return a, b


composition_checks = 0
for a in range(3, 20, 2):
    for b in range(3, 20, 2):
        A_b, _ = pell_A_B(b)
        A_ab, _ = pell_A_B(a * b)
        assert A_ab == int(chebyshevt(a, A_b))
        z_b = A_b // 2
        z_ab = A_ab // 2
        assert z_ab % z_b == 0
        assert 1 < z_b < z_ab
        composition_checks += 1


# Exact known simultaneous-prime examples and the first canonical residue.
def pair(m):
    a, b = pell_A_B(m)
    return (3 * b - 1) // 2, a // 2


assert pair(5) == (313, 181)
assert pair(17) == (2_288_805_793, 1_321_442_641)
assert all(isprime(v) for v in pair(5) + pair(17))
x13, z13 = pair(13)
assert x13 == 11_798_281 == 11 * 877 * 1223
assert z13 == 6_811_741 and isprime(z13)


# Finite experiment on prime m == 1 (mod 12), through m=1000.
tested = []
simultaneous_hits = []
prime_z_indices = []
A, B = 1, 0
for m in range(1, 1001):
    A, B = step(A, B)
    if m % 12 == 1 and isprime(m):
        x, z = (3 * B - 1) // 2, A // 2
        tested.append(m)
        if isprime(z):
            prime_z_indices.append(m)
        if isprime(x) and isprime(z):
            simultaneous_hits.append(m)

assert len(tested) == 36
assert simultaneous_hits == []
assert prime_z_indices == [13]


print("FM37 Nagell-collapse/prime-index checks: PASS")
print(f"odd Pell solutions checked: {odd_checks}")
print(f"Chebyshev composition checks: {composition_checks}")
print("odd-index modulo-120 period: 6 (equivalently m modulo 12)")
print(f"prime m == 1 mod 12 through 1000: {len(tested)}")
print(f"simultaneous-prime hits in that scan: {simultaneous_hits}")
print(f"prime-z indices in that scan: {prime_z_indices}")
print("Nagell's theorem: external published dependency, not checked here")
print("scope: finite exact checks; no formal verification or OPN claim")
