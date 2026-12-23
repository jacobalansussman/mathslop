"""FM30 finite checks. Python 3.10+, standard library only."""
from itertools import combinations
from math import isqrt

if not __debug__:
    raise RuntimeError("Run Python without -O.")

FERMAT = [3, 5, 17, 257, 65537]


def geom_mod(x, n, p):
    x %= p
    if x == 1:
        return n % p
    return (pow(x, n, p) - 1) * pow(x - 1, -1, p) % p


def geom_mod_composite(x, n, modulus):
    """Binary recursion for 1+x+...+x^(n-1), valid for any modulus."""
    if n == 0:
        return 0
    if n == 1:
        return 1 % modulus
    h = n // 2
    left = geom_mod_composite(x, h, modulus)
    xh = pow(x, h, modulus)
    doubled = left * (1 + xh) % modulus
    if n % 2 == 0:
        return doubled
    return (doubled + pow(x, 2*h, modulus)) % modulus


def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def geom(x, n):
    return (x**n - 1) // (x - 1)


def root_asymmetry():
    pairs = 0
    reverse_extra = 0
    for i, g in enumerate(FERMAT):
        for f in FERMAT[i + 1:]:
            roots = [x for x in range(g) if geom_mod(x, f, g) == f % g]
            assert roots == [1]
            pairs += 1
            # The reverse direction is deliberately not used.
            rev = [x for x in range(f) if geom_mod(x, g, f) == g % f]
            if len(rev) > 1:
                reverse_extra += 1
    assert reverse_extra
    print("ordered Fermat pairs", pairs, "reverse pairs with extra roots", reverse_extra)


def lifting_checks():
    lhs_checks = 0
    rhs_checks = 0
    for i, g in enumerate(FERMAT[:-1]):
        for f in FERMAT[i + 1:]:
            for t in range(1, 101):
                x = 1 + g*t
                v = valuation(x - 1, g)
                mod = g**(v + 1)
                delta = (geom_mod_composite(x, f, mod) - f) % mod
                assert delta % g**v == 0 and delta % g**(v + 1) != 0
                lhs_checks += 1
        for u in range(1, 101):
            r = 1 + g*u
            for e in range(1, 31):
                assert valuation(r**e - 1, g) == valuation(r - 1, g) + valuation(e, g)
                rhs_checks += 1
    print("polynomial lifts", lhs_checks, "LTE lifts", rhs_checks)


def subset_staircases():
    checked = 0
    largest_sum = 0.0
    for k in range(1, len(FERMAT) + 1):
        for fs in combinations(FERMAT, k):
            P = 1
            reciprocal = 0.0
            product_prefix = 1
            rhs_product = 1
            for i, f in enumerate(fs):
                P *= f
                assert P >= 3**(2**i)
                reciprocal += 1/(2*P)
                product_prefix *= P
                rhs_product *= f**(k-i)
            assert product_prefix == rhs_product
            assert reciprocal < 0.25
            largest_sum = max(largest_sum, reciprocal)
            checked += 1
    print("Fermat subsets", checked, "largest reciprocal staircase", format(largest_sum, ".12f"))


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def exact_example():
    f, x, r, e, g = 5, 151, 104670301, 1, 3
    assert all(is_prime(z) for z in (f, x, r, g))
    assert geom(x, f) == f * r**e
    assert (r - 1) % g == 0
    assert x % g == 1
    assert valuation(x - 1, g) == valuation(r - 1, g) + valuation(e, g) == 1
    print("exact example G_5(151)=5*104670301; v_3 identity=1")


if __name__ == "__main__":
    root_asymmetry()
    lifting_checks()
    subset_staircases()
    exact_example()
    print("PASS finite checks only. No OPN existence or formal verification claim.")
