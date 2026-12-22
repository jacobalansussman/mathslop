"""ER5 finite arithmetic checks. Python 3.9+, assertions enabled.

The Nagell--Ljunggren classification used in the proof is external and is not
proved by this program.
"""
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("assertions required")


def primes(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, n + 1):
        if sieve[p]:
            yield p
            if p * p <= n:
                sieve[p * p::p] = bytes((n - p * p) // p + 1)


def sigma_prime_power(p, a):
    return (p ** (a + 1) - 1) // (p - 1)


def factor_split_checks():
    tests = 0
    squares = []
    for q in primes(20000):
        if q % 4 != 1:
            continue
        for alpha in range(5, 202, 4):
            m = (alpha + 1) // 2
            left = (q ** m + 1) // 2
            right = sigma_prime_power(q, m - 1)
            assert m % 2 == 1 and m >= 3
            assert gcd(left, right) == 1
            assert left * right == sigma_prime_power(q, alpha) // 2
            tests += 1
            if isqrt(left * right) ** 2 == left * right:
                squares.append((q, alpha))
    assert not squares
    print("Euler half-sigma splits checked", tests, "square products", squares)


def alpha_one_path_checks():
    # Direct path q -> r^(2a): q+1=2R and sigma(R)=q cannot hold.
    direct = 0
    for r in primes(1000):
        if r == 2:
            continue
        R = r * r
        while R < 10 ** 18:
            q = 2 * R - 1
            # The displayed inequality is the proof, independent of q prime.
            assert 2 * R - 1 > 3 * R // 2
            # sigma(r^a)/r^a < r/(r-1) <= 3/2.
            a = 0
            z = R
            while z > 1:
                z //= r
                a += 1
            assert 2 * sigma_prime_power(r, a) < 3 * R
            assert sigma_prime_power(r, a) != q
            direct += 1
            if R > (10 ** 18) // (r * r):
                break
            R *= r * r
    # The only odd-base, odd-length square exception is 1+3+...+3^4=11^2.
    assert sigma_prime_power(3, 4) == 11 ** 2
    assert sigma_prime_power(11, 2) == 7 * 19 == 133
    assert 133 != 3 and 133 % 2 and not all(133 % d for d in range(2, 12))
    print("Alpha-one direct path inequalities checked", direct)


def theorem_nl_exceptions():
    # Theorem NL's square solutions, checked arithmetically here.
    assert sigma_prime_power(3, 4) == 11 ** 2
    assert sigma_prime_power(7, 3) == 20 ** 2
    # For odd length and odd base only (3,5,11) remains. The base is 3 mod 4.
    exceptions = [(3, 5, 11), (7, 4, 20)]
    assert [(x, n, y) for x, n, y in exceptions if n % 2] == [(3, 5, 11)]
    assert 3 % 4 != 1
    print("Theorem NL listed square exceptions checked", exceptions)


if __name__ == "__main__":
    theorem_nl_exceptions()
    alpha_one_path_checks()
    factor_split_checks()
    print("PASS. Finite checks only; Theorem NL remains external.")
