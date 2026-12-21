"""Exact checks for Odd-perfect-component-valuation-descent.md.

Python 3.10+, standard library only.  The default search enumerates every
odd square r^2 with 3 <= r <= 10^7.  All comparisons are integer exact.
"""

from argparse import ArgumentParser
from math import gcd


def factor_from_spf(n, spf):
    out = []
    while n > 1:
        p = spf[n]
        a = 0
        while n % p == 0:
            n //= p
            a += 1
        out.append((p, a))
    return out


def sigma_prime_power(p, a):
    return (p ** (a + 1) - 1) // (p - 1)


def make_spf(limit):
    spf = list(range(limit + 1))
    for p in range(3, int(limit**0.5) + 1, 2):
        if spf[p] != p:
            continue
        for n in range(p * p, limit + 1, 2 * p):
            if spf[n] == n:
                spf[n] = p
    return spf


def data(root, spf):
    factors = factor_from_spf(root, spf)
    m = root * root
    sigma = 1
    radical = 1
    height = 1
    for p, a in factors:
        e = 2 * a
        sigma *= sigma_prime_power(p, e)
        radical *= p
        height *= p ** (e - 1)
    assert height == m // radical
    denominator = m // gcd(m, sigma)
    return factors, m, sigma, radical, height, denominator


def check_descent_identities(limit, spf):
    checks = 0
    for root in range(3, min(limit, 100_000) + 1, 2):
        factors, m, sigma, radical, height, denominator = data(root, spf)
        u = sigma // gcd(m, sigma)
        for p, multiplicity in factors:
            exponent = 2 * multiplicity
            lower_root = root // p
            _, lower_m, lower_sigma, lower_radical, lower_height, lower_d = data(
                lower_root, spf
            ) if lower_root > 1 else ([], 1, 1, 1, 1, 1)
            a_part = p * p * sigma_prime_power(p, exponent - 2)
            b_part = sigma_prime_power(p, exponent)
            assert gcd(a_part, b_part) == 1
            c_part = gcd(u, b_part)
            h_part = gcd(denominator, a_part)
            assert lower_d == denominator * b_part // (c_part * h_part)
            lam = 1 if exponent == 2 else 2
            assert lower_height * p**lam == height
            # Cross-multiplied version of equation (4), with C cancelled.
            assert (
                lower_height * denominator**3 * p**lam * b_part**3
                == height * lower_d**3 * (c_part * h_part) ** 3
            )
            checks += 1
    print("descent identities", checks)


def check_valuation_inequalities():
    checks = 0
    for p in range(3, 500, 2):
        if any(p % d == 0 for d in range(3, int(p**0.5) + 1, 2)):
            continue
        for h in range(1, 40):
            x = p**h
            t = (x - 1) // (p - 1)
            s = (p * x * x - 1) // (p - 1)
            residue = x - t
            if p >= 5:
                assert residue * (2 * x - 1) > s
            elif h % 2:
                assert (residue + x) * (2 * x - 1) > s
            else:
                assert s == (3 * x - 3) * residue + 1
                assert (residue + 2 * x) * (2 * x - 1) > s
            checks += 1
    print("valuation inequalities", checks)


def search(limit, spf):
    deficient = 0
    best_num, best_den = 0, 1
    records = []
    for root in range(3, limit + 1, 2):
        _, m, sigma, _, height, denominator = data(root, spf)
        if sigma >= 2 * m:
            continue
        deficient += 1
        den = denominator**3
        if height * best_den > best_num * den:
            best_num, best_den = height, den
            records.append((root, denominator, height, den, sigma))
    print("root limit", limit)
    print("deficient squares", deficient)
    print("records")
    for root, denominator, num, den, sigma in records:
        print(root, denominator, num, den, sigma)
    print("best decimal", format(best_num / best_den, ".15f"))
    if limit == 10_000_000:
        assert deficient == 4_919_917
        assert records == [
            (3, 9, 3, 729, 13),
            (2379, 61, 2379, 226981, 8999757),
        ]


def main():
    parser = ArgumentParser()
    parser.add_argument("--limit", type=int, default=10_000_000)
    args = parser.parse_args()
    if args.limit < 3 or args.limit > 10_000_000:
        raise SystemExit("limit must be between 3 and 10000000")
    spf = make_spf(args.limit)
    check_descent_identities(args.limit, spf)
    check_valuation_inequalities()
    search(args.limit, spf)


if __name__ == "__main__":
    main()
