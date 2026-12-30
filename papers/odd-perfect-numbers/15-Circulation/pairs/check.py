"""Exact local tests of the two-prime inequality in README.md."""
from collections import Counter
from math import gcd, isqrt


def need(test, context):
    if not test:
        raise ArithmeticError(context)


def capped(n, p, cap):
    v = 0
    while v < cap and n % p == 0:
        n //= p
        v += 1
    return v


def check_pair(b, c, a, d, sb, sc):
    key = b, c, a, d
    Y = b**a * c**d
    s = sb*sc
    A = gcd(Y, s)
    k = capped(sc, b, a)
    ell = capped(sb, c, d)
    need(A == b**k*c**ell, key)
    R = Y*Y//A
    need(Y*s > A*max(b**5, (b*c)**2), key)
    need(R >= b**5, key)
    if a >= 2 and d >= 2:
        need(R >= (b*c)**2, key)
        if a == d == 2:
            need(ell <= 1, key)
            return "both square"
        return "both high, at least five total"
    if a == 1:
        need(ell == 0 and R >= b*c**4, key)
        return "smaller exponent one"
    need(d == 1 and a % 2 == 0 and ell <= 1, key)
    if not ell:
        need(R >= (b*c)**2, key)
        if a == k == 2:
            need(c >= 2*b*b-1, key)
            return "larger exponent one, smaller fully supplied square"
        return "larger exponent one, no supply from smaller"
    m = sb//c
    need(m*b > b**k and b**(a-k)*m >= b*b, key)
    need((b-1)*m % (b**k) == 1 % (b**k), key)
    need(a != 2 or k == 0, key)
    if k:
        return "larger exponent one, mutual supply"
    if R < (b*c)**2:
        return "full divisor sums needed"
    return "larger exponent one, only smaller sends"


def run():
    primes = [p for p in range(3, 300, 2)
              if all(p % j for j in range(3, isqrt(p)+1, 2))]
    exps = range(1, 11)
    sums = {(p, e): (p**(e+1)-1)//(p-1) for p in primes for e in exps}
    counts = Counter()
    for i, b in enumerate(primes):
        for c in primes[i+1:]:
            for a in exps:
                for d in exps:
                    if a % 2 and d % 2:
                        continue
                    counts[check_pair(b, c, a, d, sums[b, a], sums[c, d])] += 1
    need(len(counts) == 8, counts)
    need(check_pair(3, 13, 2, 1, 13, 14) == "full divisor sums needed", counts)
    print("Two-prime inequality checks", sum(counts.values()))
    print("Branches", dict(sorted(counts.items())))


if __name__ == "__main__":
    run()
