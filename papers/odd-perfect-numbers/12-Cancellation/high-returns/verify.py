"""Independent finite reduction and cross-checks for the high-returns note.

Python 3.11+, standard library, assertions on. With --logs also check the
reported totals. The full large-precision search is in columns.cpp.
"""
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
from sys import argv

if not __debug__:
    raise RuntimeError("Enable assertions")

LIMIT = 1_000_000
SEVEN = (6361, 271177, 287257, 318841, 747673, 949513, 978217)
# Hints from the FM50 witness pool. Every primality, divisibility and
# order claim used here is recomputed.
WITNESS = {
    53113: 7639277, 54217: 503, 63913: 6886519, 172681: 2879,
    268153: 12312647, 343081: 1907, 369913: 1860194971,
    662281: 32869133009, 743881: 5318743, 764857: 21247,
    789673: 1223055131, 882697: 28583976779,
}
HERE = Path(__file__).resolve().parent


def sieve(n):
    flags = bytearray([1]) * (n+1)
    flags[0:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = bytes((n-p*p)//p+1)
    return flags


P = sieve(LIMIT)


def prime(n):
    if n <= LIMIT:
        return n >= 2 and bool(P[n])
    return all(n % j != 0 for j in range(2, isqrt(n)+1))


def factors(n):
    result = []
    j = 2
    while j*j <= n:
        if n % j == 0:
            result.append(j)
            while n % j == 0:
                n //= j
        j += 1
    if n > 1:
        result.append(n)
    return result


def order(x, p):
    assert prime(p) and x % p != 0
    d = p-1
    for t in factors(p-1):
        while d % t == 0 and pow(x, d//t, p) == 1:
            d //= t
    assert pow(x, d, p) == 1
    assert all(pow(x, d//t, p) != 1 for t in factors(d))
    return d


def geometric(y, n):
    return (pow(y, n)-1)//(y-1)


def census():
    count = Counter()
    cases = []
    for y in range(3, (LIMIT+1)//2+1, 2):
        if not P[y]:
            continue
        b = y
        while 2*b-1 <= LIMIT:
            Q = 2*b-1
            if P[Q]:
                count["prime Q of form 2y^a-1"] += 1
                M = order(y, Q)
                if M % 2 and prime(M):
                    cases.append((Q, y, M))
                    assert b == y and M >= 5 and (y-1) % (2*M) == 0
                    S = geometric(y, M)
                    assert S % (Q*M) == 0 and gcd(S//(Q*M), Q*M) == 1
            b *= y
    print("Euler primes of the required form through 1000000:", sum(count.values()))
    print("Odd prime order M:", len(cases))
    count.clear()
    alive = []
    used = set()
    for Q, y, M in sorted(cases):
        d = order(M, y)
        if d % 2:
            if not prime(d):
                assert d > 1
                reason = "odd composite"
            else:
                assert d == M and pow(2*M+1, M-2) > geometric(M, M)
                reason = "self length"
        elif d % 4 == 0:
            reason = "order multiple of four"
        elif Q in WITNESS:
            p = WITNESS[Q]
            assert prime(p) and p not in (M, Q, y)
            assert geometric(y, M) % p == 0
            e = order(p, y)
            assert e > 1 and (e % 2 == 0 or not prime(e))
            used.add(Q)
            reason = "witness"
            print(f"witness Q={Q} p={p} ord_y(p)={e}")
        else:
            assert d % 4 == 2 and (d//2) % M == 0
            alive.append((Q, y, M))
            reason = "prefix search"
        count[reason] += 1
    print("Census:", sorted(count.items()))
    assert used == set(WITNESS)
    assert tuple(Q for Q, y, M in alive) == SEVEN
    return alive


def direct(y, M, ell, R, levels):
    # Independent implementation. Start with every root modulo y and
    # solve for one base-y digit at a time from the derivative.
    roots = [t for t in range(2, y) if pow(t, ell, y) == 1]
    assert len(roots) == ell-1
    inverses = [pow(ell*pow(x, ell-1, y), -1, y) for x in roots]
    count = 0
    modulus = y
    for h in range(1, levels+1):
        for k, x in enumerate(roots):
            assert 1 < x < modulus and pow(x, ell, modulus) == 1
            if x % (2*M) == 1:
                count += 1
                assert R % x != 0
            if h < levels:
                e = pow(x, ell, modulus*y)-1
                assert e % modulus == 0
                roots[k] += modulus * (-(e//modulus)*inverses[k] % y)
        modulus *= y
    return count


def order15(y, M, R):
    # Extra check for composite return lengths. Enumerate just the eight
    # roots of exact order 15 modulo y and lift each to full precision.
    roots = [x for x in range(2, y) if pow(x, 15, y) == 1
             and pow(x, 3, y) != 1 and pow(x, 5, y) != 1]
    assert len(roots) == 8 and (y-1) % 15 == 0
    bound = M-2
    count = 0
    for x in roots:
        old = x
        t = 1
        while t < bound:
            t = min(2*t, bound)
            m = y**t
            x = (x - (pow(x, 15, m)-1)*pow(15*pow(x, 14, m), -1, m)) % m
        assert x % y == old and pow(x, 15, y**bound) == 1
        prefix, scale = 0, 1
        for _ in range(bound):
            x, digit = divmod(x, y)
            prefix += digit*scale
            scale *= y
            if prefix % (2*M) == 1:
                count += 1
                assert prefix > 1 and R % prefix != 0
        assert x == 0
    print(f"extra order 15 y={y} prefixes={bound*8} congruent={count} hits=0")


def read_rows(name, start, stop):
    lines = (HERE/name).read_text().splitlines()
    assert lines[-1] == stop
    return [tuple(map(int, line.split())) for line in lines[start:-1]]


def main():
    alive = census()
    expected = {}
    for Q, y, M in alive:
        R = geometric(y, M)//(Q*M)
        assert 1 < R < y**(M-2)
        assert tuple(factors(y-1)) in ((2, 3, M), (2, 3, 5, M))
        if (y-1) % 5 == 0:
            order15(y, M, R)
        levels = M-2 if Q == 6361 else 4
        for ell in factors(y-1):
            if ell == 2:
                continue
            n = direct(y, M, ell, R, levels)
            expected[Q, y, M, ell] = ((ell-1)*(M-2), n, levels)
            print(f"direct Q={Q} ell={ell} through={levels} congruent={n} hits=0")
    print("Full prefix count required:", sum(x[0] for x in expected.values()))
    if "--logs" in argv:
        data = read_rows("columns.log", 1, "Exhausted 7 input(s).")
        assert len(data) == len(expected)
        checked = 0
        for Q, y, M, ell, size, congruent, hits in data:
            total, n, levels = expected.pop((Q, y, M, ell))
            assert size == total and hits == 0 and congruent >= n
            if levels == M-2:
                assert congruent == n
            checked += congruent
        assert not expected
        print("Full log congruent prefixes:", checked)
        data = read_rows("lifts.log", 2, "All seven bounded small-return configurations excluded.")
        assert len(data) == len(alive)
        for (_, _, M), row in zip(alive, data):
            base, roots, tested, fermat, retained, C, order_tests, compatible = row
            assert M == base and roots == sum(t-1 for t in factors(M-1) if t > 2)
            assert tested == roots*255 and 0 <= order_tests <= retained <= fermat <= tested
            assert compatible == 0 and C*(M+2) < 100000**2
        print("Both C++ logs passed the structural checks.")
    print("Python checks passed.")


if __name__ == "__main__":
    main()
