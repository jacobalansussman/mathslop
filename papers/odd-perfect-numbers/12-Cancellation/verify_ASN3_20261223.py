#!/usr/bin/env python3
"""Exact finite checks for ASN3. No assumption that an OPN exists."""
from collections import Counter
from fractions import Fraction as F
from math import prod, isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def factors(n):
    assert n >= 1
    ans, d = Counter(), 2
    while d*d <= n:
        while n % d == 0:
            ans[d] += 1
            n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        ans[n] += 1
    return ans


def order(y, q):
    d = q-1
    for p in factors(d):
        while d % p == 0 and pow(y, d//p, q) == 1:
            d //= p
    assert pow(y, d, q) == 1
    return d


def sieve(n):
    marks = bytearray([1])*(n+1)
    marks[:2] = b'\0\0'
    for j in range(2, isqrt(n)+1):
        if marks[j]:
            marks[j*j::j] = bytes((n-j*j)//j+1)
    return [i for i in range(2, n+1) if marks[i]]


def euler():
    total = odd = multi = 0
    best = 10**9
    for q in sieve(200000):
        if q % 4 != 1:
            continue
        for y, t in factors(q+1).items():
            if y == 2:
                continue
            total += 1
            d = order(y, q)
            v = y**t
            c = (q+1)//v
            assert c % 2 == 0 and d > t
            assert (pow(y, d-t, q) - c) % q == 0
            assert d > 3*t
            assert pow(y, d-2*t, q) == c*c % q
            if d % 2 == 0:
                continue
            odd += 1
            multi += t > 1
            best = min(best, d-3*t)
    assert order(3, 5) == 4  # one more than 3t at t = 1
    assert order(13, 337) == 21 and factors(338)[13] == 2
    print(f"Euler pairs Q <= 200000: {total}, odd order {odd}, t >= 2 among odd {multi}, min d-3t {best}")


def cofactor():
    primes = sieve(170)[1:]
    pairs = 0
    for x in primes:
        for a in range(1, 23):
            if a % 2 and (x % 4 != 1 or a % 4 != 1):
                continue
            g = (x**(a+1)-1)//(x-1)
            m = x**a
            for y in primes:
                if g % y:
                    continue
                c = g
                while c % y == 0:
                    c //= y
                # Take all candidate return lengths up to 300 giving a full payment.
                t = order(y, x)
                for n in range(t, 301, t):
                    if n == 1 or pow(y, n, m*(y-1)) != 1:
                        continue
                    k = ((x-1)*c)**n - (-1)**n
                    assert k % m == 0 and 0 < k < (x*c)**n
                    pairs += 1
    assert pairs
    print(f"Full reciprocal cofactor examples: {pairs}")


def logs(x, r=60):
    """Lower and upper rational bounds for natural log x, 1 <= x <= 6."""
    x = F(x)
    assert 1 <= x <= 6
    t = (x-1)/(x+1)
    lo = 2*sum(t**(2*j+1)/(2*j+1) for j in range(r))
    return lo, lo+2*t**(2*r+1)/((2*r+1)*(1-t*t))


def constants():
    # Bound the coefficient multiplying sqrt(t^2-1) in t G(t).
    T = F(7, 2)
    p, q = F(9646786, 10**7), F(7329972, 10**7)
    d = F(1, 10**7)
    assert p**8 < F(3, 4) < (p+d)**8
    assert q**8 < F(1, 12) < (q+d)**8
    lo, hi = F("1.2704"), F("1.271")
    assert lo**2 < (p+q)**2*T/(T-1)**2
    assert hi**2 > (p+q+2*d)**2*T/(T-1)**2
    # Squared comparison for the increasing function G.
    def gain_above(t, rate):
        return lo**2*(1-F(1, t*t)) > (F(rate)+F(4, 5))**2
    assert gain_above(2, F(47, 200)) and hi/3 < F("0.47")
    assert gain_above(6, "0.45") and gain_above(8, "0.46")
    for m in range(8, 10):
        assert 1+F("0.45")*(m-2) > F("0.46")*m
    assert 1 > 2*F("0.47")
    assert F(3, 4) >= F("0.47")
    # Archimedean and height constants.
    B = 2*logs(T)[1]+2*(T/(T-1)*logs(T)[1]-logs(T-1)[0])-F("4.83")
    L6 = logs(6)[1]
    assert L6 + max(0, L6+B) < F("2.935")
    assert (F("0.47")-F(1, 3))*27 < F("3.7")
    assert 2**9 > 100  # exp(-9) < 1/100
    L3, U3 = logs(3)
    assert 1 < L3 < U3 < F("1.1")
    assert 2*logs(5)[1]-L3-1+U3/25 < F("2.2")
    eta = F("0.46")*F(4, 5)-F(1, 3)
    assert eta == F(13, 375) and 10*eta > F(1, 3)
    assert eta*38*(logs(2)[0]+logs(5)[0]) > F("2.95")
    gap = F("0.47")-F(1, 3)-F("0.47")/25
    assert gap == F(221, 1875)
    assert F("0.47") < 4*gap and F("1.44") < 13*gap
    assert F("3.7")+F("0.47")*F("2.2") < 41*gap
    assert F(4, 5)**10 < F("0.108")
    print("Rational intervals: roots, frame, gains at 3, height constants and 4/5 threshold passed")


def arithmetic():
    rows = plain = 0
    for x in sieve(151)[1:]:
        for n in range(2, 38):
            if n % 2 == 0 and (n % 4 != 2 or x % 4 != 1):
                continue
            S = (x**n-1)//(x-1)
            if S > 10**13:
                continue
            f = factors(S)
            assert prod(p**b for p,b in f.items()) == S
            assert f[2] == int(n % 2 == 0)
            for p, b in f.items():
                if p == 2:
                    continue
                t = order(x, p)
                assert n % t == 0
                if (p-1) & (p-2) == 0:
                    assert t <= 2
                    extra = factors(x+1)[p] if n % 2 == 0 else 0
                    assert b == factors(n)[p]+extra
            if n % 2 and n >= 5:
                active = [p for p in f if order(x, p) > 2]
                if len(active) == 1:
                    z = active[0]
                    assert f[z] == 1 or (x,n,z,f[z]) == (3,5,11,2)
                    if f[z] == 1:
                        assert z > x**((n-1)//2)
                    plain += 1
            rows += 1
    print(f"Factored local divisor sums: {rows}, high regular nonsplit {plain}")


def accounts():
    count = 0
    for delta in range(20):
        for L in range(21):
            for s in range(L+1):
                for A in range(2*delta+s+1):
                    w = 3*delta+3*s+1-A
                    first = 4*delta+2*s-A+3*(w-1+delta)+2*L+(A+3)*(2*L+2)
                    bound = 16*delta+19*L+6+(2*L-2)*A
                    assert first <= bound
                    t = max(delta, L)
                    assert bound <= 6*t*t+35*t+6 < 6*(t+3)**2
                    if A <= 2*delta-1:
                        assert bound <= 16*delta+6+(4*delta+19)*L
                    count += 1
    # Direct test of (11) on valuations with a denominator shortfall.
    clips = 0
    for a in range(1, 40):
        for i in range(13):
            for extras in range(20):
                if not i and extras:
                    continue
                deficit = max(0, a-i-extras)
                assert a <= deficit+extras+min(i, a)
                assert min(i, a) <= 2+max(0, a-2)
                clips += 1
    print(f"Exponent-account endpoints: {count}, denominator clipping tests {clips}")


def recursive():
    # A branching example attaining the factor at every internal step.
    # Integer units are abstract log weights, not prime factorizations.
    layers = [[10**10]]
    for j in range(1, 11):
        layers.append([2*x//5 for x in layers[-1] for _ in range(2)])
        assert 5*sum(layers[-1]) == 4*sum(layers[-2])
    heights = [sum(layer) for layer in layers]
    for j in range(11):
        assert 5**j*sum(heights[j:]) <= 4**j*sum(heights)
    print("Branching recurrence: 10 levels, 2047 vertices passed")


if __name__ == "__main__":
    euler()
    cofactor()
    arithmetic()
    constants()
    accounts()
    recursive()
    print("All finite checks passed.")
