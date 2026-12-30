"""Exact finite checks for QuarterGap.md. Run with Python 3.9+ (standard library).
The synthetic congruences do not assert the existence of a perfect number.
"""
from collections import Counter
from fractions import Fraction
from math import prod, comb, gcd, isqrt
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions.")

counts = Counter()


def G(n, x):
    return (x**n - 1) // (x - 1)


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def mul(f, g):
    out = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i+j] += a*b
    return out


def val(f, x):
    ans = 0
    for a in reversed(f):
        ans = ans*x + a
    return ans


def pade(j, M):
    assert j > M > 0
    pairs = []
    for a, b in [(M-1, M), (M, M-1)]:
        P = [comb(a+b-i, b)*comb(j-b+i-1, i) for i in range(a+1)]
        Q = [(-1)**i*comb(a+b-i, a)*comb(j+a, i) for i in range(b+1)]
        power = [(-1)**i*comb(j, i) for i in range(2*M)]
        assert mul(P, power)[:2*M] == Q + [0]*(2*M-len(Q))
        pairs.append((P, Q))
    (P, Q), (R, S) = pairs
    left, right = mul(P, S) + [0, 0], mul(Q, R)
    assert left[:-1] == right[:-1] and right[-1] != 0
    return pairs


def resultant(f, g):
    # Sylvester matrix, ascending input coefficients, fraction-free elimination.
    n, m = len(f)-1, len(g)-1
    a = [[0]*i + poly[::-1] + [0]*(deg-i-1)
         for poly, deg in ((f, m), (g, n)) for i in range(deg)]
    prev = sign = 1
    for i in range(n+m-1):
        if not a[i][i]:
            k = next((k for k in range(i+1, n+m) if a[k][i]), None)
            if k is None:
                return 0
            a[i], a[k] = a[k], a[i]
            sign *= -1
        pivot = a[i][i]
        for k in range(i+1, n+m):
            for j in range(i+1, n+m):
                num = a[k][j]*pivot - a[k][i]*a[i][j]
                assert num % prev == 0
                a[k][j] = num // prev
        prev = pivot
    return sign*a[-1][-1]


def valuation(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def check_local(f, a, E, p, b, x, d):
    # Local examples can have extra factors, missing demands, or composite E.
    assert G(b+1, p) % E == 0
    k = valuation(E+1, f)
    C = (E+1)//f**k
    m = G(b+1, p)//E
    assert k + valuation(m, f) <= a
    B = f**(a+1-k)
    M = (C-B)*m
    Z = B+(p-1)*M
    assert Z % 2
    assert B*G(b+1, p)-M == m*C*(f**(a+1)-1)
    assert B*p**(b+1)-Z == (p-1)*m*C*(f**(a+1)-1)
    L = valuation(G(a+1, f), p)
    if L <= b:
        assert p**L * f**valuation(m, f) <= 4*B*(C+B)*m
    e = valuation(G(d+1, x), p)
    assert 1 <= e <= b
    w = G(d+1, x)//p**e
    lam = w*(1-x)
    mod = x**d
    V = mod//gcd(G(a+1, f), mod)
    assert V*(B*p**(b+1)-Z) % mod == 0
    if V == 1:
        counts["full input"] += 1
    elif V < mod:
        counts["partial input"] += 1
    i, r = divmod(b, e)
    short = B*p**r-M*lam**i-(B-M)*p**(e-1)*lam**(i+1)
    assert short % 2 and V*short % mod == 0
    counts["short congruence"] += 1
    for h in (1, 2):
        j = (2*h*(b+1)+e)//(2*e)
        s = j*e-h*(b+1)
        if 3*abs(s) <= e:
            break
    assert j >= 1 and 3*abs(s) <= e
    left = B**h*p**max(0, -s)
    right = -Z**h*p**max(0, s)*w**j
    expr = left+right*(1-x)**j
    assert expr % 2 and V*expr % mod == 0
    counts[f"rounded h={h}"] += 1
    if j > d//2:
        vals = [V*(left*val(P, x)+right*val(Q, x)) for P, Q in pade(j, d//2)]
        assert any(vals) and all(v % mod == 0 for v in vals)
        counts["reduced congruence"] += 1
    R = resultant([-1]+[0]*(e-1)+[w], [B-M]+[B]*b)
    assert V*R % x == 0
    if R == 0:
        assert b*valuation(w, f) == e*(1+a-k-valuation(m, f))
    counts["resultant tests"] += 1


def check_exceptional():
    # Force a common root 1/f^v, so b*v_f(w) = e*(v_f(B)-v_f(M)).
    for f, v, b, e in product((3, 5, 7), (1, 2), (2, 4, 6), range(1, 5)):
        w = f**(v*e)
        B = f**(v*b)
        M = G(b+1, f**v)
        assert resultant([-1]+[0]*(e-1)+[w], [B-M]+[B]*b) == 0
        assert b*valuation(w, f) == e*(valuation(B, f)-valuation(M, f))
        counts["forced common roots"] += 1


def check_selection():
    for h in range(1, 16):
        for y, u in product(range(h+1), range(h+4)):
            missed = Fraction(u*(h-y), h)
            excess = max(0, u-h)
            waste = Fraction(y*(h-min(u, h)), h)
            assert waste <= y-Fraction(u*y, h)+excess
            if 2*y <= h:
                assert u <= 2*missed
            else:
                assert h-min(u, h) <= 2*waste
                assert h-y <= 2*waste+missed
            counts["selection inequalities"] += 1


def main():
    examples = [(3, 4, 2801, 7, 4, 11, 2),
                (3, 4, 29, 7, 6, 11, 2),
                (5, 4, 29, 7, 6, 71, 6),
                (7, 2, 13, 3, 2, 19, 2),
                (11, 4, 917087137, 31, 6, 5, 2)]
    for f, a, E, p, b, x, d in examples:
        assert all(prime(z) for z in (f, E, p, x))
        assert (E+1) % f == G(a+1, f) % x == 0
        check_local(f, a, E, p, b, x, d)
    assert G(5, 3) == 11**2 and G(3, 11) == 7*19
    assert G(5, 7) == 2801 and 2802 == 2*3*467
    assert Fraction(valuation(2802, 3), 4)*Fraction(valuation(133, 7), 4) == Fraction(1, 16)
    abundancy = prod(Fraction(G(d+1, x), x**d)
                     for x, d in ((3, 4), (2801, 1), (7, 4), (11, 2), (19, 1)))
    assert abundancy == Fraction(18680, 9261) > 2
    for f, p in product((3, 5, 7, 11), (3, 7, 13, 19, 31)):
        if f == p:
            continue
        for x in range(3, 101, 2):
            if not prime(x) or x in (p, f):
                continue
            for d in (2, 4, 6):
                e = valuation(G(d+1, x), p)
                if not e:
                    continue
                for b in (2, 4, 6):
                    E = G(b+1, p)
                    if b >= e and valuation(E+1, f) <= 8:
                        check_local(f, 8, E, p, b, x, d)
    check_exceptional()
    check_selection()
    for key in ["rounded h=2", "full input", "partial input", "forced common roots"]:
        assert counts[key]
    for label, number in sorted(counts.items()):
        print(f"{label}: {number}")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
