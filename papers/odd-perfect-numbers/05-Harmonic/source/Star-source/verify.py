"""Exact finite checks for Star.md. Run with Python 3.9+ (standard library).
The synthetic congruences do not assert the existence of a perfect number.
"""
from collections import Counter
from math import comb, gcd, isqrt, prod
from fractions import Fraction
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


def pade(j, d):
    M = (d+1)//2
    assert j > M > 0 and d >= 2
    pairs = []
    for a, b in [(M-1, d-M), (M, d-M-1)]:
        P = [comb(a+b-i, b)*comb(j-b+i-1, i) for i in range(a+1)]
        Q = [(-1)**i*comb(a+b-i, a)*comb(j+a, i) for i in range(b+1)]
        power = [(-1)**i*comb(j, i) for i in range(d)]
        assert mul(P, power)[:d] == Q + [0]*(d-len(Q))
        pairs.append((P, Q))
    (P, Q), (R, S) = pairs
    left, right = mul(P, S) + [0, 0], mul(Q, R)
    assert left[:-1] == right[:-1] and right[-1] != 0
    return pairs


def valuation(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def check_row(x, d, p):
    g = G(d+1, x)
    e = valuation(g, p)
    assert e > 0 and p != x
    w = g // p**e
    mod = x**d
    for A in range(2, 23):
        V = mod // gcd(mod, G(A, p))
        if w == 1:
            assert d % 2 == 0 and (V*A) % x**(d-1) == 0
            counts["pure row tests"] += 1
        for h in (1, 2, 3):
            j = (2*h*A+e) // (2*e)
            r = j*e - h*A
            if 4*abs(r) <= e:
                break
        assert 4*abs(r) <= e
        C = p**max(-r, 0)
        J = -(w**j)*p**max(r, 0)
        val0 = C+J*(1-x)**j
        assert val0 and V*val0 % mod == 0
        counts[f"h={h}"] += 1
        if j == 0:
            assert val0 == p**(h*A)-1
            counts["j=0"] += 1
        if d == 1:
            assert C+J != 0 and V*(C+J) % mod == 0
            counts["linear case"] += 1
        elif j > (d+1)//2:
            vals = [V*(C*val(P, x)+J*val(Q, x)) for P, Q in pade(j, d)]
            assert any(vals) and all(a % mod == 0 for a in vals)
            counts["odd d Pade" if d % 2 else "even d Pade"] += 1


def factors(a):
    out = {}
    f = 2
    while f*f <= a:
        if a % f == 0:
            out[f] = valuation(a, f)
            a //= f**out[f]
        f += 1
    if a != 1:
        out[a] = 1
    return out


def rank_of_logs(values):
    # Prime valuations are exact coordinates of logs of positive rationals.
    rows = []
    for r in values:
        f, g = factors(r.numerator), factors(r.denominator)
        rows.append({p: f.get(p, 0)-g.get(p, 0) for p in f.keys() | g.keys()})
    basis = {}
    for row in rows:
        while row:
            i = min(row)
            if i not in basis:
                basis[i] = {p: Fraction(a, row[i]) for p, a in row.items()}
                break
            t = row[i]
            for p, a in basis[i].items():
                row[p] = row.get(p, 0) - t*a
                if not row[p]:
                    del row[p]
    return len(basis)


def check_independence():
    for n in (3, 5, 7):
        x = [a for a in range(3, 32, 2) if prime(a)]
        z = [Fraction(a**n-1, a**n) for a in x]
        assert rank_of_logs(z) == len(z)
        diffs = [z[0]/t for t in z[1:]]
        assert rank_of_logs(diffs) == len(diffs)
        counts["independent difference forms"] += len(diffs)
    for p in (3, 7, 11):
        x = [q for q in range(3, 500, 2) if prime(q) and valuation(q+1, p) == 1][:10]
        u = [(q*q-1)//p for q in x]
        assert all(valuation(q*q-1, p) == 1 for q in x)
        args = [Fraction(q) for q in x] + [Fraction(t, u[0]) for t in u[1:]]
        diffs = [Fraction(q*q*u[0], x[0]**2*t) for q, t in zip(x[1:], u[1:])]
        assert len(x)-1 <= rank_of_logs(args) <= len(args)
        assert rank_of_logs(diffs) == len(x)-1
        counts["repeated-exponent groups"] += 1


def check_subsets():
    # Exponentiating turns the minimum additive cost into a minimum product.
    for p, A in product((3, 5, 7, 13, 31), range(2, 14)):
        pairs = []
        for x in (3, 5, 7, 11, 13, 17, 19, 23):
            if x == p:
                continue
            d = 2 if x % 3 else 4
            supplied = p**valuation(G(d+1, x), p)
            missing = x**d // gcd(x**d, G(A, p))
            pairs.append((supplied, missing))
        assert min(prod(v) for v in product(*pairs)) == prod(min(pair) for pair in pairs)
        counts["subset minima"] += 1


def check_returns():
    # Use rational weights, including cases with u>c. The argument permits
    # any additive budget covering the total excess and outgoing imbalance.
    options = [(u, v, c) for c in (2, 3)
               for u in range(c+2) for v in range(c+1)]
    for rows in product(options, repeat=3):
        s = sum(u for u, v, c in rows)
        z = sum(Fraction(u*(c-v), c) for u, v, c in rows)
        budget = max(0, sum(v for u, v, c in rows)-s) + sum(
            max(0, u-c) for u, v, c in rows)
        omitted = sum(u for u, v, c in rows if 2*v <= c)
        included = sum(c-v for u, v, c in rows if 2*v > c)
        best = sum(min(u, c-v) for u, v, c in rows)
        for u, v, c in rows:
            if 2*v > c:
                assert c*(c-v) <= u*(c-v) + v*(c-min(c, u))
            else:
                assert c*u <= 2*u*(c-v)
        assert omitted <= 2*z
        assert z-budget <= best <= omitted+included <= 3*z+budget
        counts["return comparisons"] += 1
    for a, b, c in product(range(4), repeat=3):
        if a != b and b != c:
            for p in range(4):
                assert (a, b, c).count(p) <= 1 + int(a == p == c)
                counts["three-position bounds"] += 1


def main():
    for x in range(3, 61, 2):
        if not prime(x):
            continue
        for d in range(1, 12):
            for p in range(3, 150, 2):
                if prime(p) and G(d+1, x) % p == 0:
                    check_row(x, d, p)
    for e in range(3, 10):
        p = 3
        x = next(w*p**e-1 for w in range(2, 500, 2) if w % p and prime(w*p**e-1))
        check_row(x, 1, p)
    check_subsets()
    check_returns()
    check_independence()
    for name in ["pure row tests", "j=0", "odd d Pade", "even d Pade", "linear case",
                 "h=1", "h=2", "h=3", "subset minima", "independent difference forms"]:
        assert counts[name] > 0
    for name, count in sorted(counts.items()):
        print(f"{name}: {count}")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
