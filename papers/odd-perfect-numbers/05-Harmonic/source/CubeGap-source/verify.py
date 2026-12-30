"""Exact finite checks for CubeGap.md. Run with Python 3.9+ (standard library).
The synthetic congruences do not assert the existence of a perfect number.
"""
from collections import Counter
from math import comb, gcd, isqrt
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


def check_pade():
    for M in range(1, 41):
        for j in [*range(M+1, M+20), 5*M+1, 1024]:
            pade(j, M)
            counts["Pade pairs"] += 1


def check_rows():
    rows = {}
    for x, n in product(range(3, 120, 2), range(3, 24, 2)):
        if not prime(x):
            continue
        g = G(n, x)
        candidates = list(range(3, 300, 2))
        if 300 < g <= 10**10:
            candidates.append(g)
        for p in candidates:
            if g % p or not prime(p):
                continue
            w, e = g, 0
            while w % p == 0:
                e += 1
                w //= p
            assert p != x and w*(1-x)*p**e == 1-x**n
            counts["divisor-sum rows"] += 1
            if not prime(n) or (p-1) % n:
                assert w >= x
                if not prime(n):
                    ell = next(r for r in range(3, n, 2) if n % r == 0)
                    assert w >= x**(n//ell-1)
            elif w**8 <= p**e:
                rows.setdefault((p, n), []).append((x, e, w))
            if (e >= 2 and n <= 13) or (e == 1 and n in (3, 5)):
                yield x, n-1, p, e, w
    for (p, n), group in rows.items():
        for x, e, w in group:
            same_bin = [(y, f) for y, f, _ in group if 3*e <= 3*f < 4*e]
            assert all(y < p**e and pow(y, n, p**e) == 1 for y, f in same_bin)
            assert len(same_bin) <= (1 if n >= 9 else n)
            for y, f, wy in group:
                if w == wy == 1 and y > x:
                    assert y >= p**e and f > (n-1)*e
            counts["root bins"] += 1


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


def check_congruences(x, d, p, e, w):
    mod = x**d
    assert G(d+1, x) == w*p**e and w % p
    for A, W in product(range(e+1, 5*e+4), (w, w*x)):
        # Choose m positive so W(G_A(p)+m) is divisible by x^d.
        step = mod // gcd(mod, W)
        m = step - G(A, p) % step
        while (m*(p-1)-1) % p == 0 or m % p == 0:
            m += step
        t = m*(p-1)-1
        assert W*(p**A+t) % mod == 0
        if A <= 9:
            for T, modulus in [(0, x), (x, mod)]:
                lead = w*(1-T)
                R = resultant([-1]+[0]*(e-1)+[lead], [1+m]+[1]*(A-1))
                assert 0 < abs(R) <= abs(lead)**(A-1)*(A+m)**e
                assert W*R % modulus == 0
                counts["resultant evaluations"] += 1
        for h in (1, 2):
            j = (2*h*A+e)//(2*e)
            s = j*e-h*A
            if 3*abs(s) <= e:
                break
        assert 3*abs(s) <= e
        C = p**max(-s, 0)
        J = -(-t)**h*w**j*p**max(s, 0)
        bracket = C+J*(1-x)**j
        assert bracket % 2 and W*bracket % mod == 0
        counts[f"h={h}"] += 1
        counts["negative s" if s < 0 else "positive s" if s else "zero s"] += 1
        if j > d//2:
            forms = [W*(C*val(P, x)+J*val(Q, x)) for P, Q in pade(j, d//2)]
            assert any(forms) and all(f % mod == 0 for f in forms)
            counts["reduced congruences"] += 1
        else:
            counts["direct congruences"] += 1


def main():
    check_pade()
    examples = list(check_rows())
    for e in (3, 4, 5):
        # Ensure both signs of s and the doubled multiple are exercised.
        x = next(i for i in range(3, 2000000, 2)
                 if G(3, i) % 7**e == 0 and G(3, i) % 7**(e+1) and prime(i))
        examples.append((x, 2, 7, e, G(3, x)//7**e))
    for row in examples:
        check_congruences(*row)
    for key in ["h=1", "h=2", "positive s", "negative s", "zero s",
                "direct congruences", "reduced congruences", "root bins"]:
        assert counts[key]
    for label, number in sorted(counts.items()):
        print(f"{label}: {number}")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
