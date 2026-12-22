"""Finite audits for SC24. Python 3.10+, no third-party dependencies."""
from fractions import Fraction as Q
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions required")


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def G(x, L):
    return (x**L - 1) // (x - 1)


def v(n, p=2):
    assert n > 0
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def main():
    assert all(prime(x) for x in (59, 181, 313))
    assert [v(G(x, L), 181) for x, L in [(313, 3), (59, 5)]] == [2, 1]
    assert G(313, 3) == 3 * 181**2
    print("Mixed rows at 181: 2 + 1 > 2")
    assert G(3, 5) == 11**2 and G(11, 3) == 7 * 19
    assert all(prime(x) and pow(11, 3, x) == 1 and 11 % x != 1 for x in (7, 19))
    for L in range(3, 260, 2):
        r = G(3, L)
        assert r % 9 == 4 and r % 4 == 1
        assert 4 * G(r, 3) == 3 * (3**(2*L-1) + 1)
    for f in (5, 8):
        assert pow(f, 6, 9) == 1 and (f - 1) % 3
        assert {G(f, k) % 9 for k in (1, 5)} <= {1, 7}
    print("Residue cases and 129 first steps passed")
    checked = 0
    for x in range(3, 302, 2):
        for L in range(3, 132, 2):
            t = v(x-1) + v(L-1)
            assert v(G(x, L)-L) == t-1
            assert v(x**(L-1)-1) == t + v(x+1)-1
            checked += 1
    print("Dyadic identities:", checked, "odd base/length pairs")
    for d in (2, 4, 8):
        f = 2**d + 1
        for k in range(1, 25):
            x = 1 + 2*k*f
            m = x**(f-1)
            b, rem = divmod(G(x, f), f)
            assert rem == 0 and v(b-1) == v(x-1)+d-1
            assert b**4 > m**3
    for f in (5, 17, 257):
        for L in range(3, 82, 2):
            r = G(f, L)
            assert v(r-1) == v(L-1) and r > f**(2**v(r-1))
    print("72 normalized steps and 120 input height checks passed")
    assert Q(5, 4)*(Q(1, 5**6)+Q(1, 5*5**5)) < Q(1, 1000)
    assert sum((Q(1, 2**(2*d)) for d in range(4, 101, 4)), Q(0)) < Q(1, 128)
    C = Q(4, 3)*Q(13, 12)*Q(31, 30)*Q(128, 127)*Q(1000, 999)
    assert 2/C > Q(33, 25)
    labels = [f for f in range(5, 491) if prime(f) and (f-1) & (f-2) == 0]
    assert labels == [5, 17, 257]
    P = [p for p in range(3, 492, 2) if prime(p) and any(p % f == 1 for f in labels)]
    assert len(P) == 28
    B = C * prod(Q(p, p-1) for p in P[:27])
    assert B < 2 < B*Q(P[27], P[27]-1)
    print("C =", C, "required residual greater than", 2/C)
    print("First 28 possible terminal primes:", *P)
    print("C times first 27 factors =", B, "< 2")
    print("Finite checks passed. Infinite argument requires review.")


if __name__ == "__main__":
    main()
