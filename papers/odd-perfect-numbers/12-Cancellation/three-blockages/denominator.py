"""Independent integer replay of Lemma 4.2 (j = 3,5,7) of Hexagon 2612.00265v3.
See Sieve-tail.md. Arithmetic progression estimates of Ramare and Rumely
are external. Python 3.10+, standard library. No floating-point operations.
"""
from array import array
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions.")

X, D, M = 4_000_000, 10**12, 2048


def log_table():
    # log(1+a/M) = 2 atanh(a/(2M+a))
    terms = 15
    n = 2*terms + 1
    assert F(2*D, n*3**n)*F(9, 8) < 1
    result = []
    for a in range(M+1):
        t = F(a, 2*M+a)
        value = sum(2*D*t**k/k for k in range(1, n, 2))
        result.append(value.numerator//value.denominator)
    return result


LOG = log_table()


def bounds(m):
    k = m.bit_length()-1
    a = ((m-(1 << k))*M) >> k
    return k*LOG[M]+LOG[a], k*(LOG[M]+2)+LOG[a+1]+2


def smallest_primes():
    s = array("I", range(X+1))
    for p in range(2, isqrt(X)+1):
        if s[p] == p:
            for m in range(p*p, X+1, p):
                if s[m] == m:
                    s[m] = p
    return s


def verify(j, b, J, spf):
    V = D
    v = array("Q", [0])*(X+1)
    v[1] = V
    moment_lo = theta_hi = max_def = integral = 0
    for n in range(1, X+1):
        if n > 1:
            p = spf[n]
            rho = 2 if p == j else (j if p % j == 1 else 1)
            if n == p:
                lo, hi = bounds(p)
                # Includes all t in [previous prime, p) before this jump.
                max_def = max(max_def, 199*hi - 100*moment_lo)
                moment_lo += rho*lo//p
                theta_hi += rho*hi
            m = n//p
            if m % p:
                v[n] = rho*v[m]//(p-rho)
                V += v[n]
        if n < X:
            r = 2*n+1
            integral += (2*V)//r + (2*V)//(3*r**3)
    deficit = max(F(max_def, 100*D),
                  F(199*bounds(X)[1], 100*D)-F(moment_lo, D)
                  + max(0, F(theta_hi, D*X)-F(199, 100)))
    assert deficit <= F(b) and F(integral, D) >= F(J)
    print(f"j={j} deficit upper {deficit}, integral lower {F(integral,D)}")


if __name__ == "__main__":
    spf = smallest_primes()
    for j, b, J in [(3, "3.23506", "646.38045"), (5, "3.47183", "396.37253"),
                    (7, "4.23811", "264.25570")]:
        verify(j, b, J, spf)
