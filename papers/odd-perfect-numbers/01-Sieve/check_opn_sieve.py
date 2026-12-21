#!/usr/bin/env python3
"""Reproduce the finite bounds in Odd-perfect-numbers.pdf with Python 3.

Run: python3 check_opn_sieve.py
Uses the standard library, about 55 MB of memory, and no external data.
All comparisons are exact. The code checks the finite arithmetic, not the
proof, the large sieve inequality, or the Ramaré–Rumely theorems.

The integral estimate follows F. Alderliefste et al., Hexagon 2612.00265v2,
Lemma 4.2. This is a separate implementation with looser constants.
"""
from array import array
from fractions import Fraction as Q
from math import isqrt

X, D, M = 4_000_000, 10**12, 2048
Y = 10**22

def check(condition, name):
    if not condition:
        raise ArithmeticError(name)

def scaled_log(h):
    """Floor of D times a lower bound for log(1+h/M) on 0 <= h <= M."""
    z = Q(h, 2*M+h)
    return int(2*D*sum(z**i/i for i in range(1, 31, 2)))

# The omitted tail of 2 atanh(z), with z <= 1/3, is < 1/D.
check(Q(2*D, 31*3**31)/(1-Q(1, 9)) < 1, "series remainder")
table = [scaled_log(h) for h in range(M+1)]

def logs(n):
    """Enclose D*log(n). Write n as 2^k times a mantissa in [1,2)."""
    k = n.bit_length()-1
    h = (n*M >> k)-M
    return (k*table[M]+table[h], k*(table[M]+2)+table[h+1]+2)

def least_prime_factors():
    ptab = array('I', [0])*(X+1)
    for p in range(2, isqrt(X)+1):
        if ptab[p] == 0:
            for n in range(p*p, X+1, p):
                if not ptab[n]:
                    ptab[n] = p
    return ptab

def certify(j, b100, J, c1000, k10, least):
    """Inputs scaled as 100*b, J, 1000*c, 10*K."""
    v = array('Q', [0])*(X+1)
    v[1] = D
    A = gap = 0
    V, I = D, 0
    for n in range(2, X+1):
        p = least[n] or n
        rho = 2 if p == j else j if p % j == 1 else 1
        if n == p:
            # A is constant between consecutive primes. Test the left limit.
            lo, hi = logs(n)
            gap = max(gap, 199*hi - 100*A)
            A += rho*lo//p
        m = n//p
        if m % p:
            v[n] = rho*v[m]//(p-rho)
        # V/D <= G(n-1). Bound the integral over [log(n-1),log(n)].
        r = 2*n-1
        I += 2*V//r + 2*V//(3*r**3)
        V += v[n]
    gap = max(gap, 199*logs(X)[1] - 100*A + 2*D)
    check(gap <= b100*D, "prime-sum bound")
    check(I >= J*D, "integral lower bound")
    # Raise positive quantities to power 100 to compare rational powers.
    b, c, K = Q(b100,100), Q(c1000,1000), Q(k10,10)
    check((Q(299,100)*J/c)**100 > (b+Q(1521,100))**299, "c")
    check((K*c*Q(49,50))**100 > 2**199, "K")
    print("j =", j, "  gap <=", Q(gap,100*D), "  I >=", Q(I,D),
          "  c >=", c, "  K <=", K)

def main():
    check(logs(X)[1] < 1521*D//100, "log X < 15.21")
    check(logs(7)[1] < 2*D, "log 7 < 2")
    check(logs(Y)[0] > 5052*D//100, "log Y > 50.52")
    check(table[M] > 693*D//1000, "log 2 > .693")
    least = least_prime_factors()
    certify(3, 324, 646, 316, 129, least)
    certify(5, 348, 396, 186, 218, least)
    # For E = H union {q}, product over (1-rho(r)/r) >= 1-5*sum_E 1/r.
    penalty = Q(10051,10000)
    check(penalty*(1-5*(Q(1,1000)+Q(1,Y))) > 1, "penalty")
    base = Q(6882,10000)
    check((Q(347,10)/(Q(99,100)*base))**100 < 53**99, "tail")
    upper = (penalty*base + Q(20,7*isqrt(Y)) + Q(1,1000)
             + Q(1,Y) + Q(1,Y-1))
    check(upper < Q(693,1000), "contradiction")
    print("PASS. The upper bound on log(2) under the hypothesis is below 0.693.")

if __name__ == "__main__":
    main()
