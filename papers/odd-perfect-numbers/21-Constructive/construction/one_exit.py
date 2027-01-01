"""Small, exact local-balance example. No large-prime oracle is needed."""
from math import gcd, isqrt
from fractions import Fraction
from itertools import count


def prime(n):
    return n == 2 or (n > 2 and n % 2 == 1
                       and all(n % d for d in range(3, isqrt(n)+1, 2)))


def F(x):
    return x*x + x + 1


B = 7**6
S = (7**7-1)//6
T = 13*B//7
M = 2**7 * 3**2 * 5 * 7**2 * 11 * 13
assert S == 29*4733 and prime(4733)
assert gcd(T,S) == 1


def lift():
    # Construct a unit root of S F(x) - T x^2 mod T M.
    a, m = 0, 1
    for p in (2,3,5,7,11,13):
        while T*M % (m*p) == 0:
            a = next(x for x in range(a, a+m*p, m)
                     if x%p and (S*F(x)-T*x*x) % (m*p) == 0)
            m *= p
    assert m == T*M and gcd(a,m) == 1
    return a, m


def upper(c):
    # Pack the smallest possible distinct prime factors. Any larger
    # primes decrease the upper bound for sigma(c)/c.
    product, h = 1, Fraction(1)
    for q in count(29, 2):
        if prime(q):
            if product*q > c:
                return h
            product *= q
            h *= Fraction(q, q-1)


def example():
    a, m = lift()
    small = [p for p in range(2,29) if prime(p)]
    for r in count(a, m):
        if r <= S or gcd(S,r) != 1:
            continue
        assert F(r) % T == 0
        C = S*(F(r)//T)
        if any(C % p == 0 for p in small) or not prime(r):
            continue
        N = 13*B*r*r
        assert gcd(C,N) == 1 and (C-r*r)%M == 0
        assert 14*S*F(r)*r*r == 2*N*C
        assert gcd(13*C, B*r*r) == gcd(13*C, 7*r*r) == 1
        assert S*F(r)*7*r*r == 13*C*B*r*r
        bound = upper(C)*C/(r*r)
        assert C < r*r and bound < 1
        print('B, S, T, M:', B, S, T, M)
        print('Residue and modulus:', a, m)
        print('Prime r:', r)
        print('N:', N)
        print('C:', C)
        print('sigma(N)/(2N):', Fraction(C, r*r))
        print('Upper bound for sigma(C)/r^2:', bound)
        print('r^2-C:', r*r-C)
        print('All primes of C and r exceed 23. C = r^2 mod M.')
        return


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use Python with assertions enabled')
    example()
