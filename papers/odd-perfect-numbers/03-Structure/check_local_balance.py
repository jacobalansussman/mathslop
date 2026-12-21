#!/usr/bin/env python3
"""Small exact examples for Odd-perfect-local-balance.pdf.

Uses only Python's standard library. This checks finite examples and the
small arithmetic identities, not the existence theorem or its asymptotics.
"""
from fractions import Fraction
from math import prod, isqrt, gcd
from functools import lru_cache


def verify(value, note):
    if not value:
        raise ArithmeticError(note)


def valuation(a, p):
    verify(a > 0 and p >= 2, 'valuation domain')
    count = 0
    while a % p == 0:
        count += 1
        a //= p
    return count


def geometric(p, n):
    return (p**n - 1)//(p - 1)


# Lucas primality certificates for the auxiliary factors in the 431 example.
# Each row contains a witness and the complete prime-power decomposition of n-1.
cert = {
    1811: (6, {2:1, 5:1, 181:1}),
    5101: (6, {2:2, 3:1, 5:2, 17:1}),
    510101: (2, {2:2, 5:2, 5101:1}),
    3961333: (2, {2:2, 3:3, 43:1, 853:1}),
    402546032623057: (13, {2:4, 3:1, 7:1, 167:1, 1811:1, 3961333:1}),
    380808546861411923: (2, {2:1, 11:1, 43:1, 402546032623057:1})
}


@lru_cache(None)
def is_prime(n):
    if n < 2:
        return False
    if n not in cert:
        return all(n%d != 0 for d in range(2, isqrt(n)+1))
    a, factors = cert[n]
    verify(all(is_prime(p) for p in factors), 'subcertificate')
    verify(prod(p**k for p,k in factors.items()) == n-1, 'factor list')
    # The order of a in the group of units is n-1, so the group has
    # at least n-1 elements. This forces n to be prime.
    return pow(a,n-1,n)==1 and all(pow(a,(n-1)//p,n)!=1 for p in factors)


def check_example(q, p, t, n, d):
    """Edges q -> p -> t -> q, with exponents 1, n-1, d-1."""
    exponents = {q:1, p:n-1, t:d-1}
    verify(len(exponents)==3 and all(is_prime(x) for x in exponents), 'primes')
    verify(q%4==1 and p%2 and t%2 and n%2 and d%2, 'Euler shape')
    s = min(exponents)
    verify(all(n%j and d%j for j in range(2,s)), 'shifted exponent factors')
    sigma = {x:geometric(x,a+1) for x,a in exponents.items()}
    N = prod(x**a for x,a in exponents.items())
    S = prod(sigma.values())
    verify(S<2*N, 'deficiency')
    verify(valuation(S,2)==1 and all(valuation(S,r)==0
           for r in range(3,s) if is_prime(r)), 'small prime constraints')
    verify(sigma[q]%p==sigma[p]%t==sigma[t]%q==0, 'directed cycle')
    verify(valuation(S,q)==1, 'special prime exact balance')
    deficits = {x:a-valuation(S,x) for x,a in exponents.items()}
    verify(min(deficits.values())>=0 and max(deficits.values())>0, 'deficits')
    ratio = Fraction(S, 2*N)
    verify(ratio.denominator==prod(x**a for x,a in deficits.items()), 'denominator')
    print('cycle', (q,p,t), 'exponents', exponents, 'deficits', deficits)
    print('  sigma(N)/N =',float(2*ratio))
    return N,S,sigma,ratio


def main():
    N,S,sig,R = check_example(5,3,11,5,5)
    verify((N,S)==(5929605,11692230) and R==Fraction(3221,3267),'small example')
    N,S,sig,R = check_example(5,3,431,43,5)
    P=380808546861411923
    verify(sig[3]==431*P and sig[431]==5*71*191*510101, 'divisor sums')
    verify(all(is_prime(x) for x in (P,71,191,510101)), 'new primes')
    verify(R==Fraction(P*71*191*510101,3**41*431**3), 'unmatched factors')
    verify(431%25==6 and 431%12==11 and pow(3,43,431)==1, 'order and residues')
    print('  pending primes =', [71,191,510101,P])
    check_example(13,7,1223,611,13)
    check_example(37,19,149,37,37)
    check_example(61,31,14519,61,61)
    print('PASS: finite examples only.')


if __name__ == '__main__':
    main()
