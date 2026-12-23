"""Exact checks for FM46. Python 3.9+, no packages or floating point."""
from fractions import Fraction as R
from math import prod, isqrt, gcd
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")

a = R(1193,4000)
rho = R(9999,10000)


def g(t):
    if t <= 1:
        return a*t
    if t <= 2:
        return a+(1-2*a)*(t-1)
    if t <= 3:
        return 1-a*(3-t)
    return R(1)


def F(n):
    return n*n+n+1


def val(n,p):
    k = 0
    while n%p == 0:
        k += 1
        n //= p
    return k


def primes(n):
    return [p for p in range(3,n+1,2) if all(p%d for d in range(3,isqrt(p)+1,2))]


def endpoints():
    # Verify rational upper enclosures for x^(-10/31) by taking 31st powers.
    bounds = {R(3):701601, R(2):799640, R(3,2):877400, R(127):210000}
    for x in bounds:
        k = bounds[x]
        while R(k,10**6)**31*x**10 <= 1:
            k += 1
        while R(k-1,10**6)**31*x**10 > 1:
            k -= 1
        bounds[x] = R(k,10**6)
        assert bounds[x]**31*x**10 > 1
    u,v,w = a+bounds[3], (1-a)*bounds[2]+bounds[R(3,2)]/2, bounds[3]+bounds[127]
    assert max(u,v,w) < rho
    print("endpoint upper bounds", u,v,w, "below",rho)
    for i in range(3001):
        t = R(i,1000)
        assert g(t)+g(3-t) == 1
    assert 21**2 < 31**2 and 21**2*(1-2*a) > 10**2*(1-3*a)


def pairs():
    P = [p for p in primes(6000) if p%3 == 1]
    count = 0
    for q in P:
        hits = [p for p in P for _ in range(val(F(p),q))]
        for i,p in enumerate(hits):
            for r in hits[:i]:
                assert g(R(2*p+1,2*q))+g(R(2*r+1,2*q)) >= 1
                count += 1
    assert g(R(2*7+1,2*19)) > 0 and F(7)%19 == 0
    print("valuation pairs",count)


def mixed():
    count = 0
    for ex in product((0,1,2,4,5,8),repeat=6):
        rows = list(zip((3,7,13,19,23,31),ex))
        S = [p for p,e in rows if p%3==1 and e==2]
        n = prod(p**e for p,e in rows)
        H = prod(p**e for p,e in rows if p==3 or e!=2)
        B = prod(p**e for p,e in rows if p%3==2 and e==2)
        sig = prod((p**(e+1)-1)//(p-1) for p,e in rows)
        X = H*((sig//gcd(sig,n))>>val(sig,2))
        A = prod(p*p for p in S)
        f = prod(F(p) for p in S)
        u = f//gcd(f,A)
        small = [r for r in primes(126) if r%3==1]
        bad = sum(any(F(p)%r==0 for r in small) for p in S)
        assert X%u == 0 and B <= X and X%3**len(S)==0
        assert 7**max(0,bad-2*len(small))*3**len(S) <= X
        count += 1
    print("mixed exponent vectors",count)


def factors(n):
    for d in range(2,isqrt(n)+1):
        if d*d>n:
            break
        while n%d==0:
            yield d
            n //= d
    if n>1:
        yield n


def euler():
    count = 0
    for p in primes(30000):
        if p%3!=1:
            continue
        for Q in set(factors(F(p))):
            if Q%4!=1:
                continue
            assert (Q+1)%p
            for P in set(factors(Q+1)):
                if P<=p or P%3!=1:
                    continue
                k = F(p)//Q
                d,m = k+1,k*((Q+1)//P)
                assert d%2 == m%6 == 0 and d%3 == 1
                assert m*P == p*p+p+d and F(P)%(p*p)
                assert (m*m*F(P)-(p+d)**2-m*(p+d)-m*m)%(p*p)==0
                count += 1
    assert F(307)==129*733 and 734==2*367 and F(283)==219*367
    assert all(p in primes(733) for p in (307,733,367,283))
    print("Euler two-step paths",count,"and the 307,733,367,283 example")


if __name__=="__main__":
    endpoints()
    pairs()
    mixed()
    euler()
    print("finite checks passed")
