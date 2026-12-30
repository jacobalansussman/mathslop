"""Finite stress test for the exceptional-factor lemma. Python 3, no packages."""
from math import prod, gcd
from functools import lru_cache
from collections import Counter


def check(b):
    if not b:
        raise ArithmeticError("exceptional-factor check failed")


def fac(n):
    if n < 1:
        raise ValueError(n)
    out = Counter()
    d = 2
    while d*d <= n:
        while n%d == 0:
            out[d] += 1
            n //= d
        d += 1
    if n > 1:
        out[n] += 1
    return out


def val(n,p):
    if n < 1:
        raise ValueError(n)
    k = 0
    while n%p == 0:
        k += 1
        n //= p
    return k


def order(p,x):
    n = x-1
    for t in fac(n):
        while n%t == 0 and pow(p,n//t,x)==1:
            n //= t
    check(pow(p,n,x)==1)
    return n


@lru_cache(None)
def phi(p,d):
    a,b = divmod(p**d-1,prod(phi(p,i) for i in range(1,d) if d%i==0))
    check(b==0)
    return a


def run():
    ps = [n for n in range(3,102,2) if fac(n)=={n:1}]
    counts = Counter()
    print("p = 7, q = 3, x in C, and factors with no return at length 3 or 5")
    for p in ps:
        seen = set()
        for q in ps:
            if q==p:
                continue
            e = order(p,q)
            d = e*q
            nu = val(q**15-1,p)
            while d<=90:
                F = phi(p,d)
                T = d//prod(fac(d))
                check(val(F,q)==1 and F%2==1)
                check(val(F-1,p)==T)
                C = F//q
                counts["layers"] += 1
                if T>nu:
                    check(val(C**15-1,p)==nu if C>1 else False)
                    counts["visible discrepancies"] += 1
                if C<10**12:
                    f = fac(C)
                    counts["fully factored"] += 1
                    check(not f.keys() & seen)
                    seen.update(f)
                    # Test exact order by all proper divisors of d.
                    for x in f:
                        check(pow(p,d,x)==1)
                        check(all(pow(p,i,x)!=1 for i in range(1,d) if d%i==0))
                    heights = {x:max(val((x**l-1)//(x-1),p) for l in (3,5)) for x in f}
                    if not nu:
                        check(any(not h for h in heights.values()))
                        counts["forced failures to return"] += 1
                    if p==7 and q==3:
                        print("index",d,dict(f),[x for x,h in heights.items() if not h])
                    for L in (15,45,75,15*d):
                        if T>nu and d>gcd(d,L)*nu:
                            check(any(h<d//gcd(d,L) for h in heights.values()))
                            counts["order tests"] += 1
                d *= q
    check(min(counts.values())>0 and len(counts)==5)
    print(dict(counts))


if __name__=='__main__':
    run()
