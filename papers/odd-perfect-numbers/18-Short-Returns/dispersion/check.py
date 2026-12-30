"""Deterministic integer tests for the common-order and input estimates."""
from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt
from fractions import Fraction


def primes(n):
    return [x for x in range(3,n+1,2)
            if all(x%d for d in range(3,isqrt(x)+1,2))]


def order(x,p):
    # Called only for distinct primes.
    a=1
    for i in range(1,p):
        a=a*x%p
        if a==1:
            return i
    raise ValueError("bad prime pair")


def part(n,p):
    t=1
    while n%p==0:
        n//=p
        t*=p
    return t


def divisors(n):
    return [a for a in range(1,n+1) if n%a==0]


def pairs():
    shared=meaningful=lifted=positive=negative=0
    for p in primes(401):
        rows=[]
        for q in primes(251):
            if q==p:
                continue
            d=order(q,p)
            if d==1 or d%2==0 or d>21:
                continue
            full=q**d
            rows.append((full,q,d,part(full-1,p)))
        for (a,x,dx,px),(b,y,dy,py) in combinations(sorted(rows),2):
            g=gcd(dx,dy)
            if g==1:
                continue
            M=min(px,py)
            u,v=x**(dx//g),y**(dy//g)
            r=next(r for r in range(1,g) if pow(u,r,p)==v%p)
            assert pow(u,r,M)==v%M
            assert b*a**g > M**(2*g)
            shared+=1
            lifted+=(px>p or py>p)
            if M*M<=a:
                continue
            meaningful+=1
            if u**r<=M:
                positive+=1
                assert v>M
            else:
                negative+=1
                assert v*u**(g-r)>M
    assert min(positive,negative,lifted)>0
    return shared,meaningful,positive,negative,lifted


def input_sizes():
    # On the left, compare the product of exact prime parts to the
    # exponentiated bound Y*tau(m)*(log f + log m). Also check each order.
    count=0
    for f in (3,5,7,11,17,31):
        for m in range(3,202,2):
            n=(f**m-1)//(f-1)
            for Y in (11,47,257,997):
                total=1
                classes=defaultdict(list)
                for q in primes(Y):
                    if n%q:
                        continue
                    r=order(f,q)
                    assert m%r==0 and (q-1)%r==0
                    classes[r].append(q)
                    t=part(n,q)
                    assert t<=f**r*m
                    total*=t
                assert all(len(rows)<=Y//r for r,rows in classes.items())
                assert total<= (f*m)**(Y*len(divisors(m)))
                count+=1
    return count


def separation_budgets():
    # Artificial log sizes test the summation in (7) under rational
    # versions of the separation condition. No primality is presumed here.
    checks=0
    for ell in (3,5,7,11,13,17,19,23,31,41,53,67):
        for lam in (Fraction(4,5),Fraction(9,10),Fraction(49,50)):
            ratio=ell*(2*lam-1)
            for length in range(1,17):
                sizes=[Fraction(1)]
                for i in range(length-1):
                    sizes.append(sizes[-1]*ratio+1)
                assert sum(sizes)<=sizes[-1]*ratio/(ratio-1)
                checks+=1
    return checks


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("requires assertions")
    print("Shared-order pairs, positive lower bounds, direct, inverse, higher valuations",*pairs())
    print("Exact input checks and geometric budgets",input_sizes(),separation_budgets())
