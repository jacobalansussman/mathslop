"""UL21. Python 3.10+, standard library. Run with assertions enabled."""
from math import gcd, isqrt, prod
from fractions import Fraction as F
from collections import Counter

if not __debug__:
    raise RuntimeError("enable assertions")

def fac(n):
    assert n>0
    a=Counter()
    d=2
    while d*d<=n:
        while n%d==0:
            a[d]+=1
            n//=d
        d+=1
    if n>1:
        a[n]+=1
    return a

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def v2(n):
    assert n>0
    return (n&-n).bit_length()-1

def geo(x,n):
    return (x**n-1)//(x-1)

def weight(x,n):
    f=fac(n)
    return sum((k+1)//2 if x%p==1 else k for p,k in f.items())-int(x==3 and max(f,default=1)==5)

def check(x,n):
    z=x
    parts=[]
    for p,k in sorted(fac(n).items(),reverse=True):
        assert (z%p==1)==(x%p==1)
        sizes=([2]*(k//2)+[1]*(k%2)) if x%p==1 else [1]*k
        for d in sizes:
            u=geo(z,p**d)
            assert (isqrt(u)**2==u)==(z==3 and p**d==5)
            assert (u%p==0)==(x%p==1)
            if x%p==1:
                assert u%(p**d)==0 and u%(p**(d+1))!=0
            for y in parts:
                g=gcd(u,y)
                if g!=1:
                    while g%p==0:
                        g//=p
                    assert g==1 and x%p==1
            parts.append(u)
            z=z**(p**d)
    a=geo(x,n)
    assert prod(parts)==a
    assert sum(isqrt(y)**2!=y for y in parts)==weight(x,n)
    if a<10**10:
        actual=sum(k%2 for k in fac(a).values())
        assert actual>=weight(x,n)
        return 1
    return 0

def upper(r,first):
    tail=F(1,2*r-2)
    return F(r,r-1)**2 * first * F(2*r-2,2*r-3)**2 / (1-(F(1,6)+tail)/7)

def run():
    rows=small=0
    for x in range(3,132,2):
        if not prime(x):
            continue
        for n in list(range(3,152,2))+[225,243,315,625,729,1125]:
            small+=check(x,n)
            rows+=1
    print("odd rows",rows,"fully factored",small)
    assert geo(7,3)==3*19 and geo(7,9)%9==0 and geo(7,9)%27!=0
    assert geo(3,15)==121*geo(243,3) and weight(3,15)==1
    print("shared 3 carry at (7,9), exceptional prefix at (3,15) checked")
    z=0
    for q in range(5,200,4):
        if prime(q):
            for m in range(3,50,2):
                a=geo(q,m)
                b=(q**m+1)//2
                assert gcd(a,b)==1 and isqrt(b)**2!=b and a*b*2==geo(q,2*m)
                if a*b<10**10:
                    assert sum(y%2 for y in fac(a*b).values())>=weight(q,m)+1
                z+=1
    print("Euler splits",z)
    cases=0
    for p in range(3,256,2):
        if not prime(p):
            continue
        for k in range(2,34,2):
            assert v2(p**k-1)==v2(p-1)+v2(p+1)+v2(k)-1
            assert v2(p**k-1)>v2(k)+v2(p+1)-1
            cases+=1
        for r in fac(geo(p,3)):
            if r%p==1:
                assert r==geo(p,3)
    print("strict dyadic gaps",cases)
    for h in [3,5,7,11,13,17,19]:
        for length in range(3,40,2):
            assert v2(geo(h,length)-1)==v2(length-1)+v2(h+1)-1
            if h==3:
                assert (geo(h,length)%5==1)==(length%4==1)
    for L in range(3,99,2):
        for D in range(L+2,301,2):
            if prime(D) and prime(L) and D%L==1:
                assert D-1>=2*(L-1)
                assert all(pow(a,D-1,D)!=L for a in range(D))
    # Independent exact comparisons for the small root ranges.
    assert all(len(set(fac(r-1))-{2})<2 for r in range(3,31,2) if prime(r))
    assert all(v2(r-1)<3 or len(set(fac(r-1))-{2})<2
               for r in range(3,121,2) if prime(r))
    for r,a in [(31,F(7,4)),(121,F(15,8))]:
        b=upper(r,a)
        assert b<2
        print("upper",r,b)
    print("PASS. Finite checks only.")

if __name__=="__main__":
    run()
