"""RC22. Python 3.10 or later, standard library only."""
from math import isqrt
from collections import Counter

if not __debug__:
    raise RuntimeError("enable assertions")

def prime(x):
    return x>=2 and all(x%p for p in range(2,isqrt(x)+1))
def fac(n):
    out=Counter()
    p=2
    while p*p<=n:
        while n%p==0:
            n//=p
            out[p]+=1
        p+=1
    if n>1:
        out[n]+=1
    return out
def geom(x,n):
    return (x**n-1)//(x-1)
def order(x,z):
    a=1
    for i in range(1,z):
        a=a*x%z
        if a==1:
            return i
    raise ValueError("base must be a unit")
def valuation(n,p):
    assert n>0
    k=0
    while n%p==0:
        n//=p
        k+=1
    return k

def run():
    probes=roots=0
    for P in range(5,10001,4):
        if not prime(P):
            continue
        r=P*P+P+1
        roots+=int(prime(r))
        for D in fac(P+1):
            if D%4==3:
                assert pow(D,(P-1)//2,P)==P-1
                assert geom(1+2*P,D)%P==D%P
                probes+=1
    print("length tests",probes,"prime r substitutions",roots)
    layers=0
    for P in (5,13,17,29,41):
        r=P**2+P+1
        u=geom(r,P)//P
        v=geom(r**P,P)//P
        from math import gcd
        assert gcd(u,v)==1 and (u*v)%P!=0 and min(u,v)>1
        assert geom(r,P**2)==P**2*u*v
        layers+=1
    print("normalized layer products",layers)
    rows=slots=hits=0
    for x in range(3,70,2):
        if not prime(x):
            continue
        for n in range(2,41):
            if n%4==0:
                continue
            a=geom(x,n)
            if a>10**11:
                continue
            rows+=1
            orders=set()
            for z,e in fac(a).items():
                if z==2:
                    continue
                d=order(x,z)
                assert n%d==0
                if d>2:
                    assert d%2==1 or d%4==2
                    assert e==valuation(x**d-1,z)+valuation(n,z)
                    orders.add(d)
                    hits+=1
                elif d==1:
                    assert e==valuation(n,z)
                else:
                    assert e==valuation(x+1,z)+valuation(n,z)
            required={d for d in range(3,n+1) if n%d==0}
            assert orders==required
            slots+=len(required)
    print("factored rows",rows,"required orders",slots,"active incidences",hits)
    # Full integer pressure is stronger than counting distinct edges.
    assert fac(geom(439,3))=={3:1,31:2,67:1}
    assert fac(geom(47,5))=={11:1,31:1,14621:1}
    assert (order(439,31),order(47,31))==(3,5)
    assert valuation(geom(439,3)*geom(47,5),31)==3
    # A pure order-3 return with an additional lifting unit.
    assert order(5,31)==3 and valuation(geom(5,3*31),31)==2
    print("31: two incidences demand 3 units, lifted row checked")
    for r in range(3,502,2):
        assert valuation(geom(r,r)-1,2)==valuation(r-1,2)+valuation(r+1,2)-1
    print("PASS. Finite consistency checks only.")
if __name__=="__main__":
    run()
