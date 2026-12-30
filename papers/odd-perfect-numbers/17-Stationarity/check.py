"""Independent arithmetic controls on unconditional local lemmas.
All triples come from actual integer divisor sums, never presumed completions.
"""
from fractions import Fraction as F
from math import isqrt,gcd
from itertools import product
from collections import Counter

def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

def val(n,p):
    assert n>0
    k=0
    while not n%p:
        n//=p
        k+=1
    return k

def geom(x,n):
    return (x**n-1)//(x-1)

def arithmetic():
    fermat=(3,5,17,257,65537)
    primes=[p for p in range(3,1201,2) if prime(p)]
    totals=Counter()
    examples={}
    for f,p,b in product(fermat,primes,range(1,81)):
        if b%2 and (b%4!=1 or p%4!=1):continue
        k=val(p+1,f) if b%2 else 0
        v=val(geom(p,b+1),f)
        assert k<=v<=k+val(b+1,f)
        totals["order"]+=1
        if b%2==0 and v: totals["ordinary_hit"]+=1
    # Enumerate p -> E -> f, including all possible f -> p shortcuts
    # up to exponent 240. Reject only local collisions or overdelivery.
    for f in fermat[:3]:
        for E in range(5,20001,4):
            if (E+1)%f or not prime(E):continue
            k=val(E+1,f)
            C=(E+1)//(f**k)
            for p in primes:
                if p in (E,f): continue
                for b in list(range(2,25,2))+([318] if p==13 else []):
                    s=geom(p,b+1)
                    if s%E or s%(E*E)==0: continue
                    m=s//E
                    v=val(m,f)
                    Q=p**val(E+1,p)
                    g=f**v
                    P=p**b
                    totals["paths"]+=1
                    if f==3:assert b>=4
                    for a in range(2,241,2):
                        if a<k+v:continue
                        A=f**a
                        sf=geom(f,a+1)
                        if sf%E==0:continue
                        J=p**val(sf,p)
                        if P%(J*Q):continue
                        B=f**(a+1-k)
                        Z=(p-1)*(C-B)*m+B
                        assert Z%2 and Z%(J*g)==0
                        assert C*m*(A*f)==B*(s+m)
                        assert J*g<=4*B*(C+B)*m
                        assert 4*B*(C+B)*m*f**k <=8*B**2*P
                        assert (P//(J*Q))*((A//f**k)//g)>0
                        # Even if the remaining required input were exactly
                        # sigma(D), the size bound in (5) still follows.
                        n2=A*E*P*(P//(J*Q))*((A//f**k)//g)
                        assert n2*2*J*g>=A*A*P*P
                        assert n2*32*f*f*(A//f**k)**4>=A**4
                        totals["valuations"]+=1
                        if J==1:continue
                        ell=val(J,p)
                        Y=(C-B)*m-B*geom(p,ell)
                        assert Y and Y%J==0
                        if p>3*B:
                            assert 2*B*geom(p,ell)<J<=2*(C+B)*m
                        key="large" if p>3*B else "small"
                        totals[key]+=1
                        examples.setdefault(key,(f,a,E,p,b,J))
                        if ell>1:totals["repeated"]+=1
                        if g>1:totals["overlap"]+=1
    return dict(sorted(totals.items())),examples

def overlaps():
    # Exhaust a small star of ordinary sources with a budgeted excess.
    # All values here are abstract units of log size. Include the zero and
    # full deliveries and a unit of drift on any one component.
    count=0
    for h in product((2,3,4),repeat=3):
        for b in ((0,0,0),(1,0,0)):
            for e in product(*(range(v+1) for v in h)):
                for d in product(*(range(v+w+1) for v,w in zip(h,b))):
                    mass=sum(F(e[i]*d[i],h[i]) for i in range(3))
                    assert mass>=sum(e)+sum(d)-sum(h)-sum(b)
                    count+=1
    return count
if __name__=="__main__":
    if not __debug__:raise RuntimeError("disable optimization")
    print("Local arithmetic",*arithmetic())
    print("Three intermediate vertices, weighted intersections",overlaps())
