"""Exact arithmetic checks for the quadratic divisor-sum rank test. Python 3.9+."""
from fractions import Fraction as Q
from math import gcd, isqrt
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O")

def F(x):
    return x*x+x+1

def prime(p):
    return p>1 and all(p%r for r in range(2,isqrt(p)+1))

def squarepart(n):
    z=1
    k=2
    while k*k<=n:
        while n%(k*k)==0:
            n//=k*k
            z*=k
        k+=1
    return n,z

def inspect(x,r,d,z):
    c=r-x
    t=x+r+1
    assert c>0 and d*z*z==F(x)*F(r)
    assert c*(c*c+3)%gcd(F(x),F(r))==0
    assert 16*d*z*z==t**4+2*(3-c*c)*t*t+(c*c+3)**2
    a=2*d*(3-c*c)
    b=d*d*(c*c+3)**2
    assert b and a*a-4*b==-48*c*c*d*d
    u=d*t*t
    v=4*d*d*t*z
    assert v*v==u**3+a*u*u+b*u
    slope=Q(3*u*u+2*a*u+b,2*v)
    x2=slope*slope-a-2*u
    assert x2==Q(t**4-(c*c+3)**2,8*t*z)**2
    if (c*c+3)**2%t:
        assert x2.denominator>1
    return a,b,u,v,x2,slope*(u-x2)-v

for x,r in [(7,11),(349,353)]:
    assert prime(x) and prime(r) and gcd(F(x),F(r))==19
    d,z=squarepart(F(x)*F(r))
    a,b,u,v,x2,y2=inspect(x,r,d,z)
    print("pair",x,r,"d",d,"z",z,"P",(u,v),"x(2P)",x2)
    if x==7:
        assert (d,z)==(21,19) and (x2,y2)==(2025,79920)
        x3=((y2-v)/(x2-u))**2-a-u-x2
        assert x3==Q(211426509,214369) and x3.denominator>1
        print("x(3P)",x3)
    else:
        assert x+r+1>(r-x)**4+6*(r-x)**2+9 and x2.denominator>1

P=[p for p in range(3,1000,2) if prime(p)]
total=share=forced=above3=forced3=0
for p,r in combinations(P,2):
    g=gcd(F(p),F(r))
    # Any decomposition d*z^2 works. Use the common factor as z.
    inspect(p,r,F(p)*F(r)//(g*g),g)
    total+=1
    if g>1:
        share+=1
        if ((r-p)**2+3)**2%(p+r+1):
            forced+=1
        if g>3:  # v_3(F(p)) is at most 1.
            assert g%9!=0
            above3+=1
            forced3+=int(((r-p)**2+3)**2%(p+r+1)!=0)
print("pairs",total,"sharing a prime",share,"of those passing the sufficient rank test",forced)
print("sharing a prime above 3",above3,"of those passing the sufficient rank test",forced3)
