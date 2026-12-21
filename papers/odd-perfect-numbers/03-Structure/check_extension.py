"""Local arithmetic checks for Odd-perfect-largest-extension.pdf.

Use Python 3 with assertions enabled. The sign and size of the resultant
are tested on actual geometric sums. The complementary parameters e and
d0 are chosen locally. None of these examples is claimed to be perfect.
The lattice, logarithm estimates and asymptotic steps need separate proof.
"""
from fractions import Fraction
from collections import Counter
from math import gcd
if not __debug__:
    raise RuntimeError("Please enable assertions")
stats=Counter()

def det(a):
    """Exact integer determinant by fraction-free elimination."""
    prev,sign=1,1
    for i in range(len(a)-1):
        if not a[i][i]:
            m=next((j for j in range(i+1,len(a)) if a[j][i]),None)
            if m is None:
                return 0
            a[i],a[m]=a[m],a[i]
            sign=-sign
        u=a[i][i]
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                a[j][k],rem=divmod(a[j][k]*u-a[j][i]*a[i][k],prev)
                assert not rem
            a[j][i]=0
        prev=u
    return sign*a[-1][-1]

def resultant(m,k,d0,b):
    f=[m]+[0]*(k-1)+[-1]
    g=[1]*b+[1+d0]
    a=[[0]*i+f+[0]*(b-1-i) for i in range(b)]
    a+=[[0]*i+g+[0]*(k-1-i) for i in range(k)]
    return det(a)

def geom(p,n): return (p**n-1)//(p-1)
def valuation(p,N):
    k=0
    while N%p==0:
        N//=p
        k+=1
    return k,N
primes=[i for i in range(3,800,2) if all(i%j for j in range(2,int(i**.5)+1))]
for r in primes[:20]:
    for n in range(2,12):
        S=geom(r,n)
        R=r**(n-1)
        for p in primes:
            if S%p: continue
            k,m=valuation(p,S)
            f=(1-r)*m
            for b in sorted({k,k+1,2*k+3}):
                i,j=divmod(b+1,k)
                for h in {0,(n-1)//2,n-1}:
                    e=m*r**h
                    M=R//r**h
                    for d0 in {M-geom(p,b+1)%M,0}:
                        if e*(geom(p,b+1)+d0)%R: continue
                        D=(p-1)*d0-1
                        z=p**j+D*f**i
                        assert z%2 and (e*z)%R==0
                        stats['remainder congruences']+=1
                        if z%R: stats['requiring e']+=1
                        if p>(2*max(d0,1)*e)**10:
                            assert m*p**k<=3*e*abs(D)*(r*m)**i
                            stats['large base range']+=1
                        if k==1:
                            y=geom(f,b+1)+d0*f**b
                            assert y%2 and (e*y)%R==0
                            stats['reversed geometric sums']+=1
                        Z=resultant(m,k,d0,b)
                        assert e*Z%r==0 and abs(Z)<=m**b*(b+1+d0)**k
                        assert (Z==0)==(m==1 and d0==0 and gcd(k,b+1)>1)
                        stats['exact resultants']+=1
                        if m==1 and not d0:
                            assert e*(b+1)%r**(n-2)==0
                            stats['pure supplies in Case II']+=1
# Additional local examples in the range p > (2de)^10.
# Here p is a prime of the form 1+r+r^2, b+1=r^2, d0=0 and e=1.
for r in primes:
    p=geom(r,3)
    if not 1024<p or any(p%j==0 for j in range(2,int(p**.5)+1)):continue
    R=r*r
    b=R-1
    assert pow(p,R,(p-1)*R)==1
    assert (1-pow(1-r,R,R))%R==0
    assert p<3*r**2 and R>=2
    stats['large base range']+=1
assert stats['large base range']>0
# Strict constants on pages 9-10. n >= 200 is sufficient.
assert Fraction(200,198)*Fraction(102,101)*Fraction(101,99)<Fraction(105,100)
# Use log 2 = 2 atanh(1/3), with a geometric upper bound on the tail.
x=Fraction(1,3)
log2hi=2*(x+x**3/3+x**5/5+x**7/(7*(1-x*x)))
assert Fraction(5,100)+Fraction(105,100)*log2hi<Fraction(78,100)
for key,count in stats.items(): print(key,count)
