"""Finite controls for Return and Collision. Run without optimization."""
from math import comb, gcd, log, prod, isqrt
from fractions import Fraction as F
from itertools import product
from paths import prime, val

def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b): out[i+j]+=v*w
    return out

def divmod_monic(a,b):
    a=list(a)
    assert b[-1]==1
    while a and a[-1]==0:a.pop()
    while len(a)>=len(b):
        c=a[-1]
        for i,v in enumerate(reversed(b)):a[-1-i]-=c*v
        while a and a[-1]==0:a.pop()
    return a

def lifts():
    count=0
    for d in (3,5,7,11,13,17):
        c=d-1
        for n,j in product(range(1,10),range(1,d)):
            B=d**(2*n)
            power=[1]
            for _ in range(n):power=mul(power,[1]*d)
            # Compute the integer lift in coefficients of z^d.
            orig=[0]*(d*n)
            a=F(1)
            for i in range(n):
                coef=B*a
                assert coef.denominator==1
                for k in range(i+1):
                    orig[d*k+j]+=int(coef)*(-1)**(i-k)*comb(i,k)
                a*=F(-j-d*i,d*(i+1))
            U=divmod_monic(orig,power)
            assert len(U)<=c*n and sum(map(abs,U))<=2*B*2**(4*n)*d**n
            # Raise modulo G^n and evaluate G(U/B) after clearing B^c.
            poly=[1]
            for k in range(1,d):
                poly=mul(poly,U)
                poly[0]+=B**k
                if k!=d-1:
                    poly=divmod_monic(poly,power)
                    assert poly
            assert not divmod_monic(poly,power)
            if n>1:assert len(U)-1>=c*(n-1)+1
            count+=1
    margins=0
    for c,n in product(range(2,70),range(1,130)):
        for lam in (max(F(1),n-F(1,2*c)),n+1-F(1,2*c)):
            assert min(c*lam,c*n)>=max(lam,c*n-1)+F(1,4)
            if n>=2:assert c*(n-1)+1>=lam+F(1,4)
            margins+=1
    return count,margins

def pade():
    count=0
    for c in range(2,30):
        M=(c+1)//2
        for j in range(M+1,M+23):
            pair=[]
            for i,k in ([(M-1,M),(M,M-1)] if c%2==0 else [(M-1,M-1),(M,M-2)]):
                u=[comb(i+k-b,k)*comb(j-k+b-1,b) for b in range(i+1)]
                w=[(-1)**b*comb(i+k-b,i)*comb(j+i,b) for b in range(k+1)]
                power=[(-1)**t*comb(j,t) for t in range(j+1)]
                assert mul(u,power)[:c]==w+[0]*(c-len(w))
                pair.append((u,w))
            (u,w),(U,W)=pair
            a,b=mul(u,W),mul(U,w)
            a+=[0]*(len(b)-len(a))
            assert len(b)==c+1 and a[:-1]==b[:-1] and a[-1]!=b[-1]
            count+=1
    return count

def rows():
    ps=[x for x in range(3,401,2) if prime(x)]
    total=hits=proper=polynomial=near=0
    for x,c in product(ps,range(1,34)):
        d=c+1
        s=sum(x**k for k in range(d))
        for p in ps:
            if p==x:continue
            total+=1
            if s%p:continue
            hits+=1
            e=val(s,p)
            m=s//p**e
            r=next(i for i in range(1,d+1) if pow(x,i,p)==1)
            if r<d and d%2:
                assert p**(4*e)<=x**(3*c)
                proper+=1
            if m**4<=x and d%2 and prime(d):
                assert p>d and r==d
                near+=1
            # Test the two-base congruence for distinct hypothetical
            # exponents at p without requiring completion to perfection.
            for a in range(e,e+12):
                A=a+1
                g=(p**A-1)//(p-1)
                V=x**(c-min(c,val(g,x)))
                if m==1:
                    assert c%2==0 and c<=val(V,x)+1+val(A,x)
                j,t=min(((j,t) for t in (1,2,3) for j in (t*A//e,t*A//e+1)),
                        key=lambda jt:abs(jt[0]*e-jt[1]*A))
                z=j*e-t*A
                assert j>0 and 4*abs(z)<=e and j*e<=7*a
                bracket=p**max(-z,0)-m**j*p**max(z,0)*(1-x)**j
                assert bracket%2 and (V*bracket)%(x**c)==0
                polynomial+=1
    return total,hits,proper,near,polynomial

def charges():
    n=0
    for h in range(1,40):
        for u,v in product(range(h+2),range((h+1)//2,h+1)):
            assert h*(h-v)<=u*(h-v)+v*(h-min(h,u))
            n+=1
    return n
