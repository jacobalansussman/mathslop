"""Finite prefix bounds for Odd-perfect-eighth-power.md, standard Python 3.9+."""
from math import gcd, isqrt, prod
from functools import lru_cache
from fractions import Fraction as Q
if not __debug__:raise RuntimeError("Assertions required")

@lru_cache(None)
def prime(n):
    return n>=3 and n%2 and all(n%i for i in range(3,isqrt(n)+1,2))

def primes(a,b):
    for p in range(a+(a%2==0),b+1,2):
        if prime(p):yield p

def envelope(K,omit,t,d,M):
    # A product of bases, B twice the product of (base-1).
    limit=10**M
    visited=[0]*(t+1)
    accepted=0
    best=0
    def rec(j,last,A,B):
        nonlocal best,accepted
        visited[j]+=1
        h=K-j
        assert j<t and A<B and A<=limit
        C=B//(B-A)
        cap=h*B//(B-A)
        # Even a next base giving a ratio above two has bounded product.
        assert A*min(C,cap)<=limit
        lo=max(last+2,C+1)
        if cap<lo:return
        if j<d:
            for p in primes(lo,cap):
                if p!=omit:rec(j+1,p,A*p,B*(p-1))
            return
        g=gcd(A,B)
        while lo<=cap:
            hi=min(cap,lo+max(1,(lo-C)//2))
            U=A*hi
            if j+1<t:
                v=B*(lo-1)
                assert v>A*lo
                U*=(h-1)*v//(v-A*lo)
            for i in range(j+2,t):
                U*=(K-i)*(1+U//g)
            if U<=limit:
                accepted+=1
                best=max(best,U)
            else:
                assert j+1<t and hi-lo<=2000000
                for p in primes(lo,hi):
                    if p!=omit:rec(j+1,p,A*p,B*(p-1))
            lo=hi+1
    rec(0,1,1,2)
    print('K omit t depth M',K,omit,t,d,M,'visited',visited,'blocks',accepted,'max digits',len(str(best)),flush=True)

@lru_cache(None)
def base_part(p,q):
    # q-part of p^d-1 for d=ord_q(p) odd and greater than one.
    u=q-1
    while u%2==0:u//=2
    if p%q==1 or pow(p,u,q)!=1:return 1
    z=q
    while pow(p,u,z*q)==1:z*=q
    return z

def cut():
    count=0
    peak=[0]*5
    arg=None
    def rec(P,A,B):
        nonlocal count,arg
        j=len(P)
        assert A<B
        cap=(11-j)*B//(B-A)
        assert A*cap<10**21
        if j<6:
            for p in primes(max(P[-1]+2,B//(B-A)+1),cap):
                if p!=5:rec(P+(p,),A*p,B*(p-1))
            return
        if cap<P[-1]+2:return
        count+=1
        g=gcd(A,B)
        a7=A*cap
        a8=a7*4*(1+a7//g)
        a9=a8*3*(1+a8//g)
        W=prod(base_part(p,q) for p in P for q in P if p!=q)
        comb=a9**8*W**3
        if comb>peak[-1]:arg=P
        for i,z in enumerate([A,a8,a9,W,comb]):peak[i]=max(peak[i],z)
    rec((3,),3,4)
    print('Cut cases',count,'digits of maxima A6 A8 A9 W joint',list(map(lambda z:len(str(z)),peak)))
    print('Joint maximum prefix',arg)
    print('Exact joint maximum',peak[-1])
    assert count and all(z<10**v for z,v in zip(peak,[12,37,71,39,642]))

if __name__=='__main__':
    for row in [(19,0,6,4,24),(19,0,7,4,43),(10,3,10,5,45),(11,3,9,5,32),
                (13,3,8,5,40),(13,5,8,5,40),(11,17,8,5,60),(10,17,9,5,109)]:
        envelope(*row)
    cut()

def arithmetic():
    # s, r are log10 N, log10 x. All inequalities here use rational coefficients.
    assert 3**8<100*2**8
    assert 374-7*50>22 and Q(50,2)>22
    for k in range(10,20):
        assert 374-24+(Q(k+3,2)-8-Q(k,4))*82>=22
        if k>=14:assert (Q(k+4,2)-8)*1499/k>65
    assert 89+28*82<30*82 and 69*82+13<70*82
    assert 3**69>10**30
    assert Q(13,82)<Q(1,2) and 820**26<10**82
    assert Q(12,82)<Q(44,100) and 820**(12*25)<10**(11*82)
    assert 10**82>2**100 and 70**6<10**7*82*6**6
    assert 820**10*3<10**82
    assert Q(55,100)*82>43 and Q(5,100)*82>1
    assert (Q(10+4,2)+Q(4*55,100)-8)*82>65
    assert Q(1499,22)>54
    for k in (12,13):assert (Q(k+5,2)-8)*1499/k>62
    # k=10, 5 present and 17 absent
    assert -Q(110,2)+Q(5,12)*(1499-10*110)>82
    assert 10**109+1<10**110
    # k=11 cut
    assert 12**6*186**6<10**21
    assert 4*127+3*(1499-11*127)-8*71>176
    assert 7*127-3*(21+2)-642>176
    # k, f, t, log10 bound for A_t, lower test r0
    for k,f,t,b,r0 in [(10,3,7,43,105),(11,3,7,43,82),(11,2,8,60,116),
                         (12,2,7,43,105),(13,2,7,43,82)]:
        u=Q(k+t-3,2)-8
        if r0>82:
            assert u-5*Q(k,12)<0
            assert u*r0+Q(5,12)*(1499-k*r0)>b+22
        assert (u+f-1)*r0-1-4*(k-3)>b+22
        assert u+f-1>Q(k-3,r0)
    assert 214638251297560*460000<10**20
    print('Numerical implications passed.')
if __name__=='__main__':arithmetic()
