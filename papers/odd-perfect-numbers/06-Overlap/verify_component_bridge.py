"""Rational bookkeeping and local divisibility tests for the component note.
Python 3, standard library. No check of external results or existence claims.
"""
from fractions import Fraction as F
from math import gcd

def check(ok):
    if not ok:
        raise ArithmeticError("check failed")

def sig(p,a):
    return (p**(a+1)-1)//(p-1)

def primes(n):
    for x in range(3,n+1,2):
        if all(x%r for r in range(3,int(x**0.5)+1,2)):
            yield x

delta=F(1,1001)
goal=F(2,11)
# Each expression is nondecreasing in the exponent a on its indicated range.
def easy(a): return F(1,2)-F(1,a)-delta*(1+F(1,a))
def high(a): return F(1,4)-F(1,2*a)-delta*(1+F(1,a))
def double(a):return F(a-1,4*a)-delta*(1+F(1,a))
for name,v in [('easy >=4',easy(4)),('high >=8',high(8)),
               ('double 4',double(4)),('double 6',double(6))]:
    check(v>goal)
    print(name,v,'>',goal)
check(1/(2+goal)==F(11,24))
check(1/(2+F(1,2))==F(2,5))
# Critical case a=2, k=1, b>=4. p <= C E^2 r and r^5 <= C p E.
check(F(5-1,2*5+1)/2==goal)
eta=F(1,160)
check((2+8*eta)/5==F(41,100))
check((2-F(1,5))*F(3,4)>F(5,4))
check((2-F(1,3))*F(1,2)*9>F(3,2))
# For each modulus G>=2 dividing sigma(p^a), test the inverse-power
# identity used to transfer the congruence from p to z. No factorization.
tests=0
for p in primes(400):
    for a in (1,2):
        n=sig(p,a)
        for k in range(1,a+1):
            for d in range(1,150):
                G=gcd(n,d)
                if G==1: continue
                z=pow(p**k,-1,G)-2*G
                check((z*p**k-1)%G==0)
                check(sig(z,a)%G==0 and abs(sig(z,a))<=abs(z)**a)
                tests+=1
print('modular transfer tests',tests)
# Actual inputs with p^k exactly dividing a second divisor sum.
cases=0
for r in primes(200):
    for b in range(1,16):
        s=sig(r,b)
        for p in primes(130):
            k,m=0,s
            while m%p==0:
                m//=p
                k+=1
            if k not in (1,2):continue
            for a in range(k,3):
                z=(1-r)*m
                G=gcd(r**b,sig(p,a))
                check((z*p**k-1)%r**b==0)
                check(sig(z,a)%G==0 and 1<=G<=abs(z)**a)
                cases+=1
print('actual supplier tests',cases)
# Test the congruence restriction when an odd divisor of sigma(p^a)
# is -1 modulo p^t by checking the lower-bound product for all forbidden t.
patterns=0
for p in primes(150):
    for h in range(1,21):
        for t in range(h+(p==3),2*h+1):
            q=p**t
            check((2*q-1)*(q-sig(p,t-1))>sig(p,2*h))
            patterns+=1
print('excluded valuation patterns',patterns)
