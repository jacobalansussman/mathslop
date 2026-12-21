"""Checks on the elementary reduction. Does not establish truncated Vojta."""
from fractions import Fraction as Q
from math import prod,gcd
from itertools import product
def check(test):
    if not test:raise ValueError("arithmetic check failed")

t=Q(1,16)
check(1/(1-7*t)==Q(16,9) and (1+2*t)/(1-7*t)==2)
def rad(n):
    a=1
    p=2
    while p*p<=n:
        if n%p==0:
            a*=p
            while n%p==0:n//=p
        p+=1
    return a*n

cases=0
primes=[3,5,7,11,13]
for exps in product(range(6),repeat=len(primes)):
    parts=[(p,a) for p,a in zip(primes,exps) if a]
    if not parts:continue
    m=prod(p**a for p,a in parts)
    R=prod(p for p,a in parts)
    sig=prod((p**(a+1)-1)//(p-1) for p,a in parts)
    if sig>2*m or sig%4==0:continue
    H=m//R
    g=gcd(m,sig)
    D=m//g
    U=sig//g
    odd=[p for p,a in parts if a%2]
    check(len(odd)<=1)
    q=prod(odd)
    T=prod(p**(a+1) for p,a in parts)
    L=prod(p**(a+1)-1 for p,a in parts)
    check(T==m*R and L==sig*prod(p-1 for p,a in parts))
    check(rad(T*L)<=R*rad(U)*prod(p-1 for p,a in parts)<=2*D*R**2)
    check(R**2<=m*q and q*q<=2*D*m and m<=2*D*H**4 and m*R<=4*D**2*H**7)
    cases+=1
print(cases,'eligible integer examples passed')
