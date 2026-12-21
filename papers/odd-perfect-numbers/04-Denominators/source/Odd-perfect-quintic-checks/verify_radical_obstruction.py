"""Finite examples only. See Odd-perfect-denominator-forest.md for the asymptotic proof.
Place next to verify_denominator_forest.py. All comparisons use integers.
"""
from math import gcd,log
from sympy import primerange
from verify_denominator_forest import certified,check

def tree(a):
    a=list(a)
    if not a:
        return 1
    while len(a)>1:
        a=[x*y for x,y in zip(a[::2],a[1::2])]+([a[-1]] if len(a)%2 else [])
    return a[0]

def example(X):
    P=[int(p) for p in primerange(3,X+1) if p**5>X**3]
    for p in P:
        check(certified(p)=={p:1})
    # Independent exact sieve to ensure the list is complete.
    sieve=bytearray([1])*(X+1)
    for i in range(2,X+1):
        if sieve[i]:
            for j in range(i*i,X+1,i):
                sieve[j]=0
    check(P==[i for i in range(2,X+1) if sieve[i] and i**5>X**3])
    R=tree(P)
    M=R*R
    sigma=tree(p*p+p+1 for p in P)
    D=M//gcd(M,sigma)
    union=set(P)
    for p in P:
        union.update(certified(p-1))
        union.update(certified(p*p+p+1))
    Q=tree(union)
    check(sigma<2*M and sigma%2 and R<=D**3)
    # Compare (15/16) log(R**3) with log(Q) via integer bit bounds.
    lo=45*(R.bit_length()-1)-16*Q.bit_length()
    hi=45*R.bit_length()-16*(Q.bit_length()-1)
    larger=True if lo>0 else False if hi<0 else R**45>Q**16
    check(larger)
    print('X',X,'k',len(P),'log(Q)/log(R)',round(log(Q)/log(R),6),
          'gap',round(45*log(R)/16-log(Q),3),'gap_positive',larger,
          'log(D)/log(R)',round(log(D)/log(R),6),flush=True)

if __name__=='__main__':
    for X in [10**4,10**5,10**6]:
        example(X)
