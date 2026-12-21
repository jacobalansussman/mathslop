"""Independent checks for Odd-perfect-square-residues.md. Python 3.10+, standard library."""
from fractions import Fraction as Q
from math import prod,gcd,isqrt

def check(test):
    if not test:raise ArithmeticError('check failed')

def factor(n):
    factors={}
    k=2
    while k*k<=n:
        if n%k==0:
            e=0
            while n%k==0:
                e+=1
                n//=k
            factors[k]=e
        k+=1
    if n>1:factors[n]=1
    return factors

def data(n):
    f=factor(n)
    t=prod(e+1 for e in f.values())
    s=prod(sum(p**j for j in range(e+1)) for p,e in f.items())
    return s,t,Q(n*t,s)
def divs(n):
    d=[1]
    for p,e in factor(n).items():
        d=[a*p**j for a in d for j in range(e+1)]
    return sorted(d)
def residue(m):
    s,t,h=data(m)
    A,B=h.numerator,h.denominator
    # Direct enumeration over all divisors, without the short congruence sieve.
    return [(m,2*d-1,int(2*h*(2*d-1)/(2*d))) for d in divs(A)
            if d>1 and (2*d-1)%B==0]

if __name__=='__main__':
    hits=[]
    for r in range(3,30001,2):
        hits.extend(residue(r*r))
    print('independent divisor scan',hits)
    check(hits==[(1001**2,22021,39),(3003**2,22021,81)])
    check(factor(22021)=={19:2,61:1})
    for m,x,K in hits:
        s,t,h=data(m)
        check(t*2*x*m==K*(x+1)*s)
        check(gcd(m,x)==1 and data(m*x)[2].denominator!=1)
        print('square',m,'formal',K,'actual H(mx)',data(m*x)[2],
              'deficiency',2*m-s,'deficiency divides m?',m%(2*m-s)==0)
    check(3003**2//(2*3003**2-data(3003**2)[0])==11011)
    N=16653**2*97
    s,t,h=data(N)
    check((N,t,Q(s,N),h.denominator)==(26900273673,162,Q(114,61),19))
    print('failed size criterion',N,t,Q(s,N),h)
    count=0
    for r in range(1,400,2):
        m=r*r
        s,t,h=data(m)
        A,B=h.numerator,h.denominator
        for p in [3,5,7,11,13,17,29,37,41,53,61,73,89,97]:
            e=factor(m).get(p,0)
            x=p**(e+1)
            u,v,h1=data(m*x)
            check(v==2*t and u==s*(x+1))
            check(h1==2*x*h/(x+1))
            check((h1.denominator==1)==(x%B==0 and A%((x+1)//2)==0))
            count+=1
    print('doubling checks',count)
