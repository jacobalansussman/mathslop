"""Finite tests accompanying Odd-perfect-divisor-count.pdf. No analytic constants assumed.
Python 3, standard library. All inequalities in these tests use rational arithmetic.
"""
from fractions import Fraction as Q
from random import Random
def check(v):
    if not v:raise ArithmeticError('comparison failed')
def primes(n):
    out=[]
    for k in range(2,n+1):
        if all(k%p for p in out if p*p<=k):out.append(k)
    return out
def comparison():
    # Arbitrary rational costs test the comparison on page 2, including the exact
    # discrepancy, which on the page is absorbed in the prime number theorem error.
    rng=Random(711481)
    pool=primes(600)[1:]
    for trial in range(2500):
        X=rng.randrange(30,360)
        I={p for p in pool if p<=X}
        A={p for p in pool if rng.random()<0.58}
        d=Q(rng.randrange(1,400),32)
        cost={p:d*Q(rng.randrange(1,101),100) for p in A}
        missed=sum(Q(1,p) for p in I-A)
        extra=sum(Q(1,p) for p in A-I)
        E1=sum(d-cost[p] for p in I&A)
        E2=sum(max(Q(0),X*d/p-cost[p]) for p in A-I)
        gap=sum(cost.values())-(d*len(I)-E1-E2-X*d*(missed-extra))
        check(gap>=0)
        check(gap==sum(d*(Q(X,p)-1) for p in I-A)+sum(max(Q(0),cost[p]-X*d/p) for p in A-I))
    print('2500 exact comparisons passed, including signed reciprocal discrepancies.')
def denominator(U,j,omitted):
    # Sum over squarefree integers <= U, using each prime at most once.
    terms={1:Q(1)}
    for r in primes(U):
        rho=j if r%j==1 and r not in omitted else 1
        w=Q(rho,r-rho)
        terms.update({n*r:a*w for n,a in terms.items() if n*r<=U})
    return sum(terms.values())
def sieve():
    cases=0
    for j in primes(31)[1:]:
        for U in [38,75,119,247,536,997]:
            before=denominator(U,j,set())
            factor=Q(1)
            omitted=set()
            for r in primes(U):
                if r%j!=1:continue
                check(r>=2*j+1)
                factor*=Q(r-1,r-j)
                check(Q(j-1,r-j)<=Q(2*j,r))
                omitted.add(r)
                if len(omitted)%5==1:
                    check(before<=factor*denominator(U,j,omitted))
                    cases+=1
    print(cases,'exact denominator ratio checks passed.')
if __name__=='__main__':
    comparison()
    sieve()
