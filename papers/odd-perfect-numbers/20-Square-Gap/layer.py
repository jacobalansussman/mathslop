"""A second, independent inverse enumeration for the exponent-two theorem."""
from functools import lru_cache
from math import gcd, prod
from fractions import Fraction as F

@lru_cache(None)
def factors(n):
    assert n>0 and n%2
    v=n
    p=3
    result=[]
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0:
                n//=p
                e+=1
            result.append((p,e))
        p+=2
    if n>1:result.append((n,1))
    assert prod(a**b for a,b in result)==v
    return tuple(result)

def sigma(n):
    return prod((p**(e+1)-1)//(p-1) for p,e in factors(n))

def inverse(d):
    # State contains a set I of primes in Y and a set O excluded from Y.
    # At every solution D * product(F(p) : p in I) divides A*Y.
    # At a leaf the remaining possible components cannot supply just themselves.
    results=set()
    def step(I,O):
        counts=dict(factors(d))
        for p in I:
            for q,m in factors(p*p+p+1):
                counts[q]=counts.get(q,0)+m
        if any(counts[q]>2 for q in I):
            return
        a=prod(q**counts[q] for q in O)
        if a>=2*d:return
        undecided=counts.keys()-I-O
        if not undecided:
            if a>d and all(counts[q]==2 for q in I):
                y=prod(I)**2
                assert gcd(y*d,a)==1 and sigma(y)*d==y*a
                results.add((y,a,d))
            return
        q=max(undecided)
        if counts[q]<=2 and q<=max(13,2*d):
            step(I|{q},O)
        if a*q**counts[q]<2*d:
            step(I,O|{q})
    step({p for p,e in factors(d)},set())
    return results

def series(x):
    """Lower and upper log bounds for 1 <= x <= 2."""
    z=(x-1)/(x+1)
    assert 0<=z<=F(1,3)
    n=12
    v=2*sum(z**j/j for j in range(1,2*n,2))
    return v,v+2*z**(2*n+1)/((2*n+1)*(1-z*z))

l2,u2=series(F(2))
def bounds(x):
    t=x.bit_length()-1
    l,u=series(F(x,2**t))
    return l+t*l2,u+t*u2

def check():
    # Threshold constants with wide rational slack.
    l3,u3=bounds(3)
    assert l3>F(10986,10000) and u3<F(10987,10000)
    assert u2<F(694,1000)
    lb,ub=series(F(4,3))
    assert F(2876,10000)<lb<=ub<F(2877,10000)
    assert u3/(2*lb)<F(191,100)
    assert bounds(2048)[0]>F(76,10)
    subs=sorted(z for d in range(3,2048,2) for z in inverse(d))
    for y,a,d in subs:
        assert bounds(d)[0]*bounds(a)[0]>2*series(F(a,d))[1]*bounds(y)[1]
    print("All exponents two. Odd D in [3,2047], leaves with R>2, passing sigma(A)<=2D",
          1023,len(subs),sum(sigma(a)<=2*d for y,a,d in subs))
    return subs

if __name__=="__main__":
    check()
