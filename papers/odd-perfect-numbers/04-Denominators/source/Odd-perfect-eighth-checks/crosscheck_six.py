"""Separate implementation of the six-prime calculation using direct powers mod q^b."""
from math import prod,gcd
from functools import lru_cache
import itertools
if not __debug__:raise RuntimeError("Assertions required")
B=10**6
s=bytearray([1])*(B+1)
for i in range(2,1001):
    if s[i]:s[i*i::i]=bytes((B-i*i)//i+1)
primes=[p for p in range(7,B+1,2) if s[p]]

@lru_cache(None)
def weight(p,q):
    if p%q==1:return 1
    a=q-1
    odd=a//(a&-a)
    if pow(p,odd,q)!=1:return 1
    # v_q(p^(q-1)-1) equals v_q(p^ord-1) by lifting.
    z=pow(p,q-1,q**12)-1
    assert z
    return gcd(z,q**12)

def enumerate_prefix(P):
    n=prod(P)
    d=2*prod(x-1 for x in P)
    if d<n:return
    j=len(P)
    rem=11-j
    cap=d*rem//(d-n)
    assert n*cap<10**21
    if j<6:
        assert cap<B
        for p in primes:
            if p>cap:break
            if p>P[-1]:yield from enumerate_prefix(P+[p])
    elif cap>=P[-1]+2:
        c=gcd(n,d)
        v=n*cap
        u=4*v*((v+c)//c)
        a9=3*u*((u+c)//c)
        w=prod(weight(p,q) for p,q in itertools.permutations(P,2))
        assert n<10**12 and u<10**37 and a9<10**71 and w<10**39
        yield a9**8*w**3,P
num=0
top=0
for value,P in enumerate_prefix([3]):
    num+=1
    if value>top:top=value;arg=P
print(num,len(str(top)),arg)
assert num==202466 and top<10**642
print('Count, extremal prefix, exact maximum',num,arg,top)
