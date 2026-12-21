"""Mixed cycle test for one million. Start with the same independently checked lifts.txt.
Use python3 without -O. SymPy locates factors. Products and primality are proved again.
"""
from math import gcd, isqrt, prod
from pathlib import Path
from collections import Counter
from hashlib import sha256
from functools import cache
from sympy import factorint
assert __debug__
B=10**6
M=100000
good=bytearray([1])*(B+1)
good[:2]=bytes(2)
for i in range(2,isqrt(B)+1):
    if good[i]:
        good[i*i::i]=bytes(1+(B-i*i)//i)
P=[i for i in range(3,B+1,2) if good[i]]
assert len(P)==78497
raw=Path('lifts.txt').read_bytes()
assert sha256(raw).hexdigest()=='9f712e9035fe8be4475bb8ca4b9a8b46026484c58a50c60955379d8d49a0262c'
W={p:1 for p in P}
for a in raw.splitlines():
    p,q=map(int,a.split())
    v=2
    assert pow(q,p-1,p*p)==1
    while pow(q,p-1,p**(v+1))==1:v+=1
    W[p]=max(W[p],v)
K=max(p**v for p,v in W.items())
print('Maximum p^W(p) over small p:',K)
assert K==1481154154199
# For M0>=M, 3^M0>(K*M0)^2048 at M, and the one-step growth
# on the right is <=(1+1/M)^2048 < 3 thereafter.
assert 3**M>(K*M)**2048 and (M+1)**2048<3*M**2048
print('Verified the height comparison starting at',M)

@cache
def certify(n):
    if n<=B:
        assert good[n]
        return
    # For each prime d|n-1, a witness forces every prime divisor of n
    # to be 1 mod the full power of d in n-1. This proves n prime.
    fac=split(n-1)
    for d in fac:
        for a in range(2,1000):
            if pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//d,n)-1,n)==1:
                break
        else:
            raise AssertionError(('missing primality witness',n,d))

@cache
def split(n):
    f={int(k):int(v) for k,v in factorint(n).items()}
    assert all(2<=k<=n and v>=1 for k,v in f.items())
    assert prod(k**v for k,v in f.items())==n
    for k in f:certify(k)
    return f

def sig(p,n): return (p**n-1)//(p-1)

def indices(p,v):
    for n in range(3,2*v+1):
        if n%2 or (p%4==1 and n%4==2):
            yield n

# An overestimate includes every small p^(n-1) that could receive a
# majority from a small q^(m-1) with m<=M, excluding n=2 (cannot send large).
possible=set()
for p in P:
    z=W[p]
    a=p
    while a<=M:
        z+=1
        a*=p
    for n in indices(p,z):
        possible.add((p,n))
print('Possible small recipients, excluding n=2:',len(possible))
print('Largest sigma there:',max(sig(p,n) for p,n in possible))
large=set()
for p,n in sorted(possible):
    s=sig(p,n)
    if s<=B:continue
    for r,v in split(s).items():
        if r<=B:continue
        if r%4==1 and n%2:
            large.add((r,2))
        for l in indices(r,v):
            if l%2 or n%2:
                large.add((r,l))
print('Possible large recipients by shifted exponent:',sorted(Counter(l for r,l in large).items()))
assert large and all(l==2 for r,l in large)
print('Largest possible outgoing large base:',max(r for r,l in large))
# The unique odd exponent is now spent. Follow *all* odd primes,
# with no size bound, taking every possible positive even exponent.
def next_nodes(F):
    out=set()
    for p,n in sorted(F):
        for q,v in split(sig(p,n)).items():
            if q!=2:
                for m in range(3,2*v+1,2):
                    out.add((q,m))
    return out

F=large
depth=0
while F:
    F=next_nodes(F)
    depth+=1
    print('Step, node count, largest base, shifted exponent counts:',
          depth,len(F),max((p for p,n in F),default=0),sorted(Counter(n for p,n in F).items()))
    if depth>=2 and len(F)<40:print('Remaining:',sorted(F))
    assert not F or (all(q<=B for q,m in F) and depth<50)
print('Factorizations and distinct primes checked, including recursive calls:',
      split.cache_info().currsize,certify.cache_info().currsize)
print('PASS')
