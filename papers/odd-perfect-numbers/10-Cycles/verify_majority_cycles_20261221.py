"""Exact finite cycle test. Python 3.10+ with assertions. Run both C++ sieves first."""
import sys
from math import isqrt
from collections import Counter
from hashlib import sha256
from pathlib import Path
assert __debug__
B=1_000_000
bound=26

def sieve():
    good=bytearray([1])*(B+1)
    for a in range(2,isqrt(B)+1):
        if good[a]:
            good[a*a::a]=bytes(1+(B-a*a)//a)
    return [p for p in range(3,B+1,2) if good[p]]

primes=sieve()
S=set(primes)
assert len(primes)==78497
N=len(primes)*(len(primes)-1)
print('Prime limit, odd primes, ordered distinct pairs:',B,len(primes),N)
raw=Path('lifts.txt').read_bytes()
if '--dual' in sys.argv:
    assert raw==Path('cross.txt').read_bytes()
    print('Independent two-digit enumeration agrees byte for byte.')
print('Lift file SHA-256:',sha256(raw).hexdigest())
assert sha256(raw).hexdigest()=='9f712e9035fe8be4475bb8ca4b9a8b46026484c58a50c60955379d8d49a0262c'
pairs=set()
counts=Counter()
for row in raw.splitlines():
    p,q=map(int,row.split())
    assert p in S and q in S and p!=q and (p,q) not in pairs
    assert pow(q,p-1,p*p)==1
    t=2
    while pow(q,p-1,p**(t+1))==1:
        t+=1
    counts[t]+=1
    pairs.add((p,q))
print('Lifts, distribution of Fermat valuations:',len(pairs),sorted(counts.items()))
assert max(counts)==10
# For M>=27, j=floor(log_3 M)>=3. The strict inequality
# 2(10+j)<3^j at j=3 persists by induction.
assert 2*(max(counts)+3)<3**3
print('Maximum shifted exponent allowed by the global bound:',bound)

# A vertex is (p,n) and means p^(n-1). The walk points from
# a demanding prime to a supplier. Keep a SUPERGRAPH. No capacity cuts.
odd=list(range(3,bound+1,2))
all_indices=[n for n in range(2,bound+1) if n%4]
def indices(p):
    return all_indices if p%4==1 else odd

def sigma(q,m): return (q**m-1)//(q-1)

def possible(q,m,p,n):
    return (p!=q and (m%2 or n%2) and
            n in indices(p) and m in indices(q) and
            sigma(q,m)%p**((n+1)//2)==0)

G={}
def insert(p,q,m):
    u=sigma(q,m)
    if u%(p*p):return
    v=2
    u//=p*p
    while not u%p:
        u//=p
        v+=1
    # All potential n>=3. The first copy of an Euler prime is handled later.
    for n in indices(p):
        if 3<=n<=2*v and (m%2 or n%2):
            G.setdefault((p,n),set()).add((q,m))

# All pairs with a square lift. Direct integer evaluation of the geometric sum.
for p,q in pairs:
    for m in indices(q):
        insert(p,q,m)
# If no square lift, a square in the output requires p|m by LTE.
# Include these cases even if they duplicate the previous pass.
for p in primes:
    if p>bound:break
    for q in primes:
        if p!=q:
            for m in range(p,bound+1,p):
                if m%4==0 or (m%2==0 and q%4!=1):continue
                insert(p,q,m)
assert all(possible(q,m,p,n) for (p,n),V in G.items() for q,m in V)
print('Shifted exponents of receiving nodes n>=3:',sorted(Counter(n for p,n in G).items()))
print('Initial nodes with n>=3 and supplier edges:',len(G),sum(map(len,G.values())))
assert (len(G),sum(map(len,G.values())))==(330,361496)

# Any vertex on a directed cycle needs an outgoing edge. The only possible
# n=2 vertices must in addition supply an n>=3 vertex. Include them all.
eulers={v for V in G.values() for v in V if v[1]==2}
print('Potential n=2 suppliers:',len(eulers))
targets=list(G)
for p,n in eulers:
    G[p,n]={(q,m) for q,m in targets if m%2 and p!=q and sigma(q,m)%p==0}
keys=set(G)
G={u:V&keys for u,V in G.items()}
assert all(possible(q,m,p,n) for (p,n),V in G.items() for q,m in V)
print('Induced graph, then repeated deletion of nodes without a supplier:')
layers=[]
while G:
    layer=len(G),sum(map(len,G.values()))
    layers.append(layer)
    print(*layer)
    keep={u for u,V in G.items() if V}
    assert len(keep)<len(G), 'A nonempty directed core survived'
    G={u:G[u]&keep for u in keep}
print(0,0)
print('All-length cycle test passed.')

# Cross-check the two zero-substitution terms for the triangle.
# T is the denominator, J is the low-order part of the numerator.
# These identities are independent of any existence hypothesis.
checks=0
for y in range(3,200,2):
    for L in range(4,201,4):
        z=L-1
        for sign in (-1,1):
            F=(y+sign)**2-L
            J=z*z-4*sign*z*y
            assert (F*F-J)%(y*y)==0
            assert J%2==1
            if sign==-1 and y*y>24*L*L:
                assert 0<J<y*y
            checks+=1
print('Triangle polynomial controls:',checks)
# Exact controls for the contraction and cleared denominators along random paths.
from fractions import Fraction
from random import Random
rng=Random(212612)
for run in range(500):
    y=rng.randrange(3,500,2)
    sign=rng.choice([-1,1])
    a,b,H=(y+sign)**2,1,4*rng.randrange(1,100)
    for step in range(6):
        assert (a-b)%y==0 and 0<4*b<=H and H%4==0 and b%2==1
        cost=4*rng.randrange(1,100)
        prior=Fraction(b,H)
        a,b,H=(a-H)**2,(b-H)**2,H*H*cost
        assert Fraction(b,H)==(prior-1)**2/cost
print('Path controls:',500*6)
# A true two-edge path on three vertices. Supply arrows, no capacity exceptions.
def examples():
    # Include two genuine adjacent majority edges with an Euler component.
    for q in primes:
        if q>10000:break
        if q%4!=1:continue
        for p in (3,5,7,11,13,17,19,23):
            if (q+1)%(p*p) or (q+1)%(p**3)==0:continue
            for r in primes:
                if r>1000:break
                if r in (p,q):continue
                if possible(r,3,q,2) and sigma(r,3)%q**2:
                    return r,q,p
r,q,p=examples()
assert possible(q,2,p,3) and possible(r,3,q,2) and not possible(p,3,r,3)
print('Two consecutive real supplies r^2 -> q -> p^2:',r,q,p)
print('PASS')
