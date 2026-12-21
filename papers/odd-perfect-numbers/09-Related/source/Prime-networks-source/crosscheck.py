"""Second enumeration starting with each odd value of C up to 3**9.
This check does not use the recursive pair-budget generator to build its list.
"""
from collections import Counter
from itertools import product
from math import isqrt
from verify_network import CAP,profiles,primes,B
import verify_network
verify_network.P=primes(CAP)
sets={4:set(),5:set(),6:set()}
for c in range(1,CAP+1,2):
    # Sieve off all small odd primes for this finite arithmetic check.
    n=c
    div=Counter()
    for q in range(3,isqrt(c)+1,2):
        while n%q==0:
            n//=q
            div[q]+=1
    if n>1:div[n]+=1
    if not all(v%2 for v in div.values()): continue
    a=tuple((q,(v+1)//2) for q,v in sorted(div.items()))
    k=sum(t for _,t in a)
    if k>=4:
        assert k<6
        assert B(a)==c
        sets[k].add(a)
for k,d in sets.items():
    assert d==set(profiles(k))
    print('Independent profile count:',k,len(d))
# Direct counts for all small-prime pairs and odd lengths through 151.
A=primes(187)
observed=set()
for p in A:
    s=1
    for n in range(3,152,2):
        s=p*p*s+p+1
        for q in A:
            if s%q==0 and isqrt(s//q)**2*q==s:observed.add((p,n,q))
assert observed=={(3,3,13),(5,3,31)}
print('Independent finite sample of singleton hits:',sorted(observed))
