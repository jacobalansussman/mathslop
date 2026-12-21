"""Exact finite feasibility check for the strict-decrease question in section 5."""
from collections import Counter
from itertools import product
from math import prod
from verify_pair_contraction_20261221 import factors,sig
assert __debug__
bases=(3,5,7,11,13,19,31,61)
exps=(0,1,2,4,5,6,8)
assert all(factors(p)=={p:1} for p in bases)
# Scale every weight by 100. Other odd primes get one unit after scaling.
W={p:100 for p in bases}
W[61]=200
facts={(p,a):factors(sig(p,a)) for p in bases for a in exps}
count=special=0
minimum=10**20
excess=0
for A in product(exps,repeat=len(bases)):
    if not any(A) or sum(a%2 for a in A)>1: continue
    f=Counter()
    for p,a in zip(bases,A):
        if a:f.update(facts[p,a])
    if f[2]>=2 or any(a%2 and not f[p] for p,a in zip(bases,A)):continue
    count+=1
    special+=int(bool(f[2]))
    x=sum(W[p]*(a//2) for p,a in zip(bases,A))
    y=sum(W.get(q,1)*(v//2) for q,v in f.items() if q!=2)
    assert x>y
    excess=max(excess,sum(v//2 for q,v in f.items() if q!=2 and q not in bases))
    if x-y<minimum:
        minimum=x-y
        witness=prod(p**a for p,a in zip(bases,A))
print("grid",len(exps)**len(bases),"eligible",count,"of which special",special)
print("minimum scaled slack",minimum,"example",witness,"max outside pairs",excess)
