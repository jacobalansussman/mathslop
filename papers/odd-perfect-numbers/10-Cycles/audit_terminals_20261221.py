"""Check the singleton obstruction, pair projection, and core counts."""
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations
assert __debug__
keys=set()
one=defaultdict(set)
adj=defaultdict(set)
with open('pairs') as P, open('triples') as T:
 for line in T:
  x,y,z,p=map(int,line.split())
  A=tuple(a for a in (x,y,z) if a)
  assert tuple(sorted(set(A)))==A and p not in A
  keys.add(A)
  if not x:assert next(P)==f"{y} {z} {p}\n"
  if not y:one[z].add(p)
  elif not x:
   adj[y].add(z)
   adj[z].add(y)
 assert not P.read()
print('keys by size',sorted(Counter(map(len,keys)).items()),'pairs match')
print('incidences',sum(1 for _ in open('triples')))
for q,S in one.items():
 if q%4==1:
  n=(q+1)//2
  for r in S:
   while n%r==0:n//=r
  assert n>1
print('singleton q = 1 mod 4 checked',sum(q%4==1 for q in one),'survivors 0')
cores=keys.copy()
cores.add(())
for j in (2,3):cores.update(combinations(sorted(one),j))
for a,b in (k for k in keys if len(k)==2):
 for c in one:
  if c!=a and c!=b:cores.add(tuple(sorted((a,b,c))))
for a,ns in adj.items():
 for b,c in combinations(ns,2):cores.add(tuple(sorted((a,b,c))))
print('cores by size',sorted(Counter(map(len,cores)).items()))
assert len(cores)==1740431
