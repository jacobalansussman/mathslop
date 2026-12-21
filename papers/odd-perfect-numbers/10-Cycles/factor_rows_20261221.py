"""Emit factorizations in the same order as the length file, without dropping any row."""
from math import prod
from hashlib import sha256
from pathlib import Path
import sympy as S
assert __debug__
assert sha256(Path("pairs10").read_bytes()).hexdigest()=="17932c85d0a513130bf999e61ce79b0c1fdbac35b9ff392e54f9ae79348d629f"
assert sha256(Path("lens").read_bytes()).hexdigest()=="d6980e474f6986bfe6ec971e4540fbd282ec3d199d5789b55e90c6aeb28caec0"
D={}
for row in open('pairs10'):
 p,d,*R=map(int,row.split())
 D[p,d]=R
for line in open('lens'):
 p,k=map(int,line.split())
 x=(p**k-1)//(p-1)
 w=[]
 for d in (k,3,5,7,11,13):
  if k%d==0 and (p,d) in D:
   for q in D[p,d]:
    while x%q==0:x//=q;w.append(q)
 if k%2==0:
  for q in S.factorint(p+1):
   while x%q==0:w.append(q);x//=q
 if x>1:
  for q,e in S.factorint(x).items():w.extend([q]*e)
 assert max(w)<=10**7 and prod(w)==(p**k-1)//(p-1)
 print(p,k-1,*sorted(w))
