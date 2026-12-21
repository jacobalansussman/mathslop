"""Finite upper bounds conditional on 3 and 5 dividing an odd perfect number."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import prod
from pathlib import Path
from itertools import combinations
from sympy import primerange, isprime
sp=list(primerange(3,100))
assert __debug__
B=10**7
assert sha256(Path('factors').read_bytes()).hexdigest()=='439e790258e34d4aaf2a08dbedeb297cfe7bcf34e39d2764750ebd6cc9692aa9'
sinks={}
both=[]
for line in open('factors'):
 p,a,*R=map(int,line.split())
 if p%15!=1 or (a+1)%5:continue
 if (a+1)%3:
  if a%2==0:
   assert a==4 and R.count(5)==1 and p not in sinks
   sinks[p]=set(R)
 else:both.append((p,a));joint=set(R)|{p}
assert both==[(1321,14)]
print('simultaneous via split base',both)
print('nonspecial split sinks',len(sinks))
parents={p:[] for p in sinks}
# enumerate the two order-three classes via a nontrivial cube root
for p in sinks:
 assert isprime(p)
 a=next(v for i in range(2,p) if (v:=pow(i,(p-1)//3,p))!=1)
 assert a!=p-1-a and (a*a+a+1)%p==0
 for x0 in (a,p-1-a):
  for x in range(x0,B+1,p):
   if x>2 and isprime(x):
    n=x*x+x+1
    e=0
    while n%p==0:n//=p;e+=1
    assert e>0
    parents[p].append((x,e,{r for r in sp if n%r==0}|{x}))
print('total candidate arrows',sum(map(len,parents.values())))
def I(p,a):return F(p**(a+1)-1,p**a*(p-1))
def fits(S,h):
 # Every other odd prime contributes at least 1+1/p, even the special one.
 return I(3,h)*I(5,6)*prod(F(x+1,x) for x in S-{3,5})<2
assert I(3,4)*I(5,6)*I(11,1)>2
assert I(3,6)*I(5,6)*I(13,1)>2
for h in (2,6):
 T=joint|({13} if h==2 else set())
 lo=I(3,h)*I(5,6)*prod(F(x+1,x) for x in T-{3,5})
 assert lo>2;print("joint lower bound",h,lo)
 dist=Counter()
 for p,R in sinks.items():
  S=R|{p}|({13} if h==2 else set())
  if not fits(S,h):continue
  A=[a for a in parents[p] if a[1]<=4 and fits(S|a[2],h)]
  mx=0
  mx=min(4,len(A))
  if mx>=2 and not any(a[1]+b[1]<=4 and fits(S|a[2]|b[2],h) for a,b in combinations(A,2)):mx=1
  dist[mx]+=1
 print('min powers',h,'retained',sum(dist.values()),'incoming upper bounds',sorted(dist.items()),'multi',sum(v for k,v in dist.items() if k>=2),'total cap',sum(k*v for k,v in dist.items()))
