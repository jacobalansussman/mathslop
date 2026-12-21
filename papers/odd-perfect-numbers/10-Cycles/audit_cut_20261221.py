"""Independent small checks of the catalogue, sharp examples and cut arithmetic."""
from math import prod,gcd,isqrt
from collections import defaultdict
assert __debug__
def sieve(B):
 t=bytearray([1])*(B+1)
 for p in range(2,isqrt(B)+1):
  if t[p]: t[p*p::p]=bytes(1+(B-p*p)//p)
 return [p for p in range(3,B+1,2) if t[p]]
def support(x):
 A=set()
 for q in range(2,isqrt(x)+1):
  if q*q>x:break
  if x%q==0:A.add(q)
  while x%q==0:x//=q
 if x!=1:A.add(x)
 return A
def phi(p,k):return (p**k-1)//(p-1)
D=defaultdict(list)
for row in open('pairs10'):
 p,d,*r=map(int,row.split())
 D[p].append(set(r))
def stages(B):
 P=sieve(B)
 S={p:None for p in P}
 pure=0
 for j in range(1,50):
  T={}
  for p in S:
   F=set()
   for R in D.get(p,[]):
    if not R<=S.keys():continue
    H=[S[r] for r in R if S[r] is not None]
    if not H:F=None;break
    F|=set.intersection(*H)
   if F is None:pure=j
   elif p%4==1 and all(r in S and (S[r] is None or p in S[r]) for r in support((p+1)//2)):F.add(p)
   if F is None or F:T[p]=F
  if not T:return pure+1,j
  S=T
 raise AssertionError
for B in (3168,5002,10006,1000000):print('restricted catalogue',B,'pure,one-special',stages(B))
rows=set()
for line in open('factors'):
 p,a,*r=map(int,line.split())
 assert (p,a) not in rows
 rows.add((p,a))
assert len(rows)==263068
def smooth(v):
 for q in range(2,min(10000000,isqrt(v))+1):
  if q*q>v:break
  while v%q==0:v//=q
 return v<=10000000
# Trial division for all admissible 2..10 exponents through base 43.
checks=0
for p in sieve(43):
 for a in range(2,11):
  if a%2 and not (a%4==1 and p%4==1):continue
  assert ((p,a) in rows)==smooth(phi(p,a+1));checks+=1
print('small trial-division rows',checks)
A=[35437,71809,5107,1242217,26479]
P=prod(A)
S=prod(phi(p,3) for p in A)
G=gcd(P*P,S)
assert all(support(p)=={p} for p in A)
assert all((p,2) in rows for p in A)
assert G==5107**2*1242217*26479 and S<2*P**2
print('example G,D',G,P**2//G)
assert 10**44*2**180<10**99 and 10**95*2**360<10**204
# Multiplicity accounting on the large-index divisors. Toy cutoffs only.
from sympy import divisors, totient, cyclotomic_poly, factorint
from fractions import Fraction
phi_tab={d:int(totient(d)) for d in range(1,1001)}
tests=0
for b in (5,13,31,100):
 for k in range(b+1,1001):
  ds=divisors(k)
  t=min(d for d in ds if d>b)
  mass=sum(phi_tab[d] for d in ds if d%t==0)
  assert mass*t>=k*phi_tab[t]
  assert t<=b*b or phi_tab[t]==t-1
  tests+=1
print('totient sum sanity checks',tests)
tests=0
for p in (3,5,7,11,13):
 for d in range(3,65):
  z=int(cyclotomic_poly(d,p))
  small=prod(int(r)**int(e) for r,e in factorint(z).items() if r<=d)
  assert d%small==0 and (small==1 or small==max(factorint(d)))
  tests+=1
print('nonprimitive part sanity checks',tests)
assert 10**14<2**47 and 2**24>10**7 and (4*24)**2*2<10**7
assert 10**95*2**360<10**204 and 4*48<=10**7
