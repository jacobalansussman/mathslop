"""Check the two sharp examples and a small independent sieve cross-check."""
from math import prod,gcd,isqrt
import sys
def prime(p):
 return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def check(A,p0,steps):
 assert all(prime(p) and 2<p<=10000000 for p in A)
 f={p:(p**(a+1)-1)//(p-1) for p,a in A.items()}
 n=prod(p**a for p,a in A.items())
 s=prod(f.values())
 D=n//gcd(n,s)
 U=s//gcd(n,s)
 assert s<2*n and s%4 and n<=10**16*prod(A)*D**3
 v=0
 while U%3==0:U//=3;v+=1
 if steps==7:assert v==0
 if steps==9:assert v>=4
 if steps==8:assert 1<=v<=3
 assert steps==7 or v==expected
 T={p0}
 for i in range(1,steps+1):
  V=set()
  for p in sorted(T):
   z=f[p]
   for q in [2]+list(A):
    if q>2 and z%q==0:V.add(q)
    while z%q==0:z//=q
   if z>1:
    assert i==steps
    print('start',p0,'bases',len(A),'first exit',i,'source',p,'external odd cofactor',z,'v3(U)',v,'D',D)
    return
  T=V
 raise AssertionError('no escape')
from fractions import Fraction as F
for steps,start,inside,boundary in [
 (8,1,{19:6,701:2,70841:2},[39103,128341,492103]),
 (9,4,{19:4,151:2,911:2,830833:2,1093:2},[337,398581,861001])]:
 base={3:2,13:2,61:2,97:1,7:2}|inside
 upper=prod(F(p**(a+1)-1,(p-1)*p**a) for p,a in base.items())*prod(F(p,p-1) for p in boundary)
 assert upper<2
 for k in (range(3) if steps==8 else range(6)):
  expected=start+k
  check(base|{p:(3**k-1 if i==0 and k else 4) for i,p in enumerate(boundary)},3,steps)
A={p:2 for p in [2801,4933,43,37,631,331,193,127,67,4404047,102673,5419,5233,683,433,307,313,733,823,1009,1693,3877,42073,42407,66739,67271,868381,1070347,2426789,4849081,7908811]}
A.update({4801:1,7:4,3:30,1783:4,31:12})
check(A,4801,7)
p,d,r=6392117,30323,60647
assert all(prime(x) for x in (p,d,r)) and p%r!=1
assert pow(p,d,r**3)==1 and pow(p,d,r**4)!=1
print('exceptional cube independently checked, valuation 3')
# All p,d through 401. Compare the 10M catalogue restricted to supports <=401.
C=401
P=[i for i in range(3,C+1,2) if prime(i)]
expected=set()
for p in P:
 for d in P:
  z=(p**d-1)//(p-1)
  for r in P:
   while z%r==0:z//=r
  if z==1:expected.add((p,d))
actual=set()
for line in sys.stdin:
 p,d,*r=map(int,line.split())
 if p<=C and max(r)<=C:actual.add((p,d))
assert actual==expected
print('brute force C',C,'tested',len(P)**2,'smooth',len(actual))
