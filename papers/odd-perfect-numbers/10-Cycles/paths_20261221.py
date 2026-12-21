import sys
from collections import defaultdict,Counter
from math import isqrt
from array import array
B=int(sys.argv[1])
sp=array('I',[0])*(B+1)
for i in range(2,isqrt(B)+1):
 if not sp[i]:
  for j in range(i*i,B+1,i):
   if not sp[j]:sp[j]=i
def factors(n):
 s=set()
 while n>1:
  p=sp[n] or n
  s.add(p)
  while n%p==0:n//=p
 return s
P=range(3,B+1,2)
P={p for p in P if not sp[p]}
D=defaultdict(list)
deg=Counter()
for ln in sys.stdin:
 p,d,*rs=map(int,ln.split())
 assert p in P and d in P and rs and set(rs)<=P
 z=(p**d-1)//(p-1)
 for r in rs:
  assert z%r==0
  while z%r==0:z//=r
 assert z==1
 D[p].append((d,set(rs)))
 deg[d]+=1
print('cap',B,'primes',len(P),'sources',len(D),'degrees',sorted(deg.items()))
Q={p:factors((p+1)//2) for p in P if p%4==1}
# None represents the entire set of optional special bases, including 0 for none.
# Finite sets are nonempty. Absence means the empty set.
A={p:None for p in P}
j=0;levels=[A]
while A:
 W={}
 for p in A:
  X=set()
  for d,H in D.get(p,()):
   if not all(r in A for r in H):continue
   Y=[A[r] for r in H if A[r] is not None]
   if not Y:
    X=None;break
   X.update(set.intersection(*Y))
  if X is not None and p in Q and all(r in A and (A[r] is None or p in A[r]) for r in Q[p]):
   X.add(p)
  if X is None or X:W[p]=X
 print('next',len(W),'universal',sum(v is None for v in W.values()),'largest finite',max((len(v) for v in W.values() if v is not None),default=0))
 j+=1
 levels.append(W)
 if len(W)<15:print('last',W)
 if W==A:
  print('stuck',len(W));break
 A=W
assert not A and j==13
def phi(p,d):return (p**d-1)//(p-1)
def dfs(left,fixed,N,S,q,balance):
 global calls,completed
 calls+=1
 if S>2*N:return
 if not left or max(left)[0]==0:
  completed+=1
  boundary={x for t,x in left if x not in fixed}
  if depth==8 and slack==3:print('interior',fixed,'boundary',sorted(boundary),'special',q)
  H=Counter()
  if balance:
   for p,d in fixed.items():
    z=phi(p,d)
    if d==2:z//=2
    for r in (Q[p] if d==2 else next(R for k,R in D[p] if k==d)):
     while z%r==0:z//=r;H[r]+=1
    assert z==1
  for choice in ([q] if q else [0]+[x for x in sorted(boundary) if x in Q]):
   A=fixed|{x:(2 if x==choice else 3) for x in sorted(boundary)}
   n=s=1
   for p,d in A.items():
    e=d-1
    if balance:
     while p==3 and e+slack<H[p]:e+=(4 if p==choice else (2*d if p in fixed else 2))
    s*=phi(p,e+1);n*=p**e
   if s<=2*n:return A
  return
 t,x=max(left);rem=left-{(t,x)}
 if x in fixed:return dfs(rem,fixed,N,S,q,balance)
 choices=D.get(x,[])
 if not q and x in Q:choices=choices+[(2,Q[x])]
 for d,r in choices:
  a=x if d==2 else q
  if any(v not in levels[t-1] or (a and levels[t-1][v] is not None and a not in levels[t-1][v]) for v in r):continue
  ans=dfs(rem|{(t-1,v) for v in r},fixed|{x:d},N*x**(d-1),S*phi(x,d),a,balance)
  if ans:return ans
for depth,slack in [(9,None),(8,3),(7,0),(7,1),(7,2),(7,3)]:
 calls=completed=0;count=0
 for p in sorted(levels[depth]):
  ans=dfs({(depth,p)},{},1,1,0,slack is not None)
  if ans:
   count+=1
   print("relaxed survivor only",p,ans)
   break
 print('depth',depth,'slack',slack,'calls',calls,'completed',completed,'survivors found',count)
 if (depth,slack) in [(9,None),(8,3),(7,0)]:assert count==0
 if count:break
