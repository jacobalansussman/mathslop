"""Exact checks for the weighted overlap draft. No external packages."""
from fractions import Fraction as F

from math import prod
from collections import Counter

def check(x):
    if not x: raise ValueError('failed check')

def factors(n):
    ans=Counter()
    q=2
    while q*q<=n:
        while n%q==0:
            ans[q]+=1
            n//=q
        q=3 if q==2 else q+2
    if n>1:ans[n]+=1
    return ans

def rad(n):return prod(factors(n))
def sig(p,a):return (p**(a+1)-1)//(p-1)
# Verify the kernel inequality and the supplier identity for genuine local factorizations.
cases=bridges=pos=0
for p in range(3,50,2):
    if rad(p)!=p or len(factors(p))!=1:continue
    for a in range(2,11):
        f=sig(p,a)
        v=factors(f)
        k=prod(q for q,d in v.items() if d%2)
        check(k*f>=prod(v)**2)
        check(F(p**(a-1),prod(v)) <= F(p**(a+1),rad(p**(a+1)*(p**(a+1)-1))))
        cases+=1
        if a%2:continue
        for pi in v:
            if v[pi]!=1:continue
            d=f//pi
            u=pi+1
            pt=1
            while u%p==0:
                pt*=p
                u//=p
            check(pt<=p**a and ((p-1)*d-1)%pt==0)
            B=((p-1)*d-1)//pt
            C=(p-1)*d*u
            check(p**(a+1)//pt+B==C and B%p)
            if a==2:check(pt==1)
            if pt>1: check(d*2>=pt)
            check(pt**2<=4*sig(p,a))
            if a==8 and f%3:check(p%3!=1)
            bridges+=1
            pos+=int(pt>1)
print('kernel cases, bridges, bridges with t>0',cases,bridges,pos)
# Check the six-deletion averaging lemma on arbitrary valuations up to nine.
# Each target supplies a number of disjoint pairs capped by its exponent.
vecs=0
for u in range(1,10):
    for bits in range(1<<8):
        h=bits.bit_count()
        c=min(u//2,h//2)
        for target in range(9):
            hits=[i for i in range(9) if i!=target]
            kept=sum(min(u//2,(h-((bits>>hits.index(i))&1))//2)
                     for i in range(6) if i!=target)
            check(kept>=3*c)
            vecs+=1
print('deletion checks',vecs)
# Coordinate bounds in order T,J,Delta,constant. Use log 2 < 1, log 27 < 4.
def add(*xs):return tuple(sum(t) for t in zip(*xs))
def mul(k,x):return tuple(k*v for v in x)
T,J,D,O=[tuple(int(i==j) for j in range(4)) for i in range(4)]
Y=mul(4,T)
def upper(v,bound):check(all(x<=y for x,y in zip(v,bound)))
def finish(w):return add(mul(3,w),mul(2,Y),J,O)
general=(392,49,30,200)
strong=(296,37,30,200)
for a in (4,6,8):
    w=mul(a,add(mul(4,Y),mul(2,J),mul(8,O)))
    upper(finish(w),general if a==8 else strong)
    print('small supplier',a,finish(w))
# Large supplier (1/2 - 4/a) W <= 2T+Y/2+J/2+2log2+Delta.
check(F(1,2)-F(4,10)==F(1,10))
w=mul(10,add(mul(2,T),mul(F(1,2),Y),mul(F(1,2),J),mul(2,O),D))
upper(finish(w),strong)
print('large supplier',tuple(map(int,finish(w))))
for v in [finish(mul(6,T)),finish(add(mul(2,Y),mul(6,O))),
          add(mul(4,Y),mul(3,J),mul(4,O)),add(mul(10,T),J)]:
    upper(v,strong)
check(F(1,4)-F(4,17)==F(1,68))
check(10**1500>(5*10**16)**68)
check(296*2<600 and 392*2<800)
print('coefficient checks passed')
