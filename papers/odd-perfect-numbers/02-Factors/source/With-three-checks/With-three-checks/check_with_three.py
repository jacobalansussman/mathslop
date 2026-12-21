"""Verify the finite proof in Odd-perfect-with-three.pdf, using only Python 3.
The large-sieve estimate and the factor-count identities are mathematical inputs.
No full factorization of a divisor sum is needed.
"""
import json
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import isqrt,prod
from pathlib import Path

def require(ok, why):
    if not ok: raise ArithmeticError(why)

def sigma(p,a):
    return sum(p**i for i in range(a+1))

def load():
    global parts
    data=json.loads(Path(__file__).with_name('with_three_data.json').read_text())
    prime={2}
    for p in sorted(map(int,data['order'])):
        a,fs=data['order'][str(p)]
        require(p>2 and all(int(r) in prime and e>=1 for r,e in fs.items()),'prime dependencies')
        require(prod(int(r)**e for r,e in fs.items())==p-1,'order factorization')
        require(pow(a,p-1,p)==1 and all(pow(a,(p-1)//int(r),p)!=1 for r in fs),'order')
        prime.add(p)
    parts={}
    for key,fs in data['parts'].items():
        p,a=map(int,key.split(','))
        d={int(r):v for r,v in fs.items()}
        require(all(r in prime and r>3 and v>0 for r,v in d.items()),'factor primality')
        require(sigma(p,a)%prod(r**v for r,v in d.items())==0,'divisor list')
        parts[key]=d
    print('Verified',len(prime)-1,'order certificates and',len(parts),'partial divisor lists.')

def partial(p,a):
    return parts.get(f'{p},{a}',{})

def primes(left,right):
    return [n for n in range(left,right) if n>=2 and all(n%d for d in range(2,isqrt(n)+1))]

def F(p):return p*p+p+1

def lb(r):
 # If a square test succeeds the lower bound is reduced even when the
 # integer that realizes it is composite. No inferred primality is needed.
 if F(isqrt(r))==r and isqrt(r)>=5:return 0
 if F(isqrt(3*r))==3*r and isqrt(3*r)>=7:return 1
 return 2

def possible(s,cap):
 global nn
 def solve(st,ff,cst):
  global nn
  nn+=1
  if min(ff)<min(701,s) or cst>cap:return True
  if any(ff[r]>st.get(r,4) for r in ff):return True
  rem=[r for r in ff if r not in st]
  if not rem or len(st)>45 or nn>6000:return False
  def ops(p):
   if p%3==2:return [2] if ff[p]<=2 else []
   z=[4] if p%5!=1 else []
   if ff[p]<=2 and cst+2*lb(p)<=cap:z.append(2)
   if ff[p]<=1 and p%4==1 and 1 not in st.values() and cst+3*lb(p)<=cap:z.append(1)
   return z
  p=min(rem,key=lambda p:(len(ops(p)),p))
  for a in ops(p):
   w=partial(p,a);total=cst
   if p%3==1:total+=(4-a)*lb(p)
   if s==97 and p==97:total+= (4-a)+2
   if s==97 and p==1674289:total+=2
   if a!=2:
    total+=sum((6+lb(r))*n for r,n in w.items() if r%3==1)
   else:
    rest=F(p)//((3 if p%3==1 else 1)*prod(r**n for r,n in w.items()))
    d=sum(w.values())+int(rest>1)
    weight=sum(lb(r)*n for r,n in w.items())
    if p%3==2 and d>=4:total+=4+weight+6*(d-4)
    if p%3==1 and d>=3:total+=1+weight+6*(d-3)
    if p%3==2 and d==3 and rest==1:total+=max(0,weight-2)
   dd=ff.copy()
   for r,n in w.items():dd[r]=dd.get(r,0)+n
   if not solve(st|{p:a},dd,total):return False
  return True
 nn=0
 return solve({},{s:0},0)

def run():
 for r in (97,1674289):
  require(F(isqrt(r))!=r and F(isqrt(3*r))!=3*r,'U target')
 for r,x,y in [(97,35,61),(1674289,1976077,3046789)]:
  require(F(x)%r==F(y)%r==0 and x%r!=y%r and 0<x<y<2*r and x%2==y%2==1,'root test')
 require(41*48197==1976077 and 3046789**2>3*1674289**2,'no link')
 require(Q(F(3)*F(5)*F(7),3**2*5**2*7**2)>2,'abundance')
 require(all(r in primes(r,r+1) for r in [31,11,331,63601,37861]),'primes at 5')
 require(sigma(31,4)%11==F(11)%7==F(331)%7==0 and F(31)==3*331,'forced 7')
 require(sigma(331,4)%(63601*37861)==0 and lb(63601)==lb(37861)==2,'case 5')
 low=[p for p in primes(7,701) if not possible(p,22)]
 print('possible least primes besides 3 up to 700:',low,flush=True)
 high=[p for p in primes(701,5000) if not possible(p,22)]
 print('possible divisors in [701,5000):',high,flush=True)
 require(not low,'least prime')
 R=360000000000
 P=(Q('0.054043')+Q('0.176828')+Q(1,701)+Q(3,1000)+Q(10000,R))/Q('.92')
 B=Q(1,6*695)
 E=Q(3,6*692)
 score=sum(Q(1,p-1) for p in high)
 total=P+score+9*B+15*E+Q(22,5000)+Q(1,4999)
 print('small reciprocal bound',float(score),'P',float(P),'overall log bound',float(total))
 require(total<Q('0.282')<Q(2,7),'logarithmic comparison')
 print('PASS: finite checks only.')
if __name__=='__main__':
 load()
 run()
