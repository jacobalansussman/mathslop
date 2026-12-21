"""Check all limiting ratios, audit table inputs and count primes needed above the cut."""
from fractions import Fraction as F
from math import prod,isqrt
from pathlib import Path
from hashlib import sha256
assert __debug__
B=10**7
for n,d in [('factors','439e790258e34d4aaf2a08dbedeb297cfe7bcf34e39d2764750ebd6cc9692aa9'),('triples','e0d360bd17278f234d7d7e27fdaf6f90e0173d95619d31db4b36e9ab0d804918')]:
 assert sha256(Path(n).read_bytes()).hexdigest()==d
def prime(n):
 return n>1 and all(n%p for p in range(2,isqrt(n)+1))
def sig(p,a):return (p**(a+1)-1)//(p-1)
cases=[
 ('T1',{3:4},[11],F(1331,810)),
 ('E1',{3:4,11:4,5:1},[3221],F(10374841,5259870)),
 ('T2',{3:2,5:6,13:2},[61,19531],F(1419412514881,714065625000)),
 ('E2',{3:6,7:2,19:2,1093:2,13:1},[127,398581],F(2562362835925369,1281253225330260)),
 ('T3',{3:2,13:2},[61,5,163],F(606523,303264))]
C=10**22
goals=[]
for label,A,T,R in cases:
 assert len(set(A)|set(T))==len(A)+len(T)
 assert all(p<=B and p%2 and prime(p) for p in [*A,*T])
 M=prod(p**a for p,a in A.items())
 s=prod(sig(p,a) for p,a in A.items())
 assert s%4 and (2*M*prod(p*p for p in T))%s==0
 assert F(s,M)*prod(F(p,p-1) for p in T)==R<2
 assert sum(a%2 for a in A.values())+len(T)==int(label[1])+(label[0]=='E')
 if label in ['E2','T3']:assert F(3999,2000)*F(25001,25000)<R
 # log(2/R) = sum_{j>=1} (1-R/2)^j / j.
 z=1-R/2
 a=sum(z**i/i for i in range(1,61))
 b=a+z**61/(61*(1-z))
 goals.append((int(a*C),int(b*C)+1,label))
 print(label,'fixed m',M,'fixed sigma',s,'ratio limit',R,'log floor',int(a*C),flush=True)
goals.sort(reverse=True)
# Odd-only segments above B, no prime table dependency.
end=600000000
t=isqrt(end)
sieve=bytearray([1])*(t+1)
for i in range(2,isqrt(t)+1):
 if sieve[i]:sieve[i*i::i]=bytes(1+(t-i*i)//i)
ps=[i for i in range(3,t+1,2) if sieve[i]]
lo=hi=n=0
W=2000000
for start in range(B+1,end,W):
 length=(min(start+W,end+1)-start)//2
 A=bytearray([1])*length
 for p in ps:
  if p*p>=start+2*length:break
  x=max(p*p,(start+p-1)//p*p)
  if x%2==0:x+=p
  i=(x-start)//2
  if i<length:A[i::p]=bytes(1+(length-1-i)//p)
 for i,ok in enumerate(A):
  if not ok:continue
  p=start+2*i
  # 1/p + 1/(2p^2) + remainder in [0,1/(3p^2(p-1))]
  term=C//p+C//(2*p*p)
  err=3+C//(3*p*p*(p-1))
  before=hi
  lo+=term;hi+=term+err;n+=1
  if hi>=goals[-1][0]:
   a,b,label=goals.pop()
   assert before<a and lo>b
   print(label,'minimum count',n,'last prime',p,'previous upper',before,'new lower',lo,flush=True)
   if not goals:break
 if not goals:break
assert not goals
