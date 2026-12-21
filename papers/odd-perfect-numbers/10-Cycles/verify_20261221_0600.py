"""Use the 0400 and 0500 directories as described in the accompanying note."""
from fractions import Fraction as F
from math import factorial,isqrt
from pathlib import Path
from bisect import bisect_right
from hashlib import sha256
import json,base64,zlib
if not __debug__: raise RuntimeError('Assertions needed')
old=Path('../0400')
grid=Path('../0500/grid.log')
assert sha256(grid.read_bytes()).hexdigest()=='9a010225849d818db4c5de6e6cedc8fb7c6440d86eb2f616d972bbbba8d004e3'
def up(a,b):return (a+b-1)//b
def ceil(v):return up(v.numerator,v.denominator)
def expr(x):return sum(F(x**i,factorial(i)) for i in range(140))
def loglo(x,n=20):return sum(x**j/j for j in range(1,n+1)) # -log(1-x)
def display(v):return ceil(v*10**12)
M=10**6
T=10**14
Y=10**11
D=10**15
S=10**16
C=F(39,19)
q=18397
_,blocks,paths=json.loads(zlib.decompress(base64.b64decode((old/'chains_20261221_0400.txt').read_text())))
surv=set()
mass={}
for line in (old/'finite.log').read_text().splitlines():
    w=line.split()
    if w[0]=='p':surv.add(int(w[1]))
    if w[0]=='large':mass[int(w[1])]=int(w[3])
assert len(surv)==2854 and set(map(int,paths))<=surv
assert mass=={1:667649555856,3:597948160046}
A=surv-{int(s) for s,v in paths.items() if max(v)<=T and all(max(blocks.get(str(t),[0]))<=T for t in v)}
assert min(A)==1531 and min(A)**2>M and 3*240**2<4*min(A)**2
assert min(t for t in A if t%12==1 and (t+1)//2 in A)==q
for r in A:
    p=isqrt(3*r*r)
    assert p*p+p+1!=3*r*r
print('possible small ordinary',len(A),min(A),'split special lower',q)
small=sum((1 if p%3==2 else C)*F(1,p-1) for p in A)
err=sum(F(2,(p-1)**2) for p in A)+F(2,M-1)
base=small+C*err+C*F(2,M)+(mass[1]+C*mass[3])/10**14
print('upper units 1e-12, base',display(base))
budget=F(1,500)
assert 3*(F(1,q)+budget)<=F(1,37)
assert q>4**4 and F(1,6)+F(1,4)+F(2,q**2)<F(42,100)
assert F(11,4)**9<q and expr(10)>q and expr(33)>T
assert sum(F(1,factorial(i)) for i in range(8))+F(2,factorial(8))<F(11,4)
assert F(42,100)*37*16/(3*9)+F(3,q)<10
qcost=2*(1+C)*(F(1,M)+F(10,2*q)+F(10,q))
assert 2*C*(F(1001,1000)+F(3*33+30,10**7))<5
print('q cost',display(qcost))
g={1:[],3:[],0:[]}
for row in grid.read_text().splitlines():
    d,j,m=map(int,row.split())
    assert j==len(g[d])
    g[d].append(m)
u=[]
b=D
for i in range(26501):
    u.append(up(b,D))
    b=up(1001*b,1000)
def integrate(Z):
    x=Y
    v={1:0,3:0}
    steps=0
    while x<Z:
        y=min(Z,x+x//10000)
        j=bisect_right(u,isqrt((y-Y)//80))-1
        assert 0<j and 80*u[j]**2<=y-Y and u[j]<Y
        size=up(y-Y,6)+u[j]**2+1
        for d in (1,3):
            cnt=2*u[j]+up(size*D*(q-3),g[d][j]*(q-7))
            v[d]+=up(cnt*(y-x)*S,x*y)
        x=y
        steps+=1
    print('steps',steps,'level',u[j])
    return F(v[1],S)+C*F(v[3],S)
for special,Z in [(5,3*10**11),(17,10**17),(53,10**19),(q,10**20)]:
    v=integrate(Z)
    lower=loglo(F(1,4))- (loglo(F(1,special))+F(1,special**20*(special-1)))
    gap=lower-base-budget-v-(qcost if special==q else 0)
    print(special,Z,display(v),int(gap*10**12),int(gap*Z/(1+C)))
    target={5:1620000000,17:298*10**12,53:54*10**15,q:545*10**15}[special]
    assert gap*Z>(1+C)*target
assert F(126,100)*37*16/(3*9)+F(3,q)<30
assert F(1001,1000)*(10**7-1)>10**7
assert 3999*(F(5,10**7)+F(1,T))<budget
assert loglo(F(1,16))-budget>F(1,17)
n=1620000000
assert (F(2*n,3))**5>(36*n)**4
assert 2**100>18*n*10**16 and F(n+1,n)**5<2**4
assert 2*n//5==648000000
# Numerical checks on the witness rows from Gemini 0530, no Lean execution
wits={17:[1871,409,14009],19:[1597,191,419],23:[47,8971,47],
      29:[59,59,59,523],31:[683,1861,311,50159]}
checked=0
for d,rs in wits.items():
    for p,r in zip([3,5,7,11],rs):
        v=(p**d-1)//(p-1)
        assert all(r%i for i in range(2,isqrt(r)+1))
        assert v%r==0 and v%(r*r)!=0 and r<=p**(d-1)
        checked+=1
print('Gemini numerical witnesses',checked)
print('All arithmetic checks passed')
assert F(31*57,25*49)>F(18,13)
assert [p for p in range(5,53,12) if p not in (5,17)]==[29,41]
assert (29+1)%10==0 and (41+1)%14==0
assert F(3,2)*F(5,4)==F(15,8)
print('Small exceptional cases passed')
